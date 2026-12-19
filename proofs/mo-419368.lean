import OMAStatements.S_mo_419368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419368.main := by
  classical
  intro d
  let e : Finset (Fin d) ≃ Fin (Fintype.card (Finset (Fin d))) :=
    Fintype.equivFin (Finset (Fin d))
  let c : Finset (Fin d) → ℝ := fun A => ((e A : ℕ) : ℝ)
  let g : Finset (Fin d) → (Fin d → ℝ) := fun A x =>
    (if x ∈ A then (1 : ℝ) else (-1 : ℝ)) * (1 + c A)
  let Fd : Set (Fin d → ℝ) := Set.range g
  have c_nonneg : ∀ A : Finset (Fin d), 0 ≤ c A := by
    intro A
    dsimp [c]
    positivity
  have c_inj : Function.Injective c := by
    intro A B h
    dsimp [c] at h
    have hnat : (e A : ℕ) = (e B : ℕ) := by
      exact_mod_cast h
    exact e.injective (Fin.ext hnat)
  have g_inj : ∀ (x : Fin d) (A B : Finset (Fin d)), g A x = g B x → A = B := by
    intro x A B h
    have hmem : x ∈ A ↔ x ∈ B := by
      constructor
      · intro hxA
        by_contra hxB
        have hA_ge : (1 : ℝ) ≤ g A x := by
          dsimp [g]
          simp [hxA]
          linarith [c_nonneg A]
        have hB_le : g B x ≤ (-1 : ℝ) := by
          dsimp [g]
          simp [hxB]
          linarith [c_nonneg B]
        linarith
      · intro hxB
        by_contra hxA
        have hB_ge : (1 : ℝ) ≤ g B x := by
          dsimp [g]
          simp [hxB]
          linarith [c_nonneg B]
        have hA_le : g A x ≤ (-1 : ℝ) := by
          dsimp [g]
          simp [hxA]
          linarith [c_nonneg A]
        linarith
    have hc : c A = c B := by
      by_cases hxA : x ∈ A
      · have hxB : x ∈ B := hmem.mp hxA
        have h' : g A x = g B x := h
        dsimp [g] at h'
        simp [hxA, hxB] at h'
        linarith
      · have hxB : x ∉ B := by
          intro hxB
          exact hxA (hmem.mpr hxB)
        have h' : g A x = g B x := h
        dsimp [g] at h'
        simp [hxA, hxB] at h'
        linarith
    exact c_inj hc
  have shatter : OMA.S_mo_419368.ShattersAt Fd Finset.univ (1 : ℝ) := by
    intro A _
    refine ⟨g A, ?_, ?_⟩
    · dsimp [Fd]
      exact ⟨A, rfl⟩
    · intro x _
      constructor
      · intro hxA
        dsimp [g]
        simp [hxA]
        linarith [c_nonneg A]
      · intro hxA
        dsimp [g]
        simp [hxA]
        linarith [c_nonneg A]
  let L : (Fin d × ℝ) → (Fin d → ℝ) := fun p =>
    if h : ∃ A : Finset (Fin d), g A p.1 = p.2
    then g (Classical.choose h) else g ∅
  have hLearn : ∀ f ∈ Fd, ∀ x : Fin d, L (x, f x) = f := by
    intro f hf x
    dsimp [Fd] at hf
    rcases hf with ⟨A, hAf⟩
    rw [← hAf]
    let hExists : ∃ B : Finset (Fin d), g B x = (g A) x := ⟨A, rfl⟩
    have hChooseEq : g (Classical.choose hExists) x = (g A) x :=
      Classical.choose_spec hExists
    have hChooseA : Classical.choose hExists = A := g_inj x _ A hChooseEq
    have hLapply : L (x, (g A) x) = g (Classical.choose hExists) := by
      dsimp [L]
      rw [dif_pos hExists]
    rw [hLapply, hChooseA]
  refine ⟨Fd, L, ?_⟩
  exact ⟨shatter, hLearn⟩
