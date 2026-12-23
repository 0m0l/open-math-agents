import OMAStatements.S_mo_179898

-- Reduction mo-179898.R1 of Does $S^4$ have a "symplecto-homeomorphic" structure?
-- Credit: @EN1AK

/-!
# A two-chart reduction of the symplectohomeomorphic four-sphere problem

`H1` isolates the elementary topological input: two Euclidean charts covering the
four-sphere. `H2` is the analytic heart of the question, namely symplectic
approximation of the two cross transitions. The diagonal transitions are proved
below by constant sequences of identity partial homeomorphisms, so they do not
remain as additional hypotheses.
-/

open Filter Set Topology Uniformity
open scoped ContDiff
open OMA.S_mo_179898

namespace OMA.R_mo_179898_R1

/-- Two Euclidean charts cover the four-sphere. -/
def H1 : Prop :=
  ∃ e₀ e₁ : OpenPartialHomeomorph FourSphere Model,
    ∀ x : FourSphere, x ∈ e₀.source ∨ x ∈ e₁.source

/-- Both cross transitions of any two charts admit symplectic approximations. -/
def H2 : Prop :=
  ∀ e₀ e₁ : OpenPartialHomeomorph FourSphere Model,
    IsSymplecticLimit (e₀.symm.trans e₁) ∧
      IsSymplecticLimit (e₁.symm.trans e₀)

/-- The identity on an open set is a symplectomorphism for `standardForm`. -/
lemma isSymplectomorphism_ofSet (s : Set Model) (hs : IsOpen s) :
    IsSymplectomorphism (OpenPartialHomeomorph.ofSet s hs) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffOn ℝ ∞ (fun x : Model => x) s
    exact contDiffOn_id
  · change ContDiffOn ℝ ∞ (fun x : Model => x) s
    exact contDiffOn_id
  · intro x hx u v
    change standardForm ((fderivWithin ℝ (fun y : Model => y) s x) u)
      ((fderivWithin ℝ (fun y : Model => y) s x) v) = standardForm u v
    have hderiv : fderivWithin ℝ (fun y : Model => y) s x =
        ContinuousLinearMap.id ℝ Model := by
      rw [show (fun y : Model => y) = id from rfl]
      exact fderivWithin_id (hs.uniqueDiffWithinAt hx)
    rw [hderiv]
    rfl

/-- Every diagonal transition is a symplectic limit, by a constant approximation. -/
lemma diagonal_isSymplecticLimit (e : OpenPartialHomeomorph FourSphere Model) :
    IsSymplecticLimit (e.symm.trans e) := by
  let t := e.symm.trans e
  let a : ℕ → OpenPartialHomeomorph Model Model :=
    fun _ => OpenPartialHomeomorph.ofSet t.source t.open_source
  change IsSymplecticLimit t
  refine ⟨a, ?_, ?_⟩
  · intro n
    exact ⟨rfl, isSymplectomorphism_ofSet t.source t.open_source⟩
  · intro u hu x hx
    refine ⟨t.source, self_mem_nhdsWithin, .of_forall ?_⟩
    intro n y hy
    have heq : t y = y := by
      have h := (OpenPartialHomeomorph.symm_trans_self e).2 hy
      simpa [t] using h
    change (t y, y) ∈ u
    rw [heq]
    exact refl_mem_uniformity hu

theorem main : H1 → H2 → type_of% @OMA.S_mo_179898.main := by
  rintro ⟨e₀, e₁, hcover⟩ hcross
  refine ⟨{e₀, e₁}, ?_, ?_⟩
  · intro x
    rcases hcover x with hx | hx
    · exact ⟨e₀, by simp, hx⟩
    · exact ⟨e₁, by simp, hx⟩
  · intro e he e' he'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
    rcases he with he | he <;> rcases he' with he' | he'
    · subst e
      subst e'
      exact diagonal_isSymplecticLimit e₀
    · subst e
      subst e'
      exact (hcross e₀ e₁).1
    · subst e
      subst e'
      exact (hcross e₀ e₁).2
    · subst e
      subst e'
      exact diagonal_isSymplecticLimit e₁

end OMA.R_mo_179898_R1
