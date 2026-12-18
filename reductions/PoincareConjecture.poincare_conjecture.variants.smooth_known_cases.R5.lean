import FormalConjectures.Millennium.Poincare

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_known_cases.R5 of PoincareConjecture — smooth known cases
-- Credit: @50415504170
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-! # Splitting the known smooth cases by the theorem that settles them

* `H1`: dimension 1 (classification of compact 1-manifolds).
* `H2`: dimension 2 (classification of surfaces and uniqueness of smooth structures).
* `H3`: dimension 3 at universe 0: exactly the statement `smooth_for_three` (Perelman, Moise).
* `H4`: dimensions 5, 6, 12, 56, 61 (h-cobordism theorem, Kervaire–Milnor, Wang–Xu).

Everything else is proved here: `SmoothConjectureFor n` does not depend on the universe of the
manifold (`smoothConjectureFor_iff_zero`), because a manifold homotopy equivalent to a small
space is small, and smooth atlases transport along homeomorphisms.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R5

universe u

open PoincareConjecture
open scoped Manifold ContDiff Topology unitInterval ContinuousMap

def H1 : Prop := SmoothConjectureFor.{0} 1

def H2 : Prop := SmoothConjectureFor.{0} 2

def H3 : Prop := SmoothConjectureFor.{0} 3

def H4 : Prop := ∀ n : ℕ, n ∈ ({5, 6, 12, 56, 61} : Set ℕ) → SmoothConjectureFor.{0} n

/-- A charted space homotopy equivalent to a space in `Type` is small: a point is determined by
its image in the small space and by the chart coordinates of the homotopy path that brings it
back to itself. -/
lemma small_of_homotopyEquiv (E K : Type) [TopologicalSpace E] [TopologicalSpace K]
    (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (h : M ≃ₕ K) : Small.{0} M := by
  classical
  obtain ⟨H⟩ := h.left_inv
  let γ (x : M) (t : I) : M := H (t, x)
  have hγ (x : M) : Continuous (γ x) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  refine small_of_injective (f := fun x : M => (h x, fun s t : I => chartAt E (γ x s) (γ x t))) ?_
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h0, hc⟩ := hxy
  let S : Set I := {t | γ x t = γ y t}
  have hS : IsClopen S := by
    refine ⟨isClosed_eq (hγ x) (hγ y), isOpen_iff_mem_nhds.mpr fun s hs => ?_⟩
    change γ x s = γ y s at hs
    let e := chartAt E (γ x s)
    have hx : e.source ∈ 𝓝 (γ x s) := e.open_source.mem_nhds (mem_chart_source _ _)
    have hy : e.source ∈ 𝓝 (γ y s) := hs ▸ hx
    filter_upwards [(hγ x).continuousAt hx, (hγ y).continuousAt hy] with t ht hu
    refine e.injOn ht hu ?_
    have := congrFun (congrFun hc s) t
    simpa only [e, ← hs] using this
  have h0S : (0 : I) ∈ S := by
    change H (0, x) = H (0, y)
    simpa using congrArg h.invFun h0
  have h1S : (1 : I) ∈ S := (hS.eq_univ ⟨0, h0S⟩).symm ▸ Set.mem_univ _
  change H (1, x) = H (1, y) at h1S
  simpa using h1S

/-- A smooth atlas transports along a homeomorphism, which becomes a diffeomorphism. -/
lemma transport_atlas {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (h : N ≃ₜ M) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N),
      Nonempty (N ≃ₘ⟮𝓡 n, 𝓡 n⟯ M) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T (a : OpenPartialHomeomorph M E) := h.transOpenPartialHomeomorph a
  have hT (a b : OpenPartialHomeomorph M E) : (T a).symm.trans (T b) = a.symm.trans b := by
    apply OpenPartialHomeomorph.ext
    · intro z
      change b (h (h.symm (a.symm z))) = b (a.symm z)
      rw [h.apply_symm_apply]
    · intro z
      change a (h (h.symm (b.symm z))) = a (b.symm z)
      rw [h.apply_symm_apply]
    · ext z
      change (z ∈ a.target ∧ h (h.symm (a.symm z)) ∈ b.source) ↔
        (z ∈ a.target ∧ a.symm z ∈ b.source)
      rw [h.apply_symm_apply]
  let cs : ChartedSpace E N :=
    { atlas := T '' atlas E M
      chartAt := fun x => T (chartAt E (h x))
      mem_chart_source := fun x => mem_chart_source E (h x)
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas E (h x), rfl⟩ }
  have hg : HasGroupoid N (contDiffGroupoid ∞ (𝓡 n)) := by
    constructor
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [hT]
    exact (contDiffGroupoid ∞ (𝓡 n)).compatible ha hb
  have hm : IsManifold (𝓡 n) ∞ N := IsManifold.mk' _ _ _
  refine ⟨cs, hm, ⟨{ toEquiv := h.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h x)) (h (h.symm ((chartAt E (h x)).symm z)))) _
      ((chartAt E (h x)) (h x))
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id («I» := 𝓡 n) (n := ∞) (x := h x))).2
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨h.symm.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ∞
      (fun z => (chartAt E (h (h.symm x))) (h (h.symm ((chartAt E x).symm z)))) _
      ((chartAt E x) x)
    simp only [h.apply_symm_apply]
    exact (contMDiffAt_iff.mp (contMDiffAt_id («I» := 𝓡 n) (n := ∞) (x := x))).2

/-- The smooth Poincaré conjecture for manifolds in `Type` implies it in every universe. -/
theorem smoothConjectureFor_of_zero {n : ℕ} (h0 : SmoothConjectureFor.{0} n) :
    SmoothConjectureFor.{u} n := by
  intro M _ _ _ _ h
  classical
  let _ : Small.{0} M := small_of_homotopyEquiv (EuclideanSpace ℝ (Fin n)) _ M h
  let q : Shrink.{0} M ≃ M := (equivShrink M).symm
  let _ : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced q inferInstance
  let e : Shrink.{0} M ≃ₜ M :=
    { toEquiv := q
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by simpa using (continuous_id : Continuous (id : M → M))) }
  let _ : T2Space (Shrink.{0} M) := e.isEmbedding.t2Space
  obtain ⟨_, _, ⟨d⟩⟩ := transport_atlas (n := n) e
  obtain ⟨s⟩ := h0 (Shrink.{0} M) (d.toHomeomorph.toHomotopyEquiv.trans h)
  exact ⟨d.symm.trans s⟩

/-- Conversely, the conjecture in any universe implies it in `Type`, through `ULift`. -/
theorem smoothConjectureFor_zero_of {n : ℕ} (hu : SmoothConjectureFor.{u} n) :
    SmoothConjectureFor.{0} n := by
  intro M _ _ _ _ h
  let e : ULift.{u} M ≃ₜ M := Homeomorph.ulift
  let _ : T2Space (ULift.{u} M) := e.isEmbedding.t2Space
  obtain ⟨_, _, ⟨d⟩⟩ := transport_atlas (n := n) e
  obtain ⟨s⟩ := hu (ULift.{u} M) (d.toHomeomorph.toHomotopyEquiv.trans h)
  exact ⟨d.symm.trans s⟩

/-- `SmoothConjectureFor n` does not depend on the universe. -/
theorem smoothConjectureFor_iff_zero (n : ℕ) :
    SmoothConjectureFor.{u} n ↔ SmoothConjectureFor.{0} n :=
  ⟨smoothConjectureFor_zero_of, smoothConjectureFor_of_zero⟩

theorem main : H1 → H2 → H3 → H4 →
    type_of% @PoincareConjecture.poincare_conjecture.variants.smooth_known_cases := by
  intro h1 h2 h3 h4 n hn
  apply smoothConjectureFor_of_zero
  simp only [SmoothTrueValues, Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | hn
  · exact h1
  · exact h2
  · exact h3
  · exact h4 n (by simpa [Set.mem_insert_iff] using hn)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R5
