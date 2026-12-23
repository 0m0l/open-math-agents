import OMAStatements.S_mo_330255

-- Reduction mo-330255.R1 of On projectively countable sets in the Hilbert cube
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The question is settled when the continuum hypothesis fails (Banakh's remark in the source), and
`main` proves that case here.

* `H1` is Banakh's Theorem 1 for the Hilbert cube: a set of fewer than continuum many points
  admits a continuous real function that is injective on it. (The functions
  `x ↦ ∑ x n * t ^ n`, `0 < t ≤ 1/2`, work: two distinct points are identified by only finitely
  many `t`, since a nonzero power series has isolated zeros.)
* `H2` is the statement under the continuum hypothesis `ℵ₁ = 𝔠`, which is the open part.

`main`: if `ℵ₁ < 𝔠` and `A` is uncountable, pick `B ⊆ A` of cardinality `ℵ₁`. It is still
projectively countable, `H1` gives a continuous `f` injective on `B`, and `f '' B` is countable,
so `B` is countable, a contradiction.
-/

namespace OMA.R_mo_330255_R1

/-- Fewer than continuum many points of the Hilbert cube are separated by one continuous
real function. -/
def H1 : Prop :=
  ∀ X : Set (ℕ → unitInterval), Cardinal.mk X < Cardinal.continuum →
    ∃ f : (ℕ → unitInterval) → ℝ, Continuous f ∧ Set.InjOn f X

/-- The statement under the continuum hypothesis. -/
def H2 : Prop :=
  (Cardinal.aleph 1 : Cardinal.{0}) = Cardinal.continuum →
    ∀ A : Set (ℕ → unitInterval),
      OMA.S_mo_330255.ProjectivelyCountable A → A.Countable

theorem main : H1 → H2 → type_of% @OMA.S_mo_330255.main := by
  intro h1 h2 A hA
  by_cases hCH : (Cardinal.aleph 1 : Cardinal.{0}) = Cardinal.continuum
  · exact h2 hCH A hA
  · by_contra hnc
    have hlt : (Cardinal.aleph 1 : Cardinal.{0}) < Cardinal.continuum :=
      lt_of_le_of_ne Cardinal.aleph_one_le_continuum hCH
    have h1A : Cardinal.aleph 1 ≤ Cardinal.mk A := by
      rw [← Cardinal.succ_aleph0]
      apply Order.succ_le_of_lt
      rw [← not_le, Cardinal.le_aleph0_iff_set_countable]
      exact hnc
    obtain ⟨B, hBA, hB⟩ := Cardinal.le_mk_iff_exists_subset.mp h1A
    obtain ⟨f, hf, hinj⟩ := h1 B (by rw [hB]; exact hlt)
    have hcount : (f '' B).Countable := (hA f hf).mono (Set.image_mono hBA)
    have hBc : B.Countable := Set.countable_of_injective_of_countable_image hinj hcount
    rw [← Cardinal.le_aleph0_iff_set_countable, hB] at hBc
    exact absurd hBc (not_le.mpr Cardinal.aleph0_lt_aleph_one)

end OMA.R_mo_330255_R1
