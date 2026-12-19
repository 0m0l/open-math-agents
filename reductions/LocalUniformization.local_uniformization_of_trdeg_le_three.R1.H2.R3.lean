import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1

/-!
Reduction LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R3 of step
LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.
Credit: @joe-salamy

The positive characteristic step H2 of reduction R1 splits into three disjoint cases.

* H1: transcendence degree at most one over a PERFECT ground field. Here Mathlib's
  `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` produces a separating
  transcendence basis, so the integral closure of `k[t]` in `F` is a Dedekind domain, hence
  regular, and is the required affine model. This case is provable today.
* H2: transcendence degree at most one over an imperfect ground field.
* H3: transcendence degree two or three (surfaces and threefolds).
-/

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R3

def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    Algebra.trdeg k F ≤ 1 → 𝒪.HasLocalUniformization k

def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    ¬ PerfectField k → Algebra.trdeg k F ≤ 1 → 𝒪.HasLocalUniformization k

def H3 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (𝒪 : ValuationSubring F) (_ : ∀ x : k, algebraMap k F x ∈ 𝒪),
    1 < Algebra.trdeg k F → Algebra.trdeg k F ≤ 3 → 𝒪.HasLocalUniformization k

theorem main : H1 → H2 → H3 →
    OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1.H2 := by
  intro h1 h2 h3 k F _ _ _ _ p _ _ 𝒪 hk hne htr1 htr3
  classical
  by_cases hlow : Algebra.trdeg k F ≤ 1
  · by_cases hp : PerfectField k
    · haveI : PerfectField k := hp
      exact h1 k F p 𝒪 hk hlow
    · exact h2 k F p 𝒪 hk hp hlow
  · exact h3 k F p 𝒪 hk (not_le.mp hlow) htr3

end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R3
