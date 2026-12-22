import OMAStatements.S_mo_120316

open Filter Manifold Set
open scoped ContDiff Topology ENNReal
open OMA.S_mo_120316

namespace OMA.P_mo_120316

/-- A finite dimensional real inner product space with its flat metric and origin. -/
noncomputable def flat (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [SecondCountableTopology E] : PointedRiemannian where
  model := E
  carrier := E
  point := 0
  metric := { riemannianMetricVectorSpace E with
    contMDiff := (riemannianMetricVectorSpace E).contMDiff.of_le le_top }
  intrinsic := show IsRiemannianManifold 𝓘(ℝ, E) E from inferInstance

noncomputable def plane : PointedRiemannian := flat (EuclideanSpace ℝ (Fin 2))
noncomputable def line : PointedRiemannian := flat ℝ

lemma noPlaneEmbedding (f : plane.carrier → line.carrier) :
    ¬ PointedEmbeddingOn plane line 1 f := by
  intro hf
  have hmem : plane.point ∈ ball plane 1 :=
    Metric.mem_eball_self (by simp)
  let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (mfderiv (𝓘(ℝ, plane.model)) (𝓘(ℝ, line.model)) f plane.point).toLinearMap
  have hD : Function.Injective D := hf.2.2.2 _ hmem
  have hdim := LinearMap.finrank_le_finrank_of_injective hD
  norm_num [finrank_euclideanSpace_fin, Module.finrank_self] at hdim

end OMA.P_mo_120316

open OMA.P_mo_120316

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120316.main) := by
  rintro ⟨t, ht⟩
  letI : TopologicalSpace PointedRiemannian := t
  let seq : ℕ → PointedRiemannian := fun n ↦ if n = 0 then line else plane
  have heq : (fun _ : ℕ ↦ plane) =ᶠ[atTop] seq := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    simp [seq, hn]
  have hlim : Tendsto seq atTop (𝓝 plane) :=
    Tendsto.congr' heq tendsto_const_nhds
  obtain ⟨f, hf, _⟩ := (ht seq plane).mpr hlim 1 zero_lt_one
  have hzero : ∃ g : plane.carrier → (seq 0).carrier,
      PointedEmbeddingOn plane (seq 0) 1 g := ⟨f 0, hf 0⟩
  rw [show seq 0 = line by simp [seq]] at hzero
  obtain ⟨g, hg⟩ := hzero
  exact noPlaneEmbedding g hg
