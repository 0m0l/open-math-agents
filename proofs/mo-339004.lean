import OMAStatements.S_mo_339004
import Mathlib

open scoped TensorProduct

namespace OMA.Aux339004

universe u v

theorem split {K : Type u} [Field K] (C : ℕ → Type v) [∀ n, AddCommGroup (C n)]
    [∀ n, Module K (C n)] (d : ∀ n, C (n + 1) →ₗ[K] C n)
    (hsurj : Function.Surjective (d 0))
    (hex : ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n)) :
    ∃ δ : ∀ n, C n →ₗ[K] C (n + 1), d 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, d (n + 1) ∘ₗ δ (n + 1) + δ n ∘ₗ d n = LinearMap.id := by
  have hdd : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0 := by
    intro n x
    have h1 : d (n + 1) x ∈ LinearMap.range (d (n + 1)) := LinearMap.mem_range_self _ x
    rw [hex n] at h1
    exact LinearMap.mem_ker.mp h1
  have step : ∀ n (s : {δ : C n →ₗ[K] C (n + 1) // ∀ x, d n (δ (d n x)) = d n x}),
      ∃ s' : {δ : C (n + 1) →ₗ[K] C (n + 2) // ∀ x, d (n + 1) (δ (d (n + 1) x)) = d (n + 1) x},
        d (n + 1) ∘ₗ s'.1 + s.1 ∘ₗ d n = LinearMap.id := by
    rintro n ⟨δn, hQ⟩
    obtain ⟨g, hg⟩ : ∃ g : C (n + 1) →ₗ[K] C (n + 1), ∀ x, g x = x - δn (d n x) :=
      ⟨LinearMap.id - δn ∘ₗ d n, fun x => rfl⟩
    have hmem : ∀ x : C (n + 1), g x ∈ LinearMap.range (d (n + 1)) := by
      intro x
      rw [hex n, LinearMap.mem_ker, hg, map_sub, hQ x, sub_self]
    obtain ⟨sec, hsec⟩ := LinearMap.exists_rightInverse_of_surjective
      (d (n + 1)).rangeRestrict (LinearMap.range_rangeRestrict _)
    have hkey : ∀ x : C (n + 1), d (n + 1) (sec ⟨g x, hmem x⟩) = x - δn (d n x) := by
      intro x
      have h2 : (((d (n + 1)).rangeRestrict (sec ⟨g x, hmem x⟩) :
          LinearMap.range (d (n + 1))) : C (n + 1)) = g x :=
        congrArg (fun f => (f ⟨g x, hmem x⟩).1) hsec
      rw [← hg]
      exact h2
    refine ⟨⟨sec ∘ₗ (LinearMap.codRestrict (LinearMap.range (d (n + 1))) g hmem), ?_⟩, ?_⟩
    · intro x
      show d (n + 1) (sec ⟨g (d (n + 1) x), hmem _⟩) = d (n + 1) x
      rw [hkey, hdd n x, map_zero, sub_zero]
    · refine LinearMap.ext fun x => ?_
      show d (n + 1) (sec ⟨g x, hmem x⟩) + δn (d n x) = x
      rw [hkey]
      abel
  obtain ⟨δ0, hδ0⟩ := LinearMap.exists_rightInverse_of_surjective (d 0)
    (LinearMap.range_eq_top.mpr hsurj)
  have hQ0 : ∀ x, d 0 (δ0 (d 0 x)) = d 0 x := by
    intro x
    have h3 := congrArg (fun f => f (d 0 x)) hδ0
    simpa using h3
  choose f hf using step
  refine ⟨fun n => (Nat.rec (motive := fun n =>
      {δ : C n →ₗ[K] C (n + 1) // ∀ x, d n (δ (d n x)) = d n x})
      ⟨δ0, hQ0⟩ (fun n s => f n s) n).1, hδ0, fun n => ?_⟩
  exact hf n _

end OMA.Aux339004

open OMA.S_mo_339004 in
theorem OMA.solution : type_of% @OMA.S_mo_339004.main := by
  intro K G _ _ _ _ d ε _ h0 _ _ hex
  have hsurj : Function.Surjective (d 0) := by
    intro c
    refine ⟨(show K from c) • (show CE K G (0 + 1) from
      (exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
        (1 : UniversalEnvelopingAlgebra K G))), ?_⟩
    rw [map_smul, h0, map_one]
    exact mul_one c
  exact OMA.Aux339004.split (CE K G) d hsurj hex
