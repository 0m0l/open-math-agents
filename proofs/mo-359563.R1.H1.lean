import OMAReductions.R_mo_359563_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_359563 (IsIndecomposable)

/-- Fitting's decomposition: a nonzero kernel rules out the injective summand
in an indecomposable module. -/
private theorem nilpotent_of_kills {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    [IsNoetherian A M] [IsArtinian A M] (hm : IsIndecomposable A M)
    (u : Module.End A M) {v : M} (hv : v ≠ 0) (hu : u v = 0) : IsNilpotent u := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp u.eventually_isCompl_ker_pow_range_pow
  have hker : v ∈ LinearMap.ker (u ^ (n + 1)) := by
    simp only [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, hu, map_zero]
  have hne : LinearMap.ker (u ^ (n + 1)) ≠ ⊥ := by
    intro h
    exact hv (by simpa [h] using hker)
  exact ⟨n + 1, LinearMap.range_eq_bot.mp
    ((hm.2 _ _ (hn _ (Nat.le_succ n))).resolve_left hne)⟩

theorem OMA.solution : OMA.R_mo_359563_R1.H1 := by
  intro k _ _ A _ _ _ M _ _ _ _ _ hm f
  haveI : Nontrivial M := hm.1
  haveI : IsArtinian A M := isArtinian_of_tower k (inferInstance : IsArtinian k M)
  haveI : IsNoetherian A M := isNoetherian_of_tower k (inferInstance : IsNoetherian k M)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrictScalars k)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let g : Module.End A M := f - c • 1
  have hg : g v = 0 := by
    change f v - c • v = 0
    exact sub_eq_zero.mpr hv.apply_eq_smul
  -- Every left multiple still kills the eigenvector, so adding 1 gives a unit.
  refine ⟨c, Ideal.mem_jacobson_iff.mpr ?_⟩
  intro y
  have hnil : IsNilpotent (y * g) :=
    nilpotent_of_kills hm (y * g) hv.2 (by simp [Module.End.mul_apply, hg])
  obtain ⟨z, hz⟩ := hnil.isUnit_add_one.exists_left_inv
  have heq : z * y * g + z = 1 := by
    simpa only [mul_add, mul_one, mul_assoc] using hz
  refine ⟨z, ?_⟩
  change z * y * g + z - 1 ∈ (⊥ : Ideal (Module.End A M))
  rw [heq, sub_self]
  exact Ideal.zero_mem _
