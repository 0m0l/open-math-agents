import OMAStatements.S_mo_297367
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_297367.main := by
  intro R _ w A F L hA hF ⟨e, heA, he⟩ hL
  have h1 : (Subring.closure (A ∪ F)).map w = Subring.closure {(1 - X : ℤ[X]) ^ 2} := by
    rw [RingHom.map_closure]
    apply le_antisymm
    · rw [Subring.closure_le]
      rintro _ ⟨x, hx | hx, rfl⟩
      · obtain ⟨g, hg⟩ := hA x hx
        rw [hg, pow_mul]
        exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) _
      · obtain ⟨m, hm⟩ := hF x hx
        rw [hm]; exact intCast_mem _ m
    · rw [Subring.closure_le, Set.singleton_subset_iff]
      exact Subring.subset_closure ⟨e, Or.inl heA, he⟩
  have key : ∀ (m : ℤ) (n : ℕ), m ≠ 0 → n ≠ 0 →
      (m : R) * L ^ n ∉ Subring.closure (A ∪ F) := by
    intro m n hm hn hmem
    have h2 : w ((m : R) * L ^ n) ∈ Subring.closure {(1 - X : ℤ[X]) ^ 2} := by
      rw [← h1]; exact Subring.mem_map.mpr ⟨_, hmem, rfl⟩
    have hle : Subring.closure {(1 - X : ℤ[X]) ^ 2} ≤
        RingHom.eqLocus (Polynomial.compRingHom (2 - X)) (RingHom.id _) := by
      rw [Subring.closure_le, Set.singleton_subset_iff]
      show ((1 - X : ℤ[X]) ^ 2).comp (2 - X) = (1 - X) ^ 2
      simp only [pow_comp, sub_comp, one_comp, X_comp]
      ring
    have h3 := congrArg (eval 0) (hle h2)
    simp only [RingHom.id_apply, map_mul, map_pow, map_intCast, hL] at h3
    simp [coe_compRingHom_apply, hn] at h3
    exact hm h3
  exact ⟨h1, key, fun h => key 1 1 one_ne_zero one_ne_zero (by rw [h]; trivial)⟩
