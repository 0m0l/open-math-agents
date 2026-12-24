import OMAStatements.S_mo_135225
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135225.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K T _ _ v χ π hπ
    have key : ∀ x : K, v (x * (π ^ (Multiplicative.toAdd (v x)))⁻¹) = 1 := by
      intro x
      rw [map_mul, map_inv, map_zpow, hπ, ← ofAdd_zsmul]
      simp
    constructor
    · intro h
      have hx : ∀ x : K, χ x = χ π ^ (Multiplicative.toAdd (v x)) := by
        intro x
        have := h _ (MonoidHom.mem_ker.mpr (key x))
        rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at this
        exact this
      refine ⟨zpowersHom T (χ π), fun x => ?_, fun g hg => ?_⟩
      · rw [zpowersHom_apply]; exact hx x
      · apply MonoidHom.ext_mint
        rw [zpowersHom_apply, ← hπ, ← hg π, hπ]
        simp
    · rintro ⟨f, hf, -⟩ u hu
      rw [hf u, MonoidHom.mem_ker.mp hu, map_one]
  · intro ι G _ U I
    refine ⟨?_, ?_, ?_⟩
    · show {i | (1 : ∀ i, G i) i ∉ U i}.Finite
      simp [one_mem]
    · intro x hx y hy
      refine Set.Finite.subset (Set.Finite.union hx hy) ?_
      intro i hi
      by_contra hc
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
      exact hi (mul_mem hc.1 hc.2)
    · intro x hx
      refine Set.Finite.subset hx ?_
      intro i hi hc
      exact hi (inv_mem hc)
  · intro ι T G _ _ U χ h x hx
    refine Set.Finite.subset hx ?_
    intro i hi hc
    exact hi (h i _ hc)
  · intro G T _ _ U S
    refine ⟨?_, ?_, ?_⟩
    · intro u _; rfl
    · intro a ha b hb u hu
      rw [MonoidHom.mul_apply, ha u hu, hb u hu, one_mul]
    · intro a ha u hu
      rw [MonoidHom.inv_apply, ha u hu, inv_one]
