import OMAStatements.S_mo_500406

open OMA.S_mo_500406
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_500406.main := by
  classical
  intro W H I J _ _ χ R u A i₀ j₀ hu hexp hnorm horth hcol hrow hsign i
  constructor
  · rintro ⟨j, hj⟩
    have hinj := linearIndependent_iff_injective_fintypeLinearCombination.mp hu
    have hA : A i = Pi.single j 1 := by
      apply hinj
      rw [Fintype.linearCombination_apply_single, one_smul, Fintype.linearCombination_apply,
        ← hexp i, hj]
    have hj₀ : j = j₀ := by
      by_contra h
      exact hcol i (by rw [hA, Pi.single_eq_of_ne (Ne.symm h)])
    subst j
    have hi₀ : i = i₀ := by
      by_contra h
      have hh := horth i h
      rw [hA] at hh
      exact hrow j₀ (by simpa [Pi.single_apply, ite_mul] using hh)
    subst i
    refine ⟨fun x y => ?_⟩
    have hx (k : J) : k = j₀ := by
      by_contra h
      exact hrow k (by rw [hA, Pi.single_eq_of_ne h])
    exact (hx x).trans (hx y).symm
  · intro hs
    let _ : Unique J := ⟨⟨j₀⟩, fun j => hs.elim j j₀⟩
    have hh := hnorm i
    rw [Fintype.sum_unique] at hh
    change (A i j₀) ^ 2 = 1 at hh
    have ha : A i j₀ = 1 := by nlinarith [hsign hs i]
    refine ⟨j₀, ?_⟩
    rw [hexp, Fintype.sum_unique]
    change A i j₀ • u j₀ = u j₀
    rw [ha, one_smul]
