import OMAStatements.S_mo_247389
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

open OMA.S_mo_247389 IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_247389.main := by
  intro k R _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    have hne : thick R n ≠ ⊤ := by
      intro h
      have : thick R n ≤ maximalIdeal R := Ideal.pow_le_self (by omega)
      rw [h] at this
      exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp this)
    have : Nontrivial (R ⧸ thick R n) := Ideal.Quotient.nontrivial_iff.mpr hne
    have hloc : IsLocalRing (R ⧸ thick R n) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    refine ⟨?_, hloc⟩
    have hnoeth : IsNoetherianRing (R ⧸ thick R n) := Ideal.Quotient.isNoetherianRing _
    rw [isArtinianRing_iff_isNilpotent_maximalIdeal (R ⧸ thick R n)]
    have hle : maximalIdeal (R ⧸ thick R n) ≤ Ideal.map (Ideal.Quotient.mk _) (maximalIdeal R) := by
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      apply Ideal.mem_map_of_mem
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      exact fun hu => hx (hu.map _)
    refine ⟨n + 1, ?_⟩
    apply le_bot_iff.mp
    calc maximalIdeal (R ⧸ thick R n) ^ (n + 1)
        ≤ (Ideal.map (Ideal.Quotient.mk _) (maximalIdeal R)) ^ (n + 1) := Ideal.pow_right_mono hle _
      _ = Ideal.map (Ideal.Quotient.mk _) (thick R n) := by rw [Ideal.map_pow]
      _ = ⊥ := Ideal.map_quotient_self _
      _ ≤ ⊥ := le_rfl
  · intro A _ _ _
    obtain ⟨j, hj⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal A).mp inferInstance
    refine ⟨j, le_bot_iff.mp ?_⟩
    calc thick A j = maximalIdeal A ^ (j + 1) := rfl
      _ ≤ maximalIdeal A ^ j := Ideal.pow_le_pow_right (by omega)
      _ = ⊥ := hj
  · intro A _ _ _ n hA f
    constructor
    · intro hf
      have hker : ∀ a ∈ thick R n, f a = 0 := by
        intro a ha
        have h1 : Ideal.map f (thick R n) ≤ thick A n := by
          unfold thick
          rw [Ideal.map_pow]
          exact Ideal.pow_right_mono hf _
        rw [hA] at h1
        exact (Submodule.mem_bot _).mp (h1 (Ideal.mem_map_of_mem _ ha))
      refine ⟨Ideal.Quotient.liftₐ (thick R n) f hker, ?_, ?_⟩
      · ext x
        exact Ideal.Quotient.lift_mk (thick R n) f.toRingHom hker
      · intro g hg
        apply Ideal.Quotient.algHom_ext
        rw [hg]
        ext x
        exact (Ideal.Quotient.lift_mk (thick R n) f.toRingHom hker).symm
    · rintro ⟨g, hg, -⟩
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h0 : f x ^ (n + 1) = 0 := by
        rw [← map_pow, ← hg, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx _), map_zero]
      have := hu.pow (n + 1)
      rw [h0] at this
      exact not_isUnit_zero this
  · intro A B _ _ _ _ u n m h g
    rfl
