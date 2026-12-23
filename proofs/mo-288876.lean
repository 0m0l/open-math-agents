import OMAStatements.S_mo_288876
import Mathlib

-- Problem: mo-288876
-- Upstream: https://mathoverflow.net/questions/288876
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_288876
open OMA.S_mo_288876 PowerSeries

lemma same {R : Type} [CommRing R] (n : ℕ) (p q : Polynomial R) :
    Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
    ∀ i ≤ n, p.coeff i = q.coeff i := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff, Polynomial.coeff_sub, sub_eq_zero]

end OMA.Aux_mo_288876

open OMA.S_mo_288876 OMA.Aux_mo_288876 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_288876.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk (truncIdeal R (n+1)) p, rfl⟩
    · intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨(p : PowerSeries R), (same n _ _).mpr ?_⟩
      intro i hi
      rw [coeff_trunc, if_pos (Nat.lt_succ_of_le hi), Polynomial.coeff_coe]
    · simp [powerSeriesTrunc]
    · intro f g
      simp [powerSeriesTrunc]
    · intro f g
      unfold powerSeriesTrunc
      rw [← map_mul]
      apply (same n _ _).mpr
      intro i hi
      have h := Nat.lt_succ_of_le hi
      rw [coeff_trunc, if_pos h, coeff_mul_eq_coeff_trunc_mul_trunc f g h,
        ← Polynomial.coe_mul, Polynomial.coeff_coe]
    · intro f
      apply (same n (trunc (n+2) f) (trunc (n+1) f)).mpr
      intro i hi
      rw [coeff_trunc, coeff_trunc, if_pos (by omega), if_pos (by omega)]
  · intro R _ c hc
    choose p hp using fun n => Ideal.Quotient.mk_surjective (c n)
    have step (n : ℕ) : ∀ i ≤ n, (p (n+1)).coeff i = (p n).coeff i := by
      apply (same n _ _).mp
      have h := hc n
      rw [← hp (n+1), ← hp n] at h
      exact h
    have stable (i n : ℕ) (h : i ≤ n) : (p i).coeff i = (p n).coeff i := by
      induction n, h using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact ih.trans (step n i hn).symm
    refine ⟨mk (fun i => (p i).coeff i), ?_, ?_⟩
    · intro n
      rw [← hp n]
      apply (same n _ _).mpr
      intro i hi
      rw [coeff_trunc, if_pos (Nat.lt_succ_of_le hi), coeff_mk, stable i n hi]
    · intro g hg
      apply PowerSeries.ext
      intro i
      have h := (same i (trunc (i+1) g) (p i)).mp ((hg i).trans (hp i).symm) i le_rfl
      rw [coeff_trunc, if_pos (Nat.lt_succ_self i)] at h
      rw [coeff_mk]
      exact h
  · intro R _
    constructor
    · rw [sub_mul, one_mul]
      apply PowerSeries.ext
      intro i
      cases i with
      | zero => rw [map_sub, coeff_zero_X_mul, sub_zero, geomSeries, coeff_mk, coeff_zero_one]
      | succ i => rw [map_sub, coeff_succ_X_mul, geomSeries, coeff_mk, coeff_mk,
          sub_self, coeff_one, if_neg (Nat.succ_ne_zero i)]
    · intro n
      dsimp only
      constructor
      · rw [mul_comm, geom_sum_mul_neg, ← map_pow, sub_eq_self]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.subset_span (Set.mem_singleton _)
      · rw [powerSeriesTrunc, trunc_apply, map_sum, Finset.range_eq_Ico]
        apply Finset.sum_congr rfl
        intro i _
        rw [geomSeries, coeff_mk, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul, map_pow]
  · intro R _ _
    refine ⟨Polynomial.coe_injective R, ?_⟩
    rintro ⟨p, hp⟩
    change (p : PowerSeries R) = geomSeries R at hp
    have h := congrArg (coeff (p.natDegree + 1)) hp
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_succ_self _), geomSeries, coeff_mk] at h
    exact zero_ne_one h
