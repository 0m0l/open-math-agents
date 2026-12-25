import OMAStatements.S_mo_287015
import Mathlib

open Polynomial OMA.S_mo_287015

theorem OMA.solution : type_of% @OMA.S_mo_287015.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ n t k htinj hk
    classical
    let s : Finset (Fin (n + 1)) := Finset.univ
    have hinjOn : Set.InjOn t s := fun a _ b _ h => htinj h
    let P : Polynomial K := Polynomial.X ^ k
    have hdeg : P.degree < (s.card : WithBot ℕ) := by
      have hc : s.card = n + 1 := by simp [s]
      rw [hc]
      have h1 : P.degree ≤ k := Polynomial.degree_X_pow_le k
      exact lt_of_le_of_lt h1 (by exact_mod_cast (by omega : k < n + 1))
    have hinterp : Lagrange.interpolate s t (fun i => P.eval (t i)) = P :=
      (Lagrange.eq_interpolate hinjOn hdeg).symm
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff n) hinterp
    have hlhs : (Lagrange.interpolate s t (fun i => P.eval (t i))).coeff n = abSum n t k := by
      rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
      unfold abSum
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbasis_coeff : (Lagrange.basis s t i).coeff n =
          (∏ j ∈ s.erase i, (t i - t j))⁻¹ := by
        rw [Lagrange.basis]
        have hnod : (s.erase i).card = n := by
          rw [Finset.card_erase_of_mem hi]; simp
        have hprod_eq : (∏ j ∈ s.erase i, Lagrange.basisDivisor (t i) (t j)) =
            Polynomial.C (∏ j ∈ s.erase i, (t i - t j))⁻¹ *
              ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (t j)) := by
          rw [← Finset.prod_inv_distrib, map_prod, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Lagrange.basisDivisor]
        rw [hprod_eq, Polynomial.coeff_C_mul]
        let Q : Polynomial K := ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (t j))
        have hmon : Q.Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
        have hnd : Q.natDegree = n := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
          simp [hnod]
        have hQn : Q.coeff n = 1 :=
          (congrArg Q.coeff hnd.symm).trans hmon.leadingCoeff
        change (∏ j ∈ s.erase i, (t i - t j))⁻¹ * Q.coeff n = (∏ j ∈ s.erase i, (t i - t j))⁻¹
        rw [hQn, mul_one]
      rw [Polynomial.coeff_C_mul, hbasis_coeff, ← div_eq_mul_inv]
      simp [P, Polynomial.eval_pow, Polynomial.eval_X, s]
    rw [hlhs] at hcoeff
    rw [hcoeff]
    simp [P, Polynomial.coeff_X_pow, eq_comm]
  · intro K _ t0 t1 hne
    have h1 : t0 - t1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : t1 - t0 ≠ 0 := sub_ne_zero.mpr hne.symm
    exact ⟨by field_simp [h1, h2]; ring, by field_simp [h1, h2]; ring⟩
  · intro K _ e1 e2 a1 a2 he1 he2 ha hm hp
    have hd1 : a1 - a2 ≠ 0 := sub_ne_zero.mpr ha
    have hd2 : a2 - a1 ≠ 0 := sub_ne_zero.mpr ha.symm
    have hs1 : a2 - a1 + e1 + e2 ≠ 0 := by
      rw [show a2 - a1 + e1 + e2 = e1 + e2 - (a1 - a2) by ring]; exact hm
    have hs2 : a1 - a2 + e1 + e2 ≠ 0 := by
      rw [show a1 - a2 + e1 + e2 = e1 + e2 + (a1 - a2) by ring]; exact hp
    have hden : (e1 + e2) ^ 2 - (a1 - a2) ^ 2 ≠ 0 := by
      rw [show (e1 + e2) ^ 2 - (a1 - a2) ^ 2 = (e1 + e2 - (a1 - a2)) * (e1 + e2 + (a1 - a2)) by ring]
      exact mul_ne_zero hm hp
    field_simp [he1, he2, hd1, hd2, hs1, hs2, hden]
    ring
  · intro K _ s d hd hm hp
    have hden : s ^ 2 - d ^ 2 ≠ 0 := by
      rw [show s ^ 2 - d ^ 2 = (s - d) * (s + d) by ring]
      exact mul_ne_zero hm hp
    field_simp [hd, hm, hp, hden]
    ring
