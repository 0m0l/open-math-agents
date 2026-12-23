import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Proof of `Erdos114.erdos_114.R1.H2.R1.H3.R1.H1.R1.H1`: root-list existence and zero-sum
centering for the normalized `k`-th derivative of a centered monic complex polynomial.
-/

open Polynomial

private lemma coeff_sub_one_prod_X_sub_C (s : Multiset ℂ) (hs : s ≠ 0) :
    (s.map fun a => X - C a).prod.coeff (s.card - 1) = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      simp
    · have hcard : 1 ≤ s.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hs0)
      have hmon : (s.map fun b => X - C b).prod.Monic :=
        monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b
      have hdeg : (s.map fun b => X - C b).prod.natDegree = s.card := by
        rw [natDegree_multiset_prod_of_monic _ fun p hp => by
          rcases Multiset.mem_map.mp hp with ⟨b, _, rfl⟩
          exact monic_X_sub_C b]
        simp
      have hX : (X * (s.map fun b => X - C b).prod).coeff s.card =
          (s.map fun b => X - C b).prod.coeff (s.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hcard]
        exact coeff_X_mul _ _
      have htop : (s.map fun b => X - C b).prod.coeff s.card = 1 := by
        rw [← hdeg]
        exact hmon.coeff_natDegree
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.add_sub_cancel, sub_mul, coeff_sub, hX, coeff_C_mul, htop, ih hs0]
      ring

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n k _ _ _ hkn G hG hdG hcG
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * (Polynomial.derivative^[k] G)
  have hkle : k ≤ n := by omega
  have hdf_ne : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkle).ne'
  have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkle, ← hdG, hG.coeff_natDegree,
      nsmul_eq_mul, mul_one]
  have hdeg : P.natDegree = n - k := by
    dsimp [P]
    rw [natDegree_C_mul (inv_ne_zero hdf_ne)]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · simpa [hdG] using natDegree_iterate_derivative G k
    · rw [htop]; exact hdf_ne
  have hmonic : P.Monic := by
    change P.leadingCoeff = 1
    rw [← coeff_natDegree, hdeg]
    dsimp [P]
    rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf_ne]
  have hcent : P.coeff (n - k - 1) = 0 := by
    dsimp [P]
    rw [coeff_C_mul, coeff_iterate_derivative, show n - k - 1 + k = n - 1 by omega,
      hcG, smul_zero, mul_zero]
  have hcard : P.roots.card = n - k := by
    rw [← hdeg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  obtain ⟨l, hl⟩ := Quotient.exists_rep P.roots
  have hlen : l.length = n - k := by
    have : (l : Multiset ℂ).card = P.roots.card := by rw [← hl]; rfl
    simpa [hcard] using this
  let ξ : Fin (n - k) → ℂ := fun i => l.get (i.cast hlen.symm)
  have hlist : List.ofFn ξ = l := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp [ξ]
  have hξ : (List.ofFn ξ : Multiset ℂ) = P.roots := by
    rw [hlist]
    exact hl
  refine ⟨ξ, hξ, ?_⟩
  have hsum : ∑ i, ξ i = P.roots.sum := by
    rw [← hξ, Multiset.sum_coe, List.sum_ofFn]
  rw [hsum]
  have hprod : (P.roots.map fun a => X - C a).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic (by rw [hcard, hdeg])
  have hne : P.roots ≠ 0 := by
    intro h0
    have : P.roots.card = 0 := by rw [h0]; rfl
    omega
  have hcoeff := coeff_sub_one_prod_X_sub_C P.roots hne
  rw [hprod, hcard, hcent] at hcoeff
  exact neg_eq_zero.mp hcoeff.symm
