import OMAStatements.S_mo_408535
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_408535.main := by
  intro k _ _ n S hS
  classical
  have key : ∀ m ∈ Finset.Icc 1 n, (S.filter (fun P => P.natDegree = m)).card ≤ (Nat.card k) ^ m / m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    rw [Nat.le_div_iff_mul_le (by omega)]
    set T := S.filter (fun P => P.natDegree = m) with hT
    let L := AlgebraicClosure k
    have : Fintype k := Fintype.ofFinite k
    have hq : 1 < Nat.card k := Finite.one_lt_card
    have hqm : 1 < (Nat.card k) ^ m := Nat.one_lt_pow (by omega) hq
    have hcard : ∀ P ∈ T, (P.aroots L).toFinset.card = m := by
      intro P hP
      rw [hT, Finset.mem_filter] at hP
      have hsep : P.Separable := PerfectField.separable_of_irreducible (hS P hP.1).2.1
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep.map)]
      rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
      exact hP.2
    have hdisj : (T : Set k[X]).PairwiseDisjoint (fun P => (P.aroots L).toFinset) := by
      intro P hP Q hQ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha hb
      rw [Multiset.mem_toFinset, mem_aroots] at ha hb
      rw [Finset.mem_coe, hT, Finset.mem_filter] at hP hQ
      apply hne
      rw [minpoly.eq_of_irreducible_of_monic (hS P hP.1).2.1 ha.2 (hS P hP.1).1,
        minpoly.eq_of_irreducible_of_monic (hS Q hQ.1).2.1 hb.2 (hS Q hQ.1).1]
    have hsub : T.biUnion (fun P => (P.aroots L).toFinset) ⊆ (X ^ ((Nat.card k) ^ m) - X : L[X]).roots.toFinset := by
      intro a ha
      rw [Finset.mem_biUnion] at ha
      obtain ⟨P, hP, ha⟩ := ha
      rw [Multiset.mem_toFinset, mem_aroots] at ha
      rw [hT, Finset.mem_filter] at hP
      rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero L hqm)]
      have hint : IsIntegral k a := Algebra.IsIntegral.isIntegral a
      have hmin := minpoly.eq_of_irreducible_of_monic (hS P hP.1).2.1 ha.2 (hS P hP.1).1
      have hfr : Module.finrank k (IntermediateField.adjoin k {a}) = m := by
        rw [IntermediateField.adjoin.finrank hint, ← hmin, hP.2]
      have : FiniteDimensional k (IntermediateField.adjoin k {a}) :=
        IntermediateField.adjoin.finiteDimensional hint
      have : Finite (IntermediateField.adjoin k {a}) := Module.finite_of_finite k
      have : Fintype (IntermediateField.adjoin k {a}) := Fintype.ofFinite _
      have hc : Fintype.card (IntermediateField.adjoin k {a}) = (Nat.card k) ^ m := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := k), hfr]
      have h := FiniteField.pow_card (IntermediateField.AdjoinSimple.gen k a)
      rw [hc] at h
      have h' := congrArg (algebraMap (IntermediateField.adjoin k {a}) L) h
      rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen] at h'
      simp only [eval_sub, eval_pow, eval_X, IsRoot.def]
      rw [h', sub_self]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul] at h1
    refine h1.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_))
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq L hqm]
  have hmaps : ∀ P ∈ S, P.natDegree ∈ Finset.Icc 1 n := fun P hP =>
    Finset.mem_Icc.2 ⟨(hS P hP).2.1.natDegree_pos, (hS P hP).2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_le_sum key
