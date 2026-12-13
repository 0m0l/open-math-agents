import OMAStatements.S_mo_455832
import Mathlib

namespace OMA.P_j5_455832

open Polynomial

variable {K : Type*} [Field K]

noncomputable def genP (n : ℕ) : (MvPolynomial (Option (Fin n)) K)[X] :=
  C (MvPolynomial.X none) * ∏ i : Fin n, (X - C (MvPolynomial.X (some i)))

noncomputable def genF {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial (Option (Fin n)) K :=
  MvPolynomial.bind₁ (fun k : Fin (n + 1) => (genP (K := K) n).coeff k) F

theorem aeval_genF {n : ℕ} (L : Type*) [CommRing L] [Algebra K L] (w : Option (Fin n) → L)
    (F : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial.aeval w (genF F) = MvPolynomial.aeval (fun k : Fin (n + 1) =>
      (C (w none) * ∏ i : Fin n, (X - C (w (some i)))).coeff k) F := by
  rw [genF, MvPolynomial.aeval_bind₁]
  have hpoly : (C (w none) * ∏ i : Fin n, (X - C (w (some i))) : L[X]) =
      (genP (K := K) n).map (MvPolynomial.aeval w).toRingHom := by
    simp [genP, Polynomial.map_prod]
  have hfun : (fun i : Fin (n + 1) => MvPolynomial.aeval w ((genP (K := K) n).coeff i)) =
      (fun k : Fin (n + 1) => (C (w none) * ∏ i : Fin n, (X - C (w (some i)))).coeff k) := by
    funext k
    rw [hpoly, Polynomial.coeff_map]
    rfl
  rw [hfun]

theorem genF_eq_zero [Infinite K] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K)
    (h : ∀ (c : K) (r : Fin n → K), c ≠ 0 → Function.Injective r →
      MvPolynomial.eval (fun k : Fin (n + 1) => (C c * ∏ i : Fin n, (X - C (r i))).coeff k) F = 0) :
    genF F = 0 := by
  classical
  let D : MvPolynomial (Option (Fin n)) K := MvPolynomial.X none *
    ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
      (MvPolynomial.X (some p.1) - MvPolynomial.X (some p.2))
  have hD : D ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    intro h0
    have hne := (Finset.mem_filter.mp hp).2
    exact hne (Option.some_injective _ (MvPolynomial.X_injective (sub_eq_zero.mp h0)))
  have hDG : D * genF F = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, map_zero]
    by_cases hc : v none = 0
    · simp [D, hc]
    by_cases hinj : Function.Injective (fun i : Fin n => v (some i))
    · have h2 : MvPolynomial.eval v (genF F) = 0 := by
        have e1 := aeval_genF K v F
        simp only [MvPolynomial.aeval_eq_eval] at e1
        rw [e1]
        exact h (v none) (fun i => v (some i)) hc hinj
      rw [h2, mul_zero]
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, v (some i) = v (some j) ∧ i ≠ j := by
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨i, j, hij, hne⟩ := hinj
        exact ⟨i, j, hij, hne⟩
      have hD0 : MvPolynomial.eval v D = 0 := by
        simp only [D, map_mul, map_prod]
        rw [Finset.prod_eq_zero (i := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)]
        · simp
        · simp [hij]
      rw [hD0, zero_mul]
  exact (mul_eq_zero.mp hDG).resolve_left hD

theorem F_eq_zero {n : ℕ} (F : MvPolynomial (Fin (n + 1)) K) (hG : genF F = 0) : F = 0 := by
  classical
  let L := AlgebraicClosure K
  have hall : ∀ a : Fin (n + 1) → L, a (Fin.last n) ≠ 0 → MvPolynomial.aeval a F = 0 := by
    intro a ha
    let q : L[X] := ∑ k : Fin (n + 1), C (a k) * X ^ (k : ℕ)
    have hcoeff : ∀ k : Fin (n + 1), q.coeff k = a k := by
      intro k
      simp [q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj]
    have hdeg : q.natDegree = n := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply Polynomial.natDegree_sum_le_of_forall_le
        intro k _
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.2)
      · have := hcoeff (Fin.last n)
        simp only [Fin.val_last] at this
        rw [this]; exact ha
    have hlead : q.leadingCoeff = a (Fin.last n) := by
      rw [leadingCoeff, hdeg]
      have := hcoeff (Fin.last n)
      simpa using this
    have hroots : Multiset.card q.roots = q.natDegree :=
      splits_iff_card_roots.mp (IsAlgClosed.splits q)
    have hq := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
    set l := q.roots.toList with hl
    have hlen : l.length = n := by rw [hl, Multiset.length_toList, hroots, hdeg]
    let w : Option (Fin n) → L := fun o => o.elim (a (Fin.last n)) (fun i => l.getD i 0)
    have hprod : (∏ i : Fin n, (X - C (w (some i)))) = (q.roots.map fun x => X - C x).prod := by
      rw [← Multiset.coe_toList q.roots, Multiset.map_coe, Multiset.prod_coe, ← hl,
        ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro i h1 h2
      have hi : i < l.length := by simp at h2; exact h2
      simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hpoly : C (w none) * ∏ i : Fin n, (X - C (w (some i))) = q := by
      rw [hprod]
      simp only [w, Option.elim_none]
      rw [← hlead]
      exact hq
    have := congrArg (MvPolynomial.aeval w) hG
    rw [aeval_genF L w F, map_zero, hpoly] at this
    rw [show a = (fun k : Fin (n + 1) => q.coeff k) from funext fun k => (hcoeff k).symm]
    exact this
  have hmap : MvPolynomial.map (algebraMap K L) F = 0 := by
    have hX : MvPolynomial.X (Fin.last n) * MvPolynomial.map (algebraMap K L) F = 0 := by
      apply MvPolynomial.funext
      intro a
      rw [map_mul, map_zero, MvPolynomial.eval_X, MvPolynomial.eval_map]
      by_cases ha : a (Fin.last n) = 0
      · rw [ha, zero_mul]
      · rw [← MvPolynomial.aeval_def, hall a ha, mul_zero]
    exact (mul_eq_zero.mp hX).resolve_left (MvPolynomial.X_ne_zero _)
  exact MvPolynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    (by rw [hmap, map_zero])

end OMA.P_j5_455832

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n G F hF
  classical
  apply OMA.P_j5_455832.F_eq_zero
  apply OMA.P_j5_455832.genF_eq_zero
  intro c r hc hr
  apply hF
  have hQsep : (∏ i : Fin n, (X - C (r i))).Separable := separable_prod_X_sub_C_iff.mpr hr
  have hsep : (C c * ∏ i : Fin n, (X - C (r i))).Separable := by
    rw [mul_comm]
    exact hQsep.mul_unit (isUnit_C.mpr (IsUnit.mk0 c hc))
  have hdeg : (C c * ∏ i : Fin n, (X - C (r i))).natDegree = n := by
    rw [natDegree_C_mul hc, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (r i))]
    simp
  refine ⟨hdeg, hsep, ?_⟩
  have hcard : Fintype.card ((C c * ∏ i : Fin n, (X - C (r i))).rootSet
      (C c * ∏ i : Fin n, (X - C (r i))).SplittingField) = n := by
    rw [card_rootSet_eq_natDegree hsep (SplittingField.splits _), hdeg]
  refine ⟨(Fintype.equivFinOfCardEq hcard).symm, fun σ => ⟨1, G.one_mem, fun i => ?_⟩⟩
  rw [Equiv.Perm.one_apply]
  have hx := ((Fintype.equivFinOfCardEq hcard).symm i).2
  rw [mem_rootSet] at hx
  obtain ⟨_, hx0⟩ := hx
  obtain ⟨j, hj⟩ : ∃ j, (((Fintype.equivFinOfCardEq hcard).symm i :
      (C c * ∏ i : Fin n, (X - C (r i))).SplittingField)) =
      algebraMap K _ (r j) := by
    simp only [map_mul, aeval_C, map_prod, map_sub, aeval_X] at hx0
    rcases mul_eq_zero.mp hx0 with h | h
    · exact absurd h (by simpa using hc)
    · obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp h
      exact ⟨j, sub_eq_zero.mp hj⟩
  rw [hj]
  exact σ.commutes _
