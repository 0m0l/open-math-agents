import OMAStatements.S_mo_270481
import Mathlib
-- Credit: @pankajarm

open Polynomial

namespace OMA.X242w3c

open Classical in
theorem fin_set (K : Type) [Field K] (p : ℕ) [hp : Fact p.Prime] (A B : K[X]) :
    {x : K | B.eval (x^p) ≠ 0 ∧ A.eval (x^p) = x * B.eval (x^p)}.Finite := by
  by_cases hB : B = 0
  · subst hB; simp
  set P : K[X] := expand K p A - X * expand K p B with hP
  have hP0 : P ≠ 0 := by
    intro h
    have hc := congrArg (fun q => q.coeff (p * B.natDegree + 1)) h
    simp only [hP, coeff_sub, coeff_zero] at hc
    have h1 : (expand K p A).coeff (p * B.natDegree + 1) = 0 := by
      rw [coeff_expand hp.out.pos, if_neg]
      intro hd
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p _)).1 hd
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
    have h2 : (X * expand K p B).coeff (p * B.natDegree + 1) = B.leadingCoeff := by
      rw [coeff_X_mul, mul_comm p, coeff_expand_mul hp.out.pos]
      rfl
    rw [h1, h2, zero_sub, neg_eq_zero, leadingCoeff_eq_zero] at hc
    exact hB hc
  apply (P.roots.toFinset.finite_toSet).subset
  rintro x ⟨-, hx⟩
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [mem_roots hP0, IsRoot.def, hP, eval_sub, eval_mul, eval_X, expand_eval, expand_eval]
  rw [hx, sub_self]

open Classical in
theorem solution' : type_of% @OMA.S_mo_270481.main := by
  intro K _ _ p hp _
  refine ⟨⟨?_, fin_set K p, ?_⟩, ?_⟩
  · exact bijective_frobenius K p
  · intro n A B
    have hfin : (⋃ i, {x : K | (B i).eval (x^p) ≠ 0 ∧
        (A i).eval (x^p) = x * (B i).eval (x^p)}).Finite :=
      Set.finite_iUnion (fun i => fin_set K p (A i) (B i))
    obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
    refine ⟨x, fun i => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
      not_and] at hx
    by_cases h : (B i).eval (x^p) = 0
    · exact Or.inl h
    · exact Or.inr (hx i h)
  · intro hK
    obtain ⟨c, hc⟩ := exists_surjective_nat K
    refine ⟨c, ?_, ?_, ?_⟩
    · intro a
      obtain ⟨i, hi⟩ := hc (a 0)
      exact ⟨i, hi.symm⟩
    · intro s
      obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (s.image c)
      refine ⟨fun _ => y, fun i hi h => hy ?_⟩
      have h0 : y = c i := h
      rw [h0]; exact Finset.mem_image_of_mem c hi
    · refine ⟨fun _ => RatFunc.X, fun i h => ?_⟩
      have : algebraMap K[X] (RatFunc K) X = algebraMap K[X] (RatFunc K) (C (c i)) := by
        rw [RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        exact h
      exact X_ne_C (c i) (RatFunc.algebraMap_injective K this)

end OMA.X242w3c

theorem OMA.solution : type_of% @OMA.S_mo_270481.main := OMA.X242w3c.solution'
