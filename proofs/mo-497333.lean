import OMAStatements.S_mo_497333

open scoped DirectSum

namespace OMA.Mo497333Proof

open OMA.S_mo_497333

variable {M : Type} [AddCommGroup M] [Module ProdInt M]

private theorem sum_of (i : ℤ) (a : weightSummand M i) :
    sumMap M (DirectSum.of (fun i => ↥(weightSummand M i)) i a) = (a : M) := by
  rw [← DirectSum.lof_eq_of ProdInt, sumMap, DirectSum.toModule_lof]
  rfl

private theorem project_sum (x : ⨁ i : ℤ, weightSummand M i) (n : ℤ) :
    projMap M (sumMap M x) n = x n := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro i a
    rw [sum_of]
    by_cases h : n = i
    · subst n
      rw [DirectSum.of_eq_same]
      apply Subtype.ext
      exact a.property
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      apply Subtype.ext
      change coordIdem n • (a : M) = 0
      have ha : coordIdem i • (a : M) = a := a.property
      have hmul : coordIdem n * coordIdem i = 0 := by
        funext k
        by_cases hk : k = n
        · subst k
          simp [coordIdem, h]
        · simp [coordIdem, hk]
      rw [← ha, smul_smul, hmul, zero_smul]
  · intro x y hx hy
    rw [map_add, map_add, Pi.add_apply, DirectSum.add_apply, hx, hy]

private theorem finite_sum (x : ⨁ i : ℤ, weightSummand M i) :
    ∃ s : Finset ℤ, sumMap M x = ∑ n ∈ s, coordIdem n • sumMap M x := by
  classical
  refine ⟨x.support, ?_⟩
  calc
    sumMap M x =
        sumMap M (∑ n ∈ x.support, DirectSum.of (fun i => ↥(weightSummand M i)) n (x n)) :=
      congrArg (sumMap M) (DirectSum.sum_support_of x).symm
    _ = ∑ n ∈ x.support, coordIdem n • sumMap M x := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [sum_of]
      exact congrArg Subtype.val (project_sum x n).symm

end OMA.Mo497333Proof

open OMA.S_mo_497333 OMA.Mo497333Proof

theorem OMA.solution : type_of% @OMA.S_mo_497333.main := by
  classical
  constructor
  · intro M _ _
    have hinj : Function.Injective (sumMap M) := by
      intro x y h
      apply DirectSum.ext
      intro n
      rw [← project_sum x n, ← project_sum y n, h]
    refine ⟨hinj, project_sum, ?_⟩
    constructor
    · rintro ⟨_, hsurj⟩ m
      obtain ⟨x, rfl⟩ := hsurj m
      exact finite_sum x
    · intro h
      refine ⟨hinj, ?_⟩
      intro m
      obtain ⟨s, hs⟩ := h m
      refine ⟨∑ n ∈ s, DirectSum.of (fun i => ↥(weightSummand M i)) n (projMap M m n), ?_⟩
      simp only [map_sum, sum_of]
      exact hs.symm
  · intro h
    obtain ⟨x, hx⟩ := h (1 : ProdInt)
    obtain ⟨s, hs⟩ := finite_sum x
    rw [hx] at hs
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
    have he := congrFun hs k
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply] at he
    have hz : (∑ n ∈ s, coordIdem n k) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hkn : k ≠ n := fun hkn => hk (hkn.symm ▸ hn)
      simp [coordIdem, hkn]
    rw [hz] at he
    exact one_ne_zero he
