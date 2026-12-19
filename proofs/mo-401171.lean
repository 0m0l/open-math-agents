import OMAStatements.S_mo_401171
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_401171.act_one {A : Type} [CommGroup A] (n : ℕ) (v : Fin n → A) :
    OMA.S_mo_401171.matAct (1 : Matrix (Fin n) (Fin n) ℤ) v = v := by
  funext i
  unfold OMA.S_mo_401171.matAct
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Matrix.one_apply_ne' hj, zpow_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem OMA.S_mo_401171.zpow_fsum {A : Type} [CommGroup A] {ι : Type} (s : Finset ι)
    (a : A) (f : ι → ℤ) : a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

theorem OMA.S_mo_401171.act_mul {A : Type} [CommGroup A] (n : ℕ)
    (M N : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A) :
    OMA.S_mo_401171.matAct (M * N) v =
      OMA.S_mo_401171.matAct M (OMA.S_mo_401171.matAct N v) := by
  funext i
  show ∏ j, v j ^ ((M * N) i j) = ∏ k, (∏ j, v j ^ N k j) ^ M i k
  have e1 : ∀ j, v j ^ ((M * N) i j) = ∏ k, (v j ^ N k j) ^ M i k := by
    intro j
    rw [Matrix.mul_apply, OMA.S_mo_401171.zpow_fsum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_mul, mul_comm]
  have e2 : ∀ k, (∏ j, v j ^ N k j) ^ M i k = ∏ j, (v j ^ N k j) ^ M i k := by
    intro k
    rw [Finset.prod_zpow]
  rw [Finset.prod_congr rfl fun j _ => e1 j, Finset.prod_congr rfl fun k _ => e2 k]
  exact Finset.prod_comm

theorem OMA.solution : type_of% @OMA.S_mo_401171.main := by
  intro A _ n
  refine ⟨OMA.S_mo_401171.act_one n, OMA.S_mo_401171.act_mul n, ?_, ?_, ?_⟩
  · intro M v w
    funext i
    unfold OMA.S_mo_401171.matAct
    simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  · intro M
    rw [Function.bijective_iff_has_inverse]
    refine ⟨OMA.S_mo_401171.matAct (M⁻¹).1, ?_, ?_⟩
    · intro v
      rw [← OMA.S_mo_401171.act_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, OMA.S_mo_401171.act_one]
    · intro v
      rw [← OMA.S_mo_401171.act_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, OMA.S_mo_401171.act_one]
  · intro B M v hv i
    exact Subgroup.prod_mem _ fun j _ => zpow_mem (hv j) _
