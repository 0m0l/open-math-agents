import OMAStatements.S_mo_410490

open OMA.S_mo_410490

namespace OMA.P_mo_410490

open Polynomial

noncomputable def cc (F : Type) [Field F] [Fintype F] : ℕ → RatFunc F
  | 0 => 1
  | 1 => 0
  | (n + 2) => cc F n ^ (Fintype.card F ^ 2) /
      ((algebraMap F[X] (RatFunc F) X) ^ (Fintype.card F ^ (n + 2)) - algebraMap F[X] (RatFunc F) X)

lemma cc_odd (F : Type) [Field F] [Fintype F] (k : ℕ) : cc F (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h, cc, ih]
    have hq : Fintype.card F ^ 2 ≠ 0 := by positivity
    simp [zero_pow hq]

lemma D_ne (F : Type) [Field F] [Fintype F] (m : ℕ) :
    (algebraMap F[X] (RatFunc F) X) ^ (Fintype.card F ^ (m + 2)) - algebraMap F[X] (RatFunc F) X ≠ 0 := by
  rw [← map_pow, ← map_sub]
  intro h
  have h2 : (X ^ Fintype.card F ^ (m + 2) - X : F[X]) = 0 :=
    RatFunc.algebraMap_injective F (by rw [h, map_zero])
  exact FiniteField.X_pow_card_pow_sub_X_ne_zero F (by omega) Fintype.one_lt_card h2

end OMA.P_mo_410490

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410490.main := by
  intro F _ _
  refine ⟨2, fun i => if i = 2 then 1 else 0, OMA.P_mo_410490.cc F, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by simp, by simp, ?_⟩
    intro i hi
    simp only [ite_eq_right_iff]
    intro h
    omega
  · refine ⟨rfl, ?_⟩
    intro n
    match n with
    | 0 => simp [mul_comm]
    | 1 =>
      simp [OMA.P_mo_410490.cc]
    | (m + 2) =>
      have hmem : 2 ∈ (Finset.range (m + 2 + 1)).erase 0 := by simp
      rw [Finset.sum_eq_single_of_mem 2 hmem (by
        intro i _ hi
        simp [hi])]
      simp only [if_true, map_one, one_mul]
      have hD := OMA.P_mo_410490.D_ne F m
      have hc : OMA.P_mo_410490.cc F (m + 2) = OMA.P_mo_410490.cc F m ^ (Fintype.card F ^ 2) /
          ((algebraMap F[X] (RatFunc F) X) ^ (Fintype.card F ^ (m + 2)) -
            algebraMap F[X] (RatFunc F) X) := rfl
      have hsub : m + 2 - 2 = m := by omega
      rw [hsub, hc]
      field_simp
      ring
  · apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
    · intro a b h
      simp only at h
      omega
    · intro k
      exact OMA.P_mo_410490.cc_odd F k
