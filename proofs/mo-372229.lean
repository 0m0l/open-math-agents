import OMAStatements.S_mo_372229
import Mathlib

namespace OMA.P_mo_372229

open OMA.S_mo_372229

private lemma fibEntryDeg_perm (σ : Equiv.Perm (Fin 4)) :
    ∑ i : Fin 4, fibEntryDeg (σ i) i = 6 := by
  have hwt : ∀ i j : Fin 4, fibEntryDeg i j = (if i.1 < 3 then 1 else 2) + (if j.1 < 3 then 1 else 2) - 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have h2 : ∑ i : Fin 4, ((if (σ i).1 < 3 then (1 : ℕ) else 2) + (if i.1 < 3 then 1 else 2)) = 10 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun j : Fin 4 => if j.1 < 3 then (1 : ℕ) else 2)]
    decide
  have hge : ∀ i : Fin 4, 1 ≤ (if (σ i).1 < 3 then (1 : ℕ) else 2) + (if i.1 < 3 then 1 else 2) := by
    intro i; split_ifs <;> omega
  have hsum : ∑ i : Fin 4, (((if (σ i).1 < 3 then (1 : ℕ) else 2) + (if i.1 < 3 then 1 else 2)) - 1) + 4 = 10 := by
    have : ∑ i : Fin 4, ((((if (σ i).1 < 3 then (1 : ℕ) else 2) + (if i.1 < 3 then 1 else 2)) - 1) + 1) =
        ∑ i : Fin 4, ((if (σ i).1 < 3 then (1 : ℕ) else 2) + (if i.1 < 3 then 1 else 2)) :=
      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hge i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin] at this
    simpa [h2] using this
  simp only [hwt]; omega

end OMA.P_mo_372229

open OMA.P_mo_372229 OMA.S_mo_372229 in
theorem OMA.solution : type_of% @OMA.S_mo_372229.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨fibEntryDeg_perm, ?_⟩, ?_⟩
  · intro R _ L Q hL; exact Finset.sum_eq_zero fun i _ => by rw [hL i, zero_mul]
  · intro R _ L Q hQ; exact Finset.sum_eq_zero fun i _ => by rw [hQ i, mul_zero]
  · intro R _ L M Q
    simp only [Fin.sum_univ_three, koszulShift, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · intro R _ g L Q
    have hdot : dotProduct (g.1.mulVec L) (((g⁻¹).1.transpose).mulVec Q) = dotProduct L Q := by
      have h1 : dotProduct (g.1.mulVec L) (((g⁻¹).1.transpose).mulVec Q) =
          dotProduct L (g.1.transpose.mulVec (((g⁻¹).1.transpose).mulVec Q)) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      rw [h1, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        show (g⁻¹).1 * g.1 = 1 from congrArg Units.val (inv_mul_cancel g),
        Matrix.transpose_one, Matrix.one_mulVec]
    simpa [dotProduct] using hdot
  · let L : Fin 3 → (Fin 6 → ℚ) → ℚ := fun i p => p ⟨i.1, by omega⟩
    let Q : Fin 3 → (Fin 6 → ℚ) → ℚ := fun i p => p ⟨i.1 + 3, by omega⟩ ^ 2
    let M : Fin 3 → (Fin 6 → ℚ) → ℚ := fun i p => if i = 0 then p 2 else 0
    let Q' : Fin 3 → (Fin 6 → ℚ) → ℚ := fun i p => koszulShift (fun j => L j p) (fun j => M j p) (fun j => Q j p) i
    refine ⟨L, Q, Q', fun p => by
        simp only [L, Q, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Fin.val_zero, Fin.val_one, Fin.val_two]
        change p 0 * p 3 ^ 2 + p 1 * p 4 ^ 2 + p 2 * p 5 ^ 2 = p 0 * p 3 ^ 2 + p 1 * p 4 ^ 2 + p 2 * p 5 ^ 2
        rfl,
      fun p => ?_, ⟨![0, 0, 1, 0, 0, 0], ?_, ?_⟩⟩
    · simp only [Fin.sum_univ_three, Q', koszulShift, L, Q, M, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      change p 0 * (p 3 ^ 2 + 0 * p 2 - 0 * p 1) + p 1 * (p 4 ^ 2 + 0 * p 0 - p 2 * p 2) +
          p 2 * (p 5 ^ 2 + p 2 * p 1 - 0 * p 0) = p 0 * p 3 ^ 2 + p 1 * p 4 ^ 2 + p 2 * p 5 ^ 2
      ring
    · intro i; fin_cases i <;> simp [Q]
    · intro h
      have h1 := h 1
      simp [Q', koszulShift, L, Q, M] at h1
  · intro R _ M hM c t
    rw [Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ _
    have hprod : ∏ i : Fin 4, M (c • t) (σ i) i = c ^ 6 * ∏ i : Fin 4, M t (σ i) i := by
      have h1 : ∏ i : Fin 4, M (c • t) (σ i) i =
          ∏ i : Fin 4, (c ^ fibEntryDeg (σ i) i * M t (σ i) i) :=
        Finset.prod_congr rfl fun i _ => hM (σ i) i c t
      rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, fibEntryDeg_perm σ]
    simp only [Units.smul_def, zsmul_eq_mul, hprod]
    ring
  · refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
    rintro d ⟨k, rfl⟩ hd
    constructor <;> intro h <;> omega
