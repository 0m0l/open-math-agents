import OMAStatements.S_mo_261796
import Mathlib.LinearAlgebra.Eigenspace.Matrix

open OMA.S_mo_261796
open Matrix

namespace OMA.P_mo_261796

def swapSites {m : ℕ} (p : Sites m) : Sites m :=
  ⟨p.val.swap, p.property.symm⟩

lemma invSwap {m : ℕ} : Function.Involutive (@swapSites m) := by
  intro p
  apply Subtype.ext
  exact Prod.swap_swap _

lemma lift_flip {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p : Sites m) (x y : Fin m → Fin d) :
    lift (OMA.S_mo_261796.flip A) p x y = lift A (swapSites p) x y := by
  have he : (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k) ↔
      (∀ k, k ≠ p.val.2 → k ≠ p.val.1 → x k = y k) :=
    ⟨fun h k h₂ h₁ => h k h₁ h₂, fun h k h₁ h₂ => h k h₂ h₁⟩
  unfold lift
  by_cases h : ∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k
  · have h' : ∀ k, k ≠ (swapSites p).val.1 → k ≠ (swapSites p).val.2 → x k = y k :=
      he.mp h
    rw [if_pos h, if_pos h']
    rfl
  · have h' : ¬ (∀ k, k ≠ (swapSites p).val.1 → k ≠ (swapSites p).val.2 → x k = y k) :=
      fun H => h (he.mpr H)
    rw [if_neg h, if_neg h']

lemma avg_sym {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    average (m := m) A = average (sym A) := by
  ext x y
  simp only [average, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have h := Fintype.sum_bijective (@swapSites m) invSwap.bijective
    (fun p : Sites m => lift (OMA.S_mo_261796.flip A) p x y) (fun p : Sites m => lift A p x y)
    (fun p => lift_flip A p x y)
  have hh (p : Sites m) : lift (sym A) p x y =
      (2 : ℂ)⁻¹ * (lift A p x y + lift (OMA.S_mo_261796.flip A) p x y) := by
    unfold lift
    split <;> simp [sym, Matrix.smul_apply, smul_eq_mul]
  simp_rw [hh, ← Finset.mul_sum, Finset.sum_add_distrib, h]
  ring

lemma avg_herm {m d : ℕ} {A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (ha : A.IsHermitian) : (average (m := m) A).IsHermitian := by
  apply IsHermitian.ext
  intro x y
  simp only [average, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, star_mul, star_inv₀,
    star_natCast, star_sum]
  rw [mul_comm (∑ p : Sites m, star (lift A p y x))]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have he : (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → y k = x k) ↔
      (∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k) :=
    ⟨fun h k h₁ h₂ => (h k h₁ h₂).symm, fun h k h₁ h₂ => (h k h₁ h₂).symm⟩
  simp only [lift, he]
  split
  · exact ha.apply _ _
  · simp

lemma lift_row {m d : ℕ} (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p : Sites m) (x : Fin m → Fin d) :
    ∑ y, ‖lift B p x y‖ = ∑ j, ‖B (x p.val.1, x p.val.2) j‖ := by
  classical
  let C (y : Fin m → Fin d) := ∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k
  have he (y : Fin m → Fin d) : ‖lift B p x y‖ =
      if C y then ‖B (x p.val.1, x p.val.2) (y p.val.1, y p.val.2)‖ else 0 := by
    unfold lift
    by_cases h : C y
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, norm_zero]
  calc
    _ = ∑ y, if C y then ‖B (x p.val.1, x p.val.2) (y p.val.1, y p.val.2)‖ else 0 :=
      Finset.sum_congr rfl fun y _ => he y
    _ = ∑ y ∈ Finset.univ.filter C, ‖B (x p.val.1, x p.val.2) (y p.val.1, y p.val.2)‖ :=
      (Finset.sum_filter _ _).symm
    _ = _ := by
        refine Finset.sum_bij (fun y _ => (y p.val.1, y p.val.2)) (by simp) ?_ ?_ (by simp)
        · intro y hy z hz e
          have hy' := (Finset.mem_filter.mp hy).2
          have hz' := (Finset.mem_filter.mp hz).2
          funext k
          by_cases h1 : k = p.val.1
          · subst k
            exact congrArg Prod.fst e
          by_cases h2 : k = p.val.2
          · subst k
            exact congrArg Prod.snd e
          exact (hy' k h1 h2).symm.trans (hz' k h1 h2)
        · intro j _
          refine ⟨fun k => if k = p.val.1 then j.1 else if k = p.val.2 then j.2 else x k, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro k h1 h2
            simp [h1, h2]
          · simp [p.property.symm]

lemma avg_row {m d : ℕ} (hm : 2 ≤ m)
    (B : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (R : ℝ)
    (hR : ∀ i, ∑ j, ‖B i j‖ ≤ R) (x : Fin m → Fin d) :
    ∑ y, ‖average (m := m) B x y‖ ≤ R := by
  have hn : Nonempty (Sites m) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by
    intro e
    have := congrArg Fin.val e
    contradiction⟩⟩
  have hc : 0 < (Fintype.card (Sites m) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [average, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul, norm_inv,
    Complex.norm_natCast, ← Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun y _ => norm_sum_le _ _) (inv_nonneg.mpr hc.le))
  rw [Finset.sum_comm]
  simp_rw [lift_row]
  calc
    _ ≤ (Fintype.card (Sites m) : ℝ)⁻¹ * ∑ p : Sites m, R :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hR _) (inv_nonneg.mpr hc.le)
    _ = R := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

end OMA.P_mo_261796

open OMA.P_mo_261796

theorem OMA.solution : type_of% @OMA.S_mo_261796.main := by
  intro m d A hm hd ha ht
  have hs := avg_sym (m := m) A
  refine ⟨hs, ⟨avg_herm ha, ?_⟩, ?_, ?_⟩
  · intro R hR
    have hh := avg_herm (m := m) ha
    have he (k : Fin m → Fin d) : |hh.eigenvalues k| ≤ R := by
      have hmem := hh.eigenvalues_mem_spectrum_real k
      have hmem' : (hh.eigenvalues k : ℂ) ∈ spectrum ℂ (average (m := m) A) :=
        spectrum.algebraMap_mem ℂ hmem
      have hev : Module.End.HasEigenvalue (Matrix.toLin' (average (m := m) A))
          (hh.eigenvalues k : ℂ) := by
        rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
        exact hmem'
      obtain ⟨i, hi⟩ := eigenvalue_mem_ball hev
      rw [mem_closedBall_iff_norm'] at hi
      calc
        |hh.eigenvalues k| = ‖(hh.eigenvalues k : ℂ)‖ := by simp
        _ ≤ ‖average (m := m) A i i - (hh.eigenvalues k : ℂ)‖ + ‖average (m := m) A i i‖ := by
          rw [← norm_neg, ← show average (m := m) A i i - (hh.eigenvalues k : ℂ) -
            average (m := m) A i i = -(hh.eigenvalues k : ℂ) by ring]
          exact norm_sub_le _ _
        _ ≤ (∑ j ∈ Finset.univ.erase i, ‖average (m := m) A i j‖) + ‖average (m := m) A i i‖ :=
          add_le_add_left hi _
        _ = ∑ j, ‖average (m := m) A i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
        _ ≤ R := by rw [hs]; exact avg_row hm _ _ hR i
    calc
      _ ≤ ∑ _ : Fin m → Fin d, R := Finset.sum_le_sum fun k _ => he k
      _ = _ := by simp [Fintype.card_pi_const]
  · intro h
    rw [Matrix.trace, Fintype.sum_prod_type] at ht
    change (∑ i : Fin d, ∑ k : Fin d, A (i,k) (i,k)) = 0 at ht
    have hsum : (∑ i : Fin d, ∑ k : Fin d, A (i,k) (i,k)) = ∑ _ : Fin d, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa using h i i
    rw [hsum] at ht
    simp at ht
    omega
  · intro h
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm] at ht
    change (∑ i : Fin d, ∑ k : Fin d, A (k,i) (k,i)) = 0 at ht
    have hsum : (∑ i : Fin d, ∑ k : Fin d, A (k,i) (k,i)) = ∑ _ : Fin d, (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa using h i i
    rw [hsum] at ht
    simp at ht
    omega
