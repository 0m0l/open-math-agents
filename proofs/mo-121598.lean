import OMAStatements.S_mo_121598
import Mathlib

private lemma a_n_sos (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), (-2 : ℝ) * (v i) ^ 2) +
      2 * (∑ i : Fin n, v i.castSucc * v i.succ) =
      -((v 0) ^ 2 + (∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2) + (v (Fin.last n)) ^ 2) := by
  have hsq : ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 =
      (∑ i : Fin n, (v i.castSucc) ^ 2) + (∑ i : Fin n, (v i.succ) ^ 2) -
        2 * (∑ i : Fin n, v i.castSucc * v i.succ) := by
    have h1 : ∀ i : Fin n, (v i.castSucc - v i.succ) ^ 2 =
        (v i.castSucc) ^ 2 + (v i.succ) ^ 2 - 2 * (v i.castSucc * v i.succ) := fun i ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hcs : (∑ i : Fin n, (v i.castSucc) ^ 2) + (v (Fin.last n)) ^ 2 =
      ∑ i : Fin (n + 1), (v i) ^ 2 :=
    (Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ (v i) ^ 2)).symm
  have hs : (v 0) ^ 2 + (∑ i : Fin n, (v i.succ) ^ 2) =
      ∑ i : Fin (n + 1), (v i) ^ 2 :=
    (Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ (v i) ^ 2)).symm
  rw [hsq, ← Finset.mul_sum]
  linarith [hcs, hs]

theorem OMA.solution : type_of% @OMA.S_mo_121598.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α β a q t N
    dsimp only [a, q, t, N]
    refine ⟨fun n ↦ by ring, by ring, by ring, by ring, by ring⟩
  · intro K _ q T k hT hqT
    have h1 : 1 - T ≠ 0 := sub_ne_zero.mpr hT.symm
    have h2 : 1 - q * T ≠ 0 := sub_ne_zero.mpr hqT.symm
    refine ⟨by field_simp [h1, h2], ?_⟩
    rw [mul_div_mul_left _ _ (inv_ne_zero h1), pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero k (inv_ne_zero h2))]
  · intro n v ⟨i0, hi0⟩
    rw [a_n_sos n v]
    have hdiff_nn : 0 ≤ ∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hpos : 0 < (v 0) ^ 2 + (∑ i : Fin n, (v i.castSucc - v i.succ) ^ 2) +
        (v (Fin.last n)) ^ 2 := by
      by_contra hle
      push_neg at hle
      have h0 : v 0 = 0 := by
        have : (v 0) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n)), hdiff_nn]
        exact sq_eq_zero_iff.mp this
      have hd0 : ∀ i : Fin n, v i.castSucc = v i.succ := fun i ↦ by
        have hsum0 : ∑ j : Fin n, (v j.castSucc - v j.succ) ^ 2 = 0 := by
          nlinarith [sq_nonneg (v 0), sq_nonneg (v (Fin.last n)), hdiff_nn]
        have hterm0 : (v i.castSucc - v i.succ) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      have hall : ∀ m : ℕ, ∀ hm : m < n + 1, v ⟨m, hm⟩ = 0 := fun m ↦ by
        induction m with
        | zero => intro hm; exact h0
        | succ k ih =>
          intro hm
          have hstep := hd0 ⟨k, by omega⟩
          exact hstep.symm.trans (ih (by omega))
      exact hi0 (hall i0.1 i0.2)
    linarith
  · intro d hd pa
    have hmul : 2 * pa = (d - 1) * (d - 2) := by
      dsimp only [pa]
      have hev : 2 ∣ (d - 1) * (d - 2) := by
        cases d with
        | zero => omega
        | succ m =>
          rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · exact ⟨k * (2 * k - 1), by
              change (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1))
              rw [show k + k = 2 * k by omega]; ring⟩
          · exact ⟨(2 * k + 1) * k, by
              change (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k)
              rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
      omega
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h0
        have : (d - 1) * (d - 2) = 0 := by omega
        rcases mul_eq_zero.mp this with h1 | h2 <;> omega
      · rintro (rfl | rfl) <;> decide
    · constructor
      · intro h1
        have hp : (d - 1) * (d - 2) = 2 := by omega
        by_contra hne
        have hge : 4 ≤ d := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : d = 1 ∨ d = 2 := by omega
            rcases this with rfl | rfl <;> norm_num at hp
          · omega
        have : 3 * 2 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · rintro rfl; decide
    · intro h4
      have : 3 * 2 ≤ (d - 1) * (d - 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
