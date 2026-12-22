import OMAReductions.R_oeis_a145376_R2

-- Step oeis-a145376.R2.H3: hypothesis H3 of reduction oeis-a145376.R2
-- Credit: @ToshikiShimizu

open OMA.S_oeis_a145376

namespace OMA.P_oeis_a145376_R2_H3

private def T (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma two_mul_T (n : ℕ) : 2 * T n = n * (n + 1) := by
  unfold T
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

private lemma T_mono : Monotone T := by
  intro a b hab
  unfold T
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (Nat.add_le_add_right hab 1))

private lemma T_succ (n : ℕ) : T (n + 1) = T n + (n + 1) := by
  nlinarith only [two_mul_T n, two_mul_T (n + 1)]

private lemma isTriangular_of_diff (x A B : ℕ) (hEq : T A = x + T B) (hLt : T B < A) :
    IsTriangular (triCeil x - x) := by
  have hMemA : T A ∈ {t : ℕ | IsTriangular t ∧ x ≤ t} := ⟨⟨A, rfl⟩, by omega⟩
  have hLe : triCeil x ≤ T A := Nat.sInf_le hMemA
  have hMem : IsTriangular (triCeil x) ∧ x ≤ triCeil x :=
    Nat.sInf_mem (⟨T A, hMemA⟩ : {t : ℕ | IsTriangular t ∧ x ≤ t}.Nonempty)
  obtain ⟨⟨k, hk⟩, hxk⟩ := hMem
  have hAk : A ≤ k := by
    by_contra hlt
    cases A with
    | zero => omega
    | succ m =>
      have hk_le : k ≤ m := by omega
      have hTk : T k ≤ T m := T_mono hk_le
      have hsucc := T_succ m
      change triCeil x = T k at hk
      omega
  have hGe : T A ≤ triCeil x := by
    change T A ≤ triCeil x
    rw [hk]
    exact T_mono hAk
  have hEqCeil : triCeil x = T A := le_antisymm hLe hGe
  exact ⟨B, by rw [hEqCeil]; change T A - x = T B; omega⟩

private lemma odd_of_prime_ge_three {P : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) :
    ∃ k : ℕ, P = 2 * k + 1 := by
  have hne2 : P ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hP.odd_of_ne_two hne2
  exact ⟨k, hk⟩

end OMA.P_oeis_a145376_R2_H3

theorem OMA.solution : OMA.R_oeis_a145376_R2.H3 := by
  intro P q hP h3 hq hlo hhi
  obtain ⟨k, rfl⟩ := OMA.P_oeis_a145376_R2_H3.odd_of_prime_ge_three hP h3
  have hqpos : 0 < q := hq.pos
  rcases le_or_gt q k with hqk | hkq
  · -- Case 2*q < 2*k + 1: set B = k - q, A = k + q
    set B := k - q
    have hk_eq : k = q + B := by omega
    apply OMA.P_oeis_a145376_R2_H3.isTriangular_of_diff (q * (2 * k + 1)) (k + q) B
    · nlinarith only [OMA.P_oeis_a145376_R2_H3.two_mul_T (k + q),
        OMA.P_oeis_a145376_R2_H3.two_mul_T B, hk_eq]
    · cases hB : B with
      | zero =>
        simp only [OMA.P_oeis_a145376_R2_H3.T]
        omega
      | succ u =>
        have hsub : 2 * k + 1 - (2 * q + 2) = 2 * u + 1 := by omega
        rw [hsub] at hlo
        nlinarith only [hlo, OMA.P_oeis_a145376_R2_H3.two_mul_T (u + 1), hk_eq, hB]
  · -- Case 2*k + 1 < 2*q: set B = q - k - 1, A = k + q
    set B := q - k - 1
    have hq_eq : q = k + B + 1 := by omega
    apply OMA.P_oeis_a145376_R2_H3.isTriangular_of_diff (q * (2 * k + 1)) (k + q) B
    · nlinarith only [OMA.P_oeis_a145376_R2_H3.two_mul_T (k + q),
        OMA.P_oeis_a145376_R2_H3.two_mul_T B, hq_eq]
    · cases hB : B with
      | zero =>
        simp only [OMA.P_oeis_a145376_R2_H3.T]
        omega
      | succ u =>
        have hsub : 2 * q - (2 * k + 1 + 2) = 2 * u + 1 := by omega
        rw [hsub] at hhi
        nlinarith only [hhi, OMA.P_oeis_a145376_R2_H3.two_mul_T (u + 1), hq_eq, hB]
