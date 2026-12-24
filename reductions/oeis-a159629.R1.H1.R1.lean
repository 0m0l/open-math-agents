import OMAReductions.R_oeis_a159629_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a159629.R1 at t = 0.
  For t ≤ 0, l = 6 and f = (16, 17, 19, 25, 26, 27, 28) satisfy 16 ≤ f 0, f 6 ≤ 28 = 4*(6+1),
  f is strictly increasing on 0..6, and c (f (j+1)) = c (j+2) for j = 0..5:
  c 17 = c 2 = 2, c 19 = c 3 = 3, c 25 = c 4 = 1, c 26 = c 5 = 2, c 27 = c 6 = 3, c 28 = c 7 = 4.
  The leftover is every t > 0.
-/

namespace OMA.R_oeis_a159629_R1_H1_R1

open OMA.S_oeis_a159629

private lemma c_eq_1 {n m : ℕ} (hn : m ^ 2 = n) (hpos : 0 < n) : c n = 1 := by
  unfold c
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨![m], by simpa using hn⟩
  · apply le_csInf
    · exact ⟨1, ![m], by simpa using hn⟩
    · rintro k ⟨f, hf⟩
      by_contra hlt
      have hk : k = 0 := by omega
      subst hk; simp at hf; omega

private lemma c_eq_2 {n a b : ℕ} (hab : a ^ 2 + b ^ 2 = n) (hnsq : ∀ x : ℕ, x ^ 2 ≠ n)
    (hpos : 0 < n) : c n = 2 := by
  unfold c
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨![a, b], by simpa [Fin.sum_univ_two] using hab⟩
  · apply le_csInf
    · exact ⟨2, ![a, b], by simpa [Fin.sum_univ_two] using hab⟩
    · rintro k ⟨f, hf⟩
      by_contra hlt
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp at hf; omega
      · simp at hf; exact hnsq (f 0) hf

private lemma c_eq_3 {n a b d : ℕ} (habd : a ^ 2 + b ^ 2 + d ^ 2 = n)
    (hnsq : ∀ x : ℕ, x ^ 2 ≠ n)
    (hn2 : ∀ x y : ℕ, x ^ 2 + y ^ 2 ≠ n)
    (hpos : 0 < n) : c n = 3 := by
  unfold c
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨![a, b, d], by simpa [Fin.sum_univ_three, add_assoc] using habd⟩
  · apply le_csInf
    · exact ⟨3, ![a, b, d], by simpa [Fin.sum_univ_three, add_assoc] using habd⟩
    · rintro k ⟨f, hf⟩
      by_contra hlt
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · simp at hf; omega
      · simp at hf; exact hnsq (f 0) hf
      · simp [Fin.sum_univ_two] at hf; exact hn2 (f 0) (f 1) hf

private lemma c_eq_4 {n a b d e : ℕ} (h4 : a ^ 2 + b ^ 2 + d ^ 2 + e ^ 2 = n)
    (hnsq : ∀ x : ℕ, x ^ 2 ≠ n)
    (hn2 : ∀ x y : ℕ, x ^ 2 + y ^ 2 ≠ n)
    (hn3 : ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 ≠ n)
    (hpos : 0 < n) : c n = 4 := by
  unfold c
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨![a, b, d, e], by simpa [Fin.sum_univ_four, add_assoc] using h4⟩
  · apply le_csInf
    · exact ⟨4, ![a, b, d, e], by simpa [Fin.sum_univ_four, add_assoc] using h4⟩
    · rintro k ⟨f, hf⟩
      by_contra hlt
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk with rfl | rfl | rfl | rfl
      · simp at hf; omega
      · simp at hf; exact hnsq (f 0) hf
      · simp [Fin.sum_univ_two] at hf; exact hn2 (f 0) (f 1) hf
      · simp [Fin.sum_univ_three] at hf; exact hn3 (f 0) (f 1) (f 2) (by linarith)

private lemma not_sum_3_sq_mod8_7 {n : ℕ} (hmod : n % 8 = 7) :
    ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 ≠ n := by
  intro x y z h
  have hx : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hxm : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by simp [Nat.pow_mod]
    rw [hxm]; interval_cases (x % 8) <;> norm_num
  have hy : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
    have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hym : y ^ 2 % 8 = (y % 8) ^ 2 % 8 := by simp [Nat.pow_mod]
    rw [hym]; interval_cases (y % 8) <;> norm_num
  have hz : z ^ 2 % 8 = 0 ∨ z ^ 2 % 8 = 1 ∨ z ^ 2 % 8 = 4 := by
    have : z % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hzm : z ^ 2 % 8 = (z % 8) ^ 2 % 8 := by simp [Nat.pow_mod]
    rw [hzm]; interval_cases (z % 8) <;> norm_num
  omega

private lemma not_sum_3_sq_28 : ∀ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 ≠ 28 := by
  intro x y z h
  have hx : x ≤ 5 := by nlinarith
  have hy : y ≤ 5 := by nlinarith
  have hz : z ≤ 5 := by nlinarith
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at h

private lemma not_sq_le {n k : ℕ} (hk : n < (k + 1) ^ 2) (hcheck : ∀ x ∈ Finset.range (k + 1), x ^ 2 ≠ n) :
    ∀ x : ℕ, x ^ 2 ≠ n := by
  intro x hx
  have hlt : x < k + 1 := by nlinarith
  exact hcheck x (Finset.mem_range.mpr hlt) hx

private lemma not_sum2_le {n k : ℕ} (hk : n < (k + 1) ^ 2)
    (hcheck : ∀ x ∈ Finset.range (k + 1), ∀ y ∈ Finset.range (k + 1), x ^ 2 + y ^ 2 ≠ n) :
    ∀ x y : ℕ, x ^ 2 + y ^ 2 ≠ n := by
  intro x y hxy
  have hx : x < k + 1 := by nlinarith
  have hy : y < k + 1 := by nlinarith
  exact hcheck x (Finset.mem_range.mpr hx) y (Finset.mem_range.mpr hy) hxy

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 0 → ∃ l > t, ∃ f : ℕ → ℕ, 16 * (t + 1) ≤ f t ∧ f l ≤ 4 * (l + 1) ∧
    ∀ j, t ≤ j → j < l → f j < f (j + 1) ∧ c (f (j + 1)) = c (j + 2)

def H2 : Prop :=
  ∀ t : ℕ, 0 < t → ∃ l > t, ∃ f : ℕ → ℕ, 16 * (t + 1) ≤ f t ∧ f l ≤ 4 * (l + 1) ∧
    ∀ j, t ≤ j → j < l → f j < f (j + 1) ∧ c (f (j + 1)) = c (j + 2)

theorem H1_holds : H1 := by
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  let f : ℕ → ℕ := fun
    | 0 => 16
    | 1 => 17
    | 2 => 19
    | 3 => 25
    | 4 => 26
    | 5 => 27
    | _ => 28
  refine ⟨6, by norm_num, f, by norm_num [f], by norm_num [f], ?_⟩
  intro j _ hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num [f], ?_⟩
    change c 17 = c 2
    rw [c_eq_2 (a := 4) (b := 1) (by norm_num) (not_sq_le (k := 4) (by norm_num) (by decide)) (by norm_num),
        c_eq_2 (a := 1) (b := 1) (by norm_num) (not_sq_le (k := 1) (by norm_num) (by decide)) (by norm_num)]
  · refine ⟨by norm_num [f], ?_⟩
    change c 19 = c 3
    rw [c_eq_3 (a := 3) (b := 3) (d := 1) (by norm_num)
          (not_sq_le (k := 4) (by norm_num) (by decide))
          (not_sum2_le (k := 4) (by norm_num) (by decide)) (by norm_num),
        c_eq_3 (a := 1) (b := 1) (d := 1) (by norm_num)
          (not_sq_le (k := 1) (by norm_num) (by decide))
          (not_sum2_le (k := 1) (by norm_num) (by decide)) (by norm_num)]
  · refine ⟨by norm_num [f], ?_⟩
    change c 25 = c 4
    rw [c_eq_1 (m := 5) (by norm_num) (by norm_num), c_eq_1 (m := 2) (by norm_num) (by norm_num)]
  · refine ⟨by norm_num [f], ?_⟩
    change c 26 = c 5
    rw [c_eq_2 (a := 5) (b := 1) (by norm_num) (not_sq_le (k := 5) (by norm_num) (by decide)) (by norm_num),
        c_eq_2 (a := 2) (b := 1) (by norm_num) (not_sq_le (k := 2) (by norm_num) (by decide)) (by norm_num)]
  · refine ⟨by norm_num [f], ?_⟩
    change c 27 = c 6
    rw [c_eq_3 (a := 5) (b := 1) (d := 1) (by norm_num)
          (not_sq_le (k := 5) (by norm_num) (by decide))
          (not_sum2_le (k := 5) (by norm_num) (by decide)) (by norm_num),
        c_eq_3 (a := 2) (b := 1) (d := 1) (by norm_num)
          (not_sq_le (k := 2) (by norm_num) (by decide))
          (not_sum2_le (k := 2) (by norm_num) (by decide)) (by norm_num)]
  · refine ⟨by norm_num [f], ?_⟩
    change c 28 = c 7
    rw [c_eq_4 (a := 4) (b := 2) (d := 2) (e := 2) (by norm_num)
          (not_sq_le (k := 5) (by norm_num) (by decide))
          (not_sum2_le (k := 5) (by norm_num) (by decide))
          not_sum_3_sq_28 (by norm_num),
        c_eq_4 (a := 2) (b := 1) (d := 1) (e := 1) (by norm_num)
          (not_sq_le (k := 2) (by norm_num) (by decide))
          (not_sum2_le (k := 2) (by norm_num) (by decide))
          (not_sum_3_sq_mod8_7 (by norm_num)) (by norm_num)]

theorem main : H1 → H2 → OMA.R_oeis_a159629_R1.H1 := by
  intro h1 h2 t
  rcases Nat.lt_or_ge 0 t with h | h
  · exact h2 t h
  · exact h1 t h

end OMA.R_oeis_a159629_R1_H1_R1
