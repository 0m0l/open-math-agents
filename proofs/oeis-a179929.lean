import OMAStatements.S_oeis_a179929
import Mathlib

namespace P179929
open OMA.S_oeis_a179929 Finset Nat

lemma pp : ∀ k, 0 < k → ∀ a n d, k ≤ n → φ k ∣ d → a ^ (n + d) ≡ a ^ n [MOD k] := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk a n d hn hd
    rcases Nat.eq_or_lt_of_le (gcd_pos_of_pos_right a hk) with h | h
    · obtain ⟨t, rfl⟩ := hd
      simpa [← pow_mul, pow_add] using ((ModEq.pow_totient h.symm).pow t).mul_left (a ^ n)
    obtain ⟨a', ha⟩ := Nat.gcd_dvd_left a k
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_right a k
    generalize a.gcd k = g at h ha hq
    subst a k
    have hq : 0 < q := pos_of_ne_zero (by rintro rfl; simp at hk)
    have := mul_le_mul_right q h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    convert ((ih q (by omega) hq (g * a') m d (by omega)
      ((totient_dvd_of_dvd (dvd_mul_left q g)).trans hd)).mul_left' g).mul_left a' using 1 <;> ring

lemma pz {k : ℕ} (hk : 0 < k) (a : ℤ) {n} (hn : k ≤ n) : a ^ (n + φ k) ≡ a ^ n [ZMOD k] := by
  have h := Int.mod_modEq a k
  rw [← Int.toNat_of_nonneg (Int.emod_nonneg a (by omega))] at h
  have := Int.natCast_modEq_iff.2 (pp k hk (a % k).toNat n _ hn dvd_rfl)
  push_cast at this
  exact (h.pow _).symm.trans (this.trans (h.pow _))

lemma sj (n j : ℕ) : (stirling2 n j * j ! : ℤ) =
    ∑ i ∈ range (j + 1), (-1 : ℤ) ^ (j + i) * j.choose i * (i : ℤ) ^ n := by
  induction n generalizing j with
  | zero =>
    simp_rw [pow_zero, mul_one, pow_add, mul_assoc, ← mul_sum, Int.alternating_sum_range_choose]
    cases j <;> simp [stirling2]
  | succ n ih =>
    rcases j with _ | j
    · simp [stirling2]
    have e := sum_range_succ (fun i => (-1 : ℤ) ^ (j + i) * j.choose i * (i : ℤ) ^ n) (j + 1)
    simp only [choose_succ_self, cast_zero, mul_zero, zero_mul, add_zero, ← ih] at e
    calc _ = (j + 1 : ℤ) * (stirling2 n (j + 1) * (j + 1)! + stirling2 n j * j !) := by
            rw [stirling2, factorial_succ]; push_cast; ring
      _ = _ := by
        rw [ih, ← e, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_succ, show j + 1 + i = j + i + 1 by omega, pow_succ]
        rcases i with _ | m
        · simp
        have h1 := add_one_mul_choose_eq j m
        have h2 := choose_succ_succ' j m
        zify at h1 h2
        push_cast
        linear_combination ((-1 : ℤ) ^ (j + (m + 1)) * (m + 1 : ℤ) ^ n) * (-h1 - (j + 1) * h2)

end P179929

open P179929 Finset OMA.S_oeis_a179929 in
theorem OMA.solution : type_of% @OMA.S_oeis_a179929.main := fun k hk => by
  refine ⟨2 * k, fun n hn => ?_⟩
  have tr (m) (v : ℕ → ℤ) (hm : k ≤ m) : ∑ j ∈ range (m + 1), v j *
      (stirling2 m j * j.factorial : ℤ) ≡ ∑ j ∈ range k, v j *
      (stirling2 m j * j.factorial : ℤ) [ZMOD k] := by
    rw [← sum_range_add_sum_Ico _ (by omega : k ≤ m + 1), Int.modEq_iff_dvd, sub_add_cancel_left]
    exact dvd_neg.2 (dvd_sum fun j hj => ((Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial hk (mem_Ico.1 hj).1)).mul_left _).mul_left _)
  refine (tr _ _ (by omega)).trans (Int.ModEq.trans (Int.ModEq.sum fun j hj => ?_) (tr n _ (by omega)).symm)
  have := mem_range.1 hj
  rw [sj, sj, show n + k.totient + j = n + j + k.totient by omega,
    show n + k.totient - j = n - j + k.totient by omega]
  exact ((pz hk _ (by omega)).mul (pz hk _ (by omega))).mul_right _ |>.mul
    (Int.ModEq.sum fun i _ => (pz hk _ (by omega)).mul_left _)
