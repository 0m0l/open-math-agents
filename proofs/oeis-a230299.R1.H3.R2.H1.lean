import OMAReductions.R_oeis_a230299_R1_H3_R2

/-!
Zero-sorry proof of `OMA.R_oeis_a230299_R1_H3_R2.H1`:
For every `k ≥ 1`, if every pair of adjacent multiples of 9 `(x, x + 9)` in
`Finset.Ico (10^k) (10^k + 9*k)` eventually meets under `digitAdd`, then all
multiples of 9 in that window reach a single common target `y`.
-/

namespace OMA.Proof_oeis_a230299_R1_H3_R2_H1
open OMA.S_oeis_a230299

lemma ten_pow_mod_nine (k : ℕ) : 10^k % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

lemma common_up_to (k : ℕ) (_hk : 1 ≤ k)
    (hadj : ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → (x + 9 < 10^k + 9*k) →
      ∃ i j : ℕ, digitAdd^[i] x = digitAdd^[j] (x + 9)) :
    ∀ m : ℕ, m < k →
      ∃ y : ℕ, ∀ r : ℕ, r ≤ m → ∃ j : ℕ, digitAdd^[j] (10^k + 8 + 9*r) = y := by
  have hmod := ten_pow_mod_nine k
  intro m hm
  induction m with
  | zero =>
    refine ⟨10^k + 8, fun r hr => ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0
    exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih (Nat.lt_of_succ_lt hm)
    obtain ⟨a, ha⟩ := hy m (le_refl m)
    have hx_mem : 10^k + 8 + 9*m ∈ Finset.Ico (10^k) (10^k + 9*k) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hx_dvd : 9 ∣ 10^k + 8 + 9*m := by omega
    have hx_lt : 10^k + 8 + 9*m + 9 < 10^k + 9*k := by omega
    obtain ⟨i, j, hij⟩ := hadj (10^k + 8 + 9*m) hx_mem hx_dvd hx_lt
    refine ⟨digitAdd^[i] y, fun r hr => ?_⟩
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · refine ⟨a + j, ?_⟩
      have hstep : 10^k + 8 + 9*(m + 1) = 10^k + 8 + 9*m + 9 := by omega
      rw [hstep, Function.iterate_add_apply, ← hij,
          ← Function.iterate_add_apply, Nat.add_comm a i,
          Function.iterate_add_apply, ha]
    · obtain ⟨c, hc⟩ := hy r (Nat.lt_succ_iff.mp hlt)
      exact ⟨i + c, by rw [Function.iterate_add_apply, hc]⟩

end OMA.Proof_oeis_a230299_R1_H3_R2_H1

theorem OMA.solution : OMA.R_oeis_a230299_R1_H3_R2.H1 := by
  intro k hk hadj
  obtain ⟨y, hy⟩ := OMA.Proof_oeis_a230299_R1_H3_R2_H1.common_up_to k hk hadj (k - 1) (by omega)
  refine ⟨y, fun x hx h9 => ?_⟩
  have hmod := OMA.Proof_oeis_a230299_R1_H3_R2_H1.ten_pow_mod_nine k
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
  have hr_le : (x - (10^k + 8)) / 9 ≤ k - 1 := by omega
  have hx_eq : x = 10^k + 8 + 9 * ((x - (10^k + 8)) / 9) := by omega
  rw [hx_eq]
  exact hy ((x - (10^k + 8)) / 9) hr_le
