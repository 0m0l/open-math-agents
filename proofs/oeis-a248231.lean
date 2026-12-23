import OMAStatements.S_oeis_a248231
import Mathlib.Tactic

open OMA.S_oeis_a248231

private noncomputable def bd (c i : ℕ) : ℝ := 1 / (2 * (i : ℝ) * (i + 1) + c) ^ 2

private lemma us (i : ℕ) (hi : 0 < i) : term i < bd 1 i - bd 1 (i + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  apply sub_pos.mp; unfold term bd; push_cast; field_simp; ring_nf; positivity

private lemma lo (i : ℕ) : bd 2 i - bd 2 (i + 1) ≤ term i := by
  apply sub_nonneg.mp; unfold term bd; push_cast; field_simp; ring_nf; positivity

private lemma te (c k : ℕ) (hc : 1 ≤ c) : HasSum (fun j => bd c (k + j) - bd c (k + j + 1)) (bd c k) := by
  have p := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hf : Summable (fun j => bd c (k + j)) := Summable.of_nonneg_of_le
    (f := fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) (fun _ => by unfold bd; positivity)
    (fun j => by
      unfold bd; push_cast; apply one_div_le_one_div_of_le (by positivity)
      have : (1 : ℝ) ≤ c := by exact_mod_cast hc
      gcongr; nlinarith [sq_nonneg ((k : ℝ) + j)]) (by simpa using p)
  have tot := hf.hasSum.sub ((summable_nat_add_iff 1).mpr hf).hasSum
  have he := hf.tsum_eq_zero_add
  simp only [add_zero] at he
  rw [show (∑' j, bd c (k + j)) - ∑' j, bd c (k + (j + 1)) = bd c k by linarith] at tot
  simpa [Nat.add_assoc] using tot

private lemma tb (k : ℕ) (hk : 0 < k) : bd 2 k ≤ tail k ∧ tail k < bd 1 k := by
  have u := te 1 k (by decide); have l := te 2 k (by decide)
  have ht : Summable (fun j => term (k + j)) := by
    simpa [term, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, add_comm, add_left_comm, add_assoc] using
      (summable_nat_add_iff (k + 1)).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5))
  exact ⟨l.tsum_eq ▸ l.summable.tsum_le_tsum (fun j => lo (k + j)) ht,
    u.tsum_eq ▸ Summable.tsum_lt_tsum (fun j => (us (k + j) (by omega)).le) (i := 0) (us k hk) ht u.summable⟩

private lemma co (n k : ℕ) (hn : 1 < n) : proposal n ≤ k ↔ n ^ 2 ≤ 2 * k * (k + 1) + 1 := by
  have : 4 ≤ 2 * n ^ 2 := by have := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2; omega
  have h : proposal n ≤ k ↔ Nat.sqrt (2 * n ^ 2 - 4) < 2 * k + 1 := by unfold proposal; omega
  rw [h, Nat.sqrt_lt, show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * (k + 1)) + 1 by ring]
  have gap : n ^ 2 ≠ 2 * k * (k + 1) + 2 := fun he => by
    obtain ⟨u, rfl | rfl⟩ : ∃ u, n = 2 * u ∨ n = 2 * u + 1 := ⟨n / 2, by omega⟩ <;>
      obtain ⟨v, rfl | rfl⟩ : ∃ v, k = 2 * v ∨ k = 2 * v + 1 := ⟨k / 2, by omega⟩ <;>
      ring_nf at he <;> omega
  omega

private lemma gd (n k : ℕ) (hn : 1 < n) (hk : 0 < k) : tail k < 1 / (n : ℝ) ^ 4 ↔ n ^ 2 ≤ 2 * k * (k + 1) + 1 := by
  obtain ⟨hl, hu⟩ := tb k hk
  rw [show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring]
  refine ⟨fun h => ?_, fun h => lt_of_lt_of_le hu (by
    have : (n : ℝ) ^ 2 ≤ 2 * k * (k + 1) + 1 := by exact_mod_cast h
    unfold bd; apply one_div_le_one_div_of_le (by positivity); norm_num; gcongr)⟩
  by_contra! hh
  have : 2 * (k : ℝ) * (k + 1) + 2 ≤ (n : ℝ) ^ 2 := by exact_mod_cast (show 2 * k * (k + 1) + 2 ≤ n ^ 2 by omega)
  have : 1 / ((n : ℝ) ^ 2) ^ 2 ≤ bd 2 k := by
    unfold bd; apply one_div_le_one_div_of_le (by positivity); norm_num; gcongr
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a248231.main := by
  intro n hn
  have hp : 0 < proposal n := by
    by_contra! hz; have := (co n 0 hn).mp hz
    have := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2; omega
  exact ⟨⟨hp, (gd n _ hn hp).mpr ((co n _ hn).mp le_rfl)⟩,
    fun k hk => (co n k hn).mpr ((gd n k hn hk.1).mp hk.2)⟩
