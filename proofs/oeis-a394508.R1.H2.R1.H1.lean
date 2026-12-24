import OMAReductions.R_oeis_a394508_R1_H2_R1

/-!
For n greater than one, every entry on the antidiagonal is an odd prime.
Consequently an even antidiagonal sums to an even integer greater than two.
-/

namespace A394508Even

open OMA.S_oeis_a394508 Finset

private lemma prime_value (k : ℕ) : (prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma iter_prime (k c : ℕ) (hc : 0 < c) : (T k c).Prime := by
  cases c with
  | zero => omega
  | succ c =>
    rw [T, Function.iterate_succ_apply']
    exact prime_value _

private lemma prime_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ prime k := by
  unfold prime
  exact (show 3 ≤ (k - 1) + 2 by omega).trans (Nat.add_two_le_nth_prime _)

private lemma entry_ge_three {n k : ℕ} (hn : 1 < n) (hk : k ∈ Icc 1 n) :
    3 ≤ T k (n + 1 - k) := by
  have hk' := mem_Icc.mp hk
  cases hstep : n + 1 - k with
  | zero => omega
  | succ c =>
    rw [T, Function.iterate_succ_apply']
    apply prime_ge_three
    by_cases hz : c = 0
    · subst c
      simp only [Function.iterate_zero, id_eq]
      omega
    · exact (iter_prime k c (Nat.pos_of_ne_zero hz)).two_le

theorem even_nonprime (n : ℕ) (hn : 1 < n) (he : Even n) : ¬ (a n).Prime := by
  have term_odd (k : ℕ) (hk : k ∈ Icc 1 n) : T k (n + 1 - k) ≡ 1 [MOD 2] := by
    have hbound := (mem_Icc.mp hk).2
    have hp := iter_prime k (n + 1 - k) (by omega)
    have hge := entry_ge_three hn hk
    have hne : T k (n + 1 - k) ≠ 2 := by omega
    simpa [Nat.ModEq] using Nat.odd_iff.mp (hp.odd_of_ne_two hne)
  have hsum : a n ≡ n [MOD 2] := by
    simpa [a] using (Nat.ModEq.sum (s := Icc 1 n) term_odd)
  have hd : 2 ∣ a n := (hsum.dvd_iff (dvd_refl _)).mpr (even_iff_two_dvd.mp he)
  have hbig : 3 ≤ a n := by
    have hmem : n ∈ Icc 1 n := mem_Icc.mpr ⟨by omega, le_rfl⟩
    unfold a
    exact (entry_ge_three hn hmem).trans
      (single_le_sum (fun k _ => Nat.zero_le (T k (n + 1 - k))) hmem)
  intro hp
  rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega

end A394508Even

theorem OMA.solution : OMA.R_oeis_a394508_R1_H2_R1.H1 := A394508Even.even_nonprime
