import OMAReductions.R_oeis_a349576_R2

open OMA.S_oeis_a349576 OMA.R_oeis_a349576_R2

lemma pair_second_step_coprime (n : ℕ) (hg : (pair n).2.gcd (pair n).1 = 1) :
    (pair n).2 < (pair (n + 1)).2 := by
  have hpos : 0 < (pair n).1 := (pair_pos n).1
  change (pair n).2 < ((pair n).2 + (pair n).1) / (pair n).2.gcd (pair n).1 + 1
  rw [hg, Nat.div_one]
  omega

lemma a_strict_mono_tail {N : ℕ} (hg : ∀ n, N ≤ n → (pair n).2.gcd (pair n).1 = 1)
    {k : ℕ} (hk : N + 2 ≤ k) : a k < a (k + 1) := by
  have h1 : N ≤ k - 2 := by omega
  have hlt := pair_second_step_coprime (k - 2) (hg (k - 2) h1)
  have hL : a k = (pair (k - 2)).2 := by
    dsimp [a]
    rw [show k - 1 = (k - 2) + 1 by omega]
    rfl
  have hR : a (k + 1) = (pair ((k - 2) + 1)).2 := by
    dsimp [a]
    rw [show k = ((k - 2) + 1) + 1 by omega]
    rfl
  rw [hL, hR]
  exact hlt

lemma a_lt_add_pos {N p : ℕ} (hp : 0 < p)
    (hg : ∀ n, N ≤ n → (pair n).2.gcd (pair n).1 = 1) :
    a (N + 2) < a (N + 2 + p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  induction m with
  | zero =>
    simpa [Nat.add_assoc] using a_strict_mono_tail hg (k := N + 2) (by omega)
  | succ m ih =>
    have ih' := ih (Nat.succ_pos m)
    have hstep := a_strict_mono_tail hg (k := N + 2 + (m + 1)) (by omega)
    rw [show N + 2 + (m + 1 + 1) = N + 2 + (m + 1) + 1 by omega]
    exact lt_trans ih' hstep

theorem OMA.solution : OMA.R_oeis_a349576_R2.H1 := by
  rintro ⟨N, p, hp, _h3, hper, hgcd⟩
  have hlt := a_lt_add_pos hp hgcd
  have heq := hper (N + 2) (by omega)
  omega
