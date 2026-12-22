import OMAStatements.S_oeis_a337136

-- Reduction oeis-a337136.R2 of A337136: a(1) = 1, a(2) = 2; for n > 1, a(n) = smallest positive number which has not yet appeared which has a common factor with a(n-2) +
-- Credit: @pat198707
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A337136 reduced to prime divisibility of the pair sums

Write `s(n) = a(n-2) + a(n-1)`. If a prime `p` divides `s(n)` for infinitely many `n`, then every
positive multiple `m` of `p` occurs: while `m` is missing, every such step has `m` as a
candidate, so it picks a new value below `m`, which can happen only finitely often.
Hence it suffices that every prime divides infinitely many pair sums: `H1` for `p = 2`,
`H2` for the odd primes. (Conversely these are necessary, since a power of `p` can only be
picked at a step with `p ∣ s(n)`, so the reduction loses nothing.)
-/

namespace OMA.R_oeis_a337136_R2
open OMA.S_oeis_a337136

/-- Infinitely many pair sums `a(n-2) + a(n-1)` are even. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ N : ℕ, ∃ n, N ≤ n ∧ 3 ≤ n ∧
  2 ∣ a (n - 2) + a (n - 1)

/-- Every odd prime divides infinitely many pair sums `a(n-2) + a(n-1)`. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ p : ℕ, p.Prime → 2 < p → ∀ N : ℕ, ∃ n, N ≤ n ∧
  3 ≤ n ∧ p ∣ a (n - 2) + a (n - 1)

lemma multiple_occurs {a : ℕ → ℕ} (ha : IsA337136 a) {p : ℕ} (hp : p.Prime)
    (hinf : ∀ N : ℕ, ∃ n, N ≤ n ∧ 3 ≤ n ∧ p ∣ a (n - 2) + a (n - 1))
    {m : ℕ} (hm : 1 ≤ m) (hd : p ∣ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hne
  push_neg at hne
  set T : Set ℕ := {n | 3 ≤ n ∧ p ∣ a (n - 2) + a (n - 1)} with hT
  have hlt : ∀ n ∈ T, a n < m := by
    intro n hn
    obtain ⟨h3, hpd⟩ := hn
    have step := ha.2.2 n h3
    have mem : m ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 n, a i ≠ m) ∧
        Nat.gcd m (a (n - 2) + a (n - 1)) ≠ 1} := by
      refine ⟨hm, fun i hi => hne i (Finset.mem_Ico.mp hi).1, ?_⟩
      intro eq
      have h := Nat.dvd_gcd hd hpd
      rw [eq] at h
      exact hp.ne_one (Nat.eq_one_of_dvd_one h)
    have hle := step.2 mem
    have hne' := hne n (by omega)
    omega
  have hinj : Set.InjOn a T := by
    intro i hi j hj hij
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with h | h
    · exact (ha.2.2 j hj.1).1.2.1 i (Finset.mem_Ico.mpr ⟨by have := hi.1; omega, h⟩) hij
    · exact (ha.2.2 i hi.1).1.2.1 j (Finset.mem_Ico.mpr ⟨by have := hj.1; omega, h⟩) hij.symm
  have himg : (a '' T).Finite :=
    (Set.finite_Iio m).subset (by
      rintro _ ⟨n, hn, rfl⟩
      exact hlt n hn)
  have hfin : T.Finite := Set.Finite.of_finite_image himg hinj
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, h3, hpd⟩ := hinf (B + 1)
  have := hB ⟨h3, hpd⟩
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337136.main := by
  intro h₁ h₂ a ha m hm
  by_cases e : m = 1
  · exact ⟨1, le_refl 1, e ▸ ha.1⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd e
  by_cases e₂ : p = 2
  · subst e₂
    exact multiple_occurs ha hp (h₁ a ha) hm hd
  · exact multiple_occurs ha hp (h₂ a ha p hp (lt_of_le_of_ne hp.two_le (Ne.symm e₂))) hm hd

end OMA.R_oeis_a337136_R2
