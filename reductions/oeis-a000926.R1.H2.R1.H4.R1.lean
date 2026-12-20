import OMAReductions.R_oeis_a000926_R1_H2_R1

/-!
# A necessary factorization for large idoneal numbers

Euler's criterion in OEIS A000926 was formalized by @divmxnd0x. The
reductions by @DevinWatson and @AaronChapman cover four progressions and
separate the tail above 10000. Here we use all representations whose smallest entry is 1:
writing n+1 = d*e with 3 ≤ d < e gives the triple (1,d-1,e-1).
For n+1 > 16, elementary factorization then leaves just a prime, twice
a prime, or the square of a prime. Each remaining branch retains the
congruence restrictions already proved in the parent.

Reduction and factorization argument: @accorneroluca, with Codex.
-/

namespace OMA.R_oeis_a000926_R1_H2_R1_H4_R1

open OMA.S_oeis_a000926

private theorem split_composite {m : ℕ} (hm : 2 ≤ m) (hc : ¬ m.Prime) :
    ∃ p k : ℕ, p.Prime ∧ p ≤ k ∧ m = p*k := by
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hc
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk2 : 2 ≤ k := by
    by_contra! h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [Nat.mul_zero] at hk; omega
    · simp only [Nat.mul_one] at hk; omega
  exact ⟨m.minFac, k, hp, Nat.minFac_le_of_dvd hk2 ⟨m.minFac, hk.trans (Nat.mul_comm ..)⟩, hk⟩

/-- A factorization with distinct factors greater than 2 gives an Euler witness. -/
theorem not_idoneal_of_factors {n d e : ℕ} (hd : 3 ≤ d) (he : d < e)
    (h : n+1 = d*e) : ¬ IsIdoneal n := by
  obtain ⟨b, hb⟩ : ∃ b, d = b+1 := ⟨d-1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, e = c+1 := ⟨e-1, by omega⟩
  subst d e
  exact OMA.R_oeis_a000926_R1.not_idoneal_of_rep
    (a := 1) (b := b) (c := c) (by decide) (by omega) (by omega) (by nlinarith)

/-- Already for n+1 > 16 the three factorization shapes are necessary. -/
theorem idoneal_succ_shape {n : ℕ} (hn : 16 < n+1) (hi : IsIdoneal n) :
    (n+1).Prime ∨ (∃ p : ℕ, p.Prime ∧ n+1 = 2*p) ∨ (∃ p : ℕ, p.Prime ∧ n+1 = p^2) := by
  by_cases prime : (n+1).Prime
  · exact Or.inl prime
  obtain ⟨p, k, hp, hpk, h⟩ := split_composite (by omega : 2 ≤ n+1) prime
  have hp2 := hp.two_le
  by_cases two : p = 2
  · subst p
    by_cases hk : k.Prime
    · exact Or.inr (Or.inl ⟨k, hk, h⟩)
    obtain ⟨q, u, hq, hqu, hu⟩ := split_composite hpk hk
    have hq2 := hq.two_le
    by_cases two' : q = 2
    · subst q
      exact False.elim (not_idoneal_of_factors (d := 4) (e := u)
        (by decide) (by omega) (by omega) hi)
    · exact False.elim (not_idoneal_of_factors (d := q) (e := 2*u)
        (by omega) (by omega) (by rw [h, hu]; ring) hi)
  · by_cases eq : p = k
    · exact Or.inr (Or.inr ⟨p, hp, by simpa [← eq, pow_two] using h⟩)
    · exact False.elim (not_idoneal_of_factors (by omega : 3 ≤ p) (by omega : p < k) h hi)

/-- In the first remaining family, n+1 itself is prime. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n → (n+1).Prime →
    n % 3 ≠ 2 → n % 4 ≠ 3 → n % 5 ≠ 4 → n % 5 ≠ 1 → ¬ IsIdoneal n

/-- In the second remaining family, n+1 is twice a prime. -/
def H2 : Prop := ∀ n p : ℕ, 10000 < n → p.Prime → n+1 = 2*p →
    n % 3 ≠ 2 → n % 4 ≠ 3 → n % 5 ≠ 4 → n % 5 ≠ 1 → ¬ IsIdoneal n

/-- In the third remaining family, n+1 is a prime square. -/
def H3 : Prop := ∀ n p : ℕ, 10000 < n → p.Prime → n+1 = p^2 →
    n % 3 ≠ 2 → n % 4 ≠ 3 → n % 5 ≠ 4 → n % 5 ≠ 1 → ¬ IsIdoneal n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000926_R1_H2_R1.H4 := by
  intro h₁ h₂ h₃ n hn _ hm3 hm4 hm54 hm51 hi
  have m3 : n % 3 ≠ 2 := fun h => hm3 ⟨h, by omega⟩
  have m4 : n % 4 ≠ 3 := fun h => hm4 ⟨h, by omega⟩
  have m54 : n % 5 ≠ 4 := fun h => hm54 ⟨h, by omega⟩
  have m51 : n % 5 ≠ 1 := fun h => hm51 ⟨h, by omega⟩
  rcases idoneal_succ_shape (by omega) hi with hp | ⟨p, hp, he⟩ | ⟨p, hp, he⟩
  · exact h₁ n hn hp m3 m4 m54 m51 hi
  · exact h₂ n p hn hp he m3 m4 m54 m51 hi
  · exact h₃ n p hn hp he m3 m4 m54 m51 hi

end OMA.R_oeis_a000926_R1_H2_R1_H4_R1
