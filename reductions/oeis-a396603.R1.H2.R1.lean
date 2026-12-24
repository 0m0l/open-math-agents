import OMAReductions.R_oeis_a396603_R1

-- Reduction oeis-a396603.R1.H2.R1 of step oeis-a396603.R1.H2
-- Credit: @survexman
-- Call stage n "k-clear" when the k+1 cells start_n, ..., start_n + k (the all-ones word of
-- length k followed by its provisional cell) can be added to the 1-cells of the terms before n
-- with no two cells of the union a knight's move apart. At a k-clear stage the word 2^k - 1 is
-- eligible whenever it is still unused, so a(n) <= 2^k - 1 there (H1, proved below as h1_proof).
-- The terms are distinct and positive, so only finitely many stages can have a(n) <= 2^k - 1;
-- hence infinitely many k-clear stages (H2, a purely geometric statement about the configuration
-- of 1-cells) force 2^k - 1 to occur. This is the even-length twin of oeis-a396603.R1.H1.R1.

namespace OMA.R_oeis_a396603_R1_H2_R1

open OMA.S_oeis_a396603

private theorem bitLength_ones (k : ℕ) (hk : 0 < k) :
    bitLength (2^k - 1) = k := by
  have hp (j : ℕ) : 0 < 2^j := by positivity
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hlo : 2^d ≤ 2^(d+1) - 1 := by rw [pow_succ]; have := hp d; omega
  have hhi : 2^(d+1) - 1 < 2^(d+1) := by have := hp (d+1); omega
  have hne : 2^(d+1) - 1 ≠ 0 := by have := hp d; omega
  have h1 : d ≤ (2^(d+1) - 1).log2 := by
    by_contra! hh
    exact (not_lt_of_ge hlo) ((Nat.log2_lt hne).mp hh)
  have h2 : (2^(d+1) - 1).log2 < d+1 := (Nat.log2_lt hne).mpr hhi
  change (2^(d+1)-1).log2 + 1 = d+1
  omega

private theorem oneAt_ones {s k i : ℕ} (hk : 0 < k) (hi : OneAt s (2^k - 1) i) :
    s ≤ i ∧ i < s + k := by
  obtain ⟨m, hm, rfl, _⟩ := hi
  rw [bitLength_ones k hk] at hm
  omega

/-- At a k-clear stage an unused all-ones word bounds the greedy term. -/
def H1 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, 0 < k → ∀ n : ℕ, 0 < n → (∀ j < n, a j ≠ 2^k - 1) →
    (∀ i, ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + k)) →
      ∀ i', ((∃ j < n, OneAt (bitOffset a j) (a j) i') ∨
        (bitOffset a n ≤ i' ∧ i' ≤ bitOffset a n + k)) →
      ¬ KnightMove (position i) (position i')) →
    a n ≤ 2^k - 1

/-- For every even positive k there are k-clear stages arbitrarily late. -/
def H2 : Prop := ∀ a : ℕ → ℕ, a 0 = 0 →
    (∀ n, 0 < n → IsLeast {v | Eligible a n v} (a n)) →
    ∀ k : ℕ, 0 < k → Even k → ∀ N : ℕ, ∃ n, N < n ∧
    (∀ i, ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + k)) →
      ∀ i', ((∃ j < n, OneAt (bitOffset a j) (a j) i') ∨
        (bitOffset a n ≤ i' ∧ i' ≤ bitOffset a n + k)) →
      ¬ KnightMove (position i) (position i'))

theorem h1_proof : H1 := by
  intro a _ ha k hk n hn hunused hclear
  apply (ha n hn).2
  have hpos : 0 < 2^k - 1 := by
    have : 1 < 2^k := Nat.one_lt_pow hk.ne' (by decide)
    omega
  refine ⟨hpos, hunused, ?_⟩
  have lift (i : ℕ) :
      ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨ OneAt (bitOffset a n) (2^k - 1) i ∨
        i = bitOffset a n + bitLength (2^k - 1)) →
      ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + k)) := by
    rintro (hp | hc | he)
    · exact Or.inl hp
    · have := oneAt_ones hk hc
      exact Or.inr ⟨this.1, this.2.le⟩
    · rw [bitLength_ones k hk] at he
      exact Or.inr ⟨by omega, by omega⟩
  intro i hi j hj
  exact hclear i (lift i hi) j (lift j hj)

theorem main : H1 → H2 → OMA.R_oeis_a396603_R1.H2 := by
  intro h1 h2 a ha0 ha k hk0 hk
  by_contra hne
  push_neg at hne
  have hinj : Function.Injective a := by
    have key : ∀ i j, i < j → a i ≠ a j := fun i j hij =>
      (ha j (by omega)).1.2.1 i hij
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j h)
    · exact h
    · exact absurd hij.symm (key j i h)
  let S : Set ℕ := {n | 0 < n ∧
    (∀ i, ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + k)) →
      ∀ i', ((∃ j < n, OneAt (bitOffset a j) (a j) i') ∨
        (bitOffset a n ≤ i' ∧ i' ≤ bitOffset a n + k)) →
      ¬ KnightMove (position i) (position i'))}
  have hS : S.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, hNn, hc⟩ := h2 a ha0 ha k hk0 hk N
    exact ⟨n, ⟨by omega, hc⟩, hNn⟩
  have himg : a '' S ⊆ Set.Iic (2^k - 1) := by
    rintro _ ⟨n, ⟨hn, hc⟩, rfl⟩
    exact h1 a ha0 ha k hk0 n hn (fun j _ => hne j) hc
  exact (hS.image hinj.injOn) ((Set.finite_Iic _).subset himg)

end OMA.R_oeis_a396603_R1_H2_R1
