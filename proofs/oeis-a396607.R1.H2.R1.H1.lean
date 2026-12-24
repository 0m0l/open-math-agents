import OMAReductions.R_oeis_a396607_R1_H2_R1

-- Credit: @KoaOkano
-- Source: https://oeis.org/A396607
-- @survexman proved the eligibility criterion privately in the parent reduction.
-- Here we only use an upper bound on the length. This also covers words
-- with zero bits in their interior, without determining any testBit.

open OMA.S_oeis_a396607

namespace SpiralWindow

private theorem eligibleOfShort {a : ℕ → ℕ} {n k v : ℕ} (hn : 2 ≤ n)
    (prev : Eligible a (n-1) (a (n-1)))
    (pos : 0 < v) (short : bitLength v ≤ k + 1) (fresh : ∀ j < n, a j ≠ v)
    (clear : ∀ i : ℕ, ((∃ j < n, OneAt (bitOffset a j) (a j) i) ∨
        (bitOffset a n ≤ i ∧ i ≤ bitOffset a n + (k + 1))) →
      ∀ l : ℕ, l ≤ k + 1 →
        ¬ DiagonallyAdjacent (position i) (position (bitOffset a n + l))) :
    Eligible a n v := by
  let old (i : ℕ) := ∃ j < n, OneAt (bitOffset a j) (a j) i
  let window (i : ℕ) := bitOffset a n ≤ i ∧ i ≤ bitOffset a n + (k + 1)
  have cover (i : ℕ) (hi : old i ∨ OneAt (bitOffset a n) v i ∨
      i = bitOffset a n + bitLength v) : old i ∨ window i := by
    rcases hi with h | ⟨l, hl, rfl, _⟩ | rfl
    · exact Or.inl h
    · exact Or.inr (by unfold window; omega)
    · exact Or.inr (by unfold window; omega)
  have earlier (i : ℕ) (hi : old i) :
      (∃ j < n-1, OneAt (bitOffset a j) (a j) i) ∨
      OneAt (bitOffset a (n-1)) (a (n-1)) i ∨
      i = bitOffset a (n-1) + bitLength (a (n-1)) := by
    obtain ⟨j, hj, hij⟩ := hi
    rcases lt_or_eq_of_le (show j ≤ n-1 by omega) with h | rfl'
    · exact Or.inl ⟨j, h, hij⟩
    · rw [rfl'] at hij
      exact Or.inr (Or.inl hij)
  have separate {i j : ℕ} (hi : old i ∨ window i) (hj : window j) :
      ¬ DiagonallyAdjacent (position i) (position j) := by
    unfold window at hj
    have h := clear i hi (j - bitOffset a n) (by omega)
    rwa [Nat.add_sub_of_le hj.1] at h
  refine ⟨pos, fresh, ?_⟩
  intro i hi j hj
  have left := cover i hi
  have right := cover j hj
  rcases left with oi | wi
  · rcases right with oj | wj
    · exact prev.2.2 i (earlier i oi) j (earlier j oj)
    · exact separate (Or.inl oi) wj
  · intro adj
    apply separate right wi
    have flip (x y : ℤ) : (x - y).natAbs = (y - x).natAbs := by
      rw [← Int.natAbs_neg (x - y), neg_sub]
    simpa only [DiagonallyAdjacent, flip (position i).1 (position j).1,
      flip (position i).2 (position j).2] using adj

end SpiralWindow

theorem OMA.solution : OMA.R_oeis_a396607_R1_H2_R1.H1 := by
  intro a _ choose n k hn fresh clear
  have hp : 0 < 2 ^ (k + 1) - 1 := by
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ k := by positivity
    omega
  apply SpiralWindow.eligibleOfShort hn (choose (n - 1) (by omega)).1 hp _ fresh clear
  unfold bitLength
  apply Nat.succ_le_of_lt
  rw [Nat.log2_lt hp.ne']
  omega

