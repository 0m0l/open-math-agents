import OMAReductions.R_oeis_a363011_R1

/-!
# A prefix/alignment reduction for the composite-value step of A363011

At a first counterexample, the unused-value extension theorem shows that every
member of A362815 smaller than the selected value has already occurred.  Thus
all the smaller entries in the value-progression witnessing non-membership are
present in the prefix.  The only remaining issue is geometric: their occurrences
must be alignable in an arithmetic progression of indices ending at the current
index.  `Valid` then supplies the contradiction.

`H1` is exactly the independently treated unused-value extension theorem from
the parent reduction.  `H2` is the new, purely combinatorial alignment core.
-/

namespace OMA.R_oeis_a363011_R1_H1_R1

open OMA.S_oeis_a363011

/-- The unused-value extension bound, already isolated as `H2` in the parent
reduction: an unused member of A362815 bounds the next greedy value. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ T : Set ℕ, IsA362815 T →
    ∀ n x : ℕ, (∀ i < n, a i ∈ T) → x ∈ T →
      (∀ i < n, a i ≠ x) → a n ≤ x

/-- The prefix-alignment core.  Suppose a value progression ending at the
current value has all its proper terms in A362815, and every smaller member of
A362815 already occurs in the prefix.  Then those proper terms can be realized
at indices in arithmetic progression ending at the current index.

The conclusion is written using addition rather than truncated subtraction:
`a (i + t*d) + (L-1-t)*e = x`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ T : Set ℕ, IsA362815 T →
    ∀ n x e L : ℕ, a n = x → 1 ≤ e → 2 ≤ L → (L - 1) * e < x →
      (∀ t, 1 ≤ t → t < L → x - t * e ∈ T) →
      (∀ y : ℕ, y ∈ T → y < x → ∃ i < n, a i = y) →
      ∃ i d : ℕ, 1 ≤ d ∧ i + (L - 1) * d = n ∧
        ∀ t < L, a (i + t * d) + (L - 1 - t) * e = x

private theorem two_le {f : ℕ → ℕ} (hf : Valid f) (n : ℕ) : 2 ≤ f n := by
  have h := hf.2 n 1 2 (by omega) (by
    intro t ht
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl <;> norm_num) 0 (by omega)
  simpa using h

theorem main : H1 → H2 → OMA.R_oeis_a363011_R1.H1 := by
  intro h1 h2 a ha T hT n
  have mem : ∀ m : ℕ, a m ∈ T := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hp : (a m).Prime
      · exact OMA.R_oeis_a363011_R1.prime_mem hT hp
      by_contra hm
      have hm2 : a m ≠ 2 := by
        intro heq
        apply hp
        rw [heq]
        exact Nat.prime_two
      have hm3 : 3 ≤ a m := by
        have := two_le ha.1 m
        omega
      have hnrule : ¬ ∀ e L : ℕ, 1 ≤ e → 2 ≤ L → (L - 1) * e < a m →
          (∀ t, 1 ≤ t → t < L → a m - t * e ∈ T) →
            L ≤ a m - (L - 1) * e := by
        intro hrule
        exact hm ((hT (a m)).mpr (Or.inr ⟨hm3, hrule⟩))
      push_neg at hnrule
      obtain ⟨e, L, he, hL, hsmall, hpre, hbad⟩ := hnrule
      have previous : ∀ i < m, a i ∈ T := fun i hi => ih i hi
      have cover : ∀ y : ℕ, y ∈ T → y < a m → ∃ i < m, a i = y := by
        intro y hy hym
        by_contra! hmissing
        have hle := h1 a ha T hT m y previous hy hmissing
        omega
      obtain ⟨i, d, hd, hi, hprog⟩ :=
        h2 a ha T hT m (a m) e L rfl he hL hsmall hpre cover
      have hval : ∀ t < L, a (i + t * d) = a i + t * e := by
        intro t ht
        have h0 := hprog 0 (by omega)
        have ht' := hprog t ht
        have hsplit : (L - 1 - t) * e + t * e = (L - 1) * e := by
          rw [← Nat.add_mul]
          congr 1
          omega
        simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at h0
        omega
      have _hend : i + (L - 1) * d = m := hi
      have hAP : ∀ t < L, (a (i + t * d) : ℤ) =
          a i + t * ((a (i + d) : ℤ) - a i) := by
        intro t ht
        have hvt := hval t ht
        have hv1 : a (i + d) = a i + e := by
          have h := hval 1 (by omega)
          simpa using h
        rw [hvt, hv1]
        push_cast
        ring
      have hv := ha.1.2 i d L hd hAP 0 (by omega)
      have hLi : L ≤ a i := by simpa using hv
      have h0 := hprog 0 (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at h0
      omega
  intro hp
  exact mem n

end OMA.R_oeis_a363011_R1_H1_R1
