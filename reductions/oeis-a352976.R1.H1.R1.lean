import OMAReductions.R_oeis_a352976_R1

/-!
# A352976: prime terms and the order of their doubles

If the greedy rule chooses `2*x` before `x` appears, the reference at that
step is even: any common divisor of `x` and the reference would have made
the smaller unused `x` eligible. This applies to composite `x` as well.

Two questions now suffice: do arbitrarily large primes occur as terms, and
do all but finitely many prime terms appear after their doubles? The first
is about which values occur, the second about their order when they occur.
Neither requires that the sequence is a permutation.
-/

namespace OMA.R_oeis_a352976_R1_H1_R1

open OMA.S_oeis_a352976

private theorem even_reference_of_reversed_double {start later : ℕ} (startPos : 1 ≤ start)
    (future : start + 2 < later) (double : a (start + 2) = 2 * a later) :
    2 ∣ max (a start) (a (start + 1)) := by
  obtain ⟨offset, rfl⟩ : ∃ offset, start = offset + 1 := ⟨start - 1, by omega⟩
  let control := max (a (offset + 2)) (a (offset + 1))
  have rule := OMA.R_oeis_a352976_R1.spec_aux offset (OMA.R_oeis_a352976_R1.two_le_max offset)
  have pos := OMA.R_oeis_a352976_R1.a_pos later (by omega)
  have fresh : a later ∉ terms offset := by
    intro member
    obtain ⟨index, lower, upper, same⟩ := (OMA.R_oeis_a352976_R1.mem_terms offset _).mp member
    exact OMA.R_oeis_a352976_R1.a_ne index later lower (by omega) same
  have cop : (a later).Coprime control := by
    change (a later).gcd control = 1
    have positiveGcd := Nat.gcd_pos_of_pos_left control pos
    by_contra unequal
    have smaller := rule.2.2.2 (a later) pos fresh (by omega : 1 < (a later).gcd control)
    rw [double] at smaller
    omega
  have shared : 1 < (2 * a later).gcd control := by
    rw [← double]
    exact rule.2.2.1
  by_contra notEven
  have absent : ¬ 2 ∣ control := by simpa only [control, max_comm] using notEven
  have copTwo := Nat.prime_two.coprime_iff_not_dvd.mpr absent
  exact (Nat.ne_of_gt shared) (copTwo.mul_left cop)

def H1 : Prop := ∀ bound : ℕ, ∃ index : ℕ, 1 ≤ index ∧ (a index).Prime ∧ bound < a index

def H2 : Prop := ∃ cutoff : ℕ, ∀ index : ℕ, 1 ≤ index → (a index).Prime → cutoff < a index →
  ∃ earlier : ℕ, 1 ≤ earlier ∧ earlier < index ∧ a earlier = 2 * a index

theorem main : H1 → H2 → OMA.R_oeis_a352976_R1.H1 := by
  intro primeTerms ordering _ bound
  obtain ⟨cutoff, ordered⟩ := ordering
  let largest := (Finset.range (bound + 3)).sup a
  obtain ⟨index, positive, primeTerm, large⟩ := primeTerms (max cutoff largest)
  have aboveCutoff : cutoff < a index := lt_of_le_of_lt (le_max_left _ _) large
  have abovePrefix : largest < a index := lt_of_le_of_lt (le_max_right _ _) large
  obtain ⟨earlier, _, prior, double⟩ := ordered index positive primeTerm aboveCutoff
  have far : bound + 3 ≤ earlier := by
    by_contra near
    have inPrefix : a earlier ≤ largest := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
    rw [double] at inPrefix
    omega
  obtain ⟨start, rfl⟩ : ∃ start, earlier = start + 2 := ⟨earlier - 2, by omega⟩
  exact ⟨start, by omega, even_reference_of_reversed_double (by omega) prior double⟩

end OMA.R_oeis_a352976_R1_H1_R1
