import OMAReductions.R_GoldbachConjecture_goldbach_R5

/-!
# Two frequency estimates for multiples of four

For the odd primes below n, let F be their unnormalized Fourier transform
on the additive group modulo n. Orthogonality turns the sum of F(r)² into
n times the number of ordered representations. There is no wraparound
ambiguity, since each sum of two primes lies strictly between 0 and 2n.

The frequencies 0 and n/2 each contribute the square of the prime count.
On frequencies of order at most log₂ n we keep those two terms and discard
all other real-part squares. The first estimate controls the loss from
the imaginary parts on this set. The second is a one-sided cancellation
estimate over the complementary frequencies. Both estimates remain open.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R5_H1_R2

open Finset

private lemma pair_sum {n p q : ℕ} [NeZero n] (hp : 0 < p) (hp' : p < n) (hq : q < n) :
    (∑ r : ZMod n, ZMod.stdAddChar ((p : ZMod n) * r) *
      ZMod.stdAddChar ((q : ZMod n) * r)) = if n = p + q then (n : ℂ) else 0 := by
  simp_rw [← AddChar.map_add_eq_mul, ← add_mul, ← Nat.cast_add]
  split_ifs with he
  · rw [← he, ZMod.natCast_self]
    simp [AddChar.map_zero_eq_one, ZMod.card]
  · have hz : ((p + q : ℕ) : ZMod n) ≠ 0 := by
      intro h
      exact he (Nat.eq_of_dvd_of_lt_two_mul (by omega)
        ((ZMod.natCast_eq_zero_iff _ _).mp h) (by omega)).symm
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hz)

private lemma count_pairs (n : ℕ) [NeZero n] (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ p < n) :
    let F := fun r : ZMod n => ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod n) * r)
    (∑ r : ZMod n, ((F r).re ^ 2 - (F r).im ^ 2)) =
      ∑ p ∈ P, ∑ q ∈ P, if n = p + q then (n : ℝ) else 0 := by
  intro F
  have h : ∑ r : ZMod n, F r ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, if n = p + q then (n : ℂ) else 0 := by
    simp only [F, pow_two, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q hq => pair_sum (hP p hp).1 (hP p hp).2 (hP q hq).2
  simpa only [Complex.re_sum, pow_two, Complex.mul_re, apply_ite Complex.re,
    Complex.natCast_re, Complex.zero_re] using congrArg Complex.re h

private lemma two_modes (n : ℕ) [NeZero n] (hn : 8 ≤ n) (hd : 4 ∣ n)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Odd p) :
    let F := fun r : ZMod n => ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod n) * r)
    2 * (P.card : ℝ) ^ 2 ≤
      ∑ r : ZMod n with addOrderOf r ≤ Nat.log 2 n, (F r).re ^ 2 := by
  intro F
  let a : ZMod n := ↑(n / 2)
  have ha : a ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by omega : 0 < n / 2) (by omega : n / 2 < n))
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have haa : a + a = 0 := by
    unfold a
    rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]
  have hc : ZMod.stdAddChar a = -1 := by
    have hs : ZMod.stdAddChar a ^ 2 = 1 := by
      rw [pow_two, ← AddChar.map_add_eq_mul, haa, AddChar.map_zero_eq_one]
    refine (sq_eq_one_iff.mp hs).resolve_left fun h => ha ?_
    exact ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
  have hF : F a = -(P.card : ℂ) := by
    have hval : ∀ p ∈ P, ZMod.stdAddChar ((p : ZMod n) * a) = -1 := by
      intro p hp
      rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hc, (hP p hp).neg_one_pow]
    unfold F
    rw [sum_congr rfl hval]
    simp
  have h0 : F 0 = (P.card : ℂ) := by simp [F, AddChar.map_zero_eq_one]
  have hlog : 2 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mpr (by norm_num; omega)
  have horder : addOrderOf a ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul, haa])
  have hsub : ({a, 0} : Finset (ZMod n)) ⊆
      univ.filter (fun r => addOrderOf r ≤ Nat.log 2 n) := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (Nat.le_of_dvd (by decide) horder).trans hlog
    · simp only [addOrderOf_zero]
      omega
  calc
    _ = ∑ r ∈ ({a, 0} : Finset (ZMod n)), (F r).re ^ 2 := by
      simp [ha, hF, h0, two_mul]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Sine energy at small denominators. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 8 ≤ n → 4 ∣ n →
    let P := (range n).filter fun p => p.Prime ∧ Odd p
    let F := fun r : ZMod n => ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod n) * r)
    ∑ r : ZMod n with addOrderOf r ≤ Nat.log 2 n, (F r).im ^ 2 ≤
      (P.card : ℝ) ^ 2 / 2

/-- Signed difference of cosine and sine energies at large denominators. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n], 8 ≤ n → 4 ∣ n →
    let P := (range n).filter fun p => p.Prime ∧ Odd p
    let F := fun r : ZMod n => ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod n) * r)
    (-(3 * (P.card : ℝ) ^ 2 / 2)) <
      ∑ r : ZMod n with (¬ addOrderOf r ≤ Nat.log 2 n), ((F r).re ^ 2 - (F r).im ^ 2)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R5.H1 := by
  intro hsmall hlarge k
  apply (OMA.R_GoldbachConjecture_goldbach_R5.nonhalt_correct (4 * k + 4)).mpr
  by_cases hk : k = 0
  · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
  let n := 4 * k + 4
  have hn : 8 ≤ n := by unfold n; omega
  have hd : 4 ∣ n := by unfold n; omega
  let : NeZero n := ⟨by omega⟩
  let P := (range n).filter fun p => p.Prime ∧ Odd p
  let F := fun r : ZMod n => ∑ p ∈ P, ZMod.stdAddChar ((p : ZMod n) * r)
  have hp : ∀ p ∈ P, 0 < p ∧ p < n := fun p h =>
    ⟨(mem_filter.mp h).2.1.pos, mem_range.mp (mem_filter.mp h).1⟩
  have pos : 0 < ∑ r : ZMod n, ((F r).re ^ 2 - (F r).im ^ 2) := by
    rw [← sum_filter_add_sum_filter_not univ (fun r : ZMod n => addOrderOf r ≤ Nat.log 2 n),
      sum_sub_distrib]
    have lo := two_modes n hn hd P (fun _ h => (mem_filter.mp h).2.2)
    have hi := hsmall n hn hd
    have tail := hlarge n hn hd
    dsimp only [F, P] at *
    linarith
  rw [count_pairs n P hp] at pos
  by_contra hno
  apply pos.not_ge
  refine sum_nonpos fun p hpp => sum_nonpos fun q hqq => ?_
  split_ifs with he
  · exact (hno ⟨p, q, (mem_filter.mp hpp).2.1, (mem_filter.mp hqq).2.1, he⟩).elim
  · exact le_rfl

end OMA.R_GoldbachConjecture_goldbach_R5_H1_R2
