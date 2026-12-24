import OMAReductions.R_oeis_a232891_R1

/-!
# Exact order restriction on the odd prime powers in A232891

An odd-prime-power counterexample has root strictly between 1 and the indexed
prime. Its residue therefore has exact order equal to the exponent. The
linear factor of the power minus one divides the index, and the size of the
power gives a second bound on the exponent. The cubic and higher-prime cases
are retained with these restrictions.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a232891_R1_H2_R1

private theorem geom_factor (z k : ℕ) : ∃ s : ℕ, (z + 1) ^ k = z * s + 1 := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s * (z + 1) + 1, by rw [pow_succ, hs]; ring⟩

/-- Necessary size, divisibility and order conditions for a prime exponent. -/
theorem constraints {n p x q : ℕ} (hn : 0 < n) (hp : p.Prime) (hnp : n < p)
    (hq : q.Prime) (he : n * p + 1 = x ^ q) :
    2 ≤ x ∧ x < p ∧ (x - 1) ∣ n ∧ q ∣ p - 1 ∧
      2 ^ q ≤ n * p + 1 ∧ n * p + 1 < p ^ 2 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hprod := Nat.mul_pos hn hp.pos
  have hx2 : 2 ≤ x := by
    by_contra h
    push Not at h
    interval_cases x
    · rw [zero_pow (by omega)] at he
      omega
    · simp at he
      omega
  have htop : n * p + 1 < p ^ 2 := by
    have hle : (n + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul, one_mul] at hle
    rw [pow_two]
    omega
  have hxp : x < p := by
    by_contra h
    push Not at h
    have hh : p ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h 2
    have hh' : x ^ 2 ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq2
    omega
  have hbound : 2 ^ q ≤ n * p + 1 := by rw [he]; exact Nat.pow_le_pow_left hx2 q
  have hlin : (x - 1) ∣ n := by
    obtain ⟨z, rfl⟩ : ∃ z : ℕ, x = z + 1 := ⟨x - 1, by omega⟩
    obtain ⟨s, hs⟩ := geom_factor z q
    have hfac : n * p = z * s := by omega
    have hcop : z.Coprime p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
    have hz : z ∣ n * p := ⟨s, hfac⟩
    simpa using hcop.dvd_of_dvd_mul_right hz
  let : Fact p.Prime := ⟨hp⟩
  have hqpow : (x : ZMod p) ^ q = 1 := by
    have hc := congrArg (fun k : ℕ => (k : ZMod p)) he
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow,
      ZMod.natCast_self, mul_zero, zero_add] using hc.symm
  have hx0 : (x : ZMod p) ≠ 0 := fun hx =>
    Nat.not_dvd_of_pos_of_lt (by omega) hxp ((ZMod.natCast_eq_zero_iff x p).mp hx)
  have hx1 : (x : ZMod p) ≠ 1 := by
    intro hh
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxp, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
    omega
  have hor : orderOf (x : ZMod p) = q := by
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hqpow) with h | h
    · exact (hx1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hdiv : q ∣ p - 1 := hor ▸ ZMod.orderOf_dvd_card_sub_one hx0
  exact ⟨hx2, hxp, hlin, hdiv, hbound, htop⟩

/-- The cubic case, with the new indexing and size conditions. -/
def H1 : Prop := ∀ n x : ℕ, 0 < n →
  let p := Nat.nth Nat.Prime (n - 1)
  2 ≤ x → x < p → (x - 1) ∣ n → 3 ∣ p - 1 →
  n * p + 1 ≠ x ^ 3

/-- Higher prime exponents must divide one less than the indexed prime and fit the size bound. -/
def H2 : Prop := ∀ n x q : ℕ, 0 < n → q.Prime → 3 < q →
  let p := Nat.nth Nat.Prime (n - 1)
  2 ≤ x → x < p → (x - 1) ∣ n → q ∣ p - 1 →
  2 ^ q ≤ n * p + 1 → n * p + 1 ≠ x ^ q

theorem main : H1 → H2 → OMA.R_oeis_a232891_R1.H2 := by
  intro hcube hhigh n x q hn hq hne he
  have hp := Nat.prime_nth_prime (n - 1)
  have hnp : n < Nat.nth Nat.Prime (n - 1) := by
    have := Nat.add_two_le_nth_prime (n - 1)
    omega
  obtain ⟨hx, hxp, hl, hd, hsize, _⟩ := constraints hn hp hnp hq he
  have hq2 := hq.two_le
  by_cases h3 : q = 3
  · subst q
    exact hcube n x hn hx hxp hl hd he
  · exact hhigh n x q hn hq (by omega) hx hxp hl hd hsize he

end OMA.R_oeis_a232891_R1_H2_R1
