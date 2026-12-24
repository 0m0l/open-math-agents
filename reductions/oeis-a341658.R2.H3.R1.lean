import OMAReductions.R_oeis_a341658_R2

-- Reduction oeis-a341658.R2.H3.R1 of step oeis-a341658.R2.H3
-- Credit: @TexanJimBo

namespace OMA.R_oeis_a341658_R2_H3_R1

/-!
A degree-two minorant for the three primes in A341658.

On the sifted interval, each of the three values is prime or a product
of two primes, counting multiplicities. Write x,y,z for their Liouville
signs. For zero, one, two or three composite values, respectively,
  xy + xz + yz - x - y - z
takes values 6, 0, -2, 0. Thus two one-sided bounds, using just singles
and pairs of signs, imply a lower bound for the triple count.
Neither bound is assumed for the unsifted interval.
-/

private lemma rough_sign {n : ℕ} (hn : 1 < n) (rough : n < n.minFac ^ 3) :
    (-1 : ℤ) ^ n.primeFactorsList.length = if n.Prime then -1 else 1 := by
  have prod := Nat.prod_primeFactorsList (n := n) (by omega)
  have lower := List.pow_card_le_prod n.primeFactorsList n.minFac
    (fun p hp => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp))
  rw [prod] at lower
  have small : n.primeFactorsList.length < 3 := by
    by_contra! bad
    exact rough.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos n) bad).trans lower)
  by_cases pr : n.Prime
  · simp [pr, Nat.primeFactorsList_prime pr]
  have nonempty : n.primeFactorsList ≠ [] := by
    rw [Ne, Nat.primeFactorsList_eq_nil]
    omega
  have many : n.primeFactorsList.length ≠ 1 := by
    intro one
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp one
    have prime : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hp])
    rw [hp, List.prod_singleton] at prod
    exact pr (prod ▸ prime)
  have pos := List.length_pos_iff.mpr nonempty
  rw [if_neg pr, show n.primeFactorsList.length = 2 by omega]
  norm_num

private lemma minorant (a b c : ℕ) (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (ra : a < a.minFac ^ 3) (rb : b < b.minFac ^ 3) (rc : c < c.minFac ^ 3) :
    let L := fun n : ℕ => (-1 : ℤ) ^ n.primeFactorsList.length
    L a * L b + L a * L c + L b * L c - (L a + L b + L c) ≤
      if a.Prime ∧ b.Prime ∧ c.Prime then (6 : ℤ) else 0 := by
  dsimp only
  rw [rough_sign ha ra, rough_sign hb rb, rough_sign hc rc]
  by_cases pa : a.Prime <;> by_cases pb : b.Prime <;> by_cases pc : c.Prime <;>
    norm_num [pa,pb,pc]

/-- Negative aggregate one-point bias on arbitrarily late sifted intervals. -/
def H1 : Prop :=
  ∀ u : ℕ, ∃ N ≥ u,
    let R := fun n : ℕ => n < n.minFac ^ 3
    let T := (Finset.Ico N (2*N)).filter fun k => R (24*k+5) ∧ R (6*k+1) ∧ R (4*k+1)
    let L := fun n : ℕ => (-1 : ℤ) ^ n.primeFactorsList.length
    3 * (∑ k ∈ T, (L (24*k+5) + L (6*k+1) + L (4*k+1))) < -(T.card : ℤ)

/-- An eventual lower bound for the aggregate of the three pair correlations. -/
def H2 : Prop :=
  ∃ u : ℕ, ∀ N ≥ u,
    let R := fun n : ℕ => n < n.minFac ^ 3
    let T := (Finset.Ico N (2*N)).filter fun k => R (24*k+5) ∧ R (6*k+1) ∧ R (4*k+1)
    let L := fun n : ℕ => (-1 : ℤ) ^ n.primeFactorsList.length
    (-(T.card : ℤ)) ≤ 4 * (∑ k ∈ T, (L (24*k+5)*L (6*k+1) +
      L (24*k+5)*L (4*k+1) + L (6*k+1)*L (4*k+1)))

theorem main : H1 → H2 → OMA.R_oeis_a341658_R2.H3 := by
  rintro singles ⟨u,pairs⟩ _
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨N,hN,hS⟩ := singles (max u (m+1))
  have hP := pairs N (by omega)
  let R := fun n : ℕ => n < n.minFac ^ 3
  let T := (Finset.Ico N (2*N)).filter fun k => R (24*k+5) ∧ R (6*k+1) ∧ R (4*k+1)
  let L := fun n : ℕ => (-1 : ℤ) ^ n.primeFactorsList.length
  let s := fun k : ℕ => L (24*k+5) + L (6*k+1) + L (4*k+1)
  let p := fun k : ℕ => L (24*k+5)*L (6*k+1) +
    L (24*k+5)*L (4*k+1) + L (6*k+1)*L (4*k+1)
  let good := fun k : ℕ => (24*k+5).Prime ∧ (6*k+1).Prime ∧ (4*k+1).Prime
  change 3 * (∑ k ∈ T, s k) < -(T.card : ℤ) at hS
  change -(T.card : ℤ) ≤ 4 * (∑ k ∈ T, p k) at hP
  have sum : (∑ k ∈ T, (p k - s k)) ≤ ∑ k ∈ T, if good k then (6 : ℤ) else 0 := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨range,ra,rb,rc⟩ := Finset.mem_filter.mp hk
    have lo := (Finset.mem_Ico.mp range).1
    exact minorant (24*k+5) (6*k+1) (4*k+1) (by omega) (by omega) (by omega) ra rb rc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at sum
  have quantitative : (T.card : ℤ) < 72 * ((T.filter good).card : ℤ) := by
    linarith only [hS,hP,sum]
  have positive : 0 < (T.filter good).card := by omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp positive
  obtain ⟨ht,g⟩ := Finset.mem_filter.mp hk
  have lo := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
  exact ⟨k,⟨by omega,g⟩,by omega⟩

end OMA.R_oeis_a341658_R2_H3_R1
