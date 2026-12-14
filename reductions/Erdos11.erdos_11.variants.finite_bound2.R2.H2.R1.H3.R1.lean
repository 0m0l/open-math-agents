import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1

-- Credit: @kimihiro64
/-!
# Two survivors suffice by cofactor rigidity modulo 24

For the last range of @Deldor14's PR 247726, sieve for a pair of
same-parity exponents i < j starting at 3. The powers of two agree
modulo 24. Any unsieved obstructing prime p has p^2 congruent to 1
modulo 24, and its positive cofactor is below 24. The residue therefore
determines the cofactor. If both shifts failed, their cofactors would
be identical. Distinct unsieved squares are too far apart for this.

The two bounds B below are chosen so 24 B^2 covers the whole band
and the largest allowed power of two does not exceed 2 B.
Both finite small-prime sieve statements remain to be proved.

Reference: Hercher, arXiv:2411.01964, Theorem 5.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H3_R1

private theorem squareResidue (p : ℕ) (prime : p.Prime) (big : 3 < p) :
    p ^ 2 % 24 = 1 := by
  have a : ¬ 2 ∣ p := fun h => by
    rcases (Nat.dvd_prime prime).mp h with h | h <;> omega
  have b : ¬ 3 ∣ p := fun h => by
    rcases (Nat.dvd_prime prime).mp h with h | h <;> omega
  have small : ∀ r : Fin 24, r.val % 2 ≠ 0 → r.val % 3 ≠ 0 →
      r.val ^ 2 % 24 = 1 := by decide
  have h2 : p % 2 ≠ 0 := fun h => a (Nat.dvd_of_mod_eq_zero h)
  have h3 : p % 3 ≠ 0 := fun h => b (Nat.dvd_of_mod_eq_zero h)
  have r := small ⟨p % 24, Nat.mod_lt _ (by decide)⟩
  change (p % 24) % 2 ≠ 0 → (p % 24) % 3 ≠ 0 → (p % 24) ^ 2 % 24 = 1 at r
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)] at r
  rw [pow_two, Nat.mul_mod]
  simpa only [pow_two] using r h2 h3

private theorem shiftResidue (i j : ℕ) (lo : 3 ≤ i) (lt : i < j)
    (hi : j ≤ 23) (same : i % 2 = j % 2) : 2 ^ i % 24 = 2 ^ j % 24 := by
  have small : ∀ a b : Fin 24, 3 ≤ a.val → a.val < b.val → a.val % 2 = b.val % 2 →
      (2 : ℕ) ^ a.val % 24 = 2 ^ b.val % 24 := by decide +kernel
  exact small ⟨i, by omega⟩ ⟨j, by omega⟩ lo lt same

private theorem obstruct {n B i : ℕ} (b : 3 < B) (cap : n < B ^ 2 * 24)
    (pos : 2 ^ i < n) (sieved : ∀ p : ℕ, p.Prime → p < B → ¬ p ^ 2 ∣ n - 2 ^ i)
    (fail : ¬ Squarefree (n - 2 ^ i)) :
    ∃ p u : ℕ, B ≤ p ∧ 0 < u ∧ u < 24 ∧ n = p ^ 2 * u + 2 ^ i ∧
      n % 24 = (u + 2 ^ i % 24) % 24 := by
  rw [Nat.squarefree_iff_prime_squarefree] at fail
  obtain ⟨p, h⟩ := not_forall.mp fail
  have hp : p.Prime := by
    by_contra no
    exact h fun yes => (no yes).elim
  have div : p ^ 2 ∣ n - 2 ^ i := by
    rw [pow_two]
    exact Classical.byContradiction fun nh => h fun _ => nh
  have big : B ≤ p := Nat.le_of_not_gt fun hlt => sieved p hp hlt div
  obtain ⟨u, hu⟩ := div
  have low : 0 < u := by
    by_contra h0
    rw [show u = 0 by omega, Nat.mul_zero] at hu
    omega
  have high : u < 24 := by
    by_contra h24
    have mul := Nat.mul_le_mul (Nat.pow_le_pow_left big 2) (show 24 ≤ u by omega)
    rw [← hu] at mul
    exact (Nat.not_le_of_gt cap) (mul.trans (Nat.sub_le _ _))
  have eq : n = p ^ 2 * u + 2 ^ i := by omega
  refine ⟨p, u, big, low, high, eq, ?_⟩
  rw [eq, Nat.add_mod, Nat.mul_mod, squareResidue p hp (by omega), Nat.one_mul,
    Nat.mod_eq_of_lt high, Nat.mod_eq_of_lt high]

private theorem gap {B q p u : ℕ} (b : B ≤ q) (lt : q < p) (hu : 0 < u) :
    q ^ 2 * u + 2 * B < p ^ 2 * u := by
  have h := Nat.pow_le_pow_left (show q + 1 ≤ p from lt) 2
  have he : (q + 1) ^ 2 = q ^ 2 + q + q + 1 := by
    simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [he] at h
  have hh := Nat.mul_le_mul_right u (show q ^ 2 + (2 * B + 1) ≤ p ^ 2 by omega)
  rw [Nat.add_mul] at hh
  have hu' : (2 * B + 1) ≤ (2 * B + 1) * u := Nat.le_mul_of_pos_right _ hu
  omega

private theorem finish {n B i j : ℕ} (b : 3 < B) (lo : 2 ^ 41 ≤ n)
    (cap : n < B ^ 2 * 24) (start : 3 ≤ i) (lt : i < j) (hi : j ≤ 23)
    (same : i % 2 = j % 2) (bound : 2 ^ j ≤ 2 * B)
    (sieve : ∀ p : ℕ, p.Prime → p < B →
      ¬ p ^ 2 ∣ n - 2 ^ i ∧ ¬ p ^ 2 ∣ n - 2 ^ j) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have shift := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi
  have diff := Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) lt
  by_contra no
  obtain ⟨p, u, hp, hu, u24, eq, res⟩ := obstruct (i := i) b cap (by omega)
    (fun r hr h => (sieve r hr h).1) (fun sf => no ⟨_, i, sf, by omega⟩)
  obtain ⟨q, v, hq, hv, v24, eq', res'⟩ := obstruct (i := j) b cap (by omega)
    (fun r hr h => (sieve r hr h).2) (fun sf => no ⟨_, j, sf, by omega⟩)
  rw [shiftResidue i j start lt hi same] at res
  have uv : u = v := by omega
  subst v
  have qp : q < p := by
    by_contra h
    have cmp := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (show p ≤ q by omega) 2)
    omega
  have h := gap hq qp hu
  have l : p ^ 2 * u ≤ n := by rw [eq]; exact Nat.le_add_right _ _
  have r : n ≤ q ^ 2 * u + 2 * B := by rw [eq']; exact Nat.add_le_add_left bound _
  exact (Nat.not_le_of_gt h) (l.trans r)

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 41 ≤ n → n < 2 ^ 45 → ¬ 3 ∣ n →
    ∃ i j : ℕ, 3 ≤ i ∧ i < j ∧ j ≤ 21 ∧ i % 2 = j % 2 ∧
      ∀ p : ℕ, p.Prime → p < 1211000 →
        ¬ p ^ 2 ∣ n - 2 ^ i ∧ ¬ p ^ 2 ∣ n - 2 ^ j

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 45 ≤ n → n < 2 ^ 50 → ¬ 3 ∣ n →
    ∃ i j : ℕ, 3 ≤ i ∧ i < j ∧ j ≤ 23 ∧ i % 2 = j % 2 ∧
      ∀ p : ℕ, p.Prime → p < 6850000 →
        ¬ p ^ 2 ∣ n - 2 ^ i ∧ ¬ p ^ 2 ∣ n - 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1.H3 := by
  intro one two n odd lo hi h3
  by_cases mid : n < 2 ^ 45
  · obtain ⟨i, j, start, lt, top, same, sieve⟩ := one n odd lo mid h3
    have s := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) top
    exact finish (B := 1211000) (by decide) lo (by omega) start lt (by omega)
      same (by omega) sieve
  · obtain ⟨i, j, start, lt, top, same, sieve⟩ := two n odd (by omega) hi h3
    have s := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) top
    exact finish (B := 6850000) (by decide) lo (by omega) start lt top
      same (by omega) sieve

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H3_R1
