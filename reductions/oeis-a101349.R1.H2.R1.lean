import OMAReductions.R_oeis_a101349_R1

-- Reduction oeis-a101349.R1.H2.R1 of step oeis-a101349.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a101349_R1_H2_R1

open OMA.S_oeis_a101349

/-- The computational range of Johnston–Sorenson–Thomas–Webster, Theorem 1.3
(`https://arxiv.org/abs/2601.15564`). -/
def H1 : Prop := ∀ k : ℕ, 0 < k → k^3 ≤ 1649*10^37 →
    ∃ p : ℕ, p.Prime ∧ k^3 < p ∧ p < (k+1)^3

/-- The explicit large-cube range of Cully-Hugill, as quoted in Section 1.1
of Johnston–Sorenson–Thomas–Webster. -/
def H2 : Prop := ∀ k : ℕ, Real.exp (Real.exp (32537/1000)) ≤ (k : ℝ) →
    ∃ p : ℕ, p.Prime ∧ k^3 < p ∧ p < (k+1)^3

/-- The remaining bounded range asks whether a binomial coefficient has a prime
factor greater than the lower cube. -/
def H3 : Prop := ∀ k : ℕ, 25453072734831 < k → (k : ℝ) < Real.exp (Real.exp (32537/1000)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ ((k+1)^3-1).choose (k^3) ∧ k^3 < p

private theorem prime_factor_iff {k : ℕ} (hk : 4 ≤ k) (p : ℕ) (hp : p.Prime) (hpk : k^3 < p) :
    p ∣ ((k+1)^3-1).choose (k^3) ↔ p < (k+1)^3 := by
  let m := (k+1)^3-1
  have next : k^3 < (k+1)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
  have hm : k^3 ≤ m := by dsimp [m]; omega
  have hl : m-k^3 ≤ k^3 := by
    have h₁ := Nat.mul_le_mul_right (k^2) hk
    have h₂ := Nat.mul_le_mul_right k hk
    have he : (k+1)^3 = k^3+(3*k^2+3*k)+1 := by ring
    have hwidth : 3*k^2+3*k ≤ k^3 := by nlinarith only [h₁,h₂]
    dsimp [m]
    rw [he, Nat.add_sub_cancel]
    omega
  have hprod := Nat.choose_mul_factorial_mul_factorial hm
  change p ∣ m.choose (k^3) ↔ _
  have bound : p ≤ m ↔ p < (k+1)^3 := by dsimp [m]; omega
  rw [←bound,←hp.dvd_factorial,←hprod,hp.dvd_mul,hp.dvd_mul,hp.dvd_factorial,hp.dvd_factorial]
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a101349_R1.H2 := by
  intro low high middle n hn
  have hit (k : ℕ) (hk : 0 < k) : ∃ p : ℕ, p.Prime ∧ k^3 < p ∧ p < (k+1)^3 := by
    by_cases hlow : k ≤ 25453072734831
    · exact low k hk ((Nat.pow_le_pow_left hlow 3).trans (by decide +kernel))
    by_cases hhigh : Real.exp (Real.exp (32537/1000)) ≤ (k : ℝ)
    · exact high k hhigh
    obtain ⟨p,hp,hd,hpk⟩ := middle k (by omega) (lt_of_not_ge hhigh)
    exact ⟨p,hp,hpk,(prime_factor_iff (by omega) p hp hpk).mp hd⟩
  have finite : {k : ℕ | prime n < k^3 ∧ k^3 < prime (n+1)}.Finite := by
    apply (Set.finite_Iio (prime (n+1))).subset
    intro k h
    exact lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) k) h.2
  apply (Set.ncard_le_one finite).mpr
  intro i hi j hj
  have impossible {i j : ℕ} (hi : prime n < i^3) (hj : j^3 < prime (n+1)) (hij : i < j) : False := by
    obtain ⟨p,hp,hlo,hhi⟩ := hit i (by by_contra! hz; simp [show i=0 by omega] at hi)
    have hu := hhi.trans_le (Nat.pow_le_pow_left (by omega : i+1 ≤ j) 3)
    have ht : p < Nat.nth Nat.Prime ((n-1)+1) := by simpa [prime,show n-1+1=n by omega] using hu.trans hj
    exact (hi.trans hlo).not_ge (Nat.le_nth_of_lt_nth_succ ht hp)
  exact le_antisymm (le_of_not_gt (impossible hj.1 hi.2)) (le_of_not_gt (impossible hi.1 hj.2))

end OMA.R_oeis_a101349_R1_H2_R1
