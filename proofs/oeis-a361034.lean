import OMAStatements.S_oeis_a361034

-- The binary factorial induction follows the earlier A361034 solution.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/proofs/oeis-a361034.lean
-- Source: https://oeis.org/A361032
-- Source: https://oeis.org/A361034
/- A row-independent version of the Legendre argument. In row r the
factorials give an integer with odd values precisely when the column
index plus r+1 is a power of two. Here we use r = 1. -/
open Finset
namespace Row361034

/-- One floor inequality works simultaneously for every row and every
prime power. At a carry, compare four copies of the new quotient. -/
private lemma floors (n r m : ℕ) (hm : 0 < m) :
    r/m + (n/m + 3*((n+r+1)/m)) ≤ (4*r+3)/m + 4*n/m := by
  by_cases h : (n+r+1)/m ≤ n/m+r/m
  · have a : 4*(n/m) ≤ 4*n/m :=
      (Nat.le_div_iff_mul_le hm).mpr (by nlinarith [Nat.div_mul_le_self n m])
    have b : 4*(r/m) ≤ (4*r+3)/m :=
      (Nat.le_div_iff_mul_le hm).mpr (by nlinarith [Nat.div_mul_le_self r m])
    omega
  by_contra! bad
  have h1 := Nat.mul_le_mul_left m (show (4*r+3)/m+4*n/m+2 ≤ 4*((n+r+1)/m) by omega)
  nlinarith only [h1, Nat.mul_div_le (n+r+1) m, Nat.lt_mul_div_succ (4*r+3) hm,
    Nat.lt_mul_div_succ (4*n) hm]

private lemma all_primes (p n r : ℕ) [hp : Fact p.Prime] :
    padicValNat p r.factorial + (padicValNat p n.factorial +
      3 * padicValNat p (n+r+1).factorial) ≤
    padicValNat p (4*r+3).factorial + padicValNat p (4*n).factorial := by
  have bound (x) (h : x ≤ 4*(n+r)+3) :
      Nat.log p x < Nat.log p (4*(n+r)+3)+1 := Nat.lt_succ_of_le (Nat.log_mono_right h)
  rw [padicValNat_factorial (bound r (by omega)), padicValNat_factorial (bound n (by omega)),
    padicValNat_factorial (bound (n+r+1) (by omega)),
    padicValNat_factorial (bound (4*r+3) (by omega)), padicValNat_factorial (bound (4*n) (by omega))]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => floors n r _ (pow_pos hp.out.pos i)

private lemma pow2 (n : ℕ) (hn : 0 < n) :
    padicValNat 2 n.factorial + 1 = n ↔ ∃ k : ℕ, n = 2^k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl|rfl⟩ : ∃ m, n=2*m ∨ n=2*m+1 := ⟨n/2, by omega⟩
    · rw [padicValNat_factorial_mul]
      have h := ih m (by omega) (by omega)
      constructor
      · intro e
        obtain ⟨k,hk⟩ := h.mp (by omega)
        exact ⟨k+1,by rw [pow_succ]; omega⟩
      · rintro ⟨_ | k,hk⟩
        · simp at hk
        rw [pow_succ] at hk
        have := h.mpr ⟨k,by omega⟩
        omega
    · rw [padicValNat_factorial_mul_add _ (by decide),padicValNat_factorial_mul]
      rcases eq_or_ne m 0 with rfl|hm
      · exact iff_of_true (by simp) ⟨0,rfl⟩
      have := padicValNat_factorial_lt_of_ne_zero 2 hm
      constructor
      · omega
      · rintro ⟨_ | k,hk⟩
        · simp at hk; omega
        rw [pow_succ] at hk
        omega

/-- Integrality and parity for every row. The normalization
(4r+4)! / (8(r+1)!) simplifies to (4r+3)! / (2r!). -/
theorem rows (r n : ℕ) :
    let A := (4*r+3).factorial * (4*n).factorial
    let B := 2 * r.factorial * (n.factorial * (n+r+1).factorial ^ 3)
    B ∣ A ∧ (Odd (A / B) ↔ ∃ k : ℕ, n+r+1 = 2^k) := by
  intro A B
  have a0 : A ≠ 0 := by unfold A; positivity
  have b0 : B ≠ 0 := by unfold B; positivity
  have numer (p : ℕ) [Fact p.Prime] :
      padicValNat p A = padicValNat p (4*r+3).factorial + padicValNat p (4*n).factorial :=
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have denom (p : ℕ) [Fact p.Prime] :
      padicValNat p B = padicValNat p 2 + padicValNat p r.factorial +
      (padicValNat p n.factorial + 3 * padicValNat p (n+r+1).factorial) := by
    unfold B
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul (by decide)
      (Nat.factorial_ne_zero _), padicValNat.mul (Nat.factorial_ne_zero _)
      (by positivity),padicValNat.pow]
  have two : padicValNat 2 A + 3 * (padicValNat 2 (n+r+1).factorial + 1) =
      padicValNat 2 B + 3*(n+r+1) := by
    rw [numer, denom, padicValNat_self, show 4*r+3=2*(2*r+1)+1 by ring,
      show 4*n=2*(2*n) by ring, padicValNat_factorial_mul_add _ (by decide),
      padicValNat_factorial_mul, padicValNat_factorial_mul_add _ (by decide)]
    simp only [padicValNat_factorial_mul]
    ring
  have div : B ∣ A := by
    apply (Nat.factorization_prime_le_iff_dvd b0 a0).mp
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    rcases hp.eq_two_or_odd with rfl|ho
    · have h := padicValNat_factorial_lt_of_ne_zero 2 (by omega : n+r+1≠0)
      omega
    · have dz : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd (by
        intro e
        have := Nat.le_of_dvd (by decide : 0 < 2) e
        have := hp.two_le
        omega)
      rw [numer,denom,dz,zero_add]
      exact all_primes p n r
  refine ⟨div,?_⟩
  obtain ⟨z,hz⟩ := div
  have nz : z ≠ 0 := right_ne_zero_of_mul (hz ▸ a0 : B*z ≠ 0)
  rw [hz,padicValNat.mul b0 nz] at two
  rw [hz,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero b0), ← pow2 _ (by omega),
      Nat.odd_iff]
  have h := padicValNat.eq_zero_iff (p:=2) (n:=z)
  omega

end Row361034

theorem OMA.solution : type_of% @OMA.S_oeis_a361034.main := by
  intro n
  have e := (Row361034.rows 1 n).2
  rw [show Nat.factorial (4*1+3) = (2*Nat.factorial 1)*2520 by decide,
      mul_assoc (2*Nat.factorial 1) 2520,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 2*Nat.factorial 1)] at e
  rw [OMA.S_oeis_a361034.a, e]
  constructor
  · rintro ⟨k,h⟩
    have u : k ≠ 0 := by rintro rfl; simp at h
    exact ⟨k,by omega,by omega⟩
  · rintro ⟨k,hk,h⟩
    have lo : 2 ≤ 2^k := le_trans (by decide : 2 ≤ 2^(1:ℕ)) (Nat.pow_le_pow_right (by decide) hk)
    exact ⟨k,by omega⟩
