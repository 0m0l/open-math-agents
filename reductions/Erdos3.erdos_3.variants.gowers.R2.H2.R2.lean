import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2

/-!
Iterate a density increment on a grid of mesh 1/q^d. Each step may
lose q^d units of iterated logarithm, so q^(2d) units suffice to
force density above one.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R2

def H1 : Prop := ∀ k N : ℕ, Erdos3.r k N ≤ N

theorem card_bound : H1 := by
  intro k N
  unfold Erdos3.r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro m ⟨S, hS, _, rfl⟩
  exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)

/-- A single density increment above the fixed baseline 1/q.
The new interval can depend on the current density level i/q^d. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ d : ℕ, 0 < d ∧
    ∀ q N i : ℕ, 2 ≤ q → i < q ^ d →
      N < q * Erdos3.r k N → i * N < q ^ d * Erdos3.r k N →
      q ^ d ≤ Nat.log 2 (Nat.log 2 N) →
      ∃ n : ℕ, n < q * Erdos3.r k n ∧
        (i + 1) * n < q ^ d * Erdos3.r k n ∧
        Nat.log 2 (Nat.log 2 N) ≤ Nat.log 2 (Nat.log 2 n) + q ^ d

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R2.H2 := by
  intro bound step k hk
  obtain ⟨d, hd, inc⟩ := step k hk
  refine ⟨d + d, 2, 1, by omega, ?_⟩
  intro N hN
  have hr := bound k N
  by_cases hz : Erdos3.r k N = 0
  · simp [hz, zero_pow (show d + d ≠ 0 by omega)]
  let q := N / Erdos3.r k N + 1
  have hq : 2 ≤ q := Nat.succ_le_succ (Nat.div_pos hr (by omega))
  have base : N < q * Erdos3.r k N := Nat.lt_mul_div_succ N (by omega : 0 < Erdos3.r k N) |>.trans_eq (Nat.mul_comm _ _)
  have upper : q * Erdos3.r k N ≤ 2 * N := by
    unfold q
    rw [Nat.succ_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hr
  let D := q ^ d
  have budget : Nat.log 2 (Nat.log 2 N) ≤ q ^ (d + d) := by
    rw [pow_add]
    by_contra! big
    have iterate : ∀ i : ℕ, i ≤ D → ∃ n : ℕ, n < q * Erdos3.r k n ∧
        i * n < D * Erdos3.r k n ∧
        D * D ≤ Nat.log 2 (Nat.log 2 n) + i * D := by
      intro i
      induction i with
      | zero =>
        intro _
        refine ⟨N, base, ?_, by simpa using big.le⟩
        rw [zero_mul]
        unfold D
        positivity
      | succ i ih =>
        intro hi
        obtain ⟨n, hn, level, rem⟩ := ih (by omega)
        have cost := Nat.mul_le_mul_right D hi
        rw [Nat.succ_mul] at cost
        obtain ⟨m, hm, nextLevel, loss⟩ := inc q n i hq hi hn level
          (show D ≤ Nat.log 2 (Nat.log 2 n) by omega)
        change Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 (Nat.log 2 m) + D at loss
        refine ⟨m, hm, nextLevel, ?_⟩
        rw [Nat.succ_mul]
        omega
    obtain ⟨n, _, impossible, _⟩ := iterate D le_rfl
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left D (bound k n))) impossible
  calc
    _ ≤ Erdos3.r k N ^ (d + d) * q ^ (d + d) := Nat.mul_le_mul_left _ budget
    _ = (q * Erdos3.r k N) ^ (d + d) := by rw [← mul_pow, mul_comm]
    _ ≤ (2 * N) ^ (d + d) := Nat.pow_le_pow_left upper _
    _ = _ := mul_pow _ _ _

end OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R2
