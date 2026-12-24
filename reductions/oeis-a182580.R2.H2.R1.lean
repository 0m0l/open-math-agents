import OMAReductions.R_oeis_a182580_R2

-- Reduction oeis-a182580.R2.H2.R1 of step oeis-a182580.R2.H2
-- Eliminates all cutpoint tuples with c 4 ≤ 2*k - 3 via the Lucas-Fibonacci balance identity,
-- cancels the dominant Fibonacci term in both surviving cases (c 4 = 2*k - 2 and c 4 = 2*k - 1),
-- and proves the sharp lower bound k + 1 ≤ c 3 for the c 4 = 2*k - 2 branch.

namespace OMA.R_oeis_a182580_R2_H2_R1

open Nat

private def lucas (k : ℕ) : ℕ := fib (2 * k + 2) + fib (2 * k)

private theorem lucas_square (k : ℕ) :
    lucas k ^ 2 + 2 = fib (4 * k + 3) + fib (4 * k + 1) := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((2 * k + 1 : ℕ) : ℤ)
  rw [Int.natAbs_natCast] at h
  have hp : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hp,
    show ((2 * k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((2 * k + 1 : ℕ) : ℤ) - 1 = ((2 * k : ℕ) : ℤ) by push_cast; ring] at h
  simp only [Int.fib_natCast] at h
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by omega, fib_two_mul_add_one (2 * k + 1),
    show 4 * k + 1 = 2 * (2 * k) + 1 by omega, fib_two_mul_add_one (2 * k),
    show 2 * k + 1 + 1 = 2 * k + 2 by omega]
  unfold lucas
  apply Int.ofNat_inj.mp
  push_cast
  nlinarith only [h]

private theorem fib_lucas_balance (k : ℕ) :
    fib (4 * k + 4) = lucas k ^ 2 + fib (4 * k) + 2 := by
  have h2 : fib (4 * k + 2) = fib (4 * k) + fib (4 * k + 1) := fib_add_two
  have h4 : fib (4 * k + 4) = fib (4 * k + 2) + fib (4 * k + 3) := by
    simpa only [show 4 * k + 2 + 1 = 4 * k + 3 by omega,
      show 4 * k + 2 + 2 = 4 * k + 4 by omega] using (@fib_add_two (4 * k + 2))
  have h := lucas_square k
  omega

private theorem top_cutpoint_H2 {k c0 c1 c2 c3 c4 t : ℕ} (hk : 12 < k)
    (h01 : c0 ≤ c1) (h12 : c1 ≤ c2) (h23 : c2 ≤ c3) (h34 : c3 ≤ c4)
    (h4 : c4 ≤ 2 * k - 1) (ht : t < lucas k - 1)
    (he : t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) +
      fib (2 * c3 + 3) + fib (2 * c4 + 4)) = fib (4 * k + 4)) :
    c4 = 2 * k - 2 ∨ c4 = 2 * k - 1 := by
  by_contra! h
  have hc4 : c4 ≤ 2 * k - 3 := by omega
  have hf0 : fib (2 * c0) ≤ fib (4 * k - 6) := fib_mono (by omega)
  have hf1 : fib (2 * c1 + 1) ≤ fib (4 * k - 5) := fib_mono (by omega)
  have hf2 : fib (2 * c2 + 2) ≤ fib (4 * k - 4) := fib_mono (by omega)
  have hf3 : fib (2 * c3 + 3) ≤ fib (4 * k - 3) := fib_mono (by omega)
  have hf4 : fib (2 * c4 + 4) ≤ fib (4 * k - 2) := fib_mono (by omega)
  have r1 : fib (4 * k - 4) = fib (4 * k - 6) + fib (4 * k - 5) := by
    simpa only [show 4 * k - 6 + 1 = 4 * k - 5 by omega,
      show 4 * k - 6 + 2 = 4 * k - 4 by omega] using (@fib_add_two (4 * k - 6))
  have r2 : fib (4 * k - 3) = fib (4 * k - 5) + fib (4 * k - 4) := by
    simpa only [show 4 * k - 5 + 1 = 4 * k - 4 by omega,
      show 4 * k - 5 + 2 = 4 * k - 3 by omega] using (@fib_add_two (4 * k - 5))
  have r3 : fib (4 * k - 2) = fib (4 * k - 4) + fib (4 * k - 3) := by
    simpa only [show 4 * k - 4 + 1 = 4 * k - 3 by omega,
      show 4 * k - 4 + 2 = 4 * k - 2 by omega] using (@fib_add_two (4 * k - 4))
  have r4 : fib (4 * k - 1) = fib (4 * k - 3) + fib (4 * k - 2) := by
    simpa only [show 4 * k - 3 + 1 = 4 * k - 2 by omega,
      show 4 * k - 3 + 2 = 4 * k - 1 by omega] using (@fib_add_two (4 * k - 3))
  have r5 : fib (4 * k) = fib (4 * k - 2) + fib (4 * k - 1) := by
    simpa only [show 4 * k - 2 + 1 = 4 * k - 1 by omega,
      show 4 * k - 2 + 2 = 4 * k by omega] using (@fib_add_two (4 * k - 2))
  have hsq : t ^ 2 ≤ lucas k ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hb := fib_lucas_balance k
  omega

private theorem lower_c3_of_eq {k c0 c1 c2 c3 t : ℕ} (hk : 12 < k)
    (h01 : c0 ≤ c1) (h12 : c1 ≤ c2) (h23 : c2 ≤ c3) (ht : t < lucas k - 1)
    (he : t ^ 2 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) +
      fib (2 * c3 + 3)) = lucas k ^ 2 + 1) :
    k + 1 ≤ c3 := by
  by_contra! h
  have hc3 : c3 ≤ k := by omega
  have hf0 : fib (2 * c0) ≤ fib (2 * k) := fib_mono (by omega)
  have hf1 : fib (2 * c1 + 1) ≤ fib (2 * k + 1) := fib_mono (by omega)
  have hf2 : fib (2 * c2 + 2) ≤ fib (2 * k + 2) := fib_mono (by omega)
  have hf3 : fib (2 * c3 + 3) ≤ fib (2 * k + 3) := fib_mono (by omega)
  have r1 : fib (2 * k + 2) = fib (2 * k) + fib (2 * k + 1) := fib_add_two
  have r2 : fib (2 * k + 3) = fib (2 * k + 1) + fib (2 * k + 2) := by
    simpa only [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
      show 2 * k + 1 + 2 = 2 * k + 3 by omega] using (@fib_add_two (2 * k + 1))
  have hmono : fib (2 * k + 1) ≤ fib (2 * k + 2) := fib_mono (by omega)
  have hpos : 2 ≤ fib (2 * k) := le_trans (by decide : 2 ≤ fib 3) (fib_mono (by omega))
  have hL : 2 ≤ lucas k := by unfold lucas; omega
  have hsq : t ^ 2 + 4 * lucas k ≤ lucas k ^ 2 + 4 := by
    have ht' : t + 2 ≤ lucas k := by omega
    nlinarith only [ht', hL]
  unfold lucas at hsq he
  omega

/-- Remaining odd-weight exclusion when the top cutpoint is `c 4 = 2*k - 2`.
Cancelling `fib (4*k)` leaves a 4-term sum complementing `t^2` to `lucas k ^ 2 + 1`,
and the gap `t < lucas k - 1` forces `k + 1 ≤ c 3 ≤ 2*k - 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, 12 < k → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → k + 1 ≤ c3 → c3 ≤ 2 * k - 2 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        (fib (2 * k + 2) + fib (2 * k)) ^ 2 + 1

/-- Remaining odd-weight exclusion when the top cutpoint is `c 4 = 2*k - 1`.
Cancelling `fib (4*k+2)` from `fib (4*k+4) = fib (4*k+3) + fib (4*k+2)` leaves a
4-term sum complementing `t^2 + 1` to `fib (4*k+3)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 12 < k → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → c3 ≤ 2 * k - 1 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        fib (4 * k + 3)

theorem main : H1 → H2 → OMA.R_oeis_a182580_R2.H2 := by
  intro h1 h2 k hk c hc t ht he
  let c0 : ℕ := c 0
  let c1 : ℕ := c 1
  let c2 : ℕ := c 2
  let c3 : ℕ := c 3
  let c4 : ℕ := c 4
  have h01 : c0 ≤ c1 := hc (by decide : (0 : Fin 5) ≤ 1)
  have h12 : c1 ≤ c2 := hc (by decide : (1 : Fin 5) ≤ 2)
  have h23 : c2 ≤ c3 := hc (by decide : (2 : Fin 5) ≤ 3)
  have h34 : c3 ≤ c4 := hc (by decide : (3 : Fin 5) ≤ 4)
  have h4 : c4 ≤ 2 * k - 1 := Nat.le_of_lt_succ (c 4).isLt
  have he' : t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) +
      fib (2 * c3 + 3) + fib (2 * c4 + 4)) = fib (4 * k + 4) := by
    simpa [c0, c1, c2, c3, c4, Fin.sum_univ_five, add_assoc] using he
  have htop := top_cutpoint_H2 hk h01 h12 h23 h34 h4 ht he'
  rcases htop with hc4 | hc4
  · have hfib4 : fib (2 * c4 + 4) = fib (4 * k) := by
      congr 1; omega
    have hb := fib_lucas_balance k
    have he1 : t ^ 2 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) +
        fib (2 * c3 + 3)) = lucas k ^ 2 + 1 := by
      rw [hfib4] at he'
      omega
    have hc3_lo : k + 1 ≤ c3 := lower_c3_of_eq hk h01 h12 h23 ht he1
    exact h1 k hk c0 c1 c2 c3 h01 h12 h23 hc3_lo (by omega) t ht he1
  · have hfib4 : fib (2 * c4 + 4) = fib (4 * k + 2) := by
      congr 1; omega
    have hsplit : fib (4 * k + 4) = fib (4 * k + 2) + fib (4 * k + 3) := by
      simpa only [show 4 * k + 2 + 1 = 4 * k + 3 by omega,
        show 4 * k + 2 + 2 = 4 * k + 4 by omega] using (@fib_add_two (4 * k + 2))
    have he2 : t ^ 2 + 1 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) +
        fib (2 * c3 + 3)) = fib (4 * k + 3) := by
      rw [hfib4, hsplit] at he'
      omega
    exact h2 k hk c0 c1 c2 c3 h01 h12 h23 (by omega) t ht he2

end OMA.R_oeis_a182580_R2_H2_R1
