import OMAStatements.S_oeis_a192248

noncomputable def OMA.u : ℕ → ℚ × ℚ × ℚ × ℚ
  | 0 => (1, 0, 1, 0)
  | n+1 => ((u n).2.1, (u n).1 + (u n).2.1,
      (u n).2.2.1 + OMA.S_oeis_a192248.c (n+2) * (u n).2.1,
      (u n).2.2.2 + OMA.S_oeis_a192248.c (n+2) * ((u n).1 + (u n).2.1))

set_option maxHeartbeats 4000000 in
open Polynomial OMA OMA.S_oeis_a192248 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192248.main := by
  have A (n : ℕ) : a (n+1) = (u n).2.2.1 := by
    have ⟨t, s, ht, hs⟩ : ∃ t s, (X:ℚ[X])^n = C (u n).2.1 * X + C (u n).1 + (X^2-X-1)*t ∧
        p n = C (u n).2.2.2 * X + C (u n).2.2.1 + (X^2-X-1)*s := by
      induction n with
      | zero => exact ⟨0, 0, by simp [u], by simp [p, u]⟩
      | succ n ih =>
        obtain ⟨t, s, ht, hs⟩ := ih
        refine ⟨X*t + C (u n).2.1, s + C (c (n+2)) * (X*t + C (u n).2.1), ?_, ?_⟩
        · rw [pow_succ, ht]
          simp [u]
          ring
        · rw [p, hs, pow_succ (X : ℚ[X]) n, ht]
          simp [u]
          ring
    rw [a, reduce, Nat.add_sub_cancel,
      (div_modByMonic_unique s _ (by monicity!) ⟨hs.symm,
        degree_linear_lt.trans_eq (Eq.symm (by compute_degree!))⟩).2]
    simp
  rw [G, PowerSeries.eq_mul_inv_iff_mul_eq (by simp), show ((PowerSeries.X - 1) *
    (PowerSeries.X^2+PowerSeries.X-1)^5 : PowerSeries ℚ) = PowerSeries.X^11+4*PowerSeries.X^10
    -15*PowerSeries.X^8-5*PowerSeries.X^7+26*PowerSeries.X^6+4*PowerSeries.X^5-25*PowerSeries.X^4
    +5*PowerSeries.X^3+10*PowerSeries.X^2-6*PowerSeries.X+1 by ring]
  ext (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_X,
    PowerSeries.coeff_mul_C, ← map_ofNat (PowerSeries.C : ℚ →+* _), A, u, c] <;> ring
