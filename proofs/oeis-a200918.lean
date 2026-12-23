import OMAStatements.S_oeis_a200918
-- Problem: A200918, the first nine prime factors of (3^1006003 - 3)/1006003^2 (OEIS A200918)
-- Upstream: lefttosolve statements/oeis-a200918.lean (declaration OMA.S_oeis_a200918.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Method: direct certificate. The kernel's GMP-accelerated `Nat` arithmetic checks
-- `(3^1006003 - 3) % (1006003^2 * q^k) = 0` (or `≠ 0`) for the exact valuation `k = v_q` and `k = v_q + 1`
-- of every prime `q ≤ 757` (`decide +kernel`); a generic lemma turns these two
-- remainders into the exact power of `q` dividing the quotient.

namespace OMA.P_oeis_a200918

theorem exact_val (X M q v : ℕ) (hM : M ∣ X) (hq : 1 < q)
    (h1 : X % (M * q ^ v) = 0) (h2 : X % (M * q ^ (v + 1)) ≠ 0) :
    ∀ e : ℕ, q ^ e ∣ X / M ↔ e ≤ v := by
  intro e
  rw [Nat.dvd_div_iff_mul_dvd hM]
  constructor
  · intro h
    by_contra hlt
    exact h2 (Nat.mod_eq_zero_of_dvd
      ((mul_dvd_mul_left M (pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_le hlt)))).trans h))
  · intro he
    exact (mul_dvd_mul_left M (pow_dvd_pow q he)).trans (Nat.dvd_of_mod_eq_zero h1)

/-- The two remainder certificates for every prime `q ≤ 757`, checked by the kernel. -/
theorem certs : ∀ q < 758, q.Prime →
    (3 ^ 1006003 - 3) % (1006003 ^ 2 *
        q ^ (if q = 2 then 3 else if q ∈ ({3, 7, 13, 19, 37, 757} : Finset ℕ) then 1 else 0)) = 0 ∧
      (3 ^ 1006003 - 3) % (1006003 ^ 2 *
        q ^ ((if q = 2 then 3 else if q ∈ ({3, 7, 13, 19, 37, 757} : Finset ℕ) then 1 else 0) + 1)) ≠ 0 := by
  decide +kernel

end OMA.P_oeis_a200918

theorem OMA.solution : type_of% @OMA.S_oeis_a200918.main := by
  have hM : 1006003 ^ 2 ∣ 3 ^ 1006003 - 3 := Nat.dvd_of_mod_eq_zero (by decide +kernel)
  refine ⟨hM, fun q hq hle => ?_⟩
  have h := OMA.P_oeis_a200918.certs q (Nat.lt_succ_of_le hle) hq
  exact OMA.P_oeis_a200918.exact_val _ _ _ _ hM hq.one_lt h.1 h.2
