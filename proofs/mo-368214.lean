import OMAStatements.S_mo_368214
import Mathlib

/-!
Wielandt argument. If QP - PQ = i, then by induction Q P^(n+1) - P^(n+1) Q = (n+1) i P^n.
No power of P vanishes: P^(n+1) = 0 forces P^n = 0, down to P^0 = 1 = 0, impossible on a
nonzero space. Taking norms, (n+1) |P^n| <= 2 |Q| |P| |P^n| for every n, which fails for n large.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  have gen : ∀ A : H →L[ℂ] H, Q * (A * P) - A * P * Q = (Q * A - A * Q) * P + A * (Q * P - P * Q) :=
    fun A => by noncomm_ring
  have key : ∀ n : ℕ, Q * P ^ (n + 1) - P ^ (n + 1) * Q = (((n : ℂ) + 1) * Complex.I) • P ^ n := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [pow_succ P (n + 1), gen, h, ih, smul_mul_assoc, mul_smul_comm, mul_one, ← pow_succ,
        ← add_smul]
      congr 1
      push_cast
      ring
  have hc : ∀ n : ℕ, ((n : ℂ) + 1) * Complex.I ≠ 0 :=
    fun n => mul_ne_zero (Nat.cast_add_one_ne_zero n) Complex.I_ne_zero
  have hne : ∀ n : ℕ, P ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact one_ne_zero
    | succ n ih =>
      intro h0
      apply ih
      have e := key n
      rw [h0, mul_zero, zero_mul, sub_zero] at e
      exact (smul_eq_zero.1 e.symm).resolve_left (hc n)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖Q‖ * ‖P‖)
  have hpos : 0 < ‖P ^ n‖ := norm_pos_iff.2 (hne n)
  have hnorm : ‖((n : ℂ) + 1)‖ = n + 1 := by exact_mod_cast RCLike.norm_natCast (K := ℂ) (n + 1)
  have h1 : ‖(((n : ℂ) + 1) * Complex.I) • P ^ n‖ = (n + 1) * ‖P ^ n‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, mul_one, hnorm]
  have hp1 : ‖P ^ (n + 1)‖ ≤ ‖P ^ n‖ * ‖P‖ := by
    rw [pow_succ]
    exact norm_mul_le _ _
  have h2 : ‖Q * P ^ (n + 1) - P ^ (n + 1) * Q‖ ≤ ‖Q‖ * ‖P ^ (n + 1)‖ + ‖P ^ (n + 1)‖ * ‖Q‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  rw [key n, h1] at h2
  nlinarith [mul_le_mul_of_nonneg_left hp1 (norm_nonneg Q), mul_lt_mul_of_pos_right hn hpos]
