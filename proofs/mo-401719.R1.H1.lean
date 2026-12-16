import OMAReductions.R_mo_401719_R1

open Polynomial Filter Topology

theorem OMA.solution : OMA.R_mo_401719_R1.H1 := by
  intro a ha
  rw [irrational_iff_ne_rational]
  intro u v hv h
  have hu : u ≠ 0 := by
    rintro rfl
    simp at h
  have he : Complex.exp (a : ℂ) * (v : ℂ) = (u : ℂ) := by
    simpa using congrArg Complex.ofReal ((eq_div_iff (by exact_mod_cast hv)).mp h)
  -- At the root a of X - a, the approximation has an integral polynomial value.
  obtain ⟨c, approx⟩ := LindemannWeierstrass.exp_polynomial_approx
    (X - C a) (by simp [ha])
  have ht := ((FloorSemiring.tendsto_pow_div_factorial_atTop c).mul_const c).mul_const ‖(v : ℂ)‖
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (show 0 * c * ‖(v : ℂ)‖ < 1 by simp))
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (N + a.natAbs + u.natAbs + 1)
  obtain ⟨n, hn, g, _, hg⟩ := approx p (by simp; omega) prime
  have hr : (a : ℂ) ∈ (X - C a).aroots ℂ := by rw [aroots_X_sub_C]; simp
  have hg' : aeval (a : ℂ) g = ((g.eval a : ℤ) : ℂ) := by
    simpa using (aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) a g)
  have small : c ^ p / (Nat.factorial (p - 1) : ℝ) * ‖(v : ℂ)‖ < 1 := by
    have hpow : c ^ p = c ^ (p - 1) * c := by rw [← pow_succ, Nat.sub_add_cancel prime.pos]
    rw [hpow, mul_div_right_comm]
    exact hN (p - 1) (by omega)
  -- Clearing the denominator produces a nonzero integer of absolute value below one.
  have hne : n * u - (p : ℤ) * g.eval a * v ≠ 0 := by
    intro hz
    have hd : (p : ℤ) ∣ n * u := ⟨g.eval a * v, by rw [sub_eq_zero.mp hz, mul_assoc]⟩
    have hd' := ((Nat.prime_iff_prime_int.mp prime).dvd_or_dvd hd).resolve_left hn
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hu) (Int.natCast_dvd.mp hd')
    omega
  have bound := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hg hr) (norm_nonneg (v : ℂ))) small
  rw [← norm_mul, zsmul_eq_mul, nsmul_eq_mul, hg', sub_mul, mul_assoc, he] at bound
  have lower : 1 ≤ ‖((n * u - (p : ℤ) * g.eval a * v : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  push_cast at lower
  exact (not_lt_of_ge lower) bound
