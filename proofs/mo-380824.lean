import OMAStatements.S_mo_380824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380824.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ p _ _ x m
    have h : (1 + x) ^ (p ^ m) = 1 + x ^ (p ^ m) := by
      rw [add_pow_char_pow, one_pow]
    refine ⟨h, fun k hk hle => ?_⟩
    rw [h, pow_eq_zero_of_le hle hk, add_zero]
  · intro R _ x k hk
    have := mul_geom_sum (-x) k
    rw [neg_pow x k, hk, mul_zero] at this
    linear_combination (-1 : R) * this
  · intro A _ p m hp hc ha
    constructor
    · intro a b hab
      obtain ⟨r, hr⟩ := ha (a - b)
      have h1 : m • (a - b) = 0 := by
        rw [smul_sub]; exact sub_eq_zero.mpr hab
      have h2 : addOrderOf (a - b) ∣ 1 := by
        have := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero hr)
        rwa [Nat.Coprime.pow_right r hc] at this
      rw [Nat.dvd_one, AddMonoid.addOrderOf_eq_one_iff] at h2
      exact sub_eq_zero.mp h2
    · intro a
      obtain ⟨r, hr⟩ := ha a
      have hco : Nat.Coprime m (p ^ r) := Nat.Coprime.pow_right r hc
      have hb := Nat.gcd_eq_gcd_ab m (p ^ r)
      rw [hco] at hb
      refine ⟨Nat.gcdA m (p ^ r) • a, ?_⟩
      have h3 : ((p ^ r : ℕ) : ℤ) • a = 0 := by rw [natCast_zsmul]; exact hr
      show m • (Nat.gcdA m (p ^ r) • a) = a
      calc m • (Nat.gcdA m (p ^ r) • a)
          = ((m : ℤ) * Nat.gcdA m (p ^ r)) • a := by rw [mul_zsmul', natCast_zsmul]; exact (smul_comm _ _ _)
        _ = ((m : ℤ) * Nat.gcdA m (p ^ r) + Nat.gcdB m (p ^ r) * ((p ^ r : ℕ) : ℤ)) • a := by
            rw [add_zsmul, mul_zsmul (a := a) (Nat.gcdB m (p ^ r)), h3, smul_zero, add_zero]
        _ = a := by
            rw [mul_comm (Nat.gcdB _ _), ← hb]; simp
  · intro A M _ _ p f hM a ⟨r, hr⟩
    have : ∀ r : ℕ, ∀ y : M, (p ^ r) • y = 0 → y = 0 := by
      intro r
      induction r with
      | zero => intro y hy; simpa using hy
      | succ n ih =>
        intro y hy
        rw [pow_succ, mul_nsmul'] at hy
        exact hM y (ih _ hy)
    exact this r _ (by rw [← map_nsmul, hr, map_zero])
