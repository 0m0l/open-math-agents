import OMAStatements.S_mo_84152
import Mathlib

/-- Descent: an integer solution of `Y² = q X² + a N²` has `N = 0`. -/
theorem OMA.key84152 (q : ℕ) (hq : q.Prime) (a : ℤ)
    (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ (N : ℕ) (X Y : ℤ), Y ^ 2 = q * X ^ 2 + a * (N : ℤ) ^ 2 → N = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqi : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hq0 : (q : ℤ) ≠ 0 := hqi.ne_zero
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X Y h
    by_contra hN
    by_cases hdiv : q ∣ N
    · obtain ⟨N', rfl⟩ := hdiv
      push_cast at h
      have hY : (q : ℤ) ∣ Y := by
        refine hqi.dvd_of_dvd_pow (n := 2) ?_
        rw [h]
        exact ⟨X ^ 2 + a * q * (N' : ℤ) ^ 2, by ring⟩
      obtain ⟨Y', rfl⟩ := hY
      have h1 : (q : ℤ) * Y' ^ 2 = X ^ 2 + a * q * (N' : ℤ) ^ 2 := by
        apply mul_left_cancel₀ hq0
        linear_combination h
      have hX : (q : ℤ) ∣ X := by
        refine hqi.dvd_of_dvd_pow (n := 2) ?_
        exact ⟨Y' ^ 2 - a * (N' : ℤ) ^ 2, by linear_combination -h1⟩
      obtain ⟨X', rfl⟩ := hX
      have h2 : Y' ^ 2 = q * X' ^ 2 + a * (N' : ℤ) ^ 2 := by
        apply mul_left_cancel₀ hq0
        linear_combination h1
      have hN' : N' ≠ 0 := by
        rintro rfl
        exact hN (mul_zero q)
      have hlt : N' < q * N' := by
        have h2le := hq.two_le
        nlinarith [Nat.pos_of_ne_zero hN']
      exact hN' (ih N' hlt X' Y' h2)
    · apply ha
      have hNz : ((N : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact hdiv
      have h3 := congrArg (Int.cast : ℤ → ZMod q) h
      push_cast at h3
      rw [ZMod.natCast_self, zero_mul, zero_add] at h3
      refine ⟨(Y : ZMod q) * ((N : ℕ) : ZMod q)⁻¹, ?_⟩
      rw [mul_pow, h3, mul_assoc, ← mul_pow, mul_inv_cancel₀ hNz, one_pow, mul_one]

theorem OMA.rat84152 (q : ℕ) (hq : q.Prime) (a : ℤ)
    (ha : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) : ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a := by
  rintro ⟨x, y, h⟩
  refine absurd (OMA.key84152 q hq a ha (x.den * y.den) (x.num * y.den) (y.num * x.den) ?_)
    (Nat.mul_ne_zero x.den_nz y.den_nz)
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have h4 : (((y.num * x.den : ℤ) ^ 2 : ℤ) : ℚ)
      = ((q * (x.num * y.den) ^ 2 + a * ((x.den * y.den : ℕ) : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hx, hy]
    linear_combination (x.den : ℚ) ^ 2 * (y.den : ℚ) ^ 2 * h
  exact_mod_cast h4

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := by
  intro q a hq ha
  refine ⟨OMA.rat84152 q hq a ha, ?_⟩
  rintro ⟨x, y, h⟩
  exact OMA.rat84152 q hq a ha ⟨x ^ 2, y, by rw [h]; ring⟩
