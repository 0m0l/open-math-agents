import OMAStatements.S_mo_514613

/-!
Credit: @bigdegenenergy.

The finite step uses a single modulus so it can be certified by finite-field
elimination. Its determinants are reductions of integer determinants, not
reductions of rational numbers. The complementary step concerns sizes above 100
and does not impose a modular nonvanishing condition on those sizes.
-/

namespace OMA.R_mo_514613_R3

/-- Finite certificate: the prime-difference matrices in sizes 4 through 100
have nonzero determinant modulo 65521. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 100 →
    (Matrix.of (fun i j : Fin n =>
      if (Int.natAbs ((i : ℤ) - (j : ℤ))).Prime then 1 else 0) :
        Matrix (Fin n) (Fin n) (ZMod 65521)).det ≠ 0

/-- The complementary rational nonsingularity problem beyond the certified range. -/
def H2 : Prop :=
  ∀ n : ℕ, 101 ≤ n → (OMA.S_mo_514613.A n).det ≠ 0

private theorem cast_prime_difference_det (R : Type*) [CommRing R] (n : ℕ) :
    (((Matrix.of (fun i j : Fin n =>
      if (Int.natAbs ((i : ℤ) - (j : ℤ))).Prime then 1 else 0) :
        Matrix (Fin n) (Fin n) ℤ).det : ℤ) : R) =
    (Matrix.of (fun i j : Fin n =>
      if (Int.natAbs ((i : ℤ) - (j : ℤ))).Prime then 1 else 0) :
        Matrix (Fin n) (Fin n) R).det := by
  rw [Int.cast_det]
  congr 1
  ext i j
  by_cases h : (Int.natAbs ((i : ℤ) - (j : ℤ))).Prime <;>
    simp [h, Matrix.map_apply, Matrix.of_apply]

theorem main : H1 → H2 → type_of% @OMA.S_mo_514613.main := by
  intro hfinite hlarge n hn
  by_cases h100 : n ≤ 100
  · intro hz
    have hQ := cast_prime_difference_det ℚ n
    change _ = (OMA.S_mo_514613.A n).det at hQ
    rw [hz] at hQ
    have hZ := (Int.cast_eq_zero.mp hQ)
    apply hfinite n hn h100
    rw [← cast_prime_difference_det (ZMod 65521) n, hZ, Int.cast_zero]
  · exact hlarge n (by omega)

end OMA.R_mo_514613_R3
