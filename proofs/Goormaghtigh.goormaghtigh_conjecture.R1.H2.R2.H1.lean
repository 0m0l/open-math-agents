import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2

/-!
# Excluding equality between three and four repunit digits

Subtracting the common quadratic part gives two factors of a cube.
Their difference is coprime to the base, so both factors are cubes.
The gap between these cubes would have to be smaller than the sum
of the three terms in the difference-of-cubes factorization.
-/

private lemma cube_factors {a b y : ℕ} (h : a * b = y ^ 3) (hd : b = a + (2 * y + 1)) :
    ∃ u v : ℕ, a = u ^ 3 ∧ b = v ^ 3 ∧ y = u * v := by
  have hy : y.Coprime (2 * y + 1) := by
    rw [two_mul, add_assoc, Nat.coprime_self_add_right, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right y
  have hab : a.Coprime b := by
    rw [hd, Nat.coprime_self_add_right]
    exact Nat.Coprime.of_dvd_left ⟨b, h.symm⟩ (hy.pow_left 3)
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd a b) by change IsUnit (a.gcd b); rw [hab.gcd_eq_one]; exact isUnit_one) h
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd b a) by change IsUnit (b.gcd a); rw [hab.symm.gcd_eq_one]; exact isUnit_one)
    ((mul_comm b a).trans h)
  refine ⟨u, v, hu, hv, Nat.pow_left_injective (n := 3) (by decide) ?_⟩
  show y ^ 3 = (u * v) ^ 3
  rw [mul_pow, ← hu, ← hv, h]

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H2_R2.H1 := by
  intro x y hy _ hyx heq
  have hprod : (x - y) * (x + y + 1) = y ^ 3 := by
    have hxy : x - y + y = x := Nat.sub_add_cancel hyx.le
    nlinarith [congrArg (fun t : ℕ => t * (x + y + 1)) hxy]
  obtain ⟨u, v, hu, hv, huv⟩ := cube_factors hprod (by omega)
  have hlt : u < v := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have hgap : u ^ 3 + (u ^ 2 + u * v + v ^ 2) ≤ v ^ 3 := by
    have h := Nat.mul_le_mul_right (u ^ 2 + u * v + v ^ 2) (show u + 1 ≤ v from hlt)
    nlinarith only [h]
  have hsum : 3 * (u * v) ≤ u ^ 2 + u * v + v ^ 2 := by
    have h := Nat.mul_le_mul_right (v - u) hlt.le
    have hd : v - u + u = v := Nat.sub_add_cancel hlt.le
    nlinarith only [h, congrArg (fun t : ℕ => t * u) hd, congrArg (fun t : ℕ => t * v) hd]
  omega
