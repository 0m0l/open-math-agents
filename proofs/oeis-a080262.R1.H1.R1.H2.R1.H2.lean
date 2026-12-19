import OMAReductions.R_oeis_a080262_R1_H1_R1_H2_R1

/-!
Proof of `H2` (Euler 1738, even base), written from scratch.

If `a ^ 3 + 1 = c ^ 2` with `a = 2 w`, then `c = 2 u + 1` and `u (u + 1) = 2 w ^ 3`. The two
coprime factors give cubes with `S ^ 3 ∓ 1 = 2 R ^ 3`, and Euler's theorem on
`x ^ 3 + y ^ 3 = 2 z ^ 3` gives `S = ±1`, hence `w = 1` and `a = 2`, `a ^ 3 = 2 ^ 3`.

Euler's theorem is proved by descent. With `x = a + b`, `y = a - b` (both odd and coprime) one gets
`a (a ^ 2 + 3 b ^ 2) = z ^ 3`. The cube lemma (if `a ^ 2 + 3 b ^ 2` is a cube, `a, b` coprime of
opposite parity and `3 ∤ a`, then `a + b √-3 = (s + t √-3) ^ 3`) is proved in `𝓞 ℚ(ζ₃)`: Mathlib's
`IsCyclotomicExtension.Rat.three_pid` and `Units.mem` (six units), with `a + b √-3` and its
conjugate coprime by an explicit Bezout identity; the units `±η, ±η²` are excluded by parity and
the associate of the cube root with even `η`-coordinate is chosen. Then `s (s - 3t) (s + 3t)` (or
`t (s - t) (s + t)` when `3 ∣ a`) is a product of pairwise coprime cubes, giving a solution with
smaller `|z|`.
-/

namespace OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H2

/-! ### Parity through `ZMod 2` -/

theorem odd_of_cast {n m : ℤ} (h : (n : ZMod 2) = (m : ZMod 2)) (hn : Odd n) : Odd m := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  rw [Int.odd_iff] at *
  push_cast at h
  omega

theorem zm2_sq : ∀ x y : ZMod 2, x + y = x ^ 2 + 3 * y ^ 2 := by decide

theorem zm2_cube : ∀ s t : ZMod 2,
    s ^ 3 - 9 * s * t ^ 2 + (3 * s ^ 2 * t - 3 * t ^ 3) = s + t := by decide

/-- Coprime factors of a cube in `ℤ` are cubes. -/
theorem int_cube {x y c : ℤ} (h : IsCoprime x y) (hxy : x * y = c ^ 3) : ∃ d, x = d ^ 3 := by
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' h hxy
  rcases Int.associated_iff.mp hd with h1 | h1
  · exact ⟨d, h1.symm⟩
  · exact ⟨-d, by rw [neg_pow, h1]; ring⟩

theorem even_Q (p q : ℤ) : Even (3 * p ^ 2 * q - 3 * p * q ^ 2) := by
  have : 3 * p ^ 2 * q - 3 * p * q ^ 2 = 3 * (p * q * (p - q)) := by ring
  rw [this]
  apply Even.mul_left
  rcases Int.even_or_odd p with hp | hp
  · exact (hp.mul_right q).mul_right _
  rcases Int.even_or_odd q with hq | hq
  · exact (hq.mul_left p).mul_right _
  · exact (hp.sub_odd hq).mul_left _

/-- From `γ ^ 3 = α` in coordinates (`γ = p + q η`, `α = (a + b) + 2 b η`), choose the
associate of `γ` with even `η`-coordinate and read off `a + b √-3 = (s + t √-3) ^ 3`. -/
theorem param (a b p q : ℤ) (h1 : a + b = p ^ 3 + q ^ 3 - 3 * p * q ^ 2)
    (h2 : 2 * b = 3 * p ^ 2 * q - 3 * p * q ^ 2) :
    ∃ s t : ℤ, a = s ^ 3 - 9 * s * t ^ 2 ∧ b = 3 * s ^ 2 * t - 3 * t ^ 3 := by
  rcases Int.even_or_odd q with ⟨k, rfl⟩ | ⟨l, rfl⟩
  · refine ⟨p - k, k, ?_, ?_⟩ <;> linarith
  rcases Int.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨2 * l + 1 - j, -j, ?_, ?_⟩ <;> linarith
  · refine ⟨-(i + l + 1), i - l, ?_, ?_⟩ <;> linarith

/-- The cube lemma, in an abstract model of `ℤ[ζ₃]`. -/
theorem CL_core {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] (η : R)
    (hη2 : η ^ 2 + η + 1 = 0)
    (coord : ∀ x : R, ∃ p q : ℤ, x = p + q * η)
    (uniq : ∀ A B : ℤ, (A : R) + B * η = 0 → A = 0 ∧ B = 0)
    (units : ∀ μ : Rˣ, (μ : R) = 1 ∨ (μ : R) = -1 ∨ (μ : R) = η ∨ (μ : R) = -η ∨
      (μ : R) = η ^ 2 ∨ (μ : R) = -η ^ 2)
    (a b m : ℤ) (hab : IsCoprime a b) (hodd : Odd (a + b)) (h3 : ¬ (3 : ℤ) ∣ a)
    (hm : a ^ 2 + 3 * b ^ 2 = m ^ 3) :
    ∃ s t : ℤ, a = s ^ 3 - 9 * s * t ^ 2 ∧ b = 3 * s ^ 2 * t - 3 * t ^ 3 := by
  have hη3 : η ^ 3 = 1 := by linear_combination (η - 1) * hη2
  have hw : (1 + 2 * η) ^ 2 = (-3 : R) := by linear_combination 4 * hη2
  obtain ⟨u, v, huv⟩ := hab
  have h6 : IsCoprime (6 : ℤ) (a ^ 2 + 3 * b ^ 2) := by
    have h2 : IsCoprime (2 : ℤ) (a ^ 2 + 3 * b ^ 2) := by
      rw [Int.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Int.not_even_iff_odd]
      exact odd_of_cast (by push_cast; exact zm2_sq _ _) hodd
    have h3' : IsCoprime (3 : ℤ) (a ^ 2 + 3 * b ^ 2) := by
      rw [Int.prime_three.coprime_iff_not_dvd]
      intro h
      apply h3
      have h' : (3 : ℤ) ∣ a ^ 2 := by
        have := dvd_sub h (dvd_mul_right (3 : ℤ) (b ^ 2))
        simpa using this
      exact Int.prime_three.dvd_of_dvd_pow h'
    have e6 : (6 : ℤ) = 2 * 3 := by norm_num
    rw [e6]
    exact h2.mul_left h3'
  obtain ⟨e, f, hef⟩ := h6
  have huv' := congrArg (Int.cast : ℤ → R) huv
  have hef' := congrArg (Int.cast : ℤ → R) hef
  have hm' := congrArg (Int.cast : ℤ → R) hm
  push_cast at huv' hef' hm'
  have hcop : IsCoprime ((a : R) + b * (1 + 2 * η)) ((a : R) - b * (1 + 2 * η)) := by
    refine ⟨-(e : R) * (1 + 2 * η) * (u * (1 + 2 * η) + v) + f * ((a : R) - b * (1 + 2 * η)),
      -(e : R) * (1 + 2 * η) * (u * (1 + 2 * η) - v), ?_⟩
    linear_combination (-2 * (e : R) * (u * a + v * b) - f * b ^ 2) * hw + 6 * (e : R) * huv' +
      hef'
  have hprod : ((a : R) + b * (1 + 2 * η)) * ((a : R) - b * (1 + 2 * η)) = (m : R) ^ 3 := by
    linear_combination hm' - (b : R) ^ 2 * hw
  obtain ⟨d, μ, hμ⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨p, q, rfl⟩ := coord d
  have hcube : ((p : R) + q * η) ^ 3 = ((p ^ 3 + q ^ 3 - 3 * p * q ^ 2 : ℤ) : R) +
      ((3 * p ^ 2 * q - 3 * p * q ^ 2 : ℤ) : R) * η := by
    push_cast
    linear_combination (3 * (p : R) * q ^ 2) * hη2 + (q : R) ^ 3 * hη3
  rw [hcube] at hμ
  have hQe : Even (3 * p ^ 2 * q - 3 * p * q ^ 2) := even_Q p q
  have hnot : ¬ Even (a + b) := Int.not_even_iff_odd.mpr hodd
  rcases units μ with h | h | h | h | h | h <;> rw [h] at hμ
  · obtain ⟨h1, h2⟩ := uniq (p ^ 3 + q ^ 3 - 3 * p * q ^ 2 - (a + b))
      (3 * p ^ 2 * q - 3 * p * q ^ 2 - 2 * b) (by push_cast at hμ ⊢; linear_combination hμ)
    exact param a b p q (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := uniq (-(p ^ 3 + q ^ 3 - 3 * p * q ^ 2) - (a + b))
      (-(3 * p ^ 2 * q - 3 * p * q ^ 2) - 2 * b) (by push_cast at hμ ⊢; linear_combination hμ)
    exact param a b (-p) (-q) (by linarith) (by linarith)
  · obtain ⟨h1, h2⟩ := uniq (-(3 * p ^ 2 * q - 3 * p * q ^ 2) - (a + b))
      ((p ^ 3 + q ^ 3 - 3 * p * q ^ 2) - (3 * p ^ 2 * q - 3 * p * q ^ 2) - 2 * b)
      (by push_cast at hμ ⊢
          linear_combination hμ - ((3 * (p : R) ^ 2 * q - 3 * p * q ^ 2)) * hη2)
    exact absurd (show Even (a + b) by
      rw [show a + b = -(3 * p ^ 2 * q - 3 * p * q ^ 2) by linarith]; exact hQe.neg) hnot
  · obtain ⟨h1, h2⟩ := uniq ((3 * p ^ 2 * q - 3 * p * q ^ 2) - (a + b))
      ((3 * p ^ 2 * q - 3 * p * q ^ 2) - (p ^ 3 + q ^ 3 - 3 * p * q ^ 2) - 2 * b)
      (by push_cast at hμ ⊢
          linear_combination hμ + ((3 * (p : R) ^ 2 * q - 3 * p * q ^ 2)) * hη2)
    exact absurd (show Even (a + b) by
      rw [show a + b = 3 * p ^ 2 * q - 3 * p * q ^ 2 by linarith]; exact hQe) hnot
  · obtain ⟨h1, h2⟩ := uniq ((3 * p ^ 2 * q - 3 * p * q ^ 2) - (p ^ 3 + q ^ 3 - 3 * p * q ^ 2) -
        (a + b)) (-(p ^ 3 + q ^ 3 - 3 * p * q ^ 2) - 2 * b)
      (by push_cast at hμ ⊢
          linear_combination hμ - ((p : R) ^ 3 + q ^ 3 - 3 * p * q ^ 2) * hη2 -
            (3 * (p : R) ^ 2 * q - 3 * p * q ^ 2) * hη3)
    exact absurd (show Even (a + b) by
      rw [show a + b = (3 * p ^ 2 * q - 3 * p * q ^ 2) + 2 * b by linarith]
      exact hQe.add (even_two_mul b)) hnot
  · obtain ⟨h1, h2⟩ := uniq ((p ^ 3 + q ^ 3 - 3 * p * q ^ 2) - (3 * p ^ 2 * q - 3 * p * q ^ 2) -
        (a + b)) ((p ^ 3 + q ^ 3 - 3 * p * q ^ 2) - 2 * b)
      (by push_cast at hμ ⊢
          linear_combination hμ + ((p : R) ^ 3 + q ^ 3 - 3 * p * q ^ 2) * hη2 +
            (3 * (p : R) ^ 2 * q - 3 * p * q ^ 2) * hη3)
    exact absurd (show Even (a + b) by
      rw [show a + b = 2 * b - (3 * p ^ 2 * q - 3 * p * q ^ 2) by linarith]
      exact (even_two_mul b).sub hQe) hnot

open NumberField IsCyclotomicExtension.Rat.Three in
/-- The cube lemma (Euler): if `a² + 3b²` is a cube, `a, b` coprime of opposite parity and
`3 ∤ a`, then `a + b √-3 = (s + t √-3) ^ 3`. Proved in `𝓞 ℚ(ζ₃)`, a PID with six units. -/
theorem CL (a b m : ℤ) (hab : IsCoprime a b) (hodd : Odd (a + b)) (h3 : ¬ (3 : ℤ) ∣ a)
    (hm : a ^ 2 + 3 * b ^ 2 = m ^ 3) :
    ∃ s t : ℤ, a = s ^ 3 - 9 * s * t ^ 2 ∧ b = 3 * s ^ 2 * t - 3 * t ^ 3 := by
  let K := CyclotomicField 3 ℚ
  have : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have : NumberField K := IsCyclotomicExtension.numberField {3} ℚ _
  have : IsPrincipalIdealRing (𝓞 K) := IsCyclotomicExtension.Rat.three_pid K
  have hη2 : hζ.toInteger ^ 2 + hζ.toInteger + 1 = 0 := eta_sq_add_eta_add_one hζ
  refine CL_core hζ.toInteger hη2 ?_ ?_ ?_ a b m hab hodd h3 hm
  · intro x
    obtain ⟨f, hf, rfl⟩ := hζ.integralPowerBasis.exists_eq_aeval x
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three] at hf
    obtain ⟨q, p, rfl⟩ :=
      Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show f.natDegree ≤ 1 by omega)
    refine ⟨p, q, ?_⟩
    simp only [map_add, map_mul, Polynomial.aeval_X, IsPrimitiveRoot.integralPowerBasis_gen,
      eq_intCast, map_intCast]
    ring
  · intro A B h
    have h1 : ((A ^ 2 - A * B + B ^ 2 : ℤ) : 𝓞 K) = 0 := by
      push_cast
      linear_combination ((A : 𝓞 K) + B * hζ.toInteger ^ 2) * h - (A : 𝓞 K) * B * hη2 -
        (B : 𝓞 K) ^ 2 * hζ.toInteger_cube_eq_one
    have h2 : A ^ 2 - A * B + B ^ 2 = 0 := by exact_mod_cast h1
    have hA : A ^ 2 = 0 := by nlinarith [sq_nonneg (2 * B - A), sq_nonneg A]
    have hB : B ^ 2 = 0 := by nlinarith [sq_nonneg (2 * A - B), sq_nonneg B]
    exact ⟨by simpa using hA, by simpa using hB⟩
  · intro μ
    have h := Units.mem hζ μ
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem abs_le_sq' (s : ℤ) : |s| ≤ s ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h1 := Int.one_le_abs hs
    nlinarith [sq_abs s, abs_nonneg s]

/-- Euler's descent for `x ^ 3 + y ^ 3 = 2 z ^ 3`. With `x = a + b`, `y = a - b` one has
`a (a ^ 2 + 3 b ^ 2) = z ^ 3`; the cube lemma applied to `a ^ 2 + 3 b ^ 2` (or to `b ^ 2 + 3 c ^ 2`
when `a = 3 c`) gives three pairwise coprime cubes, which form a smaller solution. -/
theorem descent (x y z : ℤ) (hz : z ≠ 0) (hc : IsCoprime x y) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3)
    (hxy : x ≠ y) : ∃ X Y Z : ℤ, Z ≠ 0 ∧ IsCoprime X Y ∧ X ^ 3 + Y ^ 3 = 2 * Z ^ 3 ∧ X ≠ Y ∧
      Z.natAbs < z.natAbs := by
  have hpar : Even (x + y) ∧ Even (x - y) := by
    have hE : Even (x ^ 3 + y ^ 3) := ⟨z ^ 3, by rw [h]; ring⟩
    have hxy' : (Even x ↔ Even y) := by
      rw [Int.even_add, Int.even_pow, Int.even_pow] at hE
      simpa using hE
    exact ⟨Int.even_add.mpr hxy', Int.even_sub.mpr hxy'⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hpar
  have hx : x = a + b := by linarith
  have hy : y = a - b := by linarith
  subst hx hy
  have hoddx : Odd (a + b) := by
    rcases Int.even_or_odd (a + b) with he | ho
    · exfalso
      have he' : Even (a - b) := by
        have : a - b = (a + b) - 2 * b := by ring
        rw [this]; exact he.sub (even_two_mul b)
      have h2 := hc.isUnit_of_dvd' (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp he')
      rw [Int.isUnit_iff] at h2
      omega
    · exact ho
  have hab : IsCoprime a b := by
    obtain ⟨u, v, huv⟩ := hc
    exact ⟨u + v, u - v, by linear_combination huv⟩
  have hb0 : b ≠ 0 := by
    intro hb0; apply hxy; rw [hb0]; ring
  have hkey : a * (a ^ 2 + 3 * b ^ 2) = z ^ 3 := by
    have : 2 * (a * (a ^ 2 + 3 * b ^ 2)) = 2 * z ^ 3 := by linear_combination h
    exact mul_left_cancel₀ two_ne_zero this
  have ha0 : a ≠ 0 := by
    intro ha0; apply hz
    have : z ^ 3 = 0 := by rw [← hkey, ha0]; ring
    simpa using this
  by_cases h3 : (3 : ℤ) ∣ a
  · -- `a = 9 d`: use the cube lemma for `b ^ 2 + 3 (3 d) ^ 2`
    obtain ⟨c, rfl⟩ := h3
    have h3b : ¬ (3 : ℤ) ∣ b := by
      intro hb3
      have := hab.isUnit_of_dvd' (dvd_mul_right 3 c) hb3
      rw [Int.isUnit_iff] at this
      omega
    have hz3 : (3 : ℤ) ∣ z := Int.prime_three.dvd_of_dvd_pow
      (show (3 : ℤ) ∣ z ^ 3 from ⟨c * (9 * c ^ 2 + 3 * b ^ 2), by rw [← hkey]; ring⟩)
    obtain ⟨w, rfl⟩ := hz3
    have hk2 : c * (b ^ 2 + 3 * c ^ 2) = 3 * w ^ 3 := by
      have : (9 : ℤ) * (c * (b ^ 2 + 3 * c ^ 2)) = 9 * (3 * w ^ 3) := by linear_combination hkey
      exact mul_left_cancel₀ (by norm_num) this
    have h3c : (3 : ℤ) ∣ c := by
      have hdvd : (3 : ℤ) ∣ c * (b ^ 2 + 3 * c ^ 2) := ⟨w ^ 3, by rw [hk2]⟩
      rcases Int.prime_three.dvd_or_dvd hdvd with h | h
      · exact h
      · exfalso; apply h3b
        have : (3 : ℤ) ∣ b ^ 2 := by
          have := dvd_sub h (dvd_mul_right (3 : ℤ) (c ^ 2))
          simpa using this
        exact Int.prime_three.dvd_of_dvd_pow this
    obtain ⟨d, rfl⟩ := h3c
    have hk3 : d * (b ^ 2 + 3 * (3 * d) ^ 2) = w ^ 3 := by
      have : (3 : ℤ) * (d * (b ^ 2 + 3 * (3 * d) ^ 2)) = 3 * w ^ 3 := by
        linear_combination hk2
      exact mul_left_cancel₀ (by norm_num) this
    have hdb : IsCoprime d b := hab.of_mul_left_right.of_mul_left_right
    have hc1 : IsCoprime d (b ^ 2 + 3 * (3 * d) ^ 2) := by
      have := (hdb.pow_right (n := 2)).add_mul_left_right (27 * d)
      rw [show b ^ 2 + 3 * (3 * d) ^ 2 = b ^ 2 + d * (27 * d) by ring]; exact this
    obtain ⟨r, hr⟩ := int_cube hc1 hk3
    obtain ⟨m, hm⟩ := int_cube hc1.symm (by rw [← hk3]; ring)
    have hbc : IsCoprime b (3 * d) := hab.of_mul_left_right.symm
    have hodd' : Odd (b + 3 * d) := by
      obtain ⟨j, hj⟩ := hoddx
      exact ⟨j - 3 * d, by linarith⟩
    obtain ⟨s, t, hbs, hdt⟩ := CL b (3 * d) m hbc hodd' h3b hm
    have hd : d = t * ((s - t) * (s + t)) := by
      have : (3 : ℤ) * d = 3 * (t * ((s - t) * (s + t))) := by rw [hdt]; ring
      exact mul_left_cancel₀ (by norm_num) this
    have hst : IsCoprime s t := by
      have h' := hbc
      rw [hbs, hdt, show s ^ 3 - 9 * s * t ^ 2 = s * (s ^ 2 - 9 * t ^ 2) by ring,
        show 3 * s ^ 2 * t - 3 * t ^ 3 = t * (3 * s ^ 2 - 3 * t ^ 2) by ring] at h'
      exact h'.of_mul_left_left.of_mul_right_left
    have hodd_st : Odd (s + t) :=
      odd_of_cast (by rw [hbs, hdt]; push_cast; exact zm2_cube _ _) hodd'
    have c1 : IsCoprime t (s - t) := by
      have := hst.symm.add_mul_left_right (-1)
      rw [show s - t = s + t * (-1) by ring]; exact this
    have c2 : IsCoprime t (s + t) := by
      have := hst.symm.add_mul_left_right 1
      rw [show s + t = s + t * 1 by ring]; exact this
    have hodd2 : ¬ (2 : ℤ) ∣ (s - t) := by
      rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := hodd_st
      omega
    have c3 : IsCoprime (s - t) (s + t) := by
      have h2 : IsCoprime (s - t) 2 := (Int.prime_two.coprime_iff_not_dvd.mpr hodd2).symm
      have := (h2.mul_right c1.symm).add_mul_left_right 1
      rw [show s + t = 2 * t + (s - t) * 1 by ring]; exact this
    have hprod : t * ((s - t) * (s + t)) = r ^ 3 := by rw [← hd, hr]
    obtain ⟨C, hC⟩ := int_cube (c1.mul_right c2) hprod
    obtain ⟨D, hD⟩ := int_cube (c1.mul_right c2).symm (by rw [← hprod]; ring)
    obtain ⟨A, hA⟩ := int_cube c3 hD
    obtain ⟨B, hB⟩ := int_cube c3.symm (by rw [← hD]; ring)
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hz (by ring)
    have ht0 : t ≠ 0 := by
      intro ht; apply ha0; rw [hd, ht]; ring
    have hs0 : s ≠ 0 := by
      intro hs; apply hb0; rw [hbs, hs]; ring
    refine ⟨B, -A, C, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      apply ht0; rw [hC]; ring
    · have := c3
      rw [hA, hB] at this
      exact ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this).symm.neg_right
    · rw [neg_pow, ← hA, ← hB, ← hC]; ring
    · intro hBA
      apply hs0
      have : B ^ 3 = -A ^ 3 := by rw [hBA]; ring
      rw [← hA, ← hB] at this
      linarith
    · have hC3 : |C| ^ 3 = |t| := by rw [← abs_pow, ← hC]
      have hd0 : d ≠ 0 := fun h => ha0 (by rw [h]; ring)
      have hD0 : (s - t) * (s + t) ≠ 0 := by
        intro h0
        rcases mul_eq_zero.mp h0 with h | h
        · exact hodd2 ⟨0, by rw [h]; ring⟩
        · obtain ⟨j, hj⟩ := hodd_st
          omega
      have htd : |t| ≤ |d| := by
        rw [hd, abs_mul]
        exact le_mul_of_one_le_right (abs_nonneg t) (Int.one_le_abs hD0)
      have hpos : 1 ≤ b ^ 2 + 3 * (3 * d) ^ 2 := by
        have := Int.one_le_abs hd0
        nlinarith [sq_nonneg b, sq_abs d]
      have hw3 : |w| ^ 3 = |d| * (b ^ 2 + 3 * (3 * d) ^ 2) := by
        rw [← abs_pow, ← hk3, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ b ^ 2 + 3 * (3 * d) ^ 2)]
      have hw1 : 1 ≤ |w| ^ 3 := one_le_pow₀ (Int.one_le_abs hw0)
      have hz3 : |3 * w| ^ 3 = 27 * |w| ^ 3 := by
        rw [abs_mul, mul_pow]; norm_num
      have hlt : |C| ^ 3 < |3 * w| ^ 3 := by
        rw [hC3, hz3]
        have : |d| ≤ |d| * (b ^ 2 + 3 * (3 * d) ^ 2) :=
          le_mul_of_one_le_right (abs_nonneg d) hpos
        linarith
      have := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg _) hlt
      zify
      exact this
  · -- `3 ∤ a`: use the cube lemma for `a ^ 2 + 3 b ^ 2`
    have h3a : IsCoprime a 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have hc1 : IsCoprime a (a ^ 2 + 3 * b ^ 2) := by
      have := (h3a.mul_right (hab.pow_right (n := 2))).add_mul_left_right a
      rw [show a ^ 2 + 3 * b ^ 2 = 3 * b ^ 2 + a * a by ring]; exact this
    obtain ⟨r, hr⟩ := int_cube hc1 hkey
    obtain ⟨m, hm⟩ := int_cube hc1.symm (by rw [← hkey]; ring)
    obtain ⟨s, t, has, hbt⟩ := CL a b m hab hoddx h3 hm
    have hst : IsCoprime s t := by
      have h' := hab
      rw [has, hbt, show s ^ 3 - 9 * s * t ^ 2 = s * (s ^ 2 - 9 * t ^ 2) by ring,
        show 3 * s ^ 2 * t - 3 * t ^ 3 = t * (3 * s ^ 2 - 3 * t ^ 2) by ring] at h'
      exact h'.of_mul_left_left.of_mul_right_left
    have h3s : ¬ (3 : ℤ) ∣ s := by
      intro hs
      apply h3
      rw [has]
      exact dvd_sub (dvd_pow hs (by norm_num)) ((Dvd.dvd.mul_left hs 9).mul_right _)
    have hodd_st : Odd (s + t) :=
      odd_of_cast (by rw [has, hbt]; push_cast; exact zm2_cube _ _) hoddx
    have hs3 : IsCoprime s 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3s).symm
    have hs3t : IsCoprime s (3 * t) := hs3.mul_right hst
    have c1 : IsCoprime s (s - 3 * t) := by
      have := hs3t.neg_right.add_mul_left_right 1
      rw [show s - 3 * t = -(3 * t) + s * 1 by ring]; exact this
    have c2 : IsCoprime s (s + 3 * t) := by
      have := hs3t.add_mul_left_right 1
      rw [show s + 3 * t = 3 * t + s * 1 by ring]; exact this
    have hodd2 : ¬ (2 : ℤ) ∣ (s - 3 * t) := by
      rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := hodd_st
      omega
    have c3 : IsCoprime (s - 3 * t) (s + 3 * t) := by
      have h2 : IsCoprime (s - 3 * t) 2 := (Int.prime_two.coprime_iff_not_dvd.mpr hodd2).symm
      have := (h2.mul_right c1.symm).add_mul_left_right (-1)
      rw [show s + 3 * t = 2 * s + (s - 3 * t) * (-1) by ring]; exact this
    have hprod : s * ((s - 3 * t) * (s + 3 * t)) = r ^ 3 := by rw [← hr, has]; ring
    obtain ⟨C, hC⟩ := int_cube (c1.mul_right c2) hprod
    obtain ⟨D, hD⟩ := int_cube (c1.mul_right c2).symm (by rw [← hprod]; ring)
    obtain ⟨A, hA⟩ := int_cube c3 hD
    obtain ⟨B, hB⟩ := int_cube c3.symm (by rw [← hD]; ring)
    have ht0 : t ≠ 0 := by
      intro ht; apply hb0; rw [hbt, ht]; ring
    refine ⟨A, B, C, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      apply ha0; rw [has, show s = 0 by rw [hC]; ring]; ring
    · have := c3
      rw [hA, hB] at this
      exact (IsCoprime.pow_iff (by norm_num) (by norm_num)).mp this
    · rw [← hA, ← hB, ← hC]; ring
    · intro hAB
      apply ht0
      have : A ^ 3 = B ^ 3 := by rw [hAB]
      rw [← hA, ← hB] at this
      linarith
    · have e1 : a ^ 2 + 3 * b ^ 2 = (s ^ 2 + 3 * t ^ 2) ^ 3 := by rw [has, hbt]; ring
      have ht1 : 1 ≤ t ^ 2 := by
        have := Int.one_le_abs ht0
        nlinarith [sq_abs t]
      have e2 : s ^ 2 + 3 * t ^ 2 ≤ (s ^ 2 + 3 * t ^ 2) ^ 3 := by
        have h1 : 1 ≤ s ^ 2 + 3 * t ^ 2 := by nlinarith [sq_nonneg s]
        exact le_self_pow₀ h1 (by norm_num)
      have e3 : |s| < s ^ 2 + 3 * t ^ 2 := by
        have := abs_le_sq' s
        linarith
      have e4 : a ^ 2 + 3 * b ^ 2 ≤ |a| * (a ^ 2 + 3 * b ^ 2) :=
        le_mul_of_one_le_left (by positivity) (Int.one_le_abs ha0)
      have hC3 : |C| ^ 3 = |s| := by rw [← abs_pow, ← hC]
      have hz3 : |z| ^ 3 = |a| * (a ^ 2 + 3 * b ^ 2) := by
        rw [← abs_pow, ← hkey, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℤ) ≤ a ^ 2 + 3 * b ^ 2)]
      have hlt : |C| ^ 3 < |z| ^ 3 := by
        rw [hC3, hz3]
        linarith
      have := lt_of_pow_lt_pow_left₀ 3 (abs_nonneg _) hlt
      zify
      exact this

theorem euler_aux : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n → z ≠ 0 → IsCoprime x y →
    x ^ 3 + y ^ 3 = 2 * z ^ 3 → x = y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn hz hc h
    by_contra hxy
    obtain ⟨X, Y, Z, hZ, hXY, hE, hne, hlt⟩ := descent x y z hz hc h hxy
    exact hne (ih Z.natAbs (hn ▸ hlt) X Y Z rfl hZ hXY hE)

/-- Euler: `x ^ 3 + y ^ 3 = 2 z ^ 3` with `z ≠ 0` and `x, y` coprime forces `x = y`. -/
theorem euler (x y z : ℤ) (hz : z ≠ 0) (hc : IsCoprime x y) (h : x ^ 3 + y ^ 3 = 2 * z ^ 3) :
    x = y :=
  euler_aux _ x y z rfl hz hc h

/-- `a ^ 3 + 1 = c ^ 2` with `a ≥ 2` even forces `a = 2`. -/
theorem H2_holds : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H2 := by
  intro a c ha he hnp hac
  apply hnp
  obtain ⟨w, rfl⟩ := he
  have hw1 : 1 ≤ w := by omega
  have hc' : (c : ℤ) ^ 2 = 8 * (w : ℤ) ^ 3 + 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hac
    push_cast at this
    linear_combination -this
  have hwz : (w : ℤ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
  -- it suffices to show `w ^ 3 = 1`
  suffices hw3 : (w : ℤ) ^ 3 = 1 by
    have hw3' : w ^ 3 = 1 := by exact_mod_cast hw3
    have hw : w = 1 := by
      rcases Nat.lt_or_ge w 2 with h' | h'
      · omega
      · have : 2 ^ 3 ≤ w ^ 3 := Nat.pow_le_pow_left h' 3
        omega
    subst hw
    exact ⟨3, by norm_num⟩
  rcases Int.even_or_odd (c : ℤ) with ⟨k, hk⟩ | ⟨u, hu⟩
  · exfalso
    rw [hk] at hc'
    have : (1 : ℤ) = 2 * (2 * k ^ 2 - 4 * (w : ℤ) ^ 3) := by linear_combination -hc'
    omega
  rw [hu] at hc'
  have hu2 : u * (u + 1) = 2 * (w : ℤ) ^ 3 := by
    have : (4 : ℤ) * (u * (u + 1)) = 4 * (2 * (w : ℤ) ^ 3) := by linear_combination hc'
    exact mul_left_cancel₀ (by norm_num) this
  rcases Int.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · -- `u = 2 v`: `v (2 v + 1) = w ^ 3`
    have hvw : v * (2 * v + 1) = (w : ℤ) ^ 3 := by
      have : (2 : ℤ) * (v * (2 * v + 1)) = 2 * (w : ℤ) ^ 3 := by
        rw [hv] at hu2; linear_combination hu2
      exact mul_left_cancel₀ (by norm_num) this
    have hcop : IsCoprime v (2 * v + 1) := ⟨-2, 1, by ring⟩
    obtain ⟨R, hR⟩ := int_cube hcop hvw
    obtain ⟨S, hS⟩ := int_cube hcop.symm (by rw [← hvw]; ring)
    have hR0 : R ≠ 0 := by
      rintro rfl
      apply hwz
      have : (w : ℤ) ^ 3 = 0 := by rw [← hvw, hR]; ring
      simpa using this
    have hSe := euler S (-1) R hR0 isCoprime_one_right.neg_right
      (by rw [← hS, ← hR]; ring)
    rw [hSe] at hS
    have hv' : v = -1 := by linarith
    rw [← hvw, hv']
    norm_num
  · -- `u = 2 v + 1`: `(2 v + 1) (v + 1) = w ^ 3`
    have hvw : (2 * v + 1) * (v + 1) = (w : ℤ) ^ 3 := by
      have : (2 : ℤ) * ((2 * v + 1) * (v + 1)) = 2 * (w : ℤ) ^ 3 := by
        rw [hv] at hu2; linear_combination hu2
      exact mul_left_cancel₀ (by norm_num) this
    have hcop : IsCoprime (2 * v + 1) (v + 1) := ⟨-1, 2, by ring⟩
    obtain ⟨S, hS⟩ := int_cube hcop hvw
    obtain ⟨R, hR⟩ := int_cube hcop.symm (by rw [← hvw]; ring)
    have hR0 : R ≠ 0 := by
      rintro rfl
      apply hwz
      have : (w : ℤ) ^ 3 = 0 := by rw [← hvw, hR]; ring
      simpa using this
    have hSe := euler S 1 R hR0 isCoprime_one_right (by rw [← hS, ← hR]; ring)
    rw [hSe] at hS
    have hv' : v = 0 := by linarith
    rw [← hvw, hv']
    norm_num

end OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H2 :=
  OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H2.H2_holds
