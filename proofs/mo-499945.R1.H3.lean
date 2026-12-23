import OMAReductions.R_mo_499945_R1

namespace PolynomialComposition
open Polynomial
noncomputable section

/-- Two real polynomials of positive maximal degree m cannot have a nonzero
difference of cubes of degree at most m. The quadratic factor of the difference
has a positive coefficient in degree 2m. -/
theorem cubes_rigid (P Q : ℝ[X]) (hm : 0 < max P.natDegree Q.natDegree)
    (h : (P ^ 3 - Q ^ 3).natDegree ≤ max P.natDegree Q.natDegree) : P = Q := by
  let m := max P.natDegree Q.natDegree
  have hp : P.natDegree ≤ m := le_max_left _ _
  have hq : Q.natDegree ≤ m := le_max_right _ _
  have htop : P.coeff m ≠ 0 ∨ Q.coeff m ≠ 0 := by
    rcases le_total P.natDegree Q.natDegree with le | le
    · right
      have hmQ : m = Q.natDegree := max_eq_right le
      have hn : Q ≠ 0 := by intro hz; simp [hz] at hm le; omega
      rw [hmQ, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hn
    · left
      have hmP : m = P.natDegree := max_eq_left le
      have hn : P ≠ 0 := by intro hz; simp [hz] at hm le; omega
      rw [hmP, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hn
  let S := P * P + P * Q + Q * Q
  have hcoef : S.coeff (m + m) ≠ 0 := by
    simp only [S, coeff_add, coeff_mul_add_eq_of_natDegree_le hp hp,
      coeff_mul_add_eq_of_natDegree_le hp hq, coeff_mul_add_eq_of_natDegree_le hq hq]
    intro he
    rcases htop with hP | hQ
    · nlinarith [sq_pos_of_ne_zero hP, sq_nonneg (Q.coeff m), sq_nonneg (P.coeff m + Q.coeff m)]
    · nlinarith [sq_pos_of_ne_zero hQ, sq_nonneg (P.coeff m), sq_nonneg (P.coeff m + Q.coeff m)]
  have hs : S ≠ 0 := by intro hz; simp [hz] at hcoef
  by_contra hne
  have hf : P ^ 3 - Q ^ 3 = (P - Q) * S := by dsimp [S]; ring
  rw [hf, natDegree_mul (sub_ne_zero.mpr hne) hs] at h
  have hh := le_natDegree_of_ne_zero hcoef
  change _ ≤ m at h
  change 0 < m at hm
  omega

private def cubic (u v : ℝ) (P : ℝ[X]) := P ^ 3 + C u * P + C v

private lemma root_three (c : ℝ) : ∃ t : ℝ, t ^ 3 = c := by
  by_cases h : 0 ≤ c
  · exact ⟨_, Real.rpow_inv_natCast_pow h (by decide : (3 : ℕ) ≠ 0)⟩
  · have hh := Real.rpow_inv_natCast_pow (x := -c) (by linarith) (by decide : (3 : ℕ) ≠ 0)
    refine ⟨-((-c) ^ (3⁻¹ : ℝ)), ?_⟩
    calc
      _ = -(((-c) ^ (3⁻¹ : ℝ)) ^ 3) := by ring
      _ = c := by simpa using congrArg Neg.neg hh

private lemma cubic_degree (u v : ℝ) {P : ℝ[X]} (hd : 0 < P.natDegree) :
    (cubic u v P).natDegree = 3 * P.natDegree := by
  rw [cubic, natDegree_add_C, natDegree_add_eq_left_of_natDegree_lt]
  · simp [natDegree_pow]
  · have := natDegree_C_mul_le u P
    rw [natDegree_pow]
    omega

/-- If the constant term of a depressed cubic is nonzero, its values on two
nonconstant real polynomials can only be proportional when the inputs agree. -/
theorem cubic_proportional {u v c : ℝ} (hv : v ≠ 0) {P Q : ℝ[X]}
    (hP : 0 < P.natDegree) (hQ : Q.eval 1 ≠ Q.eval 0)
    (he : cubic u v P = C c * cubic u v Q) : P = Q := by
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul] at he
    have := cubic_degree u v hP
    rw [he, natDegree_zero] at this
    omega
  obtain ⟨t, ht⟩ := root_three c
  have ht0 : t ≠ 0 := by rintro rfl; norm_num at ht; exact hc ht.symm
  let T := C t * Q
  have hT : T.natDegree = Q.natDegree := natDegree_C_mul ht0
  have identity : P ^ 3 - T ^ 3 = C c * (C u * Q + C v) - (C u * P + C v) := by
    dsimp [cubic] at he
    simp only [T, mul_pow, ← map_pow, ht]
    linear_combination he
  have heq : P = T := by
    apply cubes_rigid
    · exact lt_of_lt_of_le hP (le_max_left _ _)
    · rw [identity, hT]
      apply (natDegree_sub_le ..).trans
      apply max_le
      · apply (natDegree_C_mul_le ..).trans
        rw [natDegree_add_C]
        exact (natDegree_C_mul_le ..).trans (le_max_right _ _)
      · rw [natDegree_add_C]
        exact (natDegree_C_mul_le ..).trans (le_max_left _ _)
  have lin : C (u * (t - c)) * Q + C (v * (1 - c)) = 0 := by
    rw [heq] at he
    simp only [cubic, T, mul_pow, ← map_pow, ht] at he
    simp only [map_mul, map_sub, map_one]
    linear_combination he
  have hvv (z : ℝ) : u * (t - c) * Q.eval z + v * (1 - c) = 0 := by
    simpa using congrArg (Polynomial.eval z) lin
  have hprod : u * (t - c) * (Q.eval 1 - Q.eval 0) = 0 := by
    linarith only [hvv 1, hvv 0]
  have hcoef := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hQ)
  have hc1 : c = 1 := by
    have h := hvv 0
    rw [hcoef, zero_mul, zero_add] at h
    linarith [(mul_eq_zero.mp h).resolve_left hv]
  have ht1 : t = 1 := by
    rw [hc1] at ht
    have hpos : 0 < t ^ 2 + t + 1 := by nlinarith [sq_nonneg (t + 1/2)]
    have hprod : (t - 1) * (t ^ 2 + t + 1) = 0 := by nlinarith only [ht]
    linarith [(mul_eq_zero.mp hprod).resolve_right hpos.ne']
  simpa [T, ht1] using heq

/-- Nonvanishing of this numerator means that the value of the cubic at its
inflection point is nonzero. -/
def openCondition : MvPolynomial (Fin 4) ℝ :=
  27 * MvPolynomial.X 0 * MvPolynomial.X 3 ^ 2 -
  9 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 +
  2 * MvPolynomial.X 2 ^ 3

lemma openCondition_ne : openCondition ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin 4 => (1 : ℝ))) h
  norm_num [openCondition] at he

/-- The nonempty Zariski-open set above certifies degree three for any pair
of one-variable inputs separated at one and nonconstant on the two endpoints. -/
theorem generic_cubic_pair (a : Fin 4 → ℝ) (ha : MvPolynomial.eval a openCondition ≠ 0)
    (h3 : a 3 ≠ 0) (q : Fin 2 → ℝ[X])
    (hi : Function.Injective (fun i => (q i).eval 1))
    (hd : ∀ i, (q i).eval 1 ≠ (q i).eval 0) :
    LinearIndependent ℝ fun i => aeval (q i) (∑ j : Fin 4, C (a j) * X ^ (j : ℕ)) := by
  let u := 9 * a 3 * a 1 - 3 * a 2 ^ 2
  let v := 27 * a 0 * a 3 ^ 2 - 9 * a 1 * a 2 * a 3 + 2 * a 2 ^ 3
  have hv : v ≠ 0 := by simpa [v, openCondition] using ha
  let P (i : Fin 2) := C (3 * a 3) * q i + C (a 2)
  let d : ℝ := 27 * (a 3) ^ 2
  have he (i : Fin 2) : C d * aeval (q i) (∑ j : Fin 4, C (a j) * X ^ (j : ℕ)) =
      cubic u v (P i) := by
    simp [Fin.sum_univ_succ, cubic, P, u, v, d, C_ofNat]
    ring
  have hpos (i : Fin 2) : 0 < (P i).natDegree := by
    dsimp only [P]
    rw [natDegree_add_C, natDegree_C_mul (mul_ne_zero (by norm_num) h3)]
    by_contra! h
    have hc := eq_C_of_natDegree_le_zero h
    exact hd i (by rw [hc]; simp)
  have heval (i : Fin 2) : (P i).eval 1 ≠ (P i).eval 0 := by
    simpa [P, h3] using hd i
  rw [linearIndependent_fin2]
  constructor
  · intro hz
    have hh := cubic_degree u v (hpos 1)
    rw [← he, hz, mul_zero, natDegree_zero] at hh
    have := hpos 1
    omega
  · intro c hh
    have heq : cubic u v (P 0) = C c * cubic u v (P 1) := by
      rw [← he, ← he]
      simp only [smul_eq_C_mul] at hh
      linear_combination -(C d) * hh
    have eq := cubic_proportional hv (hpos 0) (heval 1) heq
    have : (0 : Fin 2) = 1 := hi (by simpa [P, h3] using congrArg (Polynomial.eval 1) eq)
    exact (by decide : (0 : Fin 2) ≠ 1) this

end
end PolynomialComposition

open Polynomial PolynomialComposition in
theorem OMA.solution : OMA.R_mo_499945_R1.H3 := by
  refine ⟨PolynomialComposition.openCondition, PolynomialComposition.openCondition_ne, ?_⟩
  intro a ha h3 k hk hk2 q hi hd
  interval_cases k
  · rw [linearIndependent_unique_iff]
    let r : Fin 2 → ℝ[X] := ![q 0, q 0 + 1]
    have hri : Function.Injective (fun i => (r i).eval 1) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [r] at h ⊢ <;> linarith
    have hrd : ∀ i, (r i).eval 1 ≠ (r i).eval 0 := by
      intro i
      fin_cases i <;> simpa [r] using hd 0
    exact (generic_cubic_pair a ha h3 r hri hrd).ne_zero 0
  · exact generic_cubic_pair a ha h3 q hi hd

