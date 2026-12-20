import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1

-- Proof of OpenQuantumProblem35.ame_8_4_open.R1.H1.R1.H1
-- Credit: @zebramaster

/-!
# Expansion of Ququart Weyl-Heisenberg Operators in the 2-Qubit Pauli Basis

We prove `OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H1`: every ququart Weyl-Heisenberg
operator `W_{a, b}` (`a, b : Fin 4`) expands as a complex linear combination of the 16 two-qubit
Pauli operators `E_{u, v}` (`u, v : Fin 4`), with `c 0 0 = 0` for `(a, b) ≠ (0, 0)` and
`c u v = 0` for `(u, v) ≠ (0, 0)` when `(a, b) = (0, 0)`.

The coefficients are given explicitly by the Hilbert-Schmidt inner product
`c u v = (1 / 4) * ∑ z : Fin 4, (if (z.1 + a.1) % 4 = xor2 z.1 u.1 then exp(2πi b z / 4) * (-1)^(v · z) else 0)`.
-/

namespace OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H1

open scoped BigOperators

private def xor2 (x u : Fin 4) : Fin 4 :=
  ⟨((x.1 / 2 + u.1 / 2) % 2) * 2 + (x.1 % 2 + u.1 % 2) % 2, by omega⟩

private def sign2 (v x : Fin 4) : ℂ :=
  (-1 : ℂ) ^ ((v.1 / 2) * (x.1 / 2) + (v.1 % 2) * (x.1 % 2))

private noncomputable def phase4 (b x : Fin 4) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((b.1 * x.1 : ℕ) : ℂ) / (4 : ℂ))

private def add4 (x a : Fin 4) : Fin 4 :=
  ⟨(x.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩

private lemma sum_sign2_eq (z x : Fin 4) :
    ∑ v : Fin 4, sign2 v z * sign2 v x = if z = x then (4 : ℂ) else 0 := by
  fin_cases z <;> fin_cases x <;>
    simp [Fin.sum_univ_four, sign2] <;> norm_num

private lemma xor2_self_cancel (x u y : Fin 4) :
    (y = xor2 x u) ↔ (u = xor2 x y) := by
  fin_cases x <;> fin_cases u <;> fin_cases y <;> decide

private lemma sum_phase4_eq_zero {b : Fin 4} (hb : b.1 ≠ 0) :
    ∑ z : Fin 4, phase4 b z = 0 := by
  have hi : Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I := by
    have h : 2 * Real.pi * Complex.I / 4 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hpow : ∀ z : Fin 4, phase4 b z = Complex.I ^ (b.1 * z.1) := by
    intro z
    unfold phase4
    have h : 2 * Real.pi * Complex.I * ((b.1 * z.1 : ℕ) : ℂ) / 4 =
        ((b.1 * z.1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 4) := by ring
    rw [h, Complex.exp_nat_mul, hi]
  simp only [hpow, Fin.sum_univ_four]
  fin_cases b
  · exact absurd rfl hb
  · norm_num [pow_succ, Complex.I_sq]
  · norm_num [pow_succ, Complex.I_sq]
  · norm_num [pow_succ, Complex.I_sq]

private lemma phase4_zero_left (z : Fin 4) : phase4 0 z = 1 := by
  simp [phase4]

private theorem expand_weyl (a b : Fin 4) :
    ∃ c : Fin 4 → Fin 4 → ℂ,
      ((a.1 ≠ 0 ∨ b.1 ≠ 0) → c 0 0 = 0) ∧
      (a.1 = 0 → b.1 = 0 → ∀ u v : Fin 4, (u.1 ≠ 0 ∨ v.1 ≠ 0) → c u v = 0) ∧
      ∀ x y : Fin 4,
        (if y = add4 x a then phase4 b x else 0) =
        ∑ u : Fin 4, ∑ v : Fin 4,
          c u v * (if y = xor2 x u then sign2 v x else 0) := by
  let c : Fin 4 → Fin 4 → ℂ := fun u v =>
    (1 / 4 : ℂ) * ∑ z : Fin 4,
      if add4 z a = xor2 z u then phase4 b z * sign2 v z else 0
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hab
    dsimp only [c]
    rcases hab with ha | hb
    · have hzero : ∀ z : Fin 4, add4 z a ≠ xor2 z 0 := by
        fin_cases a
        · exact absurd rfl ha
        · decide
        · decide
        · decide
      simp [hzero]
    · by_cases ha : a.1 = 0
      · have ha0 : a = 0 := Fin.ext ha
        subst ha0
        have hcond : ∀ z : Fin 4, add4 z 0 = xor2 z 0 := by decide
        have hs1 : ∀ z : Fin 4, sign2 0 z = 1 := by intro z; simp [sign2]
        simp only [hcond, hs1, mul_one, ↓reduceIte, sum_phase4_eq_zero hb, mul_zero]
      · have hzero : ∀ z : Fin 4, add4 z a ≠ xor2 z 0 := by
          fin_cases a
          · exact absurd rfl ha
          · decide
          · decide
          · decide
        simp [hzero]
  · intro ha hb u v huv
    have ha0 : a = 0 := Fin.ext ha
    have hb0 : b = 0 := Fin.ext hb
    subst ha0; subst hb0
    dsimp only [c]
    by_cases hu : u.1 = 0
    · have hu0 : u = 0 := Fin.ext hu
      subst hu0
      have hv : v.1 ≠ 0 := huv.resolve_left (by omega)
      have hcond : ∀ z : Fin 4, add4 z 0 = xor2 z 0 := by decide
      simp only [hcond, phase4_zero_left, one_mul, ↓reduceIte]
      have hsum0 : ∑ z : Fin 4, sign2 v z = 0 := by
        fin_cases v
        · exact absurd rfl hv
        · simp [Fin.sum_univ_four, sign2]
        · simp [Fin.sum_univ_four, sign2]
        · simp [Fin.sum_univ_four, sign2]
      rw [hsum0, mul_zero]
    · have hzero : ∀ z : Fin 4, add4 z 0 ≠ xor2 z u := by
        fin_cases u
        · exact absurd rfl hu
        · decide
        · decide
        · decide
      simp [hzero]
  · intro x y
    have hswap :
        ∑ u : Fin 4, ∑ v : Fin 4, c u v * (if y = xor2 x u then sign2 v x else 0) =
        ∑ v : Fin 4, c (xor2 x y) v * sign2 v x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have heq : ∀ u : Fin 4, (if y = xor2 x u then sign2 v x else 0) =
          (if u = xor2 x y then sign2 v x else 0) := by
        intro u
        by_cases h : y = xor2 x u
        · rw [if_pos h, if_pos ((xor2_self_cancel x u y).mp h)]
        · rw [if_neg h, if_neg (fun h' => h ((xor2_self_cancel x u y).mpr h'))]
      simp [heq]
    rw [hswap]
    dsimp only [c]
    have hpull :
        ∑ v : Fin 4, ((1 / 4 : ℂ) * ∑ z : Fin 4,
          if add4 z a = xor2 z (xor2 x y) then phase4 b z * sign2 v z else 0) * sign2 v x =
        (1 / 4 : ℂ) * ∑ z : Fin 4,
          (if add4 z a = xor2 z (xor2 x y) then phase4 b z else 0) *
            ∑ v : Fin 4, sign2 v z * sign2 v x := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h : add4 z a = xor2 z (xor2 x y)
      · simp [h, mul_assoc]
      · simp [h]
    rw [hpull]
    simp only [sum_sign2_eq]
    have hpick :
        (1 / 4 : ℂ) * ∑ z : Fin 4,
          (if add4 z a = xor2 z (xor2 x y) then phase4 b z else 0) *
            (if z = x then (4 : ℂ) else 0) =
        if add4 x a = xor2 x (xor2 x y) then phase4 b x else 0 := by
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hpick]
    have hcond_eq : (add4 x a = xor2 x (xor2 x y)) ↔ (y = add4 x a) := by
      fin_cases x <;> fin_cases a <;> fin_cases y <;> decide
    by_cases h : y = add4 x a
    · rw [if_pos h, if_pos (hcond_eq.mpr h)]
    · rw [if_neg h, if_neg (fun h' => h (hcond_eq.mp h'))]

end OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H1 := by
  intro a b
  exact OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H1.expand_weyl a b
