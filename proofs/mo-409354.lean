import OMAStatements.S_mo_409354
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace OMA.Mo409354

private theorem cubic (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hab : a * b < c) :
    ∃ z : ℂ, z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 ∧ 0 < z.re := by
  let f (x : ℝ) := x ^ 3 + a * x ^ 2 + b * x + c
  let T := a + |b| + c + 1
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg b]
  have hTa : 0 ≤ T - a := by dsimp [T]; linarith [abs_nonneg b]
  have hB : c + 1 ≤ T * (T - a) + b := by
    have h := mul_nonneg (show 0 ≤ T - 1 by linarith) hTa
    have h' : c + 1 ≤ T - a + b := by dsimp [T]; linarith [neg_abs_le b]
    nlinarith only [h, h']
  have hneg : f (-T) ≤ 0 := by
    have h := mul_nonneg (show 0 ≤ T - 1 by linarith)
      (show 0 ≤ T * (T - a) + b by linarith)
    dsimp [f]
    nlinarith only [h, hB]
  have hpos : 0 ≤ f (-a) := by dsimp [f]; nlinarith only [hab]
  have hcont : Continuous f := by fun_prop
  obtain ⟨t, ht, hzero⟩ :=
    intermediate_value_Icc (show -T ≤ -a by linarith) hcont.continuousOn ⟨hneg, hpos⟩
  have hta : t < -a := by
    refine lt_of_le_of_ne ht.2 ?_
    intro he
    rw [he] at hzero
    dsimp [f] at hzero
    nlinarith only [hab, hzero]
  have hz : (t : ℂ) ^ 3 + (a : ℂ) * (t : ℂ) ^ 2 +
      (b : ℂ) * (t : ℂ) + (c : ℂ) = 0 := by
    exact_mod_cast hzero
  let B : ℂ := (a : ℂ) + (t : ℂ)
  let C : ℂ := (b : ℂ) + (t : ℂ) * B
  have hfactor (z : ℂ) (hq : z ^ 2 + B * z + C = 0) :
      z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 := by
    dsimp [C, B] at hq
    linear_combination ((z - (t : ℂ)) * hq) + hz
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 - 4 * C) (by decide : 0 < (2 : ℕ))
  let u := (-B + d) / 2
  let v := (-B - d) / 2
  have hu : u ^ 2 + B * u + C = 0 := by
    dsimp [u]
    linear_combination hd / 4
  have hv : v ^ 2 + B * v + C = 0 := by
    dsimp [v]
    linear_combination hd / 4
  have hs : u + v = -B := by dsimp [u, v]; ring
  have hsre : u.re + v.re = -(a + t) := by
    simpa [B] using congrArg Complex.re hs
  by_cases h : 0 < u.re
  · exact ⟨u, hfactor u hu, h⟩
  · exact ⟨v, hfactor v hv, by linarith⟩

private theorem charDet (k r σ : ℝ) (lam : ℂ) :
    Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        OMA.S_mo_409354.jacobianAtZero k r σ) =
      (lam + 1) * (lam ^ 3 + (σ + 1 : ℂ) * lam ^ 2 +
        (σ * (1 + k - r) : ℂ) * lam + (σ * k : ℂ)) := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    !![lam, -1, 0, 0;
       (σ * k : ℂ), lam + σ, -(σ : ℂ), 0;
       0, -(r : ℂ), lam + 1, 0;
       0, 0, 0, lam + 1]
  have hA : lam • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      OMA.S_mo_409354.jacobianAtZero k r σ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, OMA.S_mo_409354.jacobianAtZero, Matrix.one_apply, sub_eq_add_neg]
  have h0 : A (Fin.last 3) 0 = 0 := rfl
  have h1 : A (Fin.last 3) 1 = 0 := rfl
  have h2 : A (Fin.last 3) 2 = 0 := rfl
  have h3 : A (Fin.last 3) 3 = lam + 1 := rfl
  have hm : A.submatrix (Fin.last 3).succAbove (3 : Fin 4).succAbove =
      !![lam, -1, 0;
         (σ * k : ℂ), lam + σ, -(σ : ℂ);
         0, -(r : ℂ), lam + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hA, Matrix.det_succ_row A (Fin.last 3), Fin.sum_univ_four]
  simp only [h0, h1, h2, h3, mul_zero, zero_mul, zero_add, hm]
  rw [Matrix.det_fin_three]
  change (-1 : ℂ) ^ 6 * (lam + 1) *
    (lam * (lam + σ) * (lam + 1) - lam * (-↑σ) * (-↑r) -
      (-1) * (↑σ * ↑k) * (lam + 1) + (-1) * (-↑σ) * 0 +
      0 * (↑σ * ↑k) * (-↑r) - 0 * (lam + σ) * 0) = _
  ring

end OMA.Mo409354

theorem OMA.solution : type_of% @OMA.S_mo_409354.main := by
  intro k r σ hk hr hσ
  refine ⟨?_, OMA.Mo409354.charDet k r σ, ?_⟩
  · intro x X Y Z
    constructor
    · rintro ⟨rfl, h₂, h₃, h₄⟩
      have hy : Y = 0 := by simpa using h₃
      have hz : Z = 0 := by simpa using h₄
      have hx : x = 0 := by
        have h := (mul_eq_zero.mp h₂).resolve_left (ne_of_gt hσ)
        rw [hy] at h
        have h' : k * x = 0 := by simpa using h
        exact (mul_eq_zero.mp h').resolve_left (ne_of_gt hk)
      exact ⟨hx, rfl, hy, hz⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp
  · intro h
    have ha : 0 < σ + 1 := by positivity
    have hab : (σ + 1) * (σ * (1 + k - r)) < σ * k := by
      have h' : 1 + k - r < k / (σ + 1) := by linarith
      have h'' := (lt_div_iff₀ ha).mp h'
      nlinarith only [mul_lt_mul_of_pos_left h'' hσ]
    obtain ⟨z, hz, hp⟩ := OMA.Mo409354.cubic (σ + 1) (σ * (1 + k - r)) (σ * k)
      ha (mul_pos hσ hk) hab
    refine ⟨z, ?_, hp⟩
    rw [OMA.Mo409354.charDet]
    push_cast at hz
    rw [hz, mul_zero]
