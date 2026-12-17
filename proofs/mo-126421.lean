import OMAStatements.S_mo_126421
import Mathlib

open Matrix

namespace OMA.mo126421

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def sk (a b c d e f : ℝ) : M4 := !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]

/-- The polarised Pfaffian. -/
def bet (X Y : M4) : ℝ :=
  X 0 1 * Y 2 3 + Y 0 1 * X 2 3 - X 0 2 * Y 1 3 - Y 0 2 * X 1 3 + X 0 3 * Y 1 2 + Y 0 3 * X 1 2

def G (p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33 : ℝ) : M4 :=
  !![p00, p01, p02, p03; p10, p11, p12, p13; p20, p21, p22, p23; p30, p31, p32, p33]

theorem detG (p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33 : ℝ) :
    (G p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33).det =
      p00 * (p11 * (p22 * p33 - p23 * p32) - p12 * (p21 * p33 - p23 * p31) + p13 * (p21 * p32 - p22 * p31))
      - p01 * (p10 * (p22 * p33 - p23 * p32) - p12 * (p20 * p33 - p23 * p30) + p13 * (p20 * p32 - p22 * p30))
      + p02 * (p10 * (p21 * p33 - p23 * p31) - p11 * (p20 * p33 - p23 * p30) + p13 * (p20 * p31 - p21 * p30))
      - p03 * (p10 * (p21 * p32 - p22 * p31) - p11 * (p20 * p32 - p22 * p30) + p12 * (p20 * p31 - p21 * p30)) := by
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have e3 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have e5 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  rw [G, det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, submatrix_apply]
  simp [e1, e3, e5]
  ring

set_option maxRecDepth 20000 in
theorem inv_core (p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33
    a b c d e f a' b' c' d' e' f' : ℝ) :
    let g := G p00 p01 p02 p03 p10 p11 p12 p13 p20 p21 p22 p23 p30 p31 p32 p33
    bet (g * sk a b c d e f * gᵀ) (g * sk a' b' c' d' e' f' * gᵀ) =
      g.det * bet (sk a b c d e f) (sk a' b' c' d' e' f') := by
  intro g
  rw [detG]
  simp [bet, g, G, sk, mul_apply, Fin.sum_univ_four]
  ring

theorem skew_eq (X : M4) (hX : Xᵀ = -X) :
    X = sk (X 0 1) (X 0 2) (X 0 3) (X 1 2) (X 1 3) (X 2 3) := by
  have h : ∀ i j, X j i = -X i j := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa [transpose_apply] using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sk] <;>
    linarith [h 0 0, h 1 1, h 2 2, h 3 3, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]

theorem g_eq (g : M4) : g = G (g 0 0) (g 0 1) (g 0 2) (g 0 3) (g 1 0) (g 1 1) (g 1 2) (g 1 3)
    (g 2 0) (g 2 1) (g 2 2) (g 2 3) (g 3 0) (g 3 1) (g 3 2) (g 3 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem bet_inv (g X Y : M4) (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    bet (g * X * gᵀ) (g * Y * gᵀ) = g.det * bet X Y := by
  rw [skew_eq X hX, skew_eq Y hY, g_eq g]
  exact inv_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem form_sk (a b c d e f : ℝ) :
    -(1 / 2) * trace (sk a b c d e f * sk a b c d e f) + (1 / 2) * bet (sk a b c d e f) (sk a b c d e f) =
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + (a * f - b * e + c * d) := by
  simp [trace, sk, mul_apply, Fin.sum_univ_four, bet]
  ring

abbrev so4 := OMA.S_mo_126421.so 4

noncomputable def Bm : LinearMap.BilinForm ℝ M4 :=
  LinearMap.mk₂ ℝ (fun X Y : M4 => -(1 / 2) * trace (X * Y) + (1 / 2) * bet X Y)
    (fun X X' Y => by
      simp only [add_mul, trace_add, bet, Matrix.add_apply]; ring)
    (fun r X Y => by
      simp only [smul_mul_assoc, trace_smul, bet, Matrix.smul_apply, smul_eq_mul]; ring)
    (fun X Y Y' => by
      simp only [mul_add, trace_add, bet, Matrix.add_apply]; ring)
    (fun r X Y => by
      simp only [mul_smul_comm, trace_smul, bet, Matrix.smul_apply, smul_eq_mul]; ring)

def ι : so4 →ₗ[ℝ] M4 where
  toFun X := (X : M4)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def Bf : LinearMap.BilinForm ℝ so4 := Bm.compl₁₂ ι ι

theorem Bf_apply (X Y : so4) :
    Bf X Y = -(1 / 2) * trace ((X : M4) * (Y : M4)) + (1 / 2) * bet X Y := rfl

theorem skew_of (X : so4) : (X : M4)ᵀ = -(X : M4) :=
  (LieAlgebra.Orthogonal.mem_so (Fin 4) ℝ (X : M4)).mp X.2

end OMA.mo126421

open OMA.mo126421 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126421.main) := by
  intro h
  have hinv : OMA.S_mo_126421.IsBiInvariantMetric 4 Bf := by
    refine ⟨fun X Y => ?_, fun X hX => ?_, fun g hg X Y X' Y' hX' hY' => ?_⟩
    · rw [Bf_apply, Bf_apply, trace_mul_comm]
      simp only [bet]; ring
    · rw [Bf_apply]
      have hXe := skew_eq (X : M4) (skew_of X)
      have hne : (X : M4) 0 1 ≠ 0 ∨ (X : M4) 0 2 ≠ 0 ∨ (X : M4) 0 3 ≠ 0 ∨ (X : M4) 1 2 ≠ 0 ∨
          (X : M4) 1 3 ≠ 0 ∨ (X : M4) 2 3 ≠ 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨ha, hb, hc, hd, he, hf⟩ := hall
        apply hX
        apply Subtype.ext
        rw [hXe, ha, hb, hc, hd, he, hf]
        show _ = (0 : M4)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sk]
      rw [hXe, form_sk]
      generalize (X : M4) 0 1 = a at hne ⊢
      generalize (X : M4) 0 2 = b at hne ⊢
      generalize (X : M4) 0 3 = c at hne ⊢
      generalize (X : M4) 1 2 = d at hne ⊢
      generalize (X : M4) 1 3 = e at hne ⊢
      generalize (X : M4) 2 3 = f at hne ⊢
      rcases hne with h0 | h0 | h0 | h0 | h0 | h0 <;>
      · have := pow_pos (abs_pos.mpr h0) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (a + f), sq_nonneg (b - e), sq_nonneg (c + d), sq_nonneg a, sq_nonneg b,
          sq_nonneg c, sq_nonneg d, sq_nonneg e, sq_nonneg f]
    · rw [Bf_apply, Bf_apply, hX', hY']
      have hg' := (Matrix.mem_specialOrthogonalGroup_iff.mp hg)
      have horth : gᵀ * g = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin 4) (R := ℝ)).mp hg'.1
      have hdet : g.det = 1 := hg'.2
      rw [bet_inv g _ _ (skew_of X) (skew_of Y), hdet, one_mul]
      congr 2
      calc trace (g * (X : M4) * gᵀ * (g * (Y : M4) * gᵀ))
          = trace (g * ((X : M4) * (gᵀ * g) * (Y : M4) * gᵀ)) := by simp only [Matrix.mul_assoc]
        _ = trace (g * ((X : M4) * (Y : M4) * gᵀ)) := by rw [horth, Matrix.mul_one]
        _ = trace ((X : M4) * (Y : M4) * gᵀ * g) := by rw [trace_mul_comm]
        _ = trace ((X : M4) * (Y : M4)) := by rw [Matrix.mul_assoc, horth, Matrix.mul_one]
  obtain ⟨c, hc⟩ := h 4 Bf hinv
  have hX0 : sk 1 0 0 0 0 0 ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sk]
  have hY0 : sk 1 0 0 0 0 1 ∈ LieAlgebra.Orthogonal.so (Fin 4) ℝ := by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sk]
  have h1 := hc ⟨_, hX0⟩ ⟨_, hX0⟩
  have h2 := hc ⟨_, hY0⟩ ⟨_, hY0⟩
  rw [Bf_apply] at h1 h2
  change -(1 / 2) * trace (sk 1 0 0 0 0 0 * sk 1 0 0 0 0 0) + (1 / 2) * bet (sk 1 0 0 0 0 0) (sk 1 0 0 0 0 0)
    = c * (-(1 / 2) * trace (sk 1 0 0 0 0 0 * sk 1 0 0 0 0 0)) at h1
  change -(1 / 2) * trace (sk 1 0 0 0 0 1 * sk 1 0 0 0 0 1) + (1 / 2) * bet (sk 1 0 0 0 0 1) (sk 1 0 0 0 0 1)
    = c * (-(1 / 2) * trace (sk 1 0 0 0 0 1 * sk 1 0 0 0 0 1)) at h2
  have t1 : trace (sk 1 0 0 0 0 0 * sk 1 0 0 0 0 0) = -2 := by
    simp [trace, sk, mul_apply, Fin.sum_univ_four]; norm_num
  have t2 : trace (sk 1 0 0 0 0 1 * sk 1 0 0 0 0 1) = -4 := by
    simp [trace, sk, mul_apply, Fin.sum_univ_four]; norm_num
  have b1 : bet (sk 1 0 0 0 0 0) (sk 1 0 0 0 0 0) = 0 := by simp [bet, sk]
  have b2 : bet (sk 1 0 0 0 0 1) (sk 1 0 0 0 0 1) = 2 := by simp [bet, sk]; norm_num
  rw [t1, b1] at h1
  rw [t2, b2] at h2
  linarith
