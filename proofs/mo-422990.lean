import OMAStatements.S_mo_422990
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace OMA.Mo422990Aux

open OMA.S_mo_422990

private lemma dot_self_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ dotProduct u u := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma bessel_two {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
  have hw : 0 ≤ dotProduct (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂)
      (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂) := by
    exact dot_self_nonneg (v - (dotProduct v e₁) • e₁ - (dotProduct v e₂) • e₂)
  have h1 := h.1
  have h2 := h.2.1
  have h12 := h.2.2
  have h21 : dotProduct e₂ e₁ = 0 := by rw [dotProduct_comm, h12]
  have he1v : dotProduct e₁ v = dotProduct v e₁ := dotProduct_comm e₁ v
  have he2v : dotProduct e₂ v = dotProduct v e₂ := dotProduct_comm e₂ v
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    h1, h2, h12, h21, he1v, he2v] at hw
  linarith

private lemma parseval_two (v e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
  rcases h with ⟨h1, h2, h12⟩
  simp only [dotProduct, Fin.sum_univ_two] at h1 h2 h12 ⊢
  set s := e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0
  have hs2 : s ^ 2 = 1 := by
    linear_combination (e₂ 0 ^ 2 + e₂ 1 ^ 2) * h1 + h2 - (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) * h12
  have hd : e₂ 1 = e₁ 0 * s := by
    linear_combination -e₂ 1 * h1 + e₁ 1 * h12
  have hc : e₂ 0 = -e₁ 1 * s := by
    linear_combination -e₂ 0 * h1 + e₁ 0 * h12
  rw [hc, hd]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * h1 + (v 1 * e₁ 0 - v 0 * e₁ 1) ^ 2 * hs2

private lemma conformal_neg {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (ho : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ < 0 := by
  have he1 : e₁ ≠ 0 := by
    intro h0
    have := ho.1
    simp [h0] at this
  have he2 : e₂ ≠ 0 := by
    intro h0
    have := ho.2.1
    simp [h0] at this
  have h1 := hH e₁ he1
  have h2 := hH e₂ he2
  have hb := bessel_two grad e₁ e₂ ho
  have hgrad :
      0 ≤ ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) :=
    mul_nonneg (sq_nonneg ε) (by linarith)
  have hinner : K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
      ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) < 0 := by
    have : 0 < ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) :=
      mul_pos hε (add_pos h1 h2)
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hinner

private lemma conformal_bound {n : ℕ} (K f ε c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (grad e₁ e₂ : Fin n → ℝ) (hK : K ≤ 0) (hε : 0 < ε) (ho : IsOrthonormalPair e₁ e₂)
    (hH : ∀ u : Fin n → ℝ, c * dotProduct u u ≤ dotProduct u (H.mulVec u)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f) := by
  have h1 : c ≤ dotProduct e₁ (H.mulVec e₁) := by
    simpa [ho.1] using hH e₁
  have h2 : c ≤ dotProduct e₂ (H.mulVec e₂) := by
    simpa [ho.2.1] using hH e₂
  have hb := bessel_two grad e₁ e₂ ho
  have hgrad :
      0 ≤ ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) :=
    mul_nonneg (sq_nonneg ε) (by linarith)
  have hinner : K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) -
      ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) ≤
      -2 * c * ε := by
    have hsum : 2 * c ≤ dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂) := by linarith
    have hmul : 2 * c * ε ≤ ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) := by
      nlinarith
    linarith
  calc
    conformalSectionalCurv K f ε H grad e₁ e₂
      ≤ Real.exp (-2 * ε * f) * (-2 * c * ε) :=
          mul_le_mul_of_nonneg_left hinner (Real.exp_pos (-2 * ε * f)).le
    _ = -2 * c * ε * Real.exp (-2 * ε * f) := by ring

private lemma conformal_dim2 (K f ε : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (grad e₁ e₂ : Fin 2 → ℝ) (ho : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv K f ε H grad e₁ e₂ =
      Real.exp (-2 * ε * f) *
        (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂))) := by
  have hp := parseval_two grad e₁ e₂ ho
  simp only [conformalSectionalCurv]
  have h0 : dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2 = 0 := by
    linarith
  rw [h0]
  ring

private lemma conformal_tendsto (f : ℝ) :
    Filter.Tendsto (fun ε : ℝ => Real.exp (2 * ε * f)) (nhds 0) (nhds 1) := by
  have hc : Continuous (fun ε : ℝ => Real.exp (2 * ε * f)) := by fun_prop
  simpa using hc.tendsto 0

private lemma monkey_nonpos (x y : ℝ) : monkeySaddleCurv x y ≤ 0 := by
  unfold monkeySaddleCurv
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x, sq_nonneg y]) (sq_nonneg _)

private lemma monkey_conformal_neg (x y ε : ℝ) (e₁ e₂ : Fin 2 → ℝ)
    (hε : 0 < ε) (ho : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv (monkeySaddleCurv x y) (x ^ 2 + y ^ 2) ε
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![2 * x, 2 * y] e₁ e₂ < 0 := by
  refine conformal_neg _ _ _ _ _ _ _ (monkey_nonpos x y) hε ho ?_
  intro u hu
  have hpos : 0 < dotProduct u u := by
    exact lt_of_le_of_ne (dot_self_nonneg u) fun h => hu (dotProduct_self_eq_zero.mp h.symm)
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

private lemma monkey_conformal_origin (ε : ℝ) (e₁ e₂ : Fin 2 → ℝ) (ho : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv (monkeySaddleCurv 0 0) 0 ε
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![0, 0] e₁ e₂ = -4 * ε := by
  have h0 : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  simp [conformalSectionalCurv, monkeySaddleCurv, Matrix.smul_mulVec, dotProduct_smul,
    ho.1, ho.2.1, h0]
  ring

private lemma euclid3_conformal (ε : ℝ) (x e₁ e₂ : Fin 3 → ℝ)
    (hε : 0 < ε) (ho : IsOrthonormalPair e₁ e₂) :
    conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
      -2 * ε * Real.exp (-ε * dotProduct x x) ∧
    conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ < 0 := by
  have hle : conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
      -2 * ε * Real.exp (-ε * dotProduct x x) := by
    have hb := conformal_bound 0 (dotProduct x x / 2) ε 1
      (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ le_rfl hε ho (fun u => by simp)
    have hr : -2 * (1 : ℝ) * ε * Real.exp (-2 * ε * (dotProduct x x / 2)) =
        -2 * ε * Real.exp (-ε * dotProduct x x) := by
      ring_nf
    linarith
  refine ⟨hle, lt_of_le_of_lt hle ?_⟩
  exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)

end OMA.Mo422990Aux

theorem OMA.solution : type_of% @OMA.S_mo_422990.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact OMA.Mo422990Aux.bessel_two
  · exact OMA.Mo422990Aux.parseval_two
  · exact OMA.Mo422990Aux.conformal_neg
  · exact OMA.Mo422990Aux.conformal_bound
  · exact OMA.Mo422990Aux.conformal_dim2
  · exact OMA.Mo422990Aux.conformal_tendsto
  · exact OMA.Mo422990Aux.monkey_nonpos
  · simp [OMA.S_mo_422990.monkeySaddleCurv]
  · exact OMA.Mo422990Aux.monkey_conformal_neg
  · exact OMA.Mo422990Aux.monkey_conformal_origin
  · exact OMA.Mo422990Aux.euclid3_conformal
