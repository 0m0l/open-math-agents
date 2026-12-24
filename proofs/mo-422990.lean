import OMAStatements.S_mo_422990
import Mathlib
-- Credit: @pankajarm

namespace OMA.X171w3B

open OMA.S_mo_422990

lemma dot_self_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ dotProduct w w := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))

lemma bessel {n : ℕ} (v e₁ e₂ : Fin n → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 ≤ dotProduct v v := by
  obtain ⟨h1, h2, h12⟩ := h
  set a := dotProduct v e₁
  set b := dotProduct v e₂
  have key := dot_self_nonneg (v - a • e₁ - b • e₂)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at key
  have c1 : dotProduct e₁ v = a := dotProduct_comm _ _
  have c2 : dotProduct e₂ v = b := dotProduct_comm _ _
  have c3 : dotProduct e₂ e₁ = 0 := by rw [dotProduct_comm]; exact h12
  rw [c1, c2, c3, h1, h2, h12] at key
  nlinarith [key]

lemma parseval (v e₁ e₂ : Fin 2 → ℝ) (h : IsOrthonormalPair e₁ e₂) :
    (dotProduct v e₁) ^ 2 + (dotProduct v e₂) ^ 2 = dotProduct v v := by
  obtain ⟨h1, h2, h12⟩ := h
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![e₁, e₂]
  have hE : E * E.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_two, dotProduct] at h1 h2 h12 ⊢ <;>
      linarith [h1, h2, h12]
  have hE' : E.transpose * E = 1 := mul_eq_one_comm.mp hE
  have g00 := congrFun (congrFun hE' 0) 0
  have g11 := congrFun (congrFun hE' 1) 1
  have g01 := congrFun (congrFun hE' 0) 1
  simp [E, Matrix.mul_apply, Fin.sum_univ_two] at g00 g11 g01
  simp only [dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * v 0) * g00 + (v 1 * v 1) * g11 + (2 * v 0 * v 1) * g01

lemma quad_bound {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ)
    (q : ℝ) (hK : K ≤ 0) (hε : 0 < ε) (h : IsOrthonormalPair e₁ e₂)
    (hq : q ≤ dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂)) :
    conformalSectionalCurv K f ε H grad e₁ e₂ ≤ Real.exp (-2 * ε * f) * (- ε * q) := by
  unfold conformalSectionalCurv
  have hb := bessel grad e₁ e₂ h
  have hex := Real.exp_pos (-2 * ε * f)
  apply mul_le_mul_of_nonneg_left _ hex.le
  have : 0 ≤ ε ^ 2 * (dotProduct grad grad - (dotProduct grad e₁) ^ 2 - (dotProduct grad e₂) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

lemma ne_zero_of_unit {n : ℕ} (e : Fin n → ℝ) (h : dotProduct e e = 1) : e ≠ 0 := by
  rintro rfl; simp at h

lemma p3 : ∀ {n : ℕ} (K f ε : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ),
      K ≤ 0 → 0 < ε → IsOrthonormalPair e₁ e₂ →
      (∀ u : Fin n → ℝ, u ≠ 0 → 0 < dotProduct u (H.mulVec u)) →
      conformalSectionalCurv K f ε H grad e₁ e₂ < 0 := by
  intro n K f ε H grad e₁ e₂ hK hε h hH
  have a1 := hH e₁ (ne_zero_of_unit e₁ h.1)
  have a2 := hH e₂ (ne_zero_of_unit e₂ h.2.1)
  have := quad_bound K f ε H grad e₁ e₂ _ hK hε h le_rfl
  have hex := Real.exp_pos (-2 * ε * f)
  have : Real.exp (-2 * ε * f) * (-ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂))) < 0 :=
    mul_neg_of_pos_of_neg hex (by nlinarith)
  linarith

lemma p4 : ∀ {n : ℕ} (K f ε c : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (grad e₁ e₂ : Fin n → ℝ),
      K ≤ 0 → 0 < ε → IsOrthonormalPair e₁ e₂ →
      (∀ u : Fin n → ℝ, c * dotProduct u u ≤ dotProduct u (H.mulVec u)) →
      conformalSectionalCurv K f ε H grad e₁ e₂ ≤ -2 * c * ε * Real.exp (-2 * ε * f) := by
  intro n K f ε c H grad e₁ e₂ hK hε h hH
  have a1 := hH e₁
  have a2 := hH e₂
  rw [h.1] at a1; rw [h.2.1] at a2
  have := quad_bound K f ε H grad e₁ e₂ (2 * c) hK hε h (by linarith)
  linarith

lemma p5 : ∀ (K f ε : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (grad e₁ e₂ : Fin 2 → ℝ),
      IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv K f ε H grad e₁ e₂ =
        Real.exp (-2 * ε * f) *
          (K - ε * (dotProduct e₁ (H.mulVec e₁) + dotProduct e₂ (H.mulVec e₂))) := by
  intro K f ε H grad e₁ e₂ h
  unfold conformalSectionalCurv
  have := parseval grad e₁ e₂ h
  rw [← this]; ring

lemma p6 : ∀ f : ℝ, Filter.Tendsto (fun ε : ℝ => Real.exp (2 * ε * f)) (nhds 0) (nhds 1) := by
  intro f
  have hc : Continuous (fun ε : ℝ => Real.exp (2 * ε * f)) := by fun_prop
  simpa using hc.tendsto 0

lemma two_one (e : Fin 2 → ℝ) (h : dotProduct e e = 1) :
    dotProduct e (((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec e) = 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, h]; simp

lemma monkey_nonpos (x y : ℝ) : monkeySaddleCurv x y ≤ 0 := by
  unfold monkeySaddleCurv
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [sq_nonneg x, sq_nonneg y]
  · positivity

lemma p7 : (∀ x y : ℝ, monkeySaddleCurv x y ≤ 0) ∧
      monkeySaddleCurv 0 0 = 0 ∧
      (∀ (x y ε : ℝ) (e₁ e₂ : Fin 2 → ℝ), 0 < ε → IsOrthonormalPair e₁ e₂ →
        conformalSectionalCurv (monkeySaddleCurv x y) (x ^ 2 + y ^ 2) ε
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![2 * x, 2 * y] e₁ e₂ < 0) ∧
      (∀ (ε : ℝ) (e₁ e₂ : Fin 2 → ℝ), IsOrthonormalPair e₁ e₂ →
        conformalSectionalCurv (monkeySaddleCurv 0 0) 0 ε
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ![0, 0] e₁ e₂ = -4 * ε) := by
  refine ⟨monkey_nonpos, by simp [monkeySaddleCurv], ?_, ?_⟩
  · intro x y ε e₁ e₂ hε h
    rw [p5 _ _ _ _ _ _ _ h, two_one e₁ h.1, two_one e₂ h.2.1]
    have := monkey_nonpos x y
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  · intro ε e₁ e₂ h
    rw [p5 _ _ _ _ _ _ _ h, two_one e₁ h.1, two_one e₂ h.2.1]
    simp [monkeySaddleCurv]; ring

lemma p8 : ∀ (ε : ℝ) (x e₁ e₂ : Fin 3 → ℝ), 0 < ε → IsOrthonormalPair e₁ e₂ →
      conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ ≤
        -2 * ε * Real.exp (-ε * dotProduct x x) ∧
      conformalSectionalCurv 0 (dotProduct x x / 2) ε (1 : Matrix (Fin 3) (Fin 3) ℝ) x e₁ e₂ < 0 := by
  intro ε x e₁ e₂ hε h
  have hb := p4 (n := 3) 0 (dotProduct x x / 2) ε 1 1 x e₁ e₂ le_rfl hε h
    (fun u => by rw [Matrix.one_mulVec]; simp)
  have he : -2 * ε * (dotProduct x x / 2) = -ε * dotProduct x x := by ring
  rw [he] at hb
  have hex := Real.exp_pos (-ε * dotProduct x x)
  refine ⟨by linarith, ?_⟩
  nlinarith

end OMA.X171w3B

theorem OMA.solution : type_of% @OMA.S_mo_422990.main :=
  ⟨fun v e₁ e₂ h => OMA.X171w3B.bessel v e₁ e₂ h, OMA.X171w3B.parseval, OMA.X171w3B.p3,
    OMA.X171w3B.p4, OMA.X171w3B.p5, OMA.X171w3B.p6, OMA.X171w3B.p7, OMA.X171w3B.p8⟩
