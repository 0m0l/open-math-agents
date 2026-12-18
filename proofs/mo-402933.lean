import OMAStatements.S_mo_402933

open OMA.S_mo_402933
open Matrix

namespace OMA.P_mo_402933

def J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun _ _ => 1)
def D : Matrix (Fin 3) (Fin 3) ℝ := !![1,0,0; 0,-1,0; 0,0,0]
def E : Matrix (Fin 3) (Fin 3) ℝ := !![0,0,0; 0,1,0; 0,0,-1]

lemma js : J.IsSymm := by
  apply IsSymm.ext
  intro i j
  rfl

lemma ds : D.IsSymm := by
  apply IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma es : E.IsSymm := by
  apply IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

lemma qJ (u : Fin 3 → ℝ) :
    u ⬝ᵥ (J *ᵥ u) = (u 0 + u 1 + u 2)^2 := by
  simp [J, mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma qD (u : Fin 3 → ℝ) :
    u ⬝ᵥ (D *ᵥ u) = (u 0)^2 - (u 1)^2 := by
  simp [D, mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma qE (u : Fin 3 → ℝ) :
    u ⬝ᵥ (E *ᵥ u) = (u 1)^2 - (u 2)^2 := by
  simp [E, mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma qnorm (u : Fin 3 → ℝ) :
    u ⬝ᵥ u = (u 0)^2 + (u 1)^2 + (u 2)^2 := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

lemma jpsd : J.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact isHermitian_iff_isSymm.mpr js
  · intro u
    rw [star_trivial, qJ]
    positivity

lemma upper (t r l : ℝ)
    (h : (J + t • D + r • E - l • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef) :
    l ≤ 0 := by
  have h01 := h.dotProduct_mulVec_nonneg ![1,-1,0]
  have h02 := h.dotProduct_mulVec_nonneg ![1,0,-1]
  have h12 := h.dotProduct_mulVec_nonneg ![0,1,-1]
  simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, qJ, qD, qE, qnorm,
    smul_eq_mul] at h01 h02 h12
  simp only [show (![1,-1,0] : Fin 3 → ℝ) 2 = 0 from rfl,
    show (![1,0,-1] : Fin 3 → ℝ) 2 = -1 from rfl,
    show (![0,1,-1] : Fin 3 → ℝ) 2 = -1 from rfl] at h01 h02 h12
  norm_num at h01 h02 h12
  linarith

end OMA.P_mo_402933

open OMA.P_mo_402933

theorem OMA.solution : type_of% @OMA.S_mo_402933.main := by
  refine ⟨J, D, E, js, ds, es, 1/3, 0, ?_, ?_, by norm_num⟩
  · constructor
    · let a : ℝ := Real.sqrt (1/3)
      have ha : a^2 = 1/3 := Real.sq_sqrt (by norm_num)
      refine ⟨![a,a,-a], ?_, ?_, ?_, ?_⟩
      · rw [qnorm]
        simp <;> nlinarith
      · rw [qD]
        simp
      · rw [qE]
        simp
      · rw [qJ]
        simp <;> nlinarith
    · rintro c ⟨u, h0, hD, hE, rfl⟩
      rw [qnorm] at h0
      rw [qD] at hD
      rw [qE] at hE
      rw [qJ]
      have hx : (u 0)^2 = 1/3 := by linarith
      have hy : u 1 = u 0 ∨ u 1 = -u 0 :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      have hz : u 2 = u 0 ∨ u 2 = -u 0 :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
      rcases hy with hy | hy <;> rcases hz with hz | hz <;>
        rw [hy, hz] <;> nlinarith
  · constructor
    · refine ⟨0, 0, ?_⟩
      simpa using jpsd
    · rintro l ⟨t, r, h⟩
      exact upper t r l h
