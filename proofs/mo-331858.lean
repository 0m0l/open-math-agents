import OMAStatements.S_mo_331858
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_331858
namespace OMA.X224w6C
variable {R : Type*} [CommRing R]
theorem gLI_eq (x : Fin 16 → R) : hkLI x = ![0, 0, 0, x 0, 0, 0, 0, x 4, 0, 0, 0, x 8, x 0, x 1, x 2, x 3 + x 12] := by
  funext s; fin_cases s <;> simp [hkLI, hkWedge, hkContract] <;> ring

theorem gLJ_eq (x : Fin 16 → R) : hkLJ x = ![0, 0, 0, 0, 0, x 0, 0, -x 2, 0, 0, -x 0, -x 1, 0, x 8, x 4, x 5 + -x 10] := by
  funext s; fin_cases s <;> simp [hkLJ, hkWedge, hkContract] <;> ring

theorem gLK_eq (x : Fin 16 → R) : hkLK x = ![0, 0, 0, 0, 0, 0, x 0, x 1, 0, x 0, 0, -x 2, 0, -x 4, x 8, x 6 + x 9] := by
  funext s; fin_cases s <;> simp [hkLK, hkWedge, hkContract] <;> ring

theorem gLamI_eq (x : Fin 16 → R) : hkLamI x = ![x 3 + x 12, x 13, x 14, x 15, x 7, 0, 0, 0, x 11, 0, 0, 0, x 15, 0, 0, 0] := by
  funext s; fin_cases s <;> simp [hkLamI, hkWedge, hkContract] <;> ring

theorem gLamJ_eq (x : Fin 16 → R) : hkLamJ x = ![x 5 + -x 10, -x 11, -x 7, 0, x 14, x 15, 0, 0, x 13, 0, -x 15, 0, 0, 0, 0, 0] := by
  funext s; fin_cases s <;> simp [hkLamJ, hkWedge, hkContract] <;> ring

theorem gLamK_eq (x : Fin 16 → R) : hkLamK x = ![x 6 + x 9, x 7, -x 11, 0, -x 13, 0, x 15, 0, x 14, x 15, 0, 0, 0, 0, 0, 0] := by
  funext s; fin_cases s <;> simp [hkLamK, hkWedge, hkContract] <;> ring

theorem gH_eq (x : Fin 16 → R) : hkH x = ![(-2) * x 0, -x 1, -x 2, 0, -x 4, 0, 0, x 7, -x 8, 0, 0, x 11, 0, x 13, x 14, (2) * x 15] := by
  funext s; fin_cases s <;> simp [hkH, hkWedge, hkContract] <;> ring

theorem gKIJ_eq (x : Fin 16 → R) : hkKIJ x = ![0, x 8, x 4, x 5 + -x 10, -x 2, -x 3 + -x 12, 0, x 14, -x 1, 0, x 3 + x 12, x 13, x 5 + -x 10, -x 11, -x 7, 0] := by
  funext s; simp only [hkKIJ, opComm, gLI_eq, gLamJ_eq]; fin_cases s <;> simp <;> ring

theorem gKJK_eq (x : Fin 16 → R) : hkKJK x = ![0, x 2, -x 1, 0, x 8, x 6 + x 9, -x 5 + x 10, x 11, -x 4, -x 5 + x 10, -x 6 + -x 9, -x 7, 0, x 14, -x 13, 0] := by
  funext s; simp only [hkKJK, opComm, gLJ_eq, gLamK_eq]; fin_cases s <;> simp <;> ring

theorem gKKI_eq (x : Fin 16 → R) : hkKKI x = ![0, x 4, -x 8, -x 6 + -x 9, -x 1, 0, x 3 + x 12, x 13, x 2, x 3 + x 12, 0, -x 14, -x 6 + -x 9, -x 7, x 11, 0] := by
  funext s; simp only [hkKKI, opComm, gLK_eq, gLamI_eq]; fin_cases s <;> simp <;> ring

theorem w0_eq (x : Fin 16 → R) : hkWedge 0 x = ![0, x 0, 0, x 2, 0, x 4, 0, x 6, 0, x 8, 0, x 10, 0, x 12, 0, x 14] := by
  funext s; fin_cases s <;> simp [hkWedge]

theorem w1_eq (x : Fin 16 → R) : hkWedge 1 x = ![0, 0, x 0, -x 1, 0, 0, x 4, -x 5, 0, 0, x 8, -x 9, 0, 0, x 12, -x 13] := by
  funext s; fin_cases s <;> simp [hkWedge]

theorem w2_eq (x : Fin 16 → R) : hkWedge 2 x = ![0, 0, 0, 0, x 0, -x 1, -x 2, x 3, 0, 0, 0, 0, x 8, -x 9, -x 10, x 11] := by
  funext s; fin_cases s <;> simp [hkWedge]

theorem w3_eq (x : Fin 16 → R) : hkWedge 3 x = ![0, 0, 0, 0, 0, 0, 0, 0, x 0, -x 1, -x 2, x 3, -x 4, x 5, x 6, -x 7] := by
  funext s; fin_cases s <;> simp [hkWedge]

theorem br0 (u v : Fin 10 → R) : so41Bracket u v 0 = (-2) * (u 0 * v 6 - u 6 * v 0) + (-2) * (u 1 * v 7 - u 7 * v 1) + 2 * (u 2 * v 9 - u 9 * v 2) := rfl
theorem br1 (u v : Fin 10 → R) : so41Bracket u v 1 = 2 * (u 0 * v 7 - u 7 * v 0) + (-2) * (u 1 * v 6 - u 6 * v 1) + (-2) * (u 2 * v 8 - u 8 * v 2) := rfl
theorem br2 (u v : Fin 10 → R) : so41Bracket u v 2 = (-2) * (u 0 * v 9 - u 9 * v 0) + 2 * (u 1 * v 8 - u 8 * v 1) + (-2) * (u 2 * v 6 - u 6 * v 2) := rfl
theorem br3 (u v : Fin 10 → R) : so41Bracket u v 3 = 2 * (u 3 * v 6 - u 6 * v 3) + (-2) * (u 4 * v 7 - u 7 * v 4) + 2 * (u 5 * v 9 - u 9 * v 5) := rfl
theorem br4 (u v : Fin 10 → R) : so41Bracket u v 4 = 2 * (u 3 * v 7 - u 7 * v 3) + 2 * (u 4 * v 6 - u 6 * v 4) + (-2) * (u 5 * v 8 - u 8 * v 5) := rfl
theorem br5 (u v : Fin 10 → R) : so41Bracket u v 5 = (-2) * (u 3 * v 9 - u 9 * v 3) + 2 * (u 4 * v 8 - u 8 * v 4) + 2 * (u 5 * v 6 - u 6 * v 5) := rfl
theorem br6 (u v : Fin 10 → R) : so41Bracket u v 6 = (u 0 * v 3 - u 3 * v 0) + (u 1 * v 4 - u 4 * v 1) + (u 2 * v 5 - u 5 * v 2) := rfl
theorem br7 (u v : Fin 10 → R) : so41Bracket u v 7 = (u 0 * v 4 - u 4 * v 0) - (u 1 * v 3 - u 3 * v 1) + (-2) * (u 8 * v 9 - u 9 * v 8) := rfl
theorem br8 (u v : Fin 10 → R) : so41Bracket u v 8 = (u 1 * v 5 - u 5 * v 1) - (u 2 * v 4 - u 4 * v 2) + 2 * (u 7 * v 9 - u 9 * v 7) := rfl
theorem br9 (u v : Fin 10 → R) : so41Bracket u v 9 = -(u 0 * v 5 - u 5 * v 0) + (u 2 * v 3 - u 3 * v 2) + (-2) * (u 7 * v 8 - u 8 * v 7) := rfl

theorem vsum (v : Fin 10 → R) (x : Fin 16 → R) (s : Fin 16) : verbitskyLin v x s = (v 0 * hkLI x s + (v 1 * hkLJ x s + (v 2 * hkLK x s + (v 3 * hkLamI x s + (v 4 * hkLamJ x s + (v 5 * hkLamK x s + (v 6 * hkH x s + (v 7 * hkKIJ x s + (v 8 * hkKJK x s + v 9 * hkKKI x s))))))))) := by
  simp only [verbitskyLin, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

theorem VL_eq (v : Fin 10 → R) (x : Fin 16 → R) : verbitskyLin v x = ![(1) * v 3 * x 3 + (1) * v 3 * x 12 + (1) * v 4 * x 5 + (-1) * v 4 * x 10 + (1) * v 5 * x 6 + (1) * v 5 * x 9 + (-2) * v 6 * x 0, (1) * v 3 * x 13 + (-1) * v 4 * x 11 + (1) * v 5 * x 7 + (-1) * v 6 * x 1 + (1) * v 7 * x 8 + (1) * v 8 * x 2 + (1) * v 9 * x 4, (1) * v 3 * x 14 + (-1) * v 4 * x 7 + (-1) * v 5 * x 11 + (-1) * v 6 * x 2 + (1) * v 7 * x 4 + (-1) * v 8 * x 1 + (-1) * v 9 * x 8, (1) * v 0 * x 0 + (1) * v 3 * x 15 + (1) * v 7 * x 5 + (-1) * v 7 * x 10 + (-1) * v 9 * x 6 + (-1) * v 9 * x 9, (1) * v 3 * x 7 + (1) * v 4 * x 14 + (-1) * v 5 * x 13 + (-1) * v 6 * x 4 + (-1) * v 7 * x 2 + (1) * v 8 * x 8 + (-1) * v 9 * x 1, (1) * v 1 * x 0 + (1) * v 4 * x 15 + (-1) * v 7 * x 3 + (-1) * v 7 * x 12 + (1) * v 8 * x 6 + (1) * v 8 * x 9, (1) * v 2 * x 0 + (1) * v 5 * x 15 + (-1) * v 8 * x 5 + (1) * v 8 * x 10 + (1) * v 9 * x 3 + (1) * v 9 * x 12, (1) * v 0 * x 4 + (-1) * v 1 * x 2 + (1) * v 2 * x 1 + (1) * v 6 * x 7 + (1) * v 7 * x 14 + (1) * v 8 * x 11 + (1) * v 9 * x 13, (1) * v 3 * x 11 + (1) * v 4 * x 13 + (1) * v 5 * x 14 + (-1) * v 6 * x 8 + (-1) * v 7 * x 1 + (-1) * v 8 * x 4 + (1) * v 9 * x 2, (1) * v 2 * x 0 + (1) * v 5 * x 15 + (-1) * v 8 * x 5 + (1) * v 8 * x 10 + (1) * v 9 * x 3 + (1) * v 9 * x 12, (-1) * v 1 * x 0 + (-1) * v 4 * x 15 + (1) * v 7 * x 3 + (1) * v 7 * x 12 + (-1) * v 8 * x 6 + (-1) * v 8 * x 9, (1) * v 0 * x 8 + (-1) * v 1 * x 1 + (-1) * v 2 * x 2 + (1) * v 6 * x 11 + (1) * v 7 * x 13 + (-1) * v 8 * x 7 + (-1) * v 9 * x 14, (1) * v 0 * x 0 + (1) * v 3 * x 15 + (1) * v 7 * x 5 + (-1) * v 7 * x 10 + (-1) * v 9 * x 6 + (-1) * v 9 * x 9, (1) * v 0 * x 1 + (1) * v 1 * x 8 + (-1) * v 2 * x 4 + (1) * v 6 * x 13 + (-1) * v 7 * x 11 + (1) * v 8 * x 14 + (-1) * v 9 * x 7, (1) * v 0 * x 2 + (1) * v 1 * x 4 + (1) * v 2 * x 8 + (1) * v 6 * x 14 + (-1) * v 7 * x 7 + (-1) * v 8 * x 13 + (1) * v 9 * x 11, (1) * v 0 * x 3 + (1) * v 0 * x 12 + (1) * v 1 * x 5 + (-1) * v 1 * x 10 + (1) * v 2 * x 6 + (1) * v 2 * x 9 + (2) * v 6 * x 15] := by
  funext s; rw [vsum]; simp only [gLI_eq, gLJ_eq, gLK_eq, gLamI_eq, gLamJ_eq, gLamK_eq, gH_eq, gKIJ_eq, gKJK_eq, gKKI_eq]
  fin_cases s <;> simp <;> ring

theorem slsum (v : Fin 10 → R) (i j : Fin 5) : so41Lin v i j = (v 0 * llvL 3 0 i j + (v 1 * llvL 3 1 i j + (v 2 * llvL 3 2 i j + (v 3 * llvLam 3 0 i j + (v 4 * llvLam 3 1 i j + (v 5 * llvLam 3 2 i j + (v 6 * llvH 3 i j + (v 7 * llvK 3 0 1 i j + (v 8 * llvK 3 1 2 i j + v 9 * llvK 3 2 0 i j))))))))) := by
  simp only [so41Lin, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

theorem SL_eq (v : Fin 10 → R) : so41Lin v = ![![0, (2) * v 7, (-2) * v 9, -v 0 + v 3, v 0 + v 3], ![(-2) * v 7, 0, (2) * v 8, -v 1 + v 4, v 1 + v 4], ![(2) * v 9, (-2) * v 8, 0, -v 2 + v 5, v 2 + v 5], ![v 0 + -v 3, v 1 + -v 4, v 2 + -v 5, 0, (2) * v 6], ![v 0 + v 3, v 1 + v 4, v 2 + v 5, (2) * v 6, 0]] := by
  funext i j; rw [slsum]
  fin_cases i <;> fin_cases j <;> simp [llvL, llvLam, llvH, llvK, boostMat, rotMat] <;> ring

theorem fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

theorem wedge_anti (a b : Fin 4) (x : Fin 16 → R) :
    hkWedge a (hkWedge b x) + hkWedge b (hkWedge a x) = 0 := by
  rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
  · simp only [w0_eq, w1_eq, w2_eq, w3_eq]
    funext s; fin_cases s <;> simp

theorem so41_anti (v : Fin 10 → R) :
    matMul (matTranspose (so41Lin v)) (lorentzEta 3) + matMul (lorentzEta 3) (so41Lin v) = 0 := by
  rw [SL_eq]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [matMul, matTranspose, lorentzEta, Fin.sum_univ_succ] <;> ring

theorem so41_br (u v : Fin 10 → R) :
    so41Lin (so41Bracket u v) = matComm (so41Lin u) (so41Lin v) := by
  rw [SL_eq, SL_eq, SL_eq]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm, matMul, Fin.sum_univ_succ, br0, br1, br2, br3, br4, br5, br6, br7, br8, br9] <;> ring

set_option maxHeartbeats 4000000 in
theorem verb_br (u v : Fin 10 → R) :
    verbitskyLin (so41Bracket u v) = opComm (verbitskyLin u) (verbitskyLin v) := by
  funext x
  simp only [opComm, VL_eq]
  funext s
  fin_cases s <;> simp [br0, br1, br2, br3, br4, br5, br6, br7, br8, br9] <;> ring

theorem verb_faithful (v : Fin 10 → R) (hv : verbitskyLin v = 0) : v = 0 := by
  have ev : ∀ (t s : Fin 16), verbitskyLin v (Pi.single t 1) s = 0 := by
    intro t s; rw [hv]; rfl
  have e0 := ev 0 3
  have e1 := ev 0 5
  have e2 := ev 0 6
  have e3 := ev 3 0
  have e4 := ev 5 0
  have e5 := ev 6 0
  have e6 := ev 1 1
  have e7 := ev 8 1
  have e8 := ev 2 1
  have e9 := ev 4 1
  simp only [VL_eq] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  simp at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  funext k
  fin_cases k <;> simp <;> assumption

theorem kpart (R : Type*) [CommRing R] :
    opComm (kahlerH (R := R)) kahlerL = (fun x s => 2 * kahlerL x s) ∧
      opComm (kahlerH (R := R)) kahlerLam = (fun x s => -(2 * kahlerLam x s)) ∧
      opComm (kahlerL (R := R)) kahlerLam = kahlerH ∧
      (∀ c0 c1 c2 : R,
        (∀ x : Fin 4 → R, ∀ s : Fin 4,
          c0 * kahlerL x s + c1 * kahlerLam x s + c2 * kahlerH x s = 0) →
        c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x s; fin_cases s <;> simp [opComm, kahlerH, kahlerL] <;> ring
  · funext x s; fin_cases s <;> simp [opComm, kahlerH, kahlerLam] <;> ring
  · funext x s; fin_cases s <;> simp [opComm, kahlerH, kahlerL, kahlerLam]
  · intro c0 c1 c2 h
    have h0 := h (Pi.single 0 1) 3
    have h1 := h (Pi.single 3 1) 0
    have h2 := h (Pi.single 0 1) 0
    simp [kahlerL, kahlerLam, kahlerH] at h0 h1 h2
    exact ⟨h0, h1, h2⟩

section Kron

variable {p q : ℕ}

theorem kL_add (A : Fin p → Fin p → R) (f g : Fin p × Fin q → R) :
    kronLeft A (f + g) = kronLeft A f + kronLeft A g := by
  funext x; obtain ⟨i, j⟩ := x
  simp [kronLeft, mul_add, Finset.sum_add_distrib]

theorem kR_add (B : Fin q → Fin q → R) (f g : Fin p × Fin q → R) :
    kronRight B (f + g) = kronRight B f + kronRight B g := by
  funext x; obtain ⟨i, j⟩ := x
  simp [kronRight, mul_add, Finset.sum_add_distrib]

theorem kL_kL (A B : Fin p → Fin p → R) (f : Fin p × Fin q → R) :
    kronLeft A (kronLeft B f) = kronLeft (matMul A B) f := by
  funext x; obtain ⟨i, j⟩ := x
  simp only [kronLeft, matMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem kR_kR (A B : Fin q → Fin q → R) (f : Fin p × Fin q → R) :
    kronRight A (kronRight B f) = kronRight (matMul A B) f := by
  funext x; obtain ⟨i, j⟩ := x
  simp only [kronRight, matMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem kL_kR (A : Fin p → Fin p → R) (B : Fin q → Fin q → R) (f : Fin p × Fin q → R) :
    kronLeft A (kronRight B f) = kronRight B (kronLeft A f) := by
  funext x; obtain ⟨i, j⟩ := x
  simp only [kronLeft, kronRight, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem kL_comm (A B : Fin p → Fin p → R) (f : Fin p × Fin q → R) :
    kronLeft (matComm A B) f = kronLeft (matMul A B) f - kronLeft (matMul B A) f := by
  funext x; obtain ⟨i, j⟩ := x
  simp [kronLeft, matComm, sub_mul, Finset.sum_sub_distrib]

theorem kR_comm (A B : Fin q → Fin q → R) (f : Fin p × Fin q → R) :
    kronRight (matComm A B) f = kronRight (matMul A B) f - kronRight (matMul B A) f := by
  funext x; obtain ⟨i, j⟩ := x
  simp [kronRight, matComm, sub_mul, Finset.sum_sub_distrib]

theorem kS_eq (A : Fin p → Fin p → R) (B : Fin q → Fin q → R) (f : Fin p × Fin q → R) :
    kronSum A B f = kronLeft A f + kronRight B f := rfl

theorem kron_part (A1 A2 : Fin p → Fin p → R) (B1 B2 : Fin q → Fin q → R) :
    opComm (kronLeft A1) (kronRight B1) = 0 ∧
      opComm (kronSum A1 B1) (kronSum A2 B2) = kronSum (matComm A1 A2) (matComm B1 B2) := by
  constructor
  · funext f
    simp only [opComm, kL_kR, sub_self]
    rfl
  · funext f
    simp only [opComm, kS_eq, kL_add, kR_add, kL_kL, kR_kR, kL_comm, kR_comm, kL_kR]
    abel

end Kron

section LLV

variable (m : ℕ)

abbrev EE {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) R := Matrix.single i j 1

theorem of_mm {n : ℕ} (A B : Fin n → Fin n → R) :
    Matrix.of (matMul A B) = Matrix.of A * Matrix.of B := by
  ext i j; simp [matMul, Matrix.mul_apply]

theorem of_mc {n : ℕ} (A B : Fin n → Fin n → R) :
    Matrix.of (matComm A B) = Matrix.of A * Matrix.of B - Matrix.of B * Matrix.of A := by
  ext i j; simp [matComm, matMul, Matrix.mul_apply]

theorem of_tr {n : ℕ} (A : Fin n → Fin n → R) :
    Matrix.of (matTranspose A) = (Matrix.of A).transpose := by
  ext i j; simp [matTranspose]

theorem of_add {n : ℕ} (A B : Fin n → Fin n → R) :
    Matrix.of (A + B) = Matrix.of A + Matrix.of B := rfl

theorem of_zero {n : ℕ} : Matrix.of (0 : Fin n → Fin n → R) = 0 := rfl

theorem of_two {n : ℕ} (A : Fin n → Fin n → R) :
    Matrix.of (fun i j => 2 * A i j) = Matrix.of A + Matrix.of A := by
  ext i j; simp; ring

theorem of_ntwo {n : ℕ} (A : Fin n → Fin n → R) :
    Matrix.of (fun i j => -(2 * A i j)) = -(Matrix.of A + Matrix.of A) := by
  ext i j; simp; ring

def ix (a : Fin m) : Fin (m + 2) := ⟨a.val, by omega⟩
def iM : Fin (m + 2) := ⟨m, by omega⟩
def iL : Fin (m + 2) := ⟨m + 1, by omega⟩

theorem L_eq (a : Fin m) : Matrix.of (llvL (R := R) m a) =
    EE (ix m a) (iL m) + EE (iL m) (ix m a) - (EE (ix m a) (iM m) - EE (iM m) (ix m a)) := by
  ext i j
  simp only [Matrix.of_apply, llvL, boostMat, rotMat, Matrix.sub_apply, Matrix.add_apply, EE,
    Matrix.single_apply, ix, iL, iM, @eq_comm _ i, @eq_comm _ j]

theorem Lam_eq (a : Fin m) : Matrix.of (llvLam (R := R) m a) =
    EE (ix m a) (iL m) + EE (iL m) (ix m a) + (EE (ix m a) (iM m) - EE (iM m) (ix m a)) := by
  ext i j
  simp only [Matrix.of_apply, llvLam, boostMat, rotMat, Matrix.sub_apply, Matrix.add_apply, EE,
    Matrix.single_apply, ix, iL, iM, @eq_comm _ i, @eq_comm _ j]

theorem H_eq : Matrix.of (llvH (R := R) m) =
    (EE (iM m) (iL m) + EE (iL m) (iM m)) + (EE (iM m) (iL m) + EE (iL m) (iM m)) := by
  ext i j
  simp only [Matrix.of_apply, llvH, boostMat, Matrix.add_apply, EE, Matrix.single_apply, iL, iM,
    @eq_comm _ i, @eq_comm _ j]
  ring

theorem K_eq (a b : Fin m) : Matrix.of (llvK (R := R) m a b) =
    (EE (ix m a) (ix m b) - EE (ix m b) (ix m a)) + (EE (ix m a) (ix m b) - EE (ix m b) (ix m a)) := by
  ext i j
  simp only [Matrix.of_apply, llvK, rotMat, Matrix.sub_apply, Matrix.add_apply, EE,
    Matrix.single_apply, ix, @eq_comm _ i, @eq_comm _ j]
  ring

theorem eta_eq : Matrix.of (lorentzEta (R := R) m) =
    1 - EE (iL m) (iL m) - EE (iL m) (iL m) := by
  ext i j
  simp only [Matrix.of_apply, lorentzEta, Matrix.sub_apply, Matrix.one_apply, EE,
    Matrix.single_apply, iL]
  by_cases h : i = j
  · subst h
    by_cases h2 : i.val = m + 1
    · have e : (⟨m + 1, by omega⟩ : Fin (m + 2)) = i := Fin.ext h2.symm
      simp only [e, h2, if_true, and_self]; ring
    · have e : ¬ (⟨m + 1, by omega⟩ : Fin (m + 2)) = i := fun e => h2 (by rw [← e])
      simp [e, h2]
  · have e : ¬ ((⟨m + 1, by omega⟩ : Fin (m + 2)) = i ∧ (⟨m + 1, by omega⟩ : Fin (m + 2)) = j) :=
      fun ⟨h1, h2⟩ => h (h1.symm.trans h2)
    simp [h, e]

end LLV

section LLV2

variable (m : ℕ)

theorem xL (a : Fin m) : ix m a ≠ iL m := by simp [ix, iL, Fin.ext_iff]; omega
theorem Lx (a : Fin m) : iL m ≠ ix m a := fun h => xL m a h.symm
theorem xM (a : Fin m) : ix m a ≠ iM m := by simp [ix, iM, Fin.ext_iff]; omega
theorem Mx (a : Fin m) : iM m ≠ ix m a := fun h => xM m a h.symm
theorem ML : iM m ≠ iL m := by simp [iM, iL, Fin.ext_iff]
theorem LM : iL m ≠ iM m := fun h => ML m h.symm
theorem xx (a b : Fin m) (h : a ≠ b) : ix m a ≠ ix m b := by
  intro e; apply h; simp [ix, Fin.ext_iff] at e; exact Fin.ext e

theorem of_ite {n : ℕ} (P Q : Prop) [Decidable P] [Decidable Q] (X Y : Fin n → Fin n → R) :
    Matrix.of (fun i j => (if P then 2 * X i j else 0) - (if Q then 2 * Y i j else 0)) =
      (if P then Matrix.of X + Matrix.of X else 0) - (if Q then Matrix.of Y + Matrix.of Y else 0) := by
  ext i j; split_ifs <;> simp <;> ring

theorem llv_part :
    (∀ a : Fin m,
        matMul (matTranspose (llvL (R := R) m a)) (lorentzEta m) +
          matMul (lorentzEta m) (llvL m a) = 0 ∧
        matMul (matTranspose (llvLam (R := R) m a)) (lorentzEta m) +
          matMul (lorentzEta m) (llvLam m a) = 0 ∧
        matComm (llvH (R := R) m) (llvL m a) = (fun i j => 2 * llvL m a i j) ∧
        matComm (llvH (R := R) m) (llvLam m a) = (fun i j => -(2 * llvLam m a i j)) ∧
        matComm (llvL (R := R) m a) (llvLam m a) = llvH m) ∧
      (matMul (matTranspose (llvH (R := R) m)) (lorentzEta m) +
        matMul (lorentzEta m) (llvH m) = 0) ∧
      (∀ a b : Fin m,
        matMul (matTranspose (llvK (R := R) m a b)) (lorentzEta m) +
          matMul (lorentzEta m) (llvK m a b) = 0 ∧
        matComm (llvL (R := R) m a) (llvL m b) = 0 ∧
        matComm (llvLam (R := R) m a) (llvLam m b) = 0 ∧
        matComm (llvH (R := R) m) (llvK m a b) = 0 ∧
        (a ≠ b → matComm (llvL (R := R) m a) (llvLam m b) = llvK m a b) ∧
        (∀ c : Fin m,
          matComm (llvK (R := R) m a b) (llvL m c) =
            (fun i j =>
              (if b = c then 2 * llvL m a i j else 0) -
              (if a = c then 2 * llvL m b i j else 0)) ∧
          matComm (llvK (R := R) m a b) (llvLam m c) =
            (fun i j =>
              (if b = c then 2 * llvLam m a i j else 0) -
              (if a = c then 2 * llvLam m b i j else 0)))) := by
  have hML := ML m
  have hLM := LM m
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h1 := xL m a
    have h2 := Lx m a
    have h3 := xM m a
    have h4 := Mx m a
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply Matrix.of.injective
      rw [of_add, of_mm, of_mm, of_tr, of_zero, L_eq, eta_eq]
      simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
      all_goals abel
    · apply Matrix.of.injective
      rw [of_add, of_mm, of_mm, of_tr, of_zero, Lam_eq, eta_eq]
      simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
      all_goals abel
    · apply Matrix.of.injective
      rw [of_mc, of_two, H_eq, L_eq]
      simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, *]
      all_goals abel
    · apply Matrix.of.injective
      rw [of_mc, of_ntwo, H_eq, Lam_eq]
      simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, *]
      all_goals abel
    · apply Matrix.of.injective
      rw [of_mc, H_eq, L_eq, Lam_eq]
      simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne, *]
      all_goals abel
  · apply Matrix.of.injective
    rw [of_add, of_mm, of_mm, of_tr, of_zero, H_eq, eta_eq]
    simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
    all_goals abel
  · intro a b
    have h1 := xL m a
    have h2 := Lx m a
    have h3 := xM m a
    have h4 := Mx m a
    have h1' := xL m b
    have h2' := Lx m b
    have h3' := xM m b
    have h4' := Mx m b
    by_cases hab : a = b
    · subst hab
      refine ⟨?_, ?_, ?_, ?_, fun h => absurd rfl h, ?_⟩
      · apply Matrix.of.injective
        rw [of_add, of_mm, of_mm, of_tr, of_zero, K_eq]
        simp
      · apply Matrix.of.injective
        rw [of_mc, of_zero]; simp
      · apply Matrix.of.injective
        rw [of_mc, of_zero]; simp
      · apply Matrix.of.injective
        rw [of_mc, of_zero, K_eq]; simp
      · intro c
        constructor
        · apply Matrix.of.injective
          rw [of_mc, of_ite, K_eq]
          simp
        · apply Matrix.of.injective
          rw [of_mc, of_ite, K_eq]
          simp
    · have h5 := xx m a b hab
      have h6 := xx m b a (Ne.symm hab)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply Matrix.of.injective
        rw [of_add, of_mm, of_mm, of_tr, of_zero, K_eq, eta_eq]
        simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
        all_goals abel
      · apply Matrix.of.injective
        rw [of_mc, of_zero, L_eq, L_eq]
        simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
        all_goals abel
      · apply Matrix.of.injective
        rw [of_mc, of_zero, Lam_eq, Lam_eq]
        simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
        all_goals abel
      · apply Matrix.of.injective
        rw [of_mc, of_zero, H_eq, K_eq]
        simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
        all_goals abel
      · intro _
        apply Matrix.of.injective
        rw [of_mc, L_eq, Lam_eq, K_eq]
        simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
        all_goals abel
      · intro c
        have g1 := xL m c
        have g2 := Lx m c
        have g3 := xM m c
        have g4 := Mx m c
        by_cases hca : c = a
        · subst hca
          constructor
          · apply Matrix.of.injective
            rw [of_mc, of_ite, K_eq]
            simp only [L_eq, if_pos rfl, if_neg (Ne.symm hab)]
            simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
            all_goals abel
          · apply Matrix.of.injective
            rw [of_mc, of_ite, K_eq]
            simp only [Lam_eq, if_pos rfl, if_neg (Ne.symm hab)]
            simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
            all_goals abel
        · by_cases hcb : c = b
          · subst hcb
            constructor
            · apply Matrix.of.injective
              rw [of_mc, of_ite, K_eq]
              simp only [L_eq, if_pos rfl, if_neg hab]
              simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
              all_goals abel
            · apply Matrix.of.injective
              rw [of_mc, of_ite, K_eq]
              simp only [Lam_eq, if_pos rfl, if_neg hab]
              simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
              all_goals abel
          · have g5 := xx m a c (Ne.symm hca)
            have g6 := xx m c a hca
            have g7 := xx m b c (Ne.symm hcb)
            have g8 := xx m c b hcb
            have n1 : ¬ b = c := Ne.symm hcb
            have n2 : ¬ a = c := Ne.symm hca
            constructor
            · apply Matrix.of.injective
              rw [of_mc, of_ite, K_eq]
              simp only [L_eq, if_neg n1, if_neg n2]
              simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
              all_goals abel
            · apply Matrix.of.injective
              rw [of_mc, of_ite, K_eq]
              simp only [Lam_eq, if_neg n1, if_neg n2]
              simp [EE, add_mul, mul_add, sub_mul, mul_sub, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, Matrix.transpose_single, *]
              all_goals abel

end LLV2

end OMA.X224w6C

open OMA.X224w6C in
theorem OMA.solution : type_of% @OMA.S_mo_331858.main := by
  refine ⟨fun R _ => kpart R, fun R _ => ⟨?_, ?_, ?_, ?_⟩, fun R _ => ⟨?_, ?_⟩⟩
  · intro a b x; exact wedge_anti a b x
  · intro v; exact so41_anti v
  · intro u v; exact ⟨so41_br u v, verb_br u v⟩
  · intro v hv; exact verb_faithful v hv
  · intro p q A1 A2 B1 B2; exact kron_part A1 A2 B1 B2
  · intro m; exact llv_part m
