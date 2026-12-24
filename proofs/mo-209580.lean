import OMAStatements.S_mo_209580

open OMA.S_mo_209580

namespace OMA.P_mo_209580

lemma binom_nat (n k : ℕ) : binomInt n (k : ℤ) = (n.choose k : ℤ) := by
  simp [binomInt]

lemma zero_c (t : ℕ) (a : Fin t → ℕ) : (binomMat a 0).det = 1 := by
  classical
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i hi
    simp [binomMat, binomInt]
  · intro i j hij
    change i.val < j.val at hij
    change binomInt (a i + 0) ((a i : ℤ) - (i.val : ℤ) + (j.val : ℤ)) = 0
    unfold binomInt
    rw [if_pos (by omega)]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma two (a b c : ℕ) (hb : 1 ≤ b) :
    ((a + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a, b] c).det =
      ((Nat.choose (a + c) a : ℤ) * (Nat.choose (b + c) b : ℤ)) *
        ((a + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (b : ℤ)) := by
  have e00 : binomMat ![a,b] c 0 0 = (Nat.choose (a+c) a : ℤ) := by
    simp [binomMat, binom_nat]
  have e11 : binomMat ![a,b] c 1 1 = (Nat.choose (b+c) b : ℤ) := by
    simp [binomMat, binom_nat]
  have e01 : binomMat ![a,b] c 0 1 = (Nat.choose (a+c) (a+1) : ℤ) := by
    simp [binomMat]
    rw [← binom_nat]
    congr 1 <;> omega
  have e10 : binomMat ![a,b] c 1 0 = (Nat.choose (b+c) (b-1) : ℤ) := by
    simp [binomMat]
    rw [← binom_nat]
    congr 1 <;> omega
  have h1n := Nat.choose_succ_right_eq (a+c) a
  rw [show a+c-a=c by omega] at h1n
  have h1 : (Nat.choose (a+c) (a+1) : ℤ) * (a+1 : ℤ) =
      (Nat.choose (a+c) a : ℤ) * c := by exact_mod_cast h1n
  have h2n := Nat.choose_succ_right_eq (b+c) (b-1)
  rw [show b - 1 + 1 = b by omega, show b+c-(b-1)=c+1 by omega] at h2n
  have h2 : (Nat.choose (b+c) b : ℤ) * b =
      (Nat.choose (b+c) (b-1) : ℤ) * (c+1 : ℤ) := by exact_mod_cast h2n
  rw [Matrix.det_fin_two, e00, e11, e01, e10]
  calc
    _ = (a+1 : ℤ) * (c+1 : ℤ) * ((Nat.choose (a+c) a : ℤ) * (Nat.choose (b+c) b : ℤ)) -
      ((Nat.choose (a+c) (a+1) : ℤ) * (a+1 : ℤ)) *
      ((Nat.choose (b+c) (b-1) : ℤ) * (c+1 : ℤ)) := by ring
    _ = _ := by rw [h1, ← h2]; ring

end OMA.P_mo_209580

theorem OMA.solution : type_of% @OMA.S_mo_209580.main := by
  refine ⟨OMA.P_mo_209580.zero_c, OMA.P_mo_209580.two, ?_⟩
  intro a c ha
  rw [OMA.P_mo_209580.two a a c ha]
  ring
