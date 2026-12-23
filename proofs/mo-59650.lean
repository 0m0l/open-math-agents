import OMAStatements.S_mo_59650

open OMA.S_mo_59650

namespace K3Congruence

def bitMatrix (rows : Fin 22 → ℕ) : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  fun i j => if (rows i).testBit j.val then 1 else 0

def P : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  bitMatrix ![9, 84, 2, 8, 80, 32, 64, 128,
    2304, 21504, 512, 2048, 20480, 8192, 16384, 32768,
    65536, 131072, 262144, 524288, 1048576, 2097152]

def C : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  bitMatrix ![4, 9, 8, 18, 32, 80, 128, 64,
    1024, 2304, 2048, 4608, 8192, 20480, 32768, 16384,
    131072, 65536, 524288, 262144, 2097152, 1048576]

abbrev A := K3form.map (Int.cast : ℤ → ZMod 2)

abbrev J := elevenH.map (Int.cast : ℤ → ZMod 2)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma left_product : P.transpose * A = C := by
  apply Matrix.ext
  have h : ∀ i j : Fin 22, (P.transpose * A) i j = C i j := by
    letI (i j : Fin 22) : Decidable ((P.transpose * A) i j = C i j) :=
      (inferInstance : DecidableEq (ZMod 2)) _ _
    decide
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma right_product : C * P = J := by
  apply Matrix.ext
  have h : ∀ i j : Fin 22, (C * P) i j = J i j := by
    letI (i j : Fin 22) : Decidable ((C * P) i j = J i j) :=
      (inferInstance : DecidableEq (ZMod 2)) _ _
    decide
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
lemma target_square : J * J = 1 := by
  apply Matrix.ext
  have h : ∀ i j : Fin 22, (J * J) i j = (1 : Matrix (Fin 22) (Fin 22) (ZMod 2)) i j := by
    letI (i j : Fin 22) : Decidable ((J * J) i j = (1 : Matrix (Fin 22) (Fin 22) (ZMod 2)) i j) :=
      (inferInstance : DecidableEq (ZMod 2)) _ _
    decide
  exact h

end K3Congruence

theorem OMA.solution : type_of% @OMA.S_mo_59650.main := by
  open K3Congruence in
  have h : P.transpose * A * P = J := by
    rw [left_product, right_product]
  have hd := congrArg Matrix.det target_square
  rw [← h, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hd
  refine ⟨P, isUnit_iff_ne_zero.mpr ?_, h⟩
  intro hz
  simp [hz] at hd
