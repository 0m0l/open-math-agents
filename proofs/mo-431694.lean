import OMAStatements.S_mo_431694
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_431694

private def J₁Z : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]
private def J₂Z : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 0, -1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, -1, 0, 0]]
private def J₃Z : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 0, 0, -1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]
private def Jbar₁Z : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]]
private def Jbar₂Z : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]
private def Jbar₃Z : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]]

private def liftZ (A : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  A.map (Int.cast : ℤ → ℝ)

private theorem liftZ_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (liftZ A).transpose = liftZ A.transpose := rfl

private theorem liftZ_neg (A : Matrix (Fin 4) (Fin 4) ℤ) :
    -(liftZ A) = liftZ (-A) := by
  ext i j; simp only [liftZ, Matrix.neg_apply, Matrix.map_apply, Int.cast_neg]

private theorem liftZ_sub (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    liftZ A - liftZ B = liftZ (A - B) := by
  ext i j; simp only [liftZ, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]

private theorem liftZ_zero : (0 : Matrix (Fin 4) (Fin 4) ℝ) = liftZ 0 := by
  ext i j; simp only [liftZ, Matrix.zero_apply, Matrix.map_apply, Int.cast_zero]

private theorem liftZ_one : (1 : Matrix (Fin 4) (Fin 4) ℝ) = liftZ 1 := by
  ext i j
  by_cases h : i = j
  · simp only [liftZ, Matrix.map_apply, Matrix.one_apply, h, ↓reduceIte, Int.cast_one]
  · simp only [liftZ, Matrix.map_apply, Matrix.one_apply, h, ↓reduceIte, Int.cast_zero]

private theorem liftZ_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    liftZ A * liftZ B = liftZ (A * B) := by
  ext i j
  simp only [liftZ, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

private theorem vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

private theorem fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

private theorem cast_int_01 (a : ℝ) (b : ℤ) (h : a = (b : ℝ)) : a = (b : ℝ) := h

private theorem hJ₁_eq : J₁ = liftZ J₁Z := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact Int.cast_zero.symm
    | exact Int.cast_one.symm
    | (change (-1 : ℝ) = ((-1 : ℤ) : ℝ); simp only [Int.cast_neg, Int.cast_one])
private theorem hJ₂_eq : J₂ = liftZ J₂Z := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact Int.cast_zero.symm
    | exact Int.cast_one.symm
    | (change (-1 : ℝ) = ((-1 : ℤ) : ℝ); simp only [Int.cast_neg, Int.cast_one])
private theorem hJ₃_eq : J₃ = liftZ J₃Z := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact Int.cast_zero.symm
    | exact Int.cast_one.symm
    | (change (-1 : ℝ) = ((-1 : ℤ) : ℝ); simp only [Int.cast_neg, Int.cast_one])
private theorem hJb₁_eq : Jbar₁ = liftZ Jbar₁Z := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact Int.cast_zero.symm
    | exact Int.cast_one.symm
    | (change (-1 : ℝ) = ((-1 : ℤ) : ℝ); simp only [Int.cast_neg, Int.cast_one])
private theorem hJb₂_eq : Jbar₂ = liftZ Jbar₂Z := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact Int.cast_zero.symm
    | exact Int.cast_one.symm
    | (change (-1 : ℝ) = ((-1 : ℤ) : ℝ); simp only [Int.cast_neg, Int.cast_one])
private theorem hJb₃_eq : Jbar₃ = liftZ Jbar₃Z := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    first
    | exact Int.cast_zero.symm
    | exact Int.cast_one.symm
    | (change (-1 : ℝ) = ((-1 : ℤ) : ℝ); simp only [Int.cast_neg, Int.cast_one])

private theorem sum_fin4 (f : Fin 4 → ℝ) :
    ∑ j : Fin 4, f j = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true]
  ring

private theorem comm_self_zero (A : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.S_mo_431694.comm A A = 0 := by
  simp only [OMA.S_mo_431694.comm, sub_self]

private theorem comm_sub_left (A B C : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.S_mo_431694.comm (A - B) C =
      OMA.S_mo_431694.comm A C - OMA.S_mo_431694.comm B C := by
  simp only [OMA.S_mo_431694.comm, sub_mul, mul_sub]
  abel

private theorem comm_smul_left (r : ℝ) (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.S_mo_431694.comm (r • A) B = r • OMA.S_mo_431694.comm A B := by
  simp only [OMA.S_mo_431694.comm, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem comm_anti (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    OMA.S_mo_431694.comm B A = -OMA.S_mo_431694.comm A B := by
  simp only [OMA.S_mo_431694.comm, neg_sub]

theorem OMA.solution : type_of% @OMA.S_mo_431694.main := by
  have ht1 : J₁.transpose = -J₁ := by
    rw [hJ₁_eq, liftZ_transpose, liftZ_neg]; exact congr_arg liftZ (by decide)
  have ht2 : J₂.transpose = -J₂ := by
    rw [hJ₂_eq, liftZ_transpose, liftZ_neg]; exact congr_arg liftZ (by decide)
  have ht3 : J₃.transpose = -J₃ := by
    rw [hJ₃_eq, liftZ_transpose, liftZ_neg]; exact congr_arg liftZ (by decide)
  have htb1 : Jbar₁.transpose = -Jbar₁ := by
    rw [hJb₁_eq, liftZ_transpose, liftZ_neg]; exact congr_arg liftZ (by decide)
  have htb2 : Jbar₂.transpose = -Jbar₂ := by
    rw [hJb₂_eq, liftZ_transpose, liftZ_neg]; exact congr_arg liftZ (by decide)
  have htb3 : Jbar₃.transpose = -Jbar₃ := by
    rw [hJb₃_eq, liftZ_transpose, liftZ_neg]; exact congr_arg liftZ (by decide)
  have hJ11 : J₁ * J₁ = -1 := by
    rw [hJ₁_eq, liftZ_mul, liftZ_one, liftZ_neg]; exact congr_arg liftZ (by decide)
  have hJ22 : J₂ * J₂ = -1 := by
    rw [hJ₂_eq, liftZ_mul, liftZ_one, liftZ_neg]; exact congr_arg liftZ (by decide)
  have hJ33 : J₃ * J₃ = -1 := by
    rw [hJ₃_eq, liftZ_mul, liftZ_one, liftZ_neg]; exact congr_arg liftZ (by decide)
  have hJ12 : J₁ * J₂ = J₃ := by
    rw [hJ₁_eq, hJ₂_eq, hJ₃_eq, liftZ_mul]; exact congr_arg liftZ (by decide)
  have hJ23 : J₂ * J₃ = J₁ := by
    rw [hJ₂_eq, hJ₃_eq, hJ₁_eq, liftZ_mul]; exact congr_arg liftZ (by decide)
  have hJ31 : J₃ * J₁ = J₂ := by
    rw [hJ₃_eq, hJ₁_eq, hJ₂_eq, liftZ_mul]; exact congr_arg liftZ (by decide)
  have hJb11 : Jbar₁ * Jbar₁ = -1 := by
    rw [hJb₁_eq, liftZ_mul, liftZ_one, liftZ_neg]; exact congr_arg liftZ (by decide)
  have hJb22 : Jbar₂ * Jbar₂ = -1 := by
    rw [hJb₂_eq, liftZ_mul, liftZ_one, liftZ_neg]; exact congr_arg liftZ (by decide)
  have hJb33 : Jbar₃ * Jbar₃ = -1 := by
    rw [hJb₃_eq, liftZ_mul, liftZ_one, liftZ_neg]; exact congr_arg liftZ (by decide)
  have hJb12 : Jbar₁ * Jbar₂ = Jbar₃ := by
    rw [hJb₁_eq, hJb₂_eq, hJb₃_eq, liftZ_mul]; exact congr_arg liftZ (by decide)
  have hJb23 : Jbar₂ * Jbar₃ = Jbar₁ := by
    rw [hJb₂_eq, hJb₃_eq, hJb₁_eq, liftZ_mul]; exact congr_arg liftZ (by decide)
  have hJb31 : Jbar₃ * Jbar₁ = Jbar₂ := by
    rw [hJb₃_eq, hJb₁_eq, hJb₂_eq, liftZ_mul]; exact congr_arg liftZ (by decide)
  have hc11 : OMA.S_mo_431694.comm J₁ Jbar₁ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₁_eq, hJb₁_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc12 : OMA.S_mo_431694.comm J₁ Jbar₂ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₁_eq, hJb₂_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc13 : OMA.S_mo_431694.comm J₁ Jbar₃ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₁_eq, hJb₃_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc21 : OMA.S_mo_431694.comm J₂ Jbar₁ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₂_eq, hJb₁_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc22 : OMA.S_mo_431694.comm J₂ Jbar₂ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₂_eq, hJb₂_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc23 : OMA.S_mo_431694.comm J₂ Jbar₃ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₂_eq, hJb₃_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc31 : OMA.S_mo_431694.comm J₃ Jbar₁ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₃_eq, hJb₁_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc32 : OMA.S_mo_431694.comm J₃ Jbar₂ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₃_eq, hJb₂_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hc33 : OMA.S_mo_431694.comm J₃ Jbar₃ = 0 := by
    rw [OMA.S_mo_431694.comm, hJ₃_eq, hJb₃_eq, liftZ_mul, liftZ_mul, liftZ_sub, liftZ_zero]
    exact congr_arg liftZ (by decide)
  have hJ21 : J₂ * J₁ = -J₃ := by
    calc J₂ * J₁ = (J₃ * J₁) * J₁ := by rw [hJ31]
      _ = J₃ * (J₁ * J₁) := by rw [Matrix.mul_assoc]
      _ = -J₃ := by rw [hJ11, mul_neg, mul_one]
  have hJ13 : J₁ * J₃ = -J₂ := by
    calc J₁ * J₃ = (J₂ * J₃) * J₃ := by rw [hJ23]
      _ = J₂ * (J₃ * J₃) := by rw [Matrix.mul_assoc]
      _ = -J₂ := by rw [hJ33, mul_neg, mul_one]
  have hJb21 : Jbar₂ * Jbar₁ = -Jbar₃ := by
    calc Jbar₂ * Jbar₁ = (Jbar₃ * Jbar₁) * Jbar₁ := by rw [hJb31]
      _ = Jbar₃ * (Jbar₁ * Jbar₁) := by rw [Matrix.mul_assoc]
      _ = -Jbar₃ := by rw [hJb11, mul_neg, mul_one]
  have hJb32 : Jbar₃ * Jbar₂ = -Jbar₁ := by
    calc Jbar₃ * Jbar₂ = (Jbar₁ * Jbar₂) * Jbar₂ := by rw [hJb12]
      _ = Jbar₁ * (Jbar₂ * Jbar₂) := by rw [Matrix.mul_assoc]
      _ = -Jbar₁ := by rw [hJb22, mul_neg, mul_one]
  have hJb13 : Jbar₁ * Jbar₃ = -Jbar₂ := by
    calc Jbar₁ * Jbar₃ = (Jbar₂ * Jbar₃) * Jbar₃ := by rw [hJb23]
      _ = Jbar₂ * (Jbar₃ * Jbar₃) := by rw [Matrix.mul_assoc]
      _ = -Jbar₂ := by rw [hJb33, mul_neg, mul_one]
  have hcJ12 : OMA.S_mo_431694.comm J₁ J₂ = (2 : ℝ) • J₃ := by
    simp only [OMA.S_mo_431694.comm, hJ12, hJ21, sub_neg_eq_add, two_smul]
  have hcJ13 : OMA.S_mo_431694.comm J₁ J₃ = (-2 : ℝ) • J₂ := by
    rw [OMA.S_mo_431694.comm, hJ13, hJ31]
    ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcJb12 : OMA.S_mo_431694.comm Jbar₁ Jbar₂ = (2 : ℝ) • Jbar₃ := by
    simp only [OMA.S_mo_431694.comm, hJb12, hJb21, sub_neg_eq_add, two_smul]
  have hcJb23 : OMA.S_mo_431694.comm Jbar₂ Jbar₃ = (2 : ℝ) • Jbar₁ := by
    simp only [OMA.S_mo_431694.comm, hJb23, hJb32, sub_neg_eq_add, two_smul]
  have hcJb31 : OMA.S_mo_431694.comm Jbar₃ Jbar₁ = (2 : ℝ) • Jbar₂ := by
    simp only [OMA.S_mo_431694.comm, hJb31, hJb13, sub_neg_eq_add, two_smul]
  have hcJb21 : OMA.S_mo_431694.comm Jbar₂ Jbar₁ = -(2 : ℝ) • Jbar₃ := by
    rw [comm_anti, hcJb12, neg_smul]
  have hcJb32 : OMA.S_mo_431694.comm Jbar₃ Jbar₂ = -(2 : ℝ) • Jbar₁ := by
    rw [comm_anti, hcJb23, neg_smul]
  have hcJb13 : OMA.S_mo_431694.comm Jbar₁ Jbar₃ = -(2 : ℝ) • Jbar₂ := by
    rw [comm_anti, hcJb31, neg_smul]
  have hcb11 : OMA.S_mo_431694.comm Jbar₁ J₁ = 0 := by rw [comm_anti, hc11, neg_zero]
  have hcb21 : OMA.S_mo_431694.comm Jbar₂ J₁ = 0 := by rw [comm_anti, hc12, neg_zero]
  have hcb31 : OMA.S_mo_431694.comm Jbar₃ J₁ = 0 := by rw [comm_anti, hc13, neg_zero]
  have hcb12 : OMA.S_mo_431694.comm Jbar₁ J₂ = 0 := by rw [comm_anti, hc21, neg_zero]
  have hcb22 : OMA.S_mo_431694.comm Jbar₂ J₂ = 0 := by rw [comm_anti, hc22, neg_zero]
  have hcb32 : OMA.S_mo_431694.comm Jbar₃ J₂ = 0 := by rw [comm_anti, hc23, neg_zero]
  have hcb13 : OMA.S_mo_431694.comm Jbar₁ J₃ = 0 := by rw [comm_anti, hc31, neg_zero]
  have hcb23 : OMA.S_mo_431694.comm Jbar₂ J₃ = 0 := by rw [comm_anti, hc32, neg_zero]
  have hcb33 : OMA.S_mo_431694.comm Jbar₃ J₃ = 0 := by rw [comm_anti, hc33, neg_zero]
  have h6 : ∀ p a₁ a₂ a₃ : ℝ,
      let ω := (p / 2) • J₁ - (a₁ / 2) • Jbar₁ - (a₂ / 2) • Jbar₂ - (a₃ / 2) • Jbar₃
      ω.transpose = -ω ∧
      OMA.S_mo_431694.comm ω J₁ = 0 ∧
      OMA.S_mo_431694.comm ω J₂ = p • J₃ ∧
      OMA.S_mo_431694.comm ω J₃ = (-p) • J₂ ∧
      OMA.S_mo_431694.comm ω Jbar₁ = a₂ • Jbar₃ - a₃ • Jbar₂ ∧
      OMA.S_mo_431694.comm ω Jbar₂ = a₃ • Jbar₁ - a₁ • Jbar₃ ∧
      OMA.S_mo_431694.comm ω Jbar₃ = a₁ • Jbar₂ - a₂ • Jbar₁ ∧
      ∀ p' a₁' a₂' a₃' : ℝ,
        (p' / 2) • J₁ - (a₁' / 2) • Jbar₁ - (a₂' / 2) • Jbar₂ - (a₃' / 2) • Jbar₃ = ω →
        p' = p ∧ a₁' = a₁ ∧ a₂' = a₂ ∧ a₃' = a₃ := by
    intro p a₁ a₂ a₃
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Matrix.transpose_sub, Matrix.transpose_smul, ht1, htb1, htb2, htb3, smul_neg]
      abel
    · simp only [comm_sub_left, comm_smul_left, comm_self_zero, hcb11, hcb21, hcb31,
        smul_zero, sub_zero]
    · simp only [comm_sub_left, comm_smul_left, hcJ12, hcb12, hcb22, hcb32,
        smul_zero, sub_zero, smul_smul]
      congr 1; ring
    · simp only [comm_sub_left, comm_smul_left, hcJ13, hcb13, hcb23, hcb33,
        smul_zero, sub_zero, smul_smul]
      congr 1; ring
    · simp only [comm_sub_left, comm_smul_left, hc11, comm_self_zero, hcJb21, hcJb31,
        smul_zero, zero_sub, sub_zero, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [comm_sub_left, comm_smul_left, hc12, comm_self_zero, hcJb12, hcJb32,
        smul_zero, zero_sub, sub_zero, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · simp only [comm_sub_left, comm_smul_left, hc13, comm_self_zero, hcJb13, hcJb23,
        smul_zero, zero_sub, sub_zero, smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
    · intro p' a₁' a₂' a₃' heq
      have e01 := congr_fun (congr_fun heq 0) 1
      have e23 := congr_fun (congr_fun heq 2) 3
      have e02 := congr_fun (congr_fun heq 0) 2
      have e03 := congr_fun (congr_fun heq 0) 3
      dsimp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        J₁, Jbar₁, Jbar₂, Jbar₃, Matrix.of_apply] at e01 e23 e02 e03
      change (p' / 2) * (-1) - (a₁' / 2) * 1 - (a₂' / 2) * 0 - (a₃' / 2) * 0 =
        (p / 2) * (-1) - (a₁ / 2) * 1 - (a₂ / 2) * 0 - (a₃ / 2) * 0 at e01
      change (p' / 2) * (-1) - (a₁' / 2) * (-1) - (a₂' / 2) * 0 - (a₃' / 2) * 0 =
        (p / 2) * (-1) - (a₁ / 2) * (-1) - (a₂ / 2) * 0 - (a₃ / 2) * 0 at e23
      change (p' / 2) * 0 - (a₁' / 2) * 0 - (a₂' / 2) * 1 - (a₃' / 2) * 0 =
        (p / 2) * 0 - (a₁ / 2) * 0 - (a₂ / 2) * 1 - (a₃ / 2) * 0 at e02
      change (p' / 2) * 0 - (a₁' / 2) * 0 - (a₂' / 2) * 0 - (a₃' / 2) * 1 =
        (p / 2) * 0 - (a₁ / 2) * 0 - (a₂ / 2) * 0 - (a₃ / 2) * 1 at e03
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have h5 : ∀ ω : Matrix (Fin 4) (Fin 4) ℝ, ω.transpose = -ω →
      (OMA.S_mo_431694.comm ω J₁ = 0 ↔
        ∃ p a₁ a₂ a₃ : ℝ,
          ω = (p / 2) • J₁ - (a₁ / 2) • Jbar₁ - (a₂ / 2) • Jbar₂ - (a₃ / 2) • Jbar₃) := by
    intro ω hskew
    constructor
    · intro hcomm
      refine ⟨-(ω 0 1 + ω 2 3), ω 2 3 - ω 0 1, -2 * ω 0 2, -2 * ω 0 3, ?_⟩
      have s : ∀ i j : Fin 4, ω j i = -ω i j := fun i j => by
        have := congr_fun (congr_fun hskew i) j
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using this
      have c : ∀ i j : Fin 4, (OMA.S_mo_431694.comm ω J₁) i j = 0 := fun i j => by
        have := congr_fun (congr_fun hcomm i) j
        simpa only [Matrix.zero_apply] using this
      have s00 := s 0 0; have s11 := s 1 1; have s22 := s 2 2; have s33 := s 3 3
      have s01 := s 0 1; have s02 := s 0 2; have s03 := s 0 3
      have s12 := s 1 2; have s13 := s 1 3; have s23 := s 2 3
      have c02 := c 0 2; have c03 := c 0 3
      simp only [OMA.S_mo_431694.comm, Matrix.sub_apply, Matrix.mul_apply,
        sum_fin4] at c02 c03
      change ω 0 0 * 0 + ω 0 1 * 0 + ω 0 2 * 0 + ω 0 3 * 1 -
        (0 * ω 0 2 + (-1) * ω 1 2 + 0 * ω 2 2 + 0 * ω 3 2) = 0 at c02
      change ω 0 0 * 0 + ω 0 1 * 0 + ω 0 2 * (-1) + ω 0 3 * 0 -
        (0 * ω 0 3 + (-1) * ω 1 3 + 0 * ω 2 3 + 0 * ω 3 3) = 0 at c03
      ext i j
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        (simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          J₁, Jbar₁, Jbar₂, Jbar₃, Matrix.of_apply, vec4_0, vec4_1, vec4_2, vec4_3];
         linarith)
    · rintro ⟨p, a₁, a₂, a₃, rfl⟩
      exact (h6 p a₁ a₂ a₃).2.1
  exact ⟨⟨ht1, ht2, ht3, htb1, htb2, htb3⟩,
    ⟨hJ11, hJ22, hJ33, hJ12, hJ23, hJ31⟩,
    ⟨hJb11, hJb22, hJb33, hJb12, hJb23, hJb31⟩,
    ⟨hc11, hc12, hc13, hc21, hc22, hc23, hc31, hc32, hc33⟩,
    h5, h6⟩
