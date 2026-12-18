-- Credit: @zhibuzhibu
import OMAStatements.S_mo_283176

namespace OMA.Work

open Matrix

def binaryBlock {k m : ℕ} (B : Matrix (Fin k) (Fin m) Bool) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) Bool :=
  Matrix.fromBlocks (fun i j => decide (i = j)) B
    (fun _ _ => false) (fun _ _ => false)

theorem block_rank {k m : ℕ} (B : Matrix (Fin k) (Fin m) ℚ) :
    (Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℚ) B
      (0 : Matrix (Fin m) (Fin k) ℚ) 0).rank = k := by
  let C := Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℚ) B
    (0 : Matrix (Fin m) (Fin k) ℚ) 0
  apply Nat.le_antisymm
  · let L := Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℚ)
      (0 : Matrix (Fin m) (Fin k) ℚ)
    let R := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℚ) B
    have hprod : L * R = C := by
      simp [L, R, C, Matrix.fromRows_mul_fromCols]
    have h₁ := Matrix.rank_mul_le_left L R
    rw [hprod] at h₁
    have h₂ : L.rank ≤ k := by
      simpa using Matrix.rank_le_card_width L
    exact h₁.trans h₂
  · have h := Matrix.rank_submatrix_le C Sum.inl Sum.inl
    have hsub : C.submatrix Sum.inl Sum.inl =
        (1 : Matrix (Fin k) (Fin k) ℚ) := by
      rfl
    rw [hsub, Matrix.rank_one, Fintype.card_fin] at h
    exact h

theorem binaryBlock_rank {k m : ℕ} (B : Matrix (Fin k) (Fin m) Bool) :
    ((binaryBlock B).map fun b => if b then (1 : ℚ) else 0).rank = k := by
  have hm : (binaryBlock B).map (fun b => if b then (1 : ℚ) else 0) =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℚ)
        (B.map fun b => if b then (1 : ℚ) else 0)
        (0 : Matrix (Fin m) (Fin k) ℚ) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [binaryBlock, Matrix.map_apply, Matrix.fromBlocks, Matrix.one_apply]
    · rfl
    · rfl
    · rfl
  rw [hm]
  exact block_rank _

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_283176.main := by
  classical
  intro n k hk
  let e : (Fin k ⊕ Fin (n - k)) ≃ Fin n :=
    Fintype.equivOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega)
  let f : Matrix (Fin k) (Fin (n - k)) Bool →
      {A : Matrix (Fin n) (Fin n) Bool //
        (A.map fun b => if b then (1 : ℚ) else 0).rank = k} := fun B =>
    ⟨Matrix.reindex e e (OMA.Work.binaryBlock B), by
      change (Matrix.reindex e e
        ((OMA.Work.binaryBlock B).map fun b => if b then (1 : ℚ) else 0)).rank = k
      rw [Matrix.rank_reindex]
      exact OMA.Work.binaryBlock_rank B⟩
  have hinj : Function.Injective f := by
    intro B D h
    have hval : Matrix.reindex e e (OMA.Work.binaryBlock B) =
        Matrix.reindex e e (OMA.Work.binaryBlock D) := congrArg Subtype.val h
    funext i j
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) Bool =>
      A (e (Sum.inl i)) (e (Sum.inr j))) hval
    simpa [Matrix.reindex, Matrix.submatrix, OMA.Work.binaryBlock,
      Matrix.fromBlocks] using hh
  have hcard := Nat.card_le_card_of_injective f hinj
  simpa [Matrix, Nat.card_eq_fintype_card, ← pow_mul, Nat.mul_comm] using hcard
