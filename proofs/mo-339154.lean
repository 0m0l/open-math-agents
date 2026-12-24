import OMAStatements.S_mo_339154
import Mathlib.Tactic

open OMA.S_mo_339154

theorem OMA.solution : type_of% @OMA.S_mo_339154.main := by
  intro n hn
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have trace_scalar (c : ℝ) : (c • I).trace = c * (n : ℝ) := by
    simp [I, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have sym_scalar (c : ℝ) : (c • I).transpose = c • I := by
    simp [I, Matrix.transpose_smul, Matrix.transpose_one]
  have scalar_mem (c : ℝ) : c • I ∈ scalarMat n :=
    Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  have scalar_le : scalarMat n ≤ symMat n := by
    intro A hA
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
    exact sym_scalar c
  have traceless_le : tracelessSym n ≤ symMat n := fun _ h => h.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm (sup_le scalar_le traceless_le)
    intro A hA
    let c : ℝ := A.trace / n
    have hs : A.transpose = A := hA
    apply Submodule.mem_sup.mpr
    refine ⟨c • I, scalar_mem c, A - c • I, ?_, ?_⟩
    · change (A - c • I).transpose = A - c • I ∧ (A - c • I).trace = 0
      constructor
      · simp [Matrix.transpose_sub, hs, sym_scalar]
      · rw [Matrix.trace_sub, trace_scalar, div_mul_cancel₀ _ hn0, sub_self]
    · abel
  · apply le_antisymm _ bot_le
    intro A hA
    obtain ⟨hc, ht⟩ := hA
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hc
    have hz : (c • I).trace = 0 := ht.2
    rw [trace_scalar] at hz
    have hc0 := (mul_eq_zero.mp hz).resolve_right hn0
    simp [hc0]
  · intro h
    have hI : I ∈ scalarMat n := Submodule.mem_span_singleton_self I
    rw [h, Submodule.mem_bot] at hI
    have ht := congrArg Matrix.trace hI
    exact hn0 (by simpa [I, Matrix.trace_one] using ht)
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by
      intro e
      have he := congrArg Fin.val e
      change 0 = 1 at he
      omega
    let B := Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)
    have hB : B ∈ tracelessSym n := by
      change B.transpose = B ∧ B.trace = 0
      constructor
      · simp [B, Matrix.transpose_add, Matrix.transpose_single, add_comm]
      · simp [B, Matrix.trace_add, Matrix.trace_single_eq_of_ne, hij, Ne.symm hij]
    intro h
    rw [h, Submodule.mem_bot] at hB
    have e := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) hB
    simpa [B, Matrix.add_apply, Matrix.single_apply, Ne.symm hij] using e
  · intro Q
    have hQ : Q.val * Q.val.transpose = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.property
    have hQt : Q.val.transpose * Q.val = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.property
    have hs (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ symMat n) :
        Q.val * A * Q.val.transpose ∈ symMat n := by
      change A.transpose = A at hA
      change (Q.val * A * Q.val.transpose).transpose = Q.val * A * Q.val.transpose
      simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]
    refine ⟨?_, ?_, hs⟩
    · intro A hA
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
      apply Submodule.mem_span_singleton.mpr
      exact ⟨c, by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hQ]⟩
    · intro A hA
      change A.transpose = A ∧ A.trace = 0 at hA
      refine ⟨hs A hA.1, ?_⟩
      rw [Matrix.trace_mul_cycle, hQt, one_mul, hA.2]
