import OMAStatements.S_mo_395613
import Mathlib

open OMA.S_mo_395613

theorem OMA.solution : type_of% @OMA.S_mo_395613.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Block 3x3 affine multiplication, determinant, and inverse
    intro R _ A₁ A₂ v₁ v₂
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [affMat, Matrix.mul_apply, Fin.sum_univ_two] <;> try ring
    · rw [Matrix.det_fin_three, Matrix.det_fin_two]
      simp [affMat]
    · intro h12 h21
      constructor
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have h00 : A₁ 0 0 * A₂ 0 0 + A₁ 0 1 * A₂ 1 0 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h12
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have h01 : A₁ 0 0 * A₂ 0 1 + A₁ 0 1 * A₂ 1 1 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) h12
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have h10 : A₁ 1 0 * A₂ 0 0 + A₁ 1 1 * A₂ 1 0 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) h12
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have h11 : A₁ 1 0 * A₂ 0 1 + A₁ 1 1 * A₂ 1 1 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) h12
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        fin_cases i <;> fin_cases j <;>
          simp [affMat] <;>
          first
          | exact h00
          | exact h01
          | exact h10
          | exact h11
          | linear_combination -v₁ 0 * h00 - v₁ 1 * h01
          | linear_combination -v₁ 0 * h10 - v₁ 1 * h11
          | ring
      · ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        have h00 : A₂ 0 0 * A₁ 0 0 + A₂ 0 1 * A₁ 1 0 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) h21
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have h01 : A₂ 0 0 * A₁ 0 1 + A₂ 0 1 * A₁ 1 1 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) h21
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have h10 : A₂ 1 0 * A₁ 0 0 + A₂ 1 1 * A₁ 1 0 = 0 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) h21
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        have h11 : A₂ 1 0 * A₁ 0 1 + A₂ 1 1 * A₁ 1 1 = 1 := by
          have := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 1) h21
          simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
        fin_cases i <;> fin_cases j <;>
          simp [affMat] <;>
          first
          | exact h00
          | exact h01
          | exact h10
          | exact h11
          | ring
  · -- 2. Translation conjugation = Kummer 1-coboundary shift
    intro R _ A c t₀
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [affMat, Matrix.mul_apply, Fin.sum_univ_three] <;> try ring
  · -- 3. Homomorphism <=> A multiplicative + Kummer 1-cocycle law
    intro R _ G _ A c
    constructor
    · intro h g h'
      have hgh := h g h'
      refine ⟨?_, ?_⟩
      · ext i j
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M i.castSucc j.castSucc) hgh
        fin_cases i <;> fin_cases j <;>
          simp [affMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] at this ⊢
        all_goals exact this.symm
      · funext i
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) R ↦ M i.castSucc 2) hgh
        fin_cases i <;>
          simp [affMat, Matrix.mul_apply, Fin.sum_univ_three] at this ⊢
        all_goals exact this.symm
    · intro h g h'
      obtain ⟨hA, hc⟩ := h g h'
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [affMat, hA, hc, Matrix.mul_apply, Fin.sum_univ_two] <;> try ring
  · -- 4. Sah's lemma step for odd prime p: -I kills H^1(GL_2(F_p), F_p^2)
    intro p hp hodd
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
      rcases hodd with ⟨k, hk⟩
      have := hp.two_le
      omega
    have hm2ne : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2ne
    refine ⟨IsUnit.mk0 (-2 : ZMod p) hm2ne, ?_⟩
    intro v
    dsimp only
    funext i
    simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_neg_eq_add, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> field_simp [hm2ne] <;> ring
  · -- 5. Exact cardinalities |GL_2(F_p)| and |Aff_2(F_p)|
    intro p hp
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hgl : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = p * (p - 1) ^ 2 * (p + 1) := by
      rw [Matrix.card_GL_field]
      simp [ZMod.card]
      have hp2 : 2 ≤ p := hp.two_le
      have h1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by
        zify [show 1 ≤ p by omega, show 1 ≤ p ^ 2 by nlinarith]; ring
      have h2 : p ^ 2 - p = p * (p - 1) := by
        zify [show 1 ≤ p by omega, show p ≤ p ^ 2 by nlinarith]; ring
      rw [h1, h2]; ring
    refine ⟨hgl, ?_⟩
    rw [Nat.card_prod, hgl, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    ring
