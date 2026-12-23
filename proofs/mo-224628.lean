import OMAStatements.S_mo_224628

open Matrix OMA.S_mo_224628

namespace RicciProof

variable {n : ℕ} {R g A : Matrix (Fin n) (Fin n) ℝ}

lemma shift (h : CompatibleMetric R g) (a : ℝ) :
    (g * (R - a • (1 : Matrix (Fin n) (Fin n) ℝ))).IsSymm := by
  have hg : gᵀ = g := h.1.1
  have hr : (g * R)ᵀ = g * R := h.2
  unfold Matrix.IsSymm
  rw [mul_sub, mul_smul_comm, mul_one, transpose_sub, transpose_smul, hr, hg]

lemma energy (h : (g * A).IsSymm) (v : Fin n → ℝ) :
    v ⬝ᵥ (g *ᵥ ((A ^ 2) *ᵥ v)) = (A *ᵥ v) ⬝ᵥ (g *ᵥ (A *ᵥ v)) := by
  have hs : (g * A)ᵀ = g * A := h
  rw [pow_two, ← mulVec_mulVec, mulVec_mulVec (A *ᵥ v) g A,
    dotProduct_mulVec, ← mulVec_transpose, hs, ← mulVec_mulVec,
    dotProduct_comm]

lemma jordan (hg : IsRiemannianMetric g) (ha : (g * A).IsSymm)
    (v : Fin n → ℝ) (hv : (A ^ 2) *ᵥ v = 0) : A *ᵥ v = 0 := by
  by_contra hn
  have hp := hg.2 _ hn
  rw [← energy ha, hv, mulVec_zero, dotProduct_zero] at hp
  exact lt_irrefl _ hp

end RicciProof

open RicciProof

theorem OMA.solution : type_of% @OMA.S_mo_224628.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R g h
    constructor
    · intro a v
      exact jordan h.1 (shift h a) v
    · intro a b v hb hv
      by_contra hn
      let A := R - a • (1 : Matrix (Fin n) (Fin n) ℝ)
      have ha : (g * A).IsSymm := shift h a
      have he := congrArg (fun w => v ⬝ᵥ (g *ᵥ w)) hv
      change v ⬝ᵥ (g *ᵥ ((A ^ 2 + b ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v)) =
        v ⬝ᵥ (g *ᵥ 0) at he
      rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul,
        dotProduct_add, energy ha, dotProduct_smul, smul_eq_mul,
        mulVec_zero, dotProduct_zero] at he
      have hp : 0 ≤ (A *ᵥ v) ⬝ᵥ (g *ᵥ (A *ᵥ v)) := by
        by_cases hz : A *ᵥ v = 0
        · simp [hz]
        · exact (h.1.2 _ hz).le
      exact (add_pos_of_nonneg_of_pos hp
        (mul_pos (sq_pos_of_ne_zero hb) (h.1.2 v hn))).ne' he
  · rintro n R ⟨P, d, hd⟩
    have hr : P.val * R = diagonal d * P.val := by
      rw [← hd, mul_assoc (P.val * R)]
      simp
    refine ⟨P.valᵀ * P.val, ⟨?_, ?_⟩, ?_⟩
    · unfold Matrix.IsSymm
      rw [transpose_mul, transpose_transpose]
    · intro v hv
      have hn : P.val *ᵥ v ≠ 0 := by
        intro hz
        apply hv
        simpa [mulVec_mulVec] using congrArg (fun w => P⁻¹.val *ᵥ w) hz
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        (Ne.symm (mt dotProduct_self_eq_zero.mp hn))
    · unfold Matrix.IsSymm
      rw [mul_assoc, hr, transpose_mul, transpose_mul, diagonal_transpose,
        transpose_transpose, mul_assoc]
  · intro n hn
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j 1
    refine ⟨A, ?_⟩
    intro g h
    have hz : (A ^ 2) *ᵥ (Pi.single j 1) = 0 := by
      rw [pow_two, ← mulVec_mulVec]
      simp [A, single_mulVec_eq, hij, Ne.symm hij]
    have he := jordan h.1 h.2 _ hz
    have hi := congrFun he i
    simp [A, single_mulVec_eq] at hi
