import OMAStatements.S_mo_261006
import Mathlib

namespace OMA.P_mo_261006

open Matrix

/-- upper unipotent block matrices with symmetric corner are symplectic -/
lemma upper_mem (n : ℕ) (S : Matrix (Fin n) (Fin n) ℂ) (hS : Sᵀ = S) :
    (fromBlocks 1 S 0 1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈
      Matrix.symplecticGroup (Fin n) ℂ := by
  rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp [hS]

lemma lower_mem (n : ℕ) :
    (fromBlocks 1 0 1 1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) ∈
      Matrix.symplecticGroup (Fin n) ℂ := by
  rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp

/-- a central element of the symplectic group squares to one -/
lemma central_sq (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (hM : M ∈ Matrix.symplecticGroup (Fin n) ℂ)
    (hc : ∀ g ∈ Matrix.symplecticGroup (Fin n) ℂ, M * g = g * M) : M * M = 1 := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  have h1 := hc _ (upper_mem n 1 (by simp))
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h1
  obtain ⟨h11, h12, -, -⟩ := h1
  have hC : C = 0 := by simpa using h11
  have hD : A = D := by
    have : A + B = B + D := by simpa using h12
    have h2 : A + B = D + B := by rw [this, add_comm]
    exact add_right_cancel h2
  have h3 := hc _ (lower_mem n)
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h3
  obtain ⟨h31, -, -, -⟩ := h3
  have hB : B = 0 := by simpa using h31
  subst hC hD hB
  have hdiag : ∀ i j, i ≠ j → A i j = 0 := by
    intro i j hij
    have h4 := hc _ (upper_mem n (diagonal (fun k => if k = j then 1 else 0))
      (diagonal_transpose _))
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h4
    obtain ⟨-, h42, -, -⟩ := h4
    have h5 := congrFun (congrFun h42 i) j
    simpa [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hij] using h5
  have hT : Aᵀ = A := by
    ext i j
    by_cases hij : i = j
    · subst hij; rfl
    · rw [transpose_apply, hdiag i j hij, hdiag j i (Ne.symm hij)]
  rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj] at hM
  obtain ⟨-, -, hM3, -⟩ := hM
  have hAA : A * A = 1 := by simpa [hT] using hM3
  rw [fromBlocks_multiply]
  simp [hAA, fromBlocks_one]

end OMA.P_mo_261006

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_261006.main := by
  intro n
  constructor
  · rintro ⟨e⟩
    by_contra hn
    have hmem : (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) ∈
        OMA.S_mo_261006.Herm n := by
      change (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))ᴴ * Matrix.J (Fin n) ℂ *
        (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) = Matrix.J (Fin n) ℂ
      simp [Matrix.conjTranspose_smul, smul_smul]
    let z : OMA.S_mo_261006.Herm n := ⟨_, hmem⟩
    have hzc : ∀ g : OMA.S_mo_261006.Herm n, z * g = g * z := by
      intro g
      apply Subtype.ext
      change (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) * g.1 =
        g.1 * (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ))
      simp
    have hw : ((e.symm z : OMA.S_mo_261006.Sp n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
        (e.symm z).1 = 1 := by
      apply OMA.P_mo_261006.central_sq n _ (e.symm z).2
      intro g hg
      have h := hzc (e ⟨g, hg⟩)
      have h2 : e.symm z * ⟨g, hg⟩ = ⟨g, hg⟩ * e.symm z := by
        apply e.injective
        simpa using h
      exact congrArg Subtype.val h2
    have hw2 : e.symm z * e.symm z = 1 := Subtype.ext hw
    have hz2 : z * z = 1 := by
      have := congrArg e hw2
      simpa using this
    have hz3 : (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) *
        (Complex.I • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)) = 1 := congrArg Subtype.val hz2
    have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have h4 := congrFun (congrFun hz3 (Sum.inl i0)) (Sum.inl i0)
    simp [smul_smul] at h4
    have h5 : (-1 : ℂ) = 1 := by simpa using h4
    norm_num at h5
  · rintro rfl
    haveI : Subsingleton (OMA.S_mo_261006.Sp 0) := Subtype.val_injective.subsingleton
    haveI : Subsingleton (OMA.S_mo_261006.Herm 0) := Subtype.val_injective.subsingleton
    haveI : Unique (OMA.S_mo_261006.Sp 0) := ⟨⟨1⟩, fun a => Subsingleton.elim _ _⟩
    haveI : Unique (OMA.S_mo_261006.Herm 0) := ⟨⟨1⟩, fun a => Subsingleton.elim _ _⟩
    exact ⟨MulEquiv.ofUnique⟩
