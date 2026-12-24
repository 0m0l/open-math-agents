import OMAStatements.S_mo_446272

open OMA.S_mo_446272 MvPolynomial

namespace SignAction

noncomputable section

abbrev U := Matrix.unitaryGroup (Fin 1) ℂ
abbrev P := MvPolynomial (Fin 1) ℂ

def G : Subgroup U where
  carrier := {g | g = 1 ∨ g = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

lemma finiteG : Finite G := by
  have h : (G : Set U) = {1, -1} := rfl
  exact Set.finite_coe_iff.mpr (by rw [h]; simp)

lemma splitPoly (p : P) :
    ∃ a b : P, p = expand 2 a + expand 2 b * X 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨c,d,rfl⟩ := hq
    exact ⟨a+c,b+d,by rw [map_add, map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨a,b,rfl⟩ := hp
    have hi : i = 0 := Subsingleton.elim _ _
    exact ⟨b * X 0, a, by rw [hi, map_mul, expand_X]; ring⟩

lemma negX : pullbackPoly (-1 : U) (X 0) = -X 0 := by
  simp [pullbackPoly]
  change C ((-1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0) * X 0 = -X 0
  simp

lemma fixed (p : P) : expand 2 p ∈ quotientAlgebra G := by
  intro g hg
  have H : (pullbackPoly g).comp (expand 2) = (expand 2 : P →ₐ[ℂ] P) := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, AlgHom.comp_apply, expand_X, map_pow]
    rcases hg with rfl | rfl
    · simp [pullbackPoly]
    · rw [negX, neg_sq]
  exact DFunLike.congr_fun H p

lemma smoothG : Algebra.Smooth ℂ (quotientAlgebra G) := by
  let f : P →ₐ[ℂ] quotientAlgebra G :=
    (expand 2).codRestrict _ fixed
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact expand_injective (by decide : 0 < 2) (congrArg Subtype.val h)
    · rintro ⟨p,hp⟩
      have h := hp (-1) (Or.inr rfl)
      obtain ⟨a,b,rfl⟩ := splitPoly p
      rw [map_add, map_mul, fixed a (-1) (Or.inr rfl),
        fixed b (-1) (Or.inr rfl), negX, mul_neg] at h
      have he := add_left_cancel h
      have hz : expand 2 b * X 0 = 0 := neg_eq_self.mp he
      refine ⟨a, Subtype.ext ?_⟩
      change expand 2 a = expand 2 a + expand 2 b * X 0
      rw [hz, add_zero]
  let e := AlgEquiv.ofBijective f hf
  exact ⟨Algebra.FormallySmooth.of_equiv e, Algebra.FinitePresentation.equiv e⟩

end

end SignAction

open SignAction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446272.main) := by
  intro H
  have free : ∀ g ∈ G, ∀ v : Fin 1 → ℂ, v ≠ 0 → g.val.mulVec v = v → g = 1 := by
    rintro g (rfl | rfl) v hv h
    · rfl
    · change (-1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec v = v at h
      rw [Matrix.neg_mulVec, Matrix.one_mulVec] at h
      exact (hv (neg_eq_self.mp h)).elim
  have h := H 1 G finiteG free (Or.inl smoothG) (-1) (Or.inr rfl)
  change (-1 : Matrix (Fin 1) (Fin 1) ℂ).det = 1 at h
  norm_num [Matrix.det_fin_one] at h
