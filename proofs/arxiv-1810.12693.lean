import OMAStatements.S_arxiv_1810_12693
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  have key : ∀ A B : Matrix (Fin m) (Fin m) Dᵐᵒᵖ,
      (A * B).transpose.map MulOpposite.unop =
        B.transpose.map MulOpposite.unop * A.transpose.map MulOpposite.unop := by
    intro A B
    have := RingEquiv.mopMatrix.map_mul A B
    simpa using congrArg MulOpposite.unop this
  have one : (1 : Matrix (Fin m) (Fin m) Dᵐᵒᵖ).transpose.map MulOpposite.unop = 1 := by
    have := (RingEquiv.mopMatrix : Matrix (Fin m) (Fin m) Dᵐᵒᵖ ≃+* _).map_one
    simpa using congrArg MulOpposite.unop this
  let f : (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ → (Matrix (Fin m) (Fin m) D)ˣ := fun g =>
    ⟨(↑(g⁻¹) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ).transpose.map MulOpposite.unop,
     (↑g : Matrix (Fin m) (Fin m) Dᵐᵒᵖ).transpose.map MulOpposite.unop,
     by rw [← key, Units.mul_inv, one], by rw [← key, Units.inv_mul, one]⟩
  have finj : Function.Injective f := by
    intro g h hgh
    have := congrArg (fun u : (Matrix (Fin m) (Fin m) D)ˣ => (↑(u⁻¹) : Matrix (Fin m) (Fin m) D)) hgh
    simp only [f, Units.inv_mk] at this
    have h2 : (↑g : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) = ↑h := by
      have := congrArg (fun M : Matrix (Fin m) (Fin m) D => (M.map MulOpposite.op).transpose) this
      simpa using this
    exact Units.ext h2
  have key2 : ∀ A B : Matrix (Fin m) (Fin m) D,
      (A * B).transpose.map MulOpposite.op =
        B.transpose.map MulOpposite.op * A.transpose.map MulOpposite.op := by
    intro A B
    have := (RingEquiv.mopMatrix : Matrix (Fin m) (Fin m) Dᵐᵒᵖ ≃+* _).symm.map_mul
      (MulOpposite.op B) (MulOpposite.op A)
    simpa using this
  have one2 : (1 : Matrix (Fin m) (Fin m) D).transpose.map MulOpposite.op = 1 := by
    have := (RingEquiv.mopMatrix : Matrix (Fin m) (Fin m) Dᵐᵒᵖ ≃+* _).symm.map_one
    simpa using this
  let g' : (Matrix (Fin m) (Fin m) D)ˣ → (Matrix (Fin m) (Fin m) Dᵐᵒᵖ)ˣ := fun u =>
    ⟨(↑(u⁻¹) : Matrix (Fin m) (Fin m) D).transpose.map MulOpposite.op,
     (↑u : Matrix (Fin m) (Fin m) D).transpose.map MulOpposite.op,
     by rw [← key2, Units.mul_inv, one2], by rw [← key2, Units.inv_mul, one2]⟩
  refine ⟨{ toFun := f, invFun := g', left_inv := ?_, right_inv := ?_, map_mul' := ?_ }, ?_⟩
  · intro g; apply finj; ext : 1
    simp only [f, g', Units.inv_mk]; ext i j; simp
  · intro u; ext : 1; simp only [f, g', Units.inv_mk]; ext i j; simp
  · intro a b; ext : 1; simp [f, mul_inv_rev, key]
  · intro g; rfl
