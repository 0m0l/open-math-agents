import OMAStatements.S_mo_219312
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_219312.main := by
  intro k V ι _ _ _ _ _ b B G hG _ A
  have hcontract_tmul : ∀ (v x y : V),
      OMA.S_mo_219312.contractRight B v (x ⊗ₜ[k] y) = B y v • x :=
    fun _ _ _ => rfl
  have hcontract_basis : ∀ (r : ι),
      OMA.S_mo_219312.contractRight B (b r) (OMA.S_mo_219312.diagTensor b A) =
        ∑ i : ι, (A * G) i r • b i := by
    intro r
    unfold OMA.S_mo_219312.diagTensor
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    have hinner :
        (∑ j : ι, OMA.S_mo_219312.contractRight B (b r) (A i j • (b i ⊗ₜ[k] b j))) =
        ∑ j : ι, (A i j * G j r) • b i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, hcontract_tmul, smul_smul, ← hG j r]
    rw [hinner]
    exact (map_sum (LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) (b i))
      (fun j => A i j * G j r) Finset.univ).symm
  constructor
  · intro hv
    have hAG : A * G = 1 := by
      ext i r
      have hbr := hv (b r)
      rw [hcontract_basis r] at hbr
      have hrepr := congrArg (fun x => b.repr x i) hbr
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hrepr
      rw [Matrix.one_apply]
      simpa [eq_comm] using hrepr
    calc A = A * (G * ⅟G) := by rw [mul_invOf_self, Matrix.mul_one]
      _ = (A * G) * ⅟G := by rw [Matrix.mul_assoc]
      _ = 1 * ⅟G := by rw [hAG]
      _ = ⅟G := Matrix.one_mul _
  · rintro rfl v
    have hbasis_eq : ∀ r : ι,
        OMA.S_mo_219312.contractRight B (b r) (OMA.S_mo_219312.diagTensor b (⅟G)) = b r := by
      intro r
      rw [hcontract_basis r, invOf_mul_self]
      simp [Matrix.one_apply]
    let f : V →ₗ[k] V :=
      { toFun := fun w => OMA.S_mo_219312.contractRight B w (OMA.S_mo_219312.diagTensor b (⅟G))
        map_add' := fun w₁ w₂ => by
          unfold OMA.S_mo_219312.diagTensor
          simp only [map_sum, map_smul, hcontract_tmul, map_add, add_smul, smul_add,
            Finset.sum_add_distrib]
        map_smul' := fun c w => by
          unfold OMA.S_mo_219312.diagTensor
          simp only [map_sum, map_smul, hcontract_tmul, RingHom.id_apply, smul_eq_mul,
            Finset.smul_sum, smul_smul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          congr 1
          exact mul_left_comm _ _ _ }
    have hfid : f = LinearMap.id := b.ext hbasis_eq
    exact LinearMap.congr_fun hfid v
