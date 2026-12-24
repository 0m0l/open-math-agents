import OMAStatements.S_mo_289096
import Mathlib

namespace OMA.W272d

open OMA.S_mo_289096
open scoped Matrix.Norms.Operator Manifold

noncomputable section

def carr : Set MatrixLie := {M | ∀ i j, ¬ (i = 0 ∧ (j = 1 ∨ j = 2)) → M i j = 0}

theorem carr_mul {a b : MatrixLie} (ha : a ∈ carr) (hb : b ∈ carr) : a * b = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l = 0
  · subst hl; rw [ha i 0 (by simp), zero_mul]
  · rw [hb l j (by tauto), mul_zero]

def hS : LieSubalgebra ℝ MatrixLie where
  carrier := carr
  add_mem' := by
    intro a b ha hb i j hij
    simp [ha i j hij, hb i j hij]
  zero_mem' := by intro i j _; rfl
  smul_mem' := by
    intro c a ha i j hij
    simp [ha i j hij]
  lie_mem' := by
    intro a b ha hb
    rw [Ring.lie_def, carr_mul ha hb, carr_mul hb ha, sub_zero]
    intro i j _; rfl

theorem hS_mul (a b : hS) : (a : MatrixLie) * (b : MatrixLie) = 0 := carr_mul a.2 b.2

def conj (a : hS) : MatrixLie ≃ₗ⁅ℝ⁆ MatrixLie where
  toFun X := (1 + (a : MatrixLie)) * X * (1 - (a : MatrixLie))
  invFun X := (1 - (a : MatrixLie)) * X * (1 + (a : MatrixLie))
  map_add' X Y := by noncomm_ring
  map_smul' c X := by simp
  map_lie' := by
    intro X Y
    have hw : (1 - (a : MatrixLie)) * (1 + (a : MatrixLie)) = 1 := by
      rw [show (1 - (a : MatrixLie)) * (1 + (a : MatrixLie)) = 1 - (a : MatrixLie) * a by
        noncomm_ring, hS_mul, sub_zero]
    simp only [Ring.lie_def]
    have key : ∀ P Q : MatrixLie, (1 + (a : MatrixLie)) * P * (1 - (a : MatrixLie)) *
        ((1 + (a : MatrixLie)) * Q * (1 - (a : MatrixLie))) =
        (1 + (a : MatrixLie)) * (P * Q) * (1 - (a : MatrixLie)) := by
      intro P Q
      calc _ = (1 + (a : MatrixLie)) * P * ((1 - (a : MatrixLie)) * (1 + (a : MatrixLie))) * Q *
          (1 - (a : MatrixLie)) := by simp only [mul_assoc]
        _ = _ := by rw [hw, mul_one]; simp only [mul_assoc]
    rw [key, key]; noncomm_ring
  left_inv X := by
    have hw : (1 - (a : MatrixLie)) * (1 + (a : MatrixLie)) = 1 := by
      rw [show (1 - (a : MatrixLie)) * (1 + (a : MatrixLie)) = 1 - (a : MatrixLie) * a by
        noncomm_ring, hS_mul, sub_zero]
    show (1 - (a : MatrixLie)) * ((1 + (a : MatrixLie)) * X * (1 - (a : MatrixLie))) *
      (1 + (a : MatrixLie)) = X
    calc _ = ((1 - (a : MatrixLie)) * (1 + (a : MatrixLie))) * X *
        ((1 - (a : MatrixLie)) * (1 + (a : MatrixLie))) := by simp only [mul_assoc]
      _ = X := by rw [hw, one_mul, mul_one]
  right_inv X := by
    have hw : (1 + (a : MatrixLie)) * (1 - (a : MatrixLie)) = 1 := by
      rw [show (1 + (a : MatrixLie)) * (1 - (a : MatrixLie)) = 1 - (a : MatrixLie) * a by
        noncomm_ring, hS_mul, sub_zero]
    show (1 + (a : MatrixLie)) * ((1 - (a : MatrixLie)) * X * (1 + (a : MatrixLie))) *
      (1 - (a : MatrixLie)) = X
    calc _ = ((1 + (a : MatrixLie)) * (1 - (a : MatrixLie))) * X *
        ((1 + (a : MatrixLie)) * (1 - (a : MatrixLie))) := by simp only [mul_assoc]
      _ = X := by rw [hw, one_mul, mul_one]

theorem conj_apply (a : hS) (X : MatrixLie) :
    conj a X = (1 + (a : MatrixLie)) * X * (1 - (a : MatrixLie)) := rfl

theorem gen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : E) :
    VectorField.mlieBracket 𝓘(ℝ, E) (fun _ => v : (x : E) → TangentSpace 𝓘(ℝ, E) x)
      (fun _ => w : (x : E) → TangentSpace 𝓘(ℝ, E) x) 0 = 0 := by
  have := VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ) (E := E)
    (V := fun _ => v) (W := fun _ => w) (s := Set.univ)
  refine (congrFun this 0).trans ?_
  simp [VectorField.lieBracketWithin]; rfl

theorem bracket_zero (v w : AddGroupLieAlgebra 𝓘(ℝ, hS) hS) : ⁅v, w⁆ = 0 := by
  have hc : ∀ u : AddGroupLieAlgebra 𝓘(ℝ, hS) hS, addInvariantVectorField u =
      (fun _ => u : (x : hS) → TangentSpace 𝓘(ℝ, hS) x) := by
    intro u; ext g
    simp only [addInvariantVectorField, mfderiv_eq_fderiv]
    rw [fderiv_const_add, fderiv_fun_id]; rfl
  rw [AddGroupLieAlgebra.bracket_def, hc, hc]
  exact gen (E := hS) v w

def e : AddGroupLieAlgebra 𝓘(ℝ, hS) hS ≃ₗ⁅ℝ⁆ hS where
  toFun v := NormedSpace.fromTangentSpace (0 : hS) v
  invFun v := (NormedSpace.fromTangentSpace (0 : hS)).symm v
  map_add' v w := map_add _ v w
  map_smul' c v := map_smul _ c v
  map_lie' := by
    intro v w
    rw [bracket_zero, map_zero]
    symm
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, hS_mul, hS_mul, sub_zero]
    rfl
  left_inv v := rfl
  right_inv v := rfl

def Lc : hS →L[ℝ] MatrixLie := LinearMap.toContinuousLinearMap hS.toSubmodule.subtype

theorem Lc_apply (a : hS) : Lc a = (a : MatrixLie) := rfl

theorem hasD (x : MatrixLie) :
    HasFDerivAt (fun a : hS => (1 + Lc a) * x * (1 - Lc a))
      (((1 + Lc 0) * x) • (-Lc) + MulOpposite.op (1 - Lc 0) • (MulOpposite.op x • Lc)) 0 := by
  have hA : HasFDerivAt (fun a : hS => 1 + Lc a) Lc 0 := Lc.hasFDerivAt.const_add 1
  have hB : HasFDerivAt (fun a : hS => (1 + Lc a) * x) (MulOpposite.op x • Lc) 0 := hA.mul_const' x
  have hC : HasFDerivAt (fun a : hS => 1 - Lc a) (-Lc) 0 := Lc.hasFDerivAt.const_sub 1
  exact hB.mul' hC

end

end OMA.W272d

open OMA.S_mo_289096 OMA.W272d in
open scoped Matrix.Norms.Operator Manifold in
theorem OMA.solution : type_of% @OMA.S_mo_289096.main := by
  refine ⟨fun L _ _ k x y => Submodule.Quotient.eq _, hS, conj, e, inferInstance, fun v => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [conj_apply]
  · intro a b x
    simp only [conj_apply]
    rw [show ((a + b : hS) : MatrixLie) = (a : MatrixLie) + b from rfl]
    have hab := hS_mul a b
    have hba := hS_mul b a
    have e1 : (1 + (a : MatrixLie)) * (1 + (b : MatrixLie)) = 1 + ((a : MatrixLie) + b) := by
      rw [show (1 + (a : MatrixLie)) * (1 + (b : MatrixLie)) = 1 + ((a : MatrixLie) + b) +
        (a : MatrixLie) * b by noncomm_ring, hab, add_zero]
    have e2 : (1 - (b : MatrixLie)) * (1 - (a : MatrixLie)) = 1 - ((a : MatrixLie) + b) := by
      rw [show (1 - (b : MatrixLie)) * (1 - (a : MatrixLie)) = 1 - ((a : MatrixLie) + b) +
        (b : MatrixLie) * a by noncomm_ring, hba, add_zero]
    rw [show (1 + (a : MatrixLie)) * ((1 + (b : MatrixLie)) * x * (1 - (b : MatrixLie))) *
      (1 - (a : MatrixLie)) = ((1 + (a : MatrixLie)) * (1 + (b : MatrixLie))) * x *
      ((1 - (b : MatrixLie)) * (1 - (a : MatrixLie))) by simp only [mul_assoc], e1, e2]
  · intro a b
    simp only [conj_apply]
    rw [show (1 + (a : MatrixLie)) * (b : MatrixLie) * (1 - (a : MatrixLie)) =
      (b : MatrixLie) + (a : MatrixLie) * b - (b : MatrixLie) * a - (a : MatrixLie) * b * a by
      noncomm_ring, hS_mul a b, hS_mul b a, zero_mul]
    simp
  · show ContDiff ℝ ⊤ (fun p : hS × MatrixLie => (1 + Lc p.1) * p.2 * (1 - Lc p.1))
    have hL : ContDiff ℝ ⊤ (fun p : hS × MatrixLie => Lc p.1) := Lc.contDiff.comp contDiff_fst
    exact ((contDiff_const.add hL).mul contDiff_snd).mul (contDiff_const.sub hL)
  · intro x v
    rw [mfderiv_eq_fderiv]
    have := (hasD x).fderiv
    show fderiv ℝ (fun a : hS => (1 + Lc a) * x * (1 - Lc a)) 0 v = _
    rw [this]
    change ((1 + Lc 0) * x) * (-(Lc v)) + (Lc v * x) * (1 - Lc 0) = Lc v * x - x * Lc v
    rw [map_zero]
    noncomm_ring
  · intro ht
    have m1 : (Matrix.single 0 1 1 : MatrixLie) ∈ carr := by
      intro i j h; simp only [Matrix.single_apply]; split_ifs with hh
      · exact absurd ⟨hh.1.symm, Or.inl hh.2.symm⟩ h
      · rfl
    have m2 : (Matrix.single 0 2 1 : MatrixLie) ∈ carr := by
      intro i j h; simp only [Matrix.single_apply]; split_ifs with hh
      · exact absurd ⟨hh.1.symm, Or.inr hh.2.symm⟩ h
      · rfl
    let a1 : hS := ⟨Matrix.single 0 1 1, m1⟩
    let a2 : hS := ⟨Matrix.single 0 2 1, m2⟩
    let z1 : MatrixLie := -Matrix.single 1 0 1
    let z2 : MatrixLie := -Matrix.single 2 0 1
    have h1 : ∃ a : hS, ∃ z : MatrixLie, ⁅(a1 : MatrixLie), z1⁆ - 0 = ⁅(a : MatrixLie), z⁆ :=
      ⟨a1, z1, by rw [sub_zero]⟩
    have h2 : ∃ a : hS, ∃ z : MatrixLie, 0 - -⁅(a2 : MatrixLie), z2⁆ = ⁅(a : MatrixLie), z⁆ :=
      ⟨a2, z2, by rw [zero_sub, neg_neg]⟩
    obtain ⟨a, z, hz⟩ := @IsTrans.trans _ _ ht _ _ _ h1 h2
    have ha : ∀ i j, ¬ (i = 0 ∧ (j = 1 ∨ j = 2)) → (a : MatrixLie) i j = 0 := a.2
    have c11 := congrFun (congrFun hz 1) 1
    have c12 := congrFun (congrFun hz 1) 2
    have c22 := congrFun (congrFun hz 2) 2
    simp [a1, a2, z1, z2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_five,
      ha] at c11 c12 c22
    rcases c12 with h | h
    · rw [h] at c11; norm_num at c11
    · rw [h] at c22; norm_num at c22
