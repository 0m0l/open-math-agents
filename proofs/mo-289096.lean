import OMAStatements.S_mo_289096

open OMA.S_mo_289096
open scoped OMA.S_mo_289096 Matrix.Norms.Operator Manifold
open Matrix

namespace OMA.P_mo_289096

def Supported (A : MatrixLie) : Prop :=
  ∀ i j, i ≠ 0 ∨ j = 0 → A i j = 0

lemma prod_zero {A B : MatrixLie} (ha : Supported A) (hb : Supported B) : A * B = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = 0
  · rw [ha i k (Or.inr hk), zero_mul]
  · rw [hb k j (Or.inl hk), mul_zero]

def H : LieSubalgebra ℝ MatrixLie where
  carrier := { A | Supported A }
  zero_mem' := by intro i j _; rfl
  add_mem' := by
    intro A B ha hb i j hij
    exact show A i j + B i j = 0 by rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c A ha i j hij
    exact show c * A i j = 0 by rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro A B ha hb
    change Supported (A * B - B * A)
    rw [prod_zero ha hb, prod_zero hb ha, sub_zero]
    intro i j _; rfl

lemma hprod (a b : H) : (a : MatrixLie) * (b : MatrixLie) = 0 := prod_zero a.property b.property

lemma hbracket (a b : H) : ⁅a, b⁆ = 0 := by
  apply Subtype.ext
  change (a : MatrixLie) * (b : MatrixLie) - (b : MatrixLie) * (a : MatrixLie) = 0
  rw [hprod, hprod, sub_zero]

lemma inv_left (a : H) : (1 - (a : MatrixLie)) * (1 + (a : MatrixLie)) = 1 := by
  rw [sub_mul, mul_add, mul_add, hprod]
  simp

lemma inv_right (a : H) : (1 + (a : MatrixLie)) * (1 - (a : MatrixLie)) = 1 := by
  rw [add_mul, mul_sub, mul_sub, hprod]
  simp

noncomputable def rho (a : H) : MatrixLie ≃ₗ⁅ℝ⁆ MatrixLie where
  toFun x := (1 + (a : MatrixLie)) * x * (1 - (a : MatrixLie))
  invFun x := (1 - (a : MatrixLie)) * x * (1 + (a : MatrixLie))
  left_inv x := by simp only [mul_assoc, ← mul_assoc (1 - (a : MatrixLie)) (1 + (a : MatrixLie)), inv_left, one_mul, inv_left, mul_one]
  right_inv x := by simp only [mul_assoc, ← mul_assoc (1 + (a : MatrixLie)) (1 - (a : MatrixLie)), inv_right, one_mul, inv_right, mul_one]
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' c x := by simp [mul_smul_comm, smul_mul_assoc]
  map_lie' := by
    intro x y
    change (1 + (a : MatrixLie)) * (x*y-y*x) * (1 - (a : MatrixLie)) =
      ((1 + (a : MatrixLie)) * x * (1 - (a : MatrixLie))) *
      ((1 + (a : MatrixLie)) * y * (1 - (a : MatrixLie))) -
      ((1 + (a : MatrixLie)) * y * (1 - (a : MatrixLie))) *
      ((1 + (a : MatrixLie)) * x * (1 - (a : MatrixLie)))
    have hm (u v : MatrixLie) :
        ((1 + (a : MatrixLie)) * u * (1 - (a : MatrixLie))) *
        ((1 + (a : MatrixLie)) * v * (1 - (a : MatrixLie))) =
        (1 + (a : MatrixLie)) * (u*v) * (1 - (a : MatrixLie)) := by
      simp only [mul_assoc, ← mul_assoc (1 - (a : MatrixLie)) (1 + (a : MatrixLie)), inv_left, one_mul]
    rw [hm, hm]
    simp [mul_sub, sub_mul]
    abel

lemma invariant_const (v : AddGroupLieAlgebra 𝓘(ℝ, H) H) :
    addInvariantVectorField v = fun g => (show TangentSpace 𝓘(ℝ, H) g from (show H from v)) := by
  funext g
  rw [addInvariantVectorField, mfderiv_eq_fderiv]
  change (fderiv ℝ (fun x : H => g + x) 0) (show H from v) = (show H from v)
  rw [fderiv_const_add (f := fun x : H => x), fderiv_fun_id]
  rfl

noncomputable def tangentEquiv : AddGroupLieAlgebra 𝓘(ℝ, H) H ≃ₗ⁅ℝ⁆ H where
  toFun v := v
  invFun v := v
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
  map_lie' := by
    intro v w
    change (⁅v, w⁆ : AddGroupLieAlgebra 𝓘(ℝ, H) H) = (⁅(show H from v), (show H from w)⁆ : H)
    rw [hbracket, AddGroupLieAlgebra.bracket_def, invariant_const, invariant_const]
    change VectorField.mlieBracketWithin 𝓘(ℝ,H)
      (fun g => (show TangentSpace 𝓘(ℝ,H) g from (show H from v)))
      (fun g => (show TangentSpace 𝓘(ℝ,H) g from (show H from w))) Set.univ 0 = _
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    change VectorField.lieBracketWithin ℝ (fun _ : H => (show H from v)) (fun _ : H => (show H from w)) Set.univ 0 = _
    rw [VectorField.lieBracketWithin_univ]
    change (fderiv ℝ (fun _ : H => (show H from w)) (0 : H)) (show H from v) -
      (fderiv ℝ (fun _ : H => (show H from v)) (0 : H)) (show H from w) = (0 : H)
    have hw : fderiv ℝ (fun _ : H => (show H from w)) (0 : H) = (0 : H →L[ℝ] H) :=
      fderiv_const_apply (show H from w)
    have hv : fderiv ℝ (fun _ : H => (show H from v)) (0 : H) = (0 : H →L[ℝ] H) :=
      fderiv_const_apply (show H from v)
    rw [hw, hv]
    change (0 : H) - (0 : H) = (0 : H)
    exact sub_self _

lemma bracket_entry (a : H) (z : MatrixLie) (i j : Fin 5) (hi : i ≠ 0) :
    (⁅(a : MatrixLie), z⁆ : MatrixLie) i j = -(z i 0 * (a : MatrixLie) 0 j) := by
  change ((a : MatrixLie)*z-z*(a : MatrixLie)) i j = _
  have ha : Supported (a : MatrixLie) := a.property
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_zero (fun k _ => by rw [ha i k (Or.inl hi), zero_mul])]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [ha k j (Or.inl hk), mul_zero]
  · simp

lemma single_mem (j : Fin 5) (hj : j ≠ 0) : Matrix.single 0 j (1 : ℝ) ∈ H := by
  intro i k hik
  rcases hik with hi | hk
  · simp [Matrix.single_apply, hi.symm]
  · subst k
    simp [Matrix.single_apply, hj]

lemma not_trans : ¬ IsTrans MatrixLie (fun x y => ∃ a : H, ∃ z : MatrixLie,
    x-y = ⁅(a : MatrixLie), z⁆) := by
  intro ht
  let a : H := ⟨Matrix.single 0 1 1, single_mem 1 (by decide)⟩
  let b : H := ⟨Matrix.single 0 2 1, single_mem 2 (by decide)⟩
  let u : MatrixLie := Matrix.single 3 0 1
  let v : MatrixLie := Matrix.single 4 0 1
  let p : MatrixLie := ⁅(a : MatrixLie), u⁆
  let q : MatrixLie := ⁅(b : MatrixLie), v⁆
  obtain ⟨c,z,hz⟩ := ht.trans (p+q) q 0
    ⟨a,u,by simp [p]⟩ ⟨b,v,by simp [q]⟩
  have hp : p = - Matrix.single 3 1 1 := by
    change Matrix.single 0 1 (1 : ℝ)*Matrix.single 3 0 1 -
      Matrix.single 3 0 1*Matrix.single 0 1 1 = _
    rw [Matrix.single_mul_single_of_ne (1 : ℝ) (0 : Fin 5) 1 3 (by decide) 1, Matrix.single_mul_single_same]
    simp
  have hq : q = - Matrix.single 4 2 1 := by
    change Matrix.single 0 2 (1 : ℝ)*Matrix.single 4 0 1 -
      Matrix.single 4 0 1*Matrix.single 0 2 1 = _
    rw [Matrix.single_mul_single_of_ne (1 : ℝ) (0 : Fin 5) 2 4 (by decide) 1, Matrix.single_mul_single_same]
    simp
  rw [sub_zero, hp, hq] at hz
  have h31 := congrArg (fun A : MatrixLie => A 3 1) hz
  have h32 := congrArg (fun A : MatrixLie => A 3 2) hz
  have h41 := congrArg (fun A : MatrixLie => A 4 1) hz
  have h42 := congrArg (fun A : MatrixLie => A 4 2) hz
  simp only [bracket_entry c z 3 1 (by decide), bracket_entry c z 3 2 (by decide),
    bracket_entry c z 4 1 (by decide), bracket_entry c z 4 2 (by decide)] at h31 h32 h41 h42
  norm_num [Matrix.single_apply, show (4 : Fin 5) ≠ 3 from by decide,
    show (3 : Fin 5) ≠ 4 from by decide, show (1 : Fin 5) ≠ 2 from by decide,
    show (2 : Fin 5) ≠ 1 from by decide] at h31 h32 h41 h42
  rcases h32 with h | h
  · rw [h, zero_mul] at h31; linarith
  · rw [h, mul_zero] at h42; linarith

end OMA.P_mo_289096

open OMA.P_mo_289096

theorem OMA.solution : type_of% @OMA.S_mo_289096.main := by
  refine ⟨?_, H, rho, tangentEquiv, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, not_trans⟩
  · intro L _ _ k x y
    exact Submodule.Quotient.eq k.toSubmodule
  · intro v; rfl
  · intro x
    change (1 + (0 : MatrixLie))*x*(1-0) = x
    simp
  · intro a b x
    change (1 + ((a : MatrixLie)+(b : MatrixLie)))*x*(1-((a : MatrixLie)+(b : MatrixLie))) = _
    change _ = (1+(a : MatrixLie))*((1+(b : MatrixLie))*x*(1-(b : MatrixLie)))*(1-(a : MatrixLie))
    have h₁ : (1+(a : MatrixLie))*(1+(b : MatrixLie)) = 1+((a : MatrixLie)+(b : MatrixLie)) := by
      rw [add_mul, mul_add, mul_add, hprod]; simp; abel
    have h₂ : (1-(b : MatrixLie))*(1-(a : MatrixLie)) = 1-((a : MatrixLie)+(b : MatrixLie)) := by
      rw [sub_mul, mul_sub, mul_sub, hprod]; simp; abel
    rw [← h₁, ← h₂]; simp only [mul_assoc]
  · intro a b
    change (1+(a : MatrixLie))*(b : MatrixLie)*(1-(a : MatrixLie)) = _
    rw [add_mul, hprod, mul_sub]; simp [hprod]
  · change ContDiff ℝ ⊤ (fun p : H × MatrixLie => (1+(p.1 : MatrixLie))*p.2*(1-(p.1 : MatrixLie)))
    have hc := H.toSubmodule.subtypeL.contDiff (n := (⊤ : WithTop ℕ∞))
    have hc' : ContDiff ℝ ⊤ (fun p : H × MatrixLie => (p.1 : MatrixLie)) := hc.comp contDiff_fst
    fun_prop
  · intro x v
    change mfderiv 𝓘(ℝ,H) 𝓘(ℝ,MatrixLie) (fun a : H => (1+(a : MatrixLie))*x*(1-(a : MatrixLie))) 0 v = _
    rw [mfderiv_eq_fderiv]
    have h := H.toSubmodule.subtypeL.hasFDerivAt (x := (0 : H))
    have hd := ((h.const_add (1 : MatrixLie)).mul_const' x).mul' (h.const_sub (1 : MatrixLie))
    change (fderiv ℝ (fun a : H => (1+(a : MatrixLie))*x*(1-(a : MatrixLie))) 0) (show H from v) =
      (show H from v).val*x-x*(show H from v).val
    have he : fderiv ℝ (fun a : H => (1+(a : MatrixLie))*x*(1-(a : MatrixLie))) 0 = _ := hd.fderiv
    rw [he]
    simp [ContinuousLinearMap.add_apply]
    change -(x * (show H from v).val) + (show H from v).val * x =
      (show H from v).val*x-x*(show H from v).val
    abel
