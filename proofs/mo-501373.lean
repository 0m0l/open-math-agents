import OMAStatements.S_mo_501373

open OMA.S_mo_501373
open CategoryTheory TensorProduct
open scoped TensorProduct

namespace OMA.P_mo_501373

noncomputable def chartEquiv {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (r : ℕ) : (B ⊗[A] (Fin r → A)) ≃+ (Fin r → B) :=
  let fwd : (B ⊗[A] (Fin r → A)) →ₗ[A] (Fin r → B) :=
    TensorProduct.lift
      { toFun := fun b =>
          { toFun := fun v l => algebraMap A B (v l) * b
            map_add' := fun v w => by
              ext l
              simp [add_mul]
            map_smul' := fun a v => by
              ext l
              simp [Algebra.smul_def, mul_assoc] }
        map_add' := fun b₁ b₂ => by
          ext v l
          simp [mul_add]
        map_smul' := fun a b => by
          ext v l
          simp [Algebra.smul_def]
          ring }
  let bwd : (Fin r → B) →+ (B ⊗[A] (Fin r → A)) :=
    { toFun := fun w => ∑ l : Fin r, w l ⊗ₜ[A] (Pi.single l (1 : A))
      map_zero' := by simp
      map_add' := fun w₁ w₂ => by
        simp [TensorProduct.add_tmul, Finset.sum_add_distrib] }
  { toFun := fwd
    invFun := bwd
    map_add' := fwd.map_add
    left_inv := fun x => by
      refine TensorProduct.induction_on x ?_ ?_ ?_
      · simp
      · intro b v
        change (∑ l : Fin r, (algebraMap A B (v l) * b) ⊗ₜ[A] Pi.single l (1 : A)) = b ⊗ₜ[A] v
        have hstep : ∀ l : Fin r,
            (algebraMap A B (v l) * b) ⊗ₜ[A] Pi.single l (1 : A) =
              b ⊗ₜ[A] (v l • Pi.single l (1 : A)) := fun l => by
          rw [← Algebra.smul_def, TensorProduct.smul_tmul]
        simp_rw [hstep, ← TensorProduct.tmul_sum]
        congr 1
        ext m
        simp [Finset.sum_apply, Pi.single_apply]
      · intro x y hx hy
        simp [map_add, hx, hy]
    right_inv := fun w => by
      ext l
      change (fwd (∑ m : Fin r, w m ⊗ₜ[A] Pi.single m (1 : A))) l = w l
      simp [fwd, map_sum, Finset.sum_apply, Pi.single_apply] }

end OMA.P_mo_501373

theorem OMA.solution : type_of% @OMA.S_mo_501373.main := by
  refine ⟨fun Y _ _ _ _ _ => ?_, ?_⟩
  · refine (subsingleton_iff_forall_eq 0).mpr fun y => ?_
    have hcont : Continuous (fun c : ℂ => c • y) := continuous_id.smul continuous_const
    have hclopen : IsClopen ((fun c : ℂ => c • y) ⁻¹' {0}) :=
      (isClopen_discrete ({0} : Set Y)).preimage hcont
    have huniv : (fun c : ℂ => c • y) ⁻¹' {0} = Set.univ :=
      hclopen.eq_univ ⟨0, by simp⟩
    have hmem : (1 : ℂ) ∈ (fun c : ℂ => c • y) ⁻¹' {0} := by
      rw [huniv]
      trivial
    simpa using hmem
  · intro C _ r D
    let compEquiv : ∀ i : C, D.extended.obj i ≃+ D.topological.obj i := fun i =>
      (D.e i).symm.trans ((OMA.P_mo_501373.chartEquiv r).trans (D.t i))
    have hhom_tmul : ∀ (i : C) (b : D.B i) (v : Fin r → D.A i),
        compEquiv i (D.e i (b ⊗ₜ[D.A i] v)) =
          D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
      intro i b v
      simp [compEquiv, OMA.P_mo_501373.chartEquiv]
    let e : D.extended ≅ D.topological :=
      NatIso.ofComponents (fun i => (compEquiv i).toAddCommGrpIso) (by
        intro i j f
        ext x
        have hx : x = D.e i ((D.e i).symm x) := ((D.e i).apply_symm_apply x).symm
        rw [hx]
        refine TensorProduct.induction_on ((D.e i).symm x) ?_ ?_ ?_
        · simp [map_zero]
        · intro b v
          change compEquiv j (D.extended.map f (D.e i (b ⊗ₜ[D.A i] v))) =
            D.topological.map f (compEquiv i (D.e i (b ⊗ₜ[D.A i] v)))
          rw [D.changeE, hhom_tmul, hhom_tmul, D.changeT]
          congr 1
          ext l
          simp [act, map_sum, Finset.sum_mul, map_mul, D.compat, mul_assoc]
        · intro a b ha hb
          simp only [map_add]
          exact congrArg₂ (· + ·) ha hb)
    refine ⟨e, ?_, fun F => ⟨F.mapIso e⟩⟩
    intro i b v
    exact hhom_tmul i b v
