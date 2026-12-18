import OMAStatements.S_mo_284849
namespace OMA.S_mo_284849
open Matrix Finset
private lemma fibers {ι α : Type*} [Fintype ι] (f g : ι → α) :
    (∃ e : Equiv.Perm ι,∀ x,f (e x)=g x) ↔
      ∀ y : α,Nat.card {x // f x=y}=Nat.card {x // g x=y} := by
  classical
  constructor
  · rintro ⟨e,he⟩ y
    let t : {x // g x=y} ≃ {x // f x=y} :=
      { toFun := fun x => ⟨e x, (he x).trans x.2⟩
        invFun := fun x => ⟨e.symm x,by rw [←he,e.apply_symm_apply];exact x.2⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun x => Subtype.ext (e.apply_symm_apply _) }
    exact Nat.card_congr t.symm
  · intro h
    let t (y : α) : {x // g x=y} ≃ {x // f x=y} :=
      Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using (h y).symm)
    let e := ((Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight t)).trans (Equiv.sigmaFiberEquiv f)
    exact ⟨e,fun x => (t (g x) ⟨x,rfl⟩).2⟩

private lemma matching (K : Type) [Field K] (n : ℕ) (A B : Mat K n) :
    (∃ e : Equiv.Perm (Fin n × Fin n), entries e A=B ∧ entries e A⁻¹=B⁻¹) ↔
        ∀ v : K × K, Nat.card {p // paired A p=v} = Nat.card {p // paired B p=v} := by
  rw [← fibers]
  constructor
  · rintro ⟨e,h,h'⟩
    exact ⟨e,fun p => Prod.ext (congrFun (congrFun h p.1) p.2) (congrFun (congrFun h' p.1) p.2)⟩
  · rintro ⟨e,he⟩
    exact ⟨e,Matrix.ext (fun i j => congrArg Prod.fst (he (i,j))),
      Matrix.ext (fun i j => congrArg Prod.snd (he (i,j)))⟩

private lemma general (K : Type) [Field K] : ∃ (A : Mat K 3) (e : Equiv.Perm (Fin 3 × Fin 3)),
      IsUnit A.det ∧ IsUnit (entries e A).det ∧ entries e A⁻¹=(entries e A)⁻¹ ∧
      ¬rowsCols A (entries e A) := by
  let A : Mat K 3 := !![1,0,0;1,1,0;1,0,1]
  let e := Equiv.prodComm (Fin 3) (Fin 3)
  have he (C : Mat K 3) : entries e C=Cᵀ := rfl
  refine ⟨A,e,?_,?_,?_,?_⟩
  · simp [A,Matrix.det_fin_three]
  · simp [he,A,Matrix.det_fin_three]
  · rw [he,he,Matrix.transpose_nonsing_inv]
  · rintro ⟨s,t,h⟩
    have hz (i : Fin 3) : ∃ j : Fin 3, A i j=0 := by
      fin_cases i
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨1,rfl⟩
    have hone (j : Fin 3) : entries e A 0 j=1 := by fin_cases j <;> rfl
    obtain ⟨j,hj⟩ := hz (s 0)
    have hh := h 0 (t.symm j)
    rw [hone,t.apply_symm_apply,hj] at hh
    exact one_ne_zero hh

private def cliqueA : Mat (ZMod 2) 12 := Matrix.of (fun i j =>
  if i ≠ j ∧ i.val/4=j.val/4 then 1 else 0)
private def cliqueB : Mat (ZMod 2) 12 := Matrix.of (fun (i j : Fin 12) =>
  if i ≠ j ∧ ((i.val < 6 ∧ j.val < 6) ∨ (6 ≤ i.val ∧ i.val / 2 = j.val / 2)) then 1 else 0)
private def degree {n : ℕ} (A : Mat (ZMod 2) n) (i : Fin n) : ℕ :=
  ∑ j,if A i j=1 then 1 else 0

set_option maxRecDepth 12000 in
private lemma binary : ∃ (A B : Mat (ZMod 2) 12) (e : Equiv.Perm (Fin 12 × Fin 12)),
      A.IsSymm ∧ B.IsSymm ∧ (∀ i,A i i=0 ∧ B i i=0) ∧ A*A=1 ∧ B*B=1 ∧
      entries e A=B ∧ entries e A⁻¹=B⁻¹ ∧ ¬rowsCols A B := by
  have hA : cliqueA*cliqueA=1 := by decide
  have hB : cliqueB*cliqueB=1 := by decide
  have ia : cliqueA⁻¹=cliqueA := Matrix.inv_eq_right_inv hA
  have ib : cliqueB⁻¹=cliqueB := Matrix.inv_eq_right_inv hB
  have hf : ∀ v : ZMod 2, Nat.card {p : Fin 12 × Fin 12 // cliqueA p.1 p.2=v} =
      Nat.card {p : Fin 12 × Fin 12 // cliqueB p.1 p.2=v} := by
    simp only [Nat.card_eq_fintype_card]
    decide
  obtain ⟨e,he⟩ := (fibers (fun p : Fin 12 × Fin 12 => cliqueA p.1 p.2)
      (fun p : Fin 12 × Fin 12 => cliqueB p.1 p.2)).2 hf
  have h : entries e cliqueA=cliqueB := Matrix.ext fun i j => he (i,j)
  refine ⟨cliqueA,cliqueB,e,by decide,by decide,by decide,hA,hB,h,by rw [ia,ib,h],?_⟩
  rintro ⟨s,t,ht⟩
  have hDeg : degree cliqueB 0=degree cliqueA (s 0) := by
    unfold degree
    simp_rw [ht]
    exact Equiv.sum_comp t (fun j => if cliqueA (s 0) j=1 then (1:ℕ) else 0)
  have ha : ∀ i, degree cliqueA i=3 := by decide
  have hb : degree cliqueB 0=5 := by decide
  rw [ha,hb] at hDeg
  omega

end OMA.S_mo_284849
theorem OMA.solution : type_of% @OMA.S_mo_284849.main :=
  ⟨OMA.S_mo_284849.matching,OMA.S_mo_284849.general,OMA.S_mo_284849.binary⟩
