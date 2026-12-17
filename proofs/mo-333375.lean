import OMAStatements.S_mo_333375

open OMA.S_mo_333375
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_333375

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

lemma adjacent {n : ℕ} (p : Fin (n + 1) → Prop)
    (hz : p 0) (ht : ¬ p (Fin.last n)) :
    ∃ j : Fin n, p j.castSucc ∧ ¬ p j.succ := by
  classical
  by_contra H
  push_neg at H
  apply ht
  exact Fin.induction hz (fun j hj => H j hj) (Fin.last n)

lemma weight_in (W : WeightStructure C) {X : C} (P Q : PureFiltration W X)
    (i : Fin P.n)
    (hi : ¬ IsZero (cokernel (Subobject.ofLE (P.F i.castSucc) (P.F i.succ) (P.mono i)))) :
    ∃ j : Fin Q.n, Q.w j = P.w i ∧
        ¬ IsZero (cokernel (Subobject.ofLE (Q.F j.castSucc) (Q.F j.succ) (Q.mono j))) := by
  classical
  let B := P.F i.succ
  let a := Subobject.ofLE (P.F i.castSucc) B (P.mono i)
  let T (j : Fin (Q.n + 1)) := B ⊓ Q.F j
  let f (j : Fin (Q.n + 1)) : (T j : C) ⟶ cokernel a :=
    Subobject.ofLE (T j) B inf_le_left ≫ cokernel.π a
  have h0 : f 0 = 0 := by
    have hz : Q.F 0 = ⊥ := Q.zero
    have h : T 0 = ⊥ := by simp [T, hz]
    have h' : Subobject.ofLE (T 0) B inf_le_left = 0 := by
      have hz' : IsZero (T 0 : C) := by
        rw [h]
        exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
      exact hz'.eq_zero_of_src _
    simp [f, h']
  have ht : f (Fin.last Q.n) ≠ 0 := by
    intro hh
    have h : T (Fin.last Q.n) = B := by simp [T, Q.top, Fin.last]
    have h' : IsIso (Subobject.ofLE (T (Fin.last Q.n)) B inf_le_left) := by
      exact (inferInstance : IsIso (Subobject.isoOfEq _ _ h).hom)
    have hp : cokernel.π a = 0 := zero_of_epi_comp (Subobject.ofLE _ _ _) hh
    exact hi (IsZero.of_epi_eq_zero _ hp)
  obtain ⟨j, hj0, hj1⟩ := adjacent (fun j => f j = 0) h0 ht
  let b := Subobject.ofLE (Q.F j.castSucc) (Q.F j.succ) (Q.mono j)
  let r := Subobject.ofLE (T j.succ) (Q.F j.succ) inf_le_right
  let g := r ≫ cokernel.π b
  let k := kernel.ι (factorThruImage g)
  have hg : (k ≫ r) ≫ cokernel.π b = 0 := by
    rw [Category.assoc]
    change k ≫ g = 0
    calc
      k ≫ g = k ≫ (factorThruImage g ≫ image.ι g) :=
        congrArg (fun q => k ≫ q) (image.fac g).symm
      _ = 0 := by rw [← Category.assoc]; simp [k]
  let s := Abelian.monoLift b (k ≫ r) hg
  have hs : s ≫ (Q.F j.castSucc).arrow = k ≫ (T j.succ).arrow := by
    calc
      s ≫ (Q.F j.castSucc).arrow = s ≫ b ≫ (Q.F j.succ).arrow := by simp [b]
      _ = (k ≫ r) ≫ (Q.F j.succ).arrow := by rw [← Category.assoc, Abelian.monoLift_comp]
      _ = _ := by simp [r]
  have hfactors : (T j.castSucc).Factors (k ≫ (T j.succ).arrow) := by
    apply (Subobject.inf_factors _).mpr
    constructor
    · have h' := Subobject.factors_comp_arrow
          (k ≫ Subobject.ofLE (T j.succ) B inf_le_left)
      simpa using h'
    · rw [← hs]
      exact Subobject.factors_comp_arrow s
  let t := (T j.castSucc).factorThru _ hfactors
  have ht' : t ≫ Subobject.ofLE (T j.castSucc) B inf_le_left =
      k ≫ Subobject.ofLE (T j.succ) B inf_le_left := by
    apply (cancel_mono B.arrow).mp
    simp [t]
  have hk : k ≫ f j.succ = 0 := by
    calc
      k ≫ f j.succ = t ≫ f j.castSucc := by simp only [f, ← Category.assoc, ht']
      _ = 0 := by rw [hj0, comp_zero]
  let h := Abelian.epiDesc (factorThruImage g) (f j.succ) hk
  have hn : h ≠ 0 := by
    intro he
    apply hj1
    rw [← Abelian.comp_epiDesc (factorThruImage g) (f j.succ) hk]
    change factorThruImage g ≫ h = 0
    simp [he]
  have hnz : ¬ IsZero (image h) := by
    intro hz
    exact nonzero_image_of_nonzero hn (hz.eq_zero_of_src (image.ι h))
  have hQ : W.IsPure (Q.w j) (image g) :=
    W.subquotient_pure (Q.pure j) ⟨_, image.ι g, inferInstance, 𝟙 _, inferInstance, trivial⟩
  have hQ' : W.IsPure (Q.w j) (image h) :=
    W.subquotient_pure hQ ⟨_, 𝟙 _, inferInstance, factorThruImage h, inferInstance, trivial⟩
  have hP : W.IsPure (P.w i) (image h) :=
    W.subquotient_pure (P.pure i) ⟨_, image.ι h, inferInstance, 𝟙 _, inferInstance, trivial⟩
  refine ⟨j, W.pure_unique hQ' hP hnz, ?_⟩
  intro hz
  apply hnz
  exact IsZero.of_epi (factorThruImage h) (IsZero.of_mono (image.ι g) hz)

end OMA.P_mo_333375

theorem OMA.solution : type_of% @OMA.S_mo_333375.main := by
  intro C _ _ W X P Q
  ext z
  constructor
  · rintro ⟨i, rfl, hi⟩
    exact OMA.P_mo_333375.weight_in W P Q i hi
  · rintro ⟨j, rfl, hj⟩
    exact OMA.P_mo_333375.weight_in W Q P j hj
