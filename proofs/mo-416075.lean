import OMAStatements.S_mo_416075

open OMA.S_mo_416075
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OMA.P_mo_416075

lemma indec {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (X : C) (hn : ¬ IsZero X)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  refine ⟨hn, fun Y Z i => ?_⟩
  let e : X ⟶ X := i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv
  have he : e ≫ e = e := by simp [e, Category.assoc]
  rcases h e he with hz | hz
  · left
    apply (IsZero.iff_id_eq_zero Y).2
    have hh := congrArg (fun f : X ⟶ X => biprod.inl ≫ i.inv ≫ f ≫ i.hom ≫ biprod.fst) hz
    simpa [e, Category.assoc] using hh
  · right
    apply (IsZero.iff_id_eq_zero Z).2
    have hh := congrArg (fun f : X ⟶ X => biprod.inr ≫ i.inv ≫ f ≫ i.hom ≫ biprod.snd) hz
    simpa [e, Category.assoc] using hh.symm

abbrev R := ModuleCat.of ℤ ℤ
abbrev c := ComplexShape.down ℤ
lemma rel : c.Rel (1 : ℤ) 0 := by decide
lemma ne : (1 : ℤ) ≠ 0 := by decide
noncomputable abbrev D : Ch := double (𝟙 R) rel
noncomputable abbrev S : Ch := (single (ModuleCat ℤ) c 0).obj R
noncomputable abbrev d₁ : D.X 1 ≅ R := doubleXIso₀ _ rel
noncomputable abbrev d₀ : D.X 0 ≅ R := doubleXIso₁ _ rel ne
noncomputable abbrev s₀ : S.X 0 ≅ R := singleObjXSelf c 0 R

lemma Rnonzero : (𝟙 R : R ⟶ R) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : R ⟶ R => f (1 : ℤ)) h
  simpa using hh

lemma Ridem (e : R ⟶ R) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 R := by
  have hm (x : ℤ) : e x = x * e 1 := by
    simpa using (e.hom.map_smul x (1 : ℤ))
  have h := congrArg (fun f : R ⟶ R => f (1 : ℤ)) he
  rw [ModuleCat.comp_apply, hm (e 1)] at h
  have hh : e 1 = 0 ∨ e 1 = 1 := by
    have : e 1 * (e 1 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  rcases hh with h0 | h1
  · left
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change e x = 0
    rw [hm x, h0, mul_zero]
  · right
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change e x = x
    rw [hm x, h1, mul_one]

lemma chnonzero (X : Ch) (i : ℤ) (a : X.X i ≅ R) : ¬ IsZero X := by
  intro h
  apply Rnonzero
  have hh := congrArg (fun f : X ⟶ X => a.inv ≫ f.f i ≫ a.hom)
    ((IsZero.iff_id_eq_zero X).mp h)
  simpa using hh

lemma chidem (X : Ch) (i : ℤ) (a : X.X i ≅ R)
    (hinj : ∀ f g : X ⟶ X, f.f i = g.f i → f = g)
    (e : X ⟶ X) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 X := by
  let t : R ⟶ R := a.inv ≫ e.f i ≫ a.hom
  have ht : t ≫ t = t := by
    have hh := congrArg (fun f : X ⟶ X => a.inv ≫ f.f i ≫ a.hom) he
    simpa [t, Category.assoc] using hh
  rcases Ridem t ht with h | h
  · left
    apply hinj
    have hh := congrArg (fun f : R ⟶ R => a.hom ≫ f ≫ a.inv) h
    simpa [t, Category.assoc] using hh
  · right
    apply hinj
    have hh := congrArg (fun f : R ⟶ R => a.hom ≫ f ≫ a.inv) h
    simpa [t, Category.assoc] using hh

lemma Dinj (f g : D ⟶ D) (h : f.f 1 = g.f 1) : f = g := by
  apply from_double_hom_ext h
  have hf := f.comm (1 : ℤ) 0
  have hg := g.comm (1 : ℤ) 0
  rw [h] at hf
  have hd : D.d 1 0 = d₁.hom ≫ d₀.inv := by simp [D, double_d _ _ ne]
  haveI : IsIso (D.d 1 0) := by rw [hd]; infer_instance
  exact (cancel_epi (D.d 1 0)).mp (hf.symm.trans hg)

lemma Dzero : IsZero (Q.obj D) := by
  apply (HomotopyCategory.isZero_quotient_obj_iff D).2
  classical
  let k : ∀ i j : ℤ, D.X i ⟶ D.X j := fun i j =>
    if h : i = 0 ∧ j = 1 then eqToHom (congrArg D.X h.1) ≫ d₀.hom ≫ d₁.inv ≫
      eqToHom (congrArg D.X h.2.symm) else 0
  refine ⟨{ hom := k, zero := ?_, comm := ?_ }⟩
  · intro i j h
    by_cases hh : i = 0 ∧ j = 1
    · obtain ⟨rfl,rfl⟩ := hh
      exact (h rel).elim
    · simp [k, hh]
  · intro i
    rw [dNext_eq k (ComplexShape.down_mk i (i-1) (by omega)),
      prevD_eq k (ComplexShape.down_mk (i+1) i (by omega))]
    by_cases h1 : i = 1
    · subst i
      norm_num [k, double_d_eq_zero₀, double_d_eq_zero₁]
      change 𝟙 (D.X 1) = D.d 1 0 ≫ d₀.hom ≫ d₁.inv
      rw [double_d _ _ ne]
      simp [Category.assoc]
    · by_cases h0 : i = 0
      · subst i
        norm_num [k, double_d_eq_zero₀, double_d_eq_zero₁]
        change 𝟙 (D.X 0) = d₀.hom ≫ d₁.inv ≫ D.d 1 0
        rw [double_d _ _ ne]
        simp [Category.assoc]
      · apply (isZero_double_X _ rel i h1 h0).eq_of_src

lemma Sinj (f g : S ⟶ S) (h : Q.map f = Q.map g) : f = g := by
  have hh := (HomotopyCategory.homotopyOfEq f g h).comm 0
  apply from_single_hom_ext
  rw [dNext_eq _ (ComplexShape.down_mk (0 : ℤ) (-1) (by decide)),
      prevD_eq _ (ComplexShape.down_mk (1 : ℤ) 0 (by decide))] at hh
  simpa using hh

end OMA.P_mo_416075

open OMA.P_mo_416075

theorem OMA.solution : type_of% @OMA.S_mo_416075.main := by
  have hd := chnonzero D 1 d₁
  have hs := chnonzero S 0 s₀
  have hq : Indecomposable (Q.obj S) := by
    apply indec
    · intro h
      apply hs
      apply (IsZero.iff_id_eq_zero S).2
      apply Sinj
      simpa using (IsZero.iff_id_eq_zero _).mp h
    · intro e he
      obtain ⟨f, rfl⟩ := Q.map_surjective e
      have hf : f ≫ f = f := Sinj _ _ (by simpa using he)
      rcases chidem S 0 s₀ (fun _ _ h => from_single_hom_ext h) f hf with h | h
      · left; simp [h]
      · right; simp [h]
  refine ⟨⟨D, indec D hd (chidem D 1 d₁ Dinj), fun h => h.1 Dzero⟩, ?_⟩
  refine ⟨S ⊞ D, fun h => (h.2 S D (Iso.refl _)).elim hs hd, ?_⟩
  let i : Q.obj (S ⊞ D) ≅ Q.obj S :=
    { hom := Q.map biprod.fst
      inv := Q.map biprod.inl
      hom_inv_id := by
        have h : Q.map (biprod.snd : S ⊞ D ⟶ D) = 0 := Dzero.eq_of_tgt _ _
        calc
          _ = Q.map (biprod.fst : S ⊞ D ⟶ S) ≫ Q.map biprod.inl +
              Q.map (biprod.snd : S ⊞ D ⟶ D) ≫ Q.map biprod.inr := by rw [h, zero_comp, add_zero]
          _ = _ := by rw [← Q.map_comp, ← Q.map_comp, ← Q.map_add, biprod.total, Q.map_id]
      inv_hom_id := by rw [← Q.map_comp, biprod.inl_fst, Q.map_id] }
  refine ⟨fun h => hq.1 (h.of_iso i.symm), fun Y Z j => ?_⟩
  exact hq.2 Y Z (i.symm.trans j)
