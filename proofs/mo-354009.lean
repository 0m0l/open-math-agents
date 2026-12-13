import OMAStatements.S_mo_354009
import Mathlib

namespace OMA_mo_354009_Proof

open CategoryTheory Limits OMA.S_mo_354009

private abbrev K : Type := ZMod 2
private abbrev A : Type := K × K

private def I₁ : Submodule A A where
  carrier := {p : A | p.2 = 0}
  add_mem' {a b} ha hb := by
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    change a.2 + b.2 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    change x.2 = 0 at hx
    change c.2 * x.2 = 0
    rw [hx, mul_zero]

private def I₂ : Submodule A A where
  carrier := {p : A | p.1 = 0}
  add_mem' {a b} ha hb := by
    change a.1 = 0 at ha
    change b.1 = 0 at hb
    change a.1 + b.1 = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    change x.1 = 0 at hx
    change c.1 * x.1 = 0
    rw [hx, mul_zero]

private def proj₁ : A →ₗ[A] I₁ where
  toFun p := ⟨(p.1, 0), rfl⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private def proj₂ : A →ₗ[A] I₂ where
  toFun p := ⟨(0, p.2), rfl⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

private lemma finite_I₁ : Module.Finite A I₁ := by
  refine Module.Finite.of_surjective proj₁ ?_
  rintro ⟨⟨a, b⟩, hb⟩
  refine ⟨(a, 0), ?_⟩
  ext
  · rfl
  · exact (show b = 0 from hb).symm

private lemma finite_I₂ : Module.Finite A I₂ := by
  refine Module.Finite.of_surjective proj₂ ?_
  rintro ⟨⟨a, b⟩, ha⟩
  refine ⟨(0, b), ?_⟩
  ext
  · exact (show a = 0 from ha).symm
  · rfl

private noncomputable def M : FGModuleCat.{0} A :=
  FGModuleCat.of A A

private noncomputable def N₁ : FGModuleCat.{0} A :=
  @FGModuleCat.of A _ I₁ _ _ finite_I₁

private noncomputable def N₂ : FGModuleCat.{0} A :=
  @FGModuleCat.of A _ I₂ _ _ finite_I₂

private noncomputable def isoFinOne : M ≅ ∐ (fun _ : Fin 1 => M) where
  hom := Sigma.ι (fun _ : Fin 1 => M) 0
  inv := Sigma.desc (fun _ => 𝟙 M)
  hom_inv_id := by simp
  inv_hom_id := by
    apply Limits.Sigma.hom_ext
    intro i
    fin_cases i
    simp

private noncomputable def isoCoprodSum (a b : ℕ) :
    (∐ (fun _ : Fin a => M)) ⨿ (∐ (fun _ : Fin b => M)) ≅
      ∐ (fun _ : Fin (a + b) => M) where
  hom :=
    coprod.desc
      (Sigma.desc (fun i => Sigma.ι (fun _ : Fin (a + b) => M) (finSumFinEquiv (Sum.inl i))))
      (Sigma.desc (fun j => Sigma.ι (fun _ : Fin (a + b) => M) (finSumFinEquiv (Sum.inr j))))
  inv :=
    Sigma.desc (fun k =>
      match finSumFinEquiv.symm k with
      | Sum.inl i => Sigma.ι (fun _ : Fin a => M) i ≫ coprod.inl
      | Sum.inr j => Sigma.ι (fun _ : Fin b => M) j ≫ coprod.inr)
  hom_inv_id := by
    apply coprod.hom_ext
    · apply Limits.Sigma.hom_ext
      intro i
      rw [← Category.assoc coprod.inl, coprod.inl_desc,
        ← Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
        colimit.ι_desc, Cofan.mk_ι_app, Equiv.symm_apply_apply, Category.comp_id]
    · apply Limits.Sigma.hom_ext
      intro j
      rw [← Category.assoc coprod.inr, coprod.inr_desc,
        ← Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
        colimit.ι_desc, Cofan.mk_ι_app, Equiv.symm_apply_apply, Category.comp_id]
  inv_hom_id := by
    apply Limits.Sigma.hom_ext
    intro k
    have hk : finSumFinEquiv (finSumFinEquiv.symm k) = k := finSumFinEquiv.apply_symm_apply k
    rw [← Category.assoc, colimit.ι_desc, Cofan.mk_ι_app, Category.comp_id]
    cases h : finSumFinEquiv.symm k with
    | inl i =>
      rw [h] at hk
      rw [Category.assoc, coprod.inl_desc, colimit.ι_desc, Cofan.mk_ι_app, hk]
    | inr j =>
      rw [h] at hk
      rw [Category.assoc, coprod.inr_desc, colimit.ι_desc, Cofan.mk_ι_app, hk]

private noncomputable def isoN1N2 : N₁ ⨿ N₂ ≅ M := by
  letI : Module.Finite A I₁ := finite_I₁
  letI : Module.Finite A I₂ := finite_I₂
  let i₁ : N₁ ⟶ M := FGModuleCat.ofHom I₁.subtype
  let i₂ : N₂ ⟶ M := FGModuleCat.ofHom I₂.subtype
  let p₁ : M ⟶ N₁ := FGModuleCat.ofHom proj₁
  let p₂ : M ⟶ N₂ := FGModuleCat.ofHom proj₂
  have hi₁p₁ : i₁ ≫ p₁ = 𝟙 N₁ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨⟨a, b⟩, hb⟩
    change (⟨(a, 0), rfl⟩ : I₁) = ⟨(a, b), hb⟩
    ext
    · rfl
    · exact (show b = 0 from hb).symm
  have hi₂p₂ : i₂ ≫ p₂ = 𝟙 N₂ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨⟨a, b⟩, ha⟩
    change (⟨(0, b), rfl⟩ : I₂) = ⟨(a, b), ha⟩
    ext
    · exact (show a = 0 from ha).symm
    · rfl
  have hi₁p₂ : i₁ ≫ p₂ = 0 := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨⟨a, b⟩, hb⟩
    change (⟨(0, b), rfl⟩ : I₂) = 0
    ext
    · rfl
    · exact hb
  have hi₂p₁ : i₂ ≫ p₁ = 0 := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨⟨a, b⟩, ha⟩
    change (⟨(a, 0), rfl⟩ : I₁) = 0
    ext
    · exact ha
    · rfl
  have hsum : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 M := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change (a, 0) + (0, b) = (a, b)
    simp
  exact
    { hom := coprod.desc i₁ i₂
      inv := p₁ ≫ coprod.inl + p₂ ≫ coprod.inr
      hom_inv_id := by
        apply coprod.hom_ext
        · rw [← Category.assoc, coprod.inl_desc, Preadditive.comp_add,
            ← Category.assoc, ← Category.assoc, hi₁p₁, hi₁p₂,
            Category.id_comp, Limits.zero_comp, add_zero, Category.comp_id]
        · rw [← Category.assoc, coprod.inr_desc, Preadditive.comp_add,
            ← Category.assoc, ← Category.assoc, hi₂p₁, hi₂p₂,
            Limits.zero_comp, Category.id_comp, zero_add, Category.comp_id]
      inv_hom_id := by
        rw [Preadditive.add_comp, Category.assoc, Category.assoc,
          coprod.inl_desc, coprod.inr_desc, hsum] }

private noncomputable def isoCoprodPi (n : ℕ) :
    (∐ (fun _ : Fin n => M)) ≅ FGModuleCat.of A (Fin n → A) := by
  let P : FGModuleCat.{0} A := FGModuleCat.of A (Fin n → A)
  let ι : Fin n → (M ⟶ P) := fun i =>
    FGModuleCat.ofHom (LinearMap.single A (fun _ : Fin n => A) i)
  let π : Fin n → (P ⟶ M) := fun i =>
    FGModuleCat.ofHom (LinearMap.proj i)
  have hιπ : ∀ i j : Fin n, ι i ≫ π j = if i = j then 𝟙 M else 0 := by
    intro i j
    split_ifs with h
    · subst h
      apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro (a : A)
      exact Pi.single_eq_same (M := fun _ : Fin n => A) i a
    · apply FGModuleCat.hom_ext
      apply LinearMap.ext
      intro (a : A)
      exact Pi.single_eq_of_ne (M := fun _ : Fin n => A) (Ne.symm h) a
  have htot : (∑ i : Fin n, π i ≫ ι i) = 𝟙 P := by
    let toLin : (P ⟶ P) →+ ((Fin n → A) →ₗ[A] (Fin n → A)) :=
      { toFun := fun f => f.hom.hom
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    apply FGModuleCat.hom_ext
    change toLin (∑ i : Fin n, π i ≫ ι i) = LinearMap.id
    rw [map_sum]
    apply LinearMap.ext
    intro f
    funext j
    rw [LinearMap.sum_apply, Finset.sum_apply]
    change (∑ i : Fin n, Pi.single (M := fun _ : Fin n => A) i (f i) j) = f j
    simp [Pi.single_apply]
  exact
    { hom := Sigma.desc ι
      inv := ∑ i : Fin n, π i ≫ Sigma.ι (fun _ : Fin n => M) i
      hom_inv_id := by
        apply Limits.Sigma.hom_ext
        intro i
        rw [← Category.assoc, colimit.ι_desc, Cofan.mk_ι_app, Preadditive.comp_sum,
          Category.comp_id]
        calc
          ∑ j : Fin n, ι i ≫ π j ≫ Sigma.ι (fun _ : Fin n => M) j
              = ∑ j : Fin n, (ι i ≫ π j) ≫ Sigma.ι (fun _ : Fin n => M) j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Category.assoc]
          _ = ∑ j : Fin n, (if i = j then 𝟙 M else 0) ≫ Sigma.ι (fun _ : Fin n => M) j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hιπ i j]
          _ = ∑ j : Fin n, if i = j then Sigma.ι (fun _ : Fin n => M) j else 0 := by
                refine Finset.sum_congr rfl fun j _ => ?_
                split_ifs <;> simp
          _ = Sigma.ι (fun _ : Fin n => M) i := by
                simp
      inv_hom_id := by
        rw [Preadditive.sum_comp]
        calc
          ∑ i : Fin n, (π i ≫ Sigma.ι (fun _ : Fin n => M) i) ≫ Sigma.desc ι
              = ∑ i : Fin n, π i ≫ ι i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Category.assoc, colimit.ι_desc, Cofan.mk_ι_app]
          _ = 𝟙 P := htot }

private def finSumsOfM : ObjectProperty (FGModuleCat.{0} A) :=
  fun X => ∃ n : ℕ, Nonempty (X ≅ ∐ (fun _ : Fin n => M))

private lemma isZero_emptyCoprod : IsZero (∐ (fun _ : Fin 0 => M)) := by
  have hInit : IsInitial (∐ (fun _ : Fin 0 => M)) :=
    IsInitial.ofUniqueHom (fun X => Sigma.desc (fun i => Fin.elim0 i)) (fun X f => by
      apply Limits.Sigma.hom_ext
      intro i
      exact Fin.elim0 i)
  have hId : 𝟙 (∐ (fun _ : Fin 0 => M)) = 0 :=
    hInit.hom_ext _ _
  refine ⟨fun X => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun X => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · rw [← Category.id_comp f, hId, Limits.zero_comp]; rfl
  · rw [← Category.comp_id f, hId, Limits.comp_zero]; rfl

private lemma finSumsOfM_isAdditive : IsAdditiveFullSubcategory finSumsOfM := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      { of_iso := fun e ⟨n, ⟨hX⟩⟩ => ⟨n, ⟨e.symm.trans hX⟩⟩ }
  · exact ⟨∐ (fun _ : Fin 0 => M), isZero_emptyCoprod, ⟨0, ⟨Iso.refl _⟩⟩⟩
  · intro X Y ⟨a, ⟨eX⟩⟩ ⟨b, ⟨eY⟩⟩
    exact ⟨a + b, ⟨(coprod.mapIso eX eY).trans (isoCoprodSum a b)⟩⟩

private lemma finSumsOfM_M : finSumsOfM M :=
  ⟨1, ⟨isoFinOne⟩⟩

private lemma addCat_N1 : addCat M N₁ :=
  ⟨1, N₂, ⟨isoN1N2.trans isoFinOne⟩⟩

private lemma card_I1 : Nat.card I₁ = 2 := by
  have e : I₁ ≃ K :=
    { toFun := fun x => x.1.1
      invFun := fun a => ⟨(a, 0), rfl⟩
      left_inv := fun ⟨⟨a, b⟩, hb⟩ => by
        ext
        · rfl
        · exact (show b = 0 from hb).symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma not_finSumsOfM_N1 : ¬ finSumsOfM N₁ := by
  rintro ⟨n, ⟨e⟩⟩
  have eEquiv : I₁ ≃ (Fin n → A) :=
    (FGModuleCat.isoToLinearEquiv (e.trans (isoCoprodPi n))).toEquiv
  have hcard : Nat.card I₁ = Nat.card (Fin n → A) := Nat.card_congr eEquiv
  have hA : Nat.card A = 4 := by
    rw [Nat.card_prod, Nat.card_zmod]
  have hpow : Nat.card (Fin n → A) = 4 ^ n := by
    rw [Nat.card_fun, hA, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [card_I1, hpow] at hcard
  rcases n with _ | k
  · norm_num at hcard
  · have h4 : 4 ≤ 4 ^ (k + 1) := by
      calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    omega

end OMA_mo_354009_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354009.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (h OMA_mo_354009_Proof.K OMA_mo_354009_Proof.A OMA_mo_354009_Proof.M).2
    ⟨OMA_mo_354009_Proof.finSumsOfM_isAdditive, OMA_mo_354009_Proof.finSumsOfM_M⟩
  exact OMA_mo_354009_Proof.not_finSumsOfM_N1 (hle _ OMA_mo_354009_Proof.addCat_N1)
