import OMAStatements.S_mo_364072

-- Credit: @menelikbaye-digitalmethod

open CategoryTheory CategoryTheory.Limits

private abbrev interval := SimplexCategory.mk 1
private abbrev vertex := SimplexCategory.mk 0

private noncomputable def diagram {D : Type*} [Category D] [HasProducts.{0} D] (A : D) :
    SimplexCategory ⥤ D where
  obj k := ∏ᶜ fun _ : k ⟶ interval => A
  map {k l} f := Pi.lift fun g : l ⟶ interval => Pi.π (fun _ : k ⟶ interval => A) (f ≫ g)
  map_id _ := by apply Pi.hom_ext; intro g; simp
  map_comp _ _ := by apply Pi.hom_ext; intro g; simp [Category.assoc]

private theorem distinguish {D : Type*} [Category D] [HasProducts.{0} D] [HasZeroMorphisms D]
    (A : D) (nonzero : 𝟙 A ≠ 0) :
    ¬ (Functor.const SimplexCategory : D ⥤ (SimplexCategory ⥤ D)).EssSurj := by
  classical
  intro h
  let f : vertex ⟶ interval := SimplexCategory.const _ _ 0
  let g : vertex ⟶ interval := SimplexCategory.const _ _ 1
  have hgf : g ≠ f := by decide
  obtain ⟨B, ⟨iso⟩⟩ := Functor.EssSurj.mem_essImage
    (Functor.const SimplexCategory : D ⥤ (SimplexCategory ⥤ D)) (diagram A)
  have equal : (diagram A).map f = (diagram A).map g := by
    apply (cancel_epi (iso.hom.app vertex)).mp
    rw [← iso.hom.naturality f, ← iso.hom.naturality g]
    rfl
  let probe : A ⟶ (diagram A).obj vertex :=
    Pi.lift (fun k : vertex ⟶ interval => if k = f then 𝟙 A else 0)
  have result := congrArg (fun m => (probe ≫ m) ≫
    Pi.π (fun _ : interval ⟶ interval => A) (𝟙 interval)) equal
  apply nonzero
  simpa [Category.assoc, diagram, probe, hgf] using result

theorem OMA.solution : type_of% @OMA.S_mo_364072.main := by
  intro C _ J A T x y hxy
  apply distinguish A
  intro bad
  have vanish (z : A.obj.obj (Opposite.op T)) : z = 0 := by
    exact congrArg (fun e : A ⟶ A => e.hom.app (Opposite.op T) z) bad
  exact hxy ((vanish x).trans (vanish y).symm)
