import OMAStatements.S_mo_99908

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace OMA.Mo99908

universe uA uB vA vB

variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
  {τ : A ⥤ B}

private abbrev Cylinder (τ : A ⥤ B) := Comma (𝟭 B) τ

private theorem mono_of_components {X Y : Cylinder τ} (f : X ⟶ Y)
    [Mono f.left] [Mono f.right] : Mono f := by
  constructor
  intro Z u v huv
  apply Comma.hom_ext
  · exact (cancel_mono f.left).mp (congrArg (fun q : Z ⟶ Y => q.left) huv)
  · exact (cancel_mono f.right).mp (congrArg (fun q : Z ⟶ Y => q.right) huv)

variable [Abelian B]

private theorem mono_right {X Y : Cylinder τ} (f : X ⟶ Y) [Mono f] : Mono f.right := by
  constructor
  intro Z u v huv
  let W : Cylinder τ := ⟨0, Z, 0⟩
  let u' : W ⟶ X := ⟨0, u, by simp [W]⟩
  let v' : W ⟶ X := ⟨0, v, by simp [W]⟩
  have h : u' ≫ f = v' ≫ f := Comma.hom_ext _ _ rfl huv
  exact congrArg (fun q : W ⟶ X => q.right) ((cancel_mono f).mp h)

variable [Abelian A]

private theorem mono_left [PreservesFiniteLimits τ]
    {X Y : Cylinder τ} (f : X ⟶ Y) [Mono f] : Mono f.left := by
  have monoR : Mono f.right := mono_right f
  have monoMap : Mono (τ.map f.right) := inferInstance
  constructor
  intro Z u v huv
  have hw : f.left ≫ Y.hom = X.hom ≫ τ.map f.right := f.w
  have hh : u ≫ X.hom = v ≫ X.hom := by
    apply (cancel_mono (τ.map f.right)).mp
    simpa only [Category.assoc, hw] using congrArg (fun q => q ≫ Y.hom) huv
  let W : Cylinder τ := ⟨Z, X.right, u ≫ X.hom⟩
  let u' : W ⟶ X := ⟨u, 𝟙 _, by simp [W]⟩
  let v' : W ⟶ X := ⟨v, 𝟙 _, by simpa [W] using hh.symm⟩
  have he : u' ≫ f = v' ≫ f := Comma.hom_ext _ _ huv rfl
  exact congrArg (fun q : W ⟶ X => q.left) ((cancel_mono f).mp he)

private noncomputable abbrev envelope (τ : A ⥤ B) (I : A) (J : B) : Cylinder τ :=
  ⟨τ.obj I ⨯ J, I, Limits.prod.fst⟩

private noncomputable def toEnvelope {X : Cylinder τ} {I : A} {J : B}
    (i : X.right ⟶ I) (j : X.left ⟶ J) : X ⟶ envelope τ I J :=
  ⟨Limits.prod.lift (X.hom ≫ τ.map i) j, i, Limits.prod.lift_fst _ _⟩

private theorem envelope_injective [PreservesFiniteLimits τ] (I : A) (J : B)
    [Injective I] [Injective J] : Injective (envelope τ I J) := by
  constructor
  intro X Y g f hf
  have monoR : Mono f.right := mono_right f
  have monoL : Mono f.left := mono_left f
  let i : Y.right ⟶ I := Injective.factorThru g.right f.right
  let j : Y.left ⟶ J := Injective.factorThru (g.left ≫ Limits.prod.snd) f.left
  have hi : f.right ≫ i = g.right := Injective.comp_factorThru g.right f.right
  have hj : f.left ≫ j = g.left ≫ Limits.prod.snd :=
    Injective.comp_factorThru (g.left ≫ Limits.prod.snd) f.left
  refine ⟨toEnvelope i j, Comma.hom_ext _ _ ?_ hi⟩
  change f.left ≫ Limits.prod.lift (Y.hom ≫ τ.map i) j = g.left
  apply Limits.prod.hom_ext
  · simp only [Category.assoc, Limits.prod.lift_fst]
    have hf' : f.left ≫ Y.hom = X.hom ≫ τ.map f.right := f.w
    have hg' : g.left ≫ Limits.prod.fst = X.hom ≫ τ.map g.right := g.w
    rw [← Category.assoc, hf', Category.assoc, ← τ.map_comp, hi, hg']
  · simpa only [Category.assoc, Limits.prod.lift_snd] using hj

end OMA.Mo99908

open OMA.Mo99908 in
theorem OMA.solution : type_of% @OMA.S_mo_99908.main := by
  intro A _ B _ _ _ τ _ hA hB
  constructor
  intro X
  obtain ⟨I⟩ := hA.presentation X.right
  obtain ⟨J⟩ := hB.presentation X.left
  let f := toEnvelope I.f J.f
  have monoR : Mono f.right := I.mono
  have monoL : Mono f.left := Limits.prod.mono_lift_of_mono_right _ J.f
  exact ⟨⟨envelope τ I.J J.J, envelope_injective I.J J.J, f, mono_of_components f⟩⟩
