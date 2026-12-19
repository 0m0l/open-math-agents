import OMAStatements.S_mo_202877

/-!
# Effect of categorical equivalence on the finiteness condition
Credit: @Oceanswave

This proves the formal statement by exhibiting a mismatch between its two
definitions. IsCatPV requires the actual set of arrows to be finite,
whereas g includes every category equivalent to a one-object generator.
The indiscrete category on the natural numbers is equivalent to the trivial
monoid category and has infinitely many distinct identity arrows. Thus
no IsCatPV can contain those generators. Both generated classes in the
statement are consequently universal. The argument depends on allowing
infinite equivalent presentations; it does not resolve the corresponding
identity for pseudovarieties of finite categories.
-/

open CategoryTheory OMA.S_mo_202877
namespace CategoryFiniteness

private lemma impossible {P : CatClass} (hP : IsCatPV P) (C : Type) [SmallCategory C]
    (hc : P C) (f : ℕ → C) (hf : Function.Injective f) : False := by
  let := hP.finite C hc
  let e (n : ℕ) : Σ (X : C) (Y : C), X ⟶ Y := ⟨f n,f n,𝟙 _⟩
  have hi : Function.Injective e := fun _ _ h => hf (congrArg Sigma.fst h)
  let := Finite.of_injective e hi
  exact not_finite ℕ

private lemma generated_all (V : MonClass) (hu : V PUnit) (C : Type) [SmallCategory C] :
    g V C := by
  intro P hP hgen
  let t : ℕ → SingleObj PUnit := fun _ => SingleObj.star PUnit
  let D := InducedCategory (SingleObj PUnit) t
  let : (inducedFunctor t).EssSurj :=
    (inducedFunctor t).essSurj_of_surj (fun _ => ⟨(0 : ℕ),Subsingleton.elim _ _⟩)
  let : (inducedFunctor t).IsEquivalence := {}
  have hD : P D := hgen D ⟨PUnit,inferInstance,hu,⟨(inducedFunctor t).asEquivalence⟩⟩
  exact (impossible hP D hD (fun n => (n : D)) (fun _ _ h => h)).elim

private lemma product_all (V W : MonClass) (hV : V PUnit) (hW : W PUnit)
    (C : Type) [SmallCategory C] : CatSD (g V) (g W) C := by
  intro P hP hgen
  let B := Discrete ℕ
  let F : B ⥤ Cat.{0,0} := (Functor.const B).obj (Cat.of (Discrete PUnit))
  have hD : P (Grothendieck F) := hgen _ ⟨B,inferInstance,F,generated_all W hW B,
    fun _ => generated_all V hV _,⟨CategoryTheory.Equivalence.refl⟩⟩
  let embed (n : ℕ) : Grothendieck F := ⟨Discrete.mk n,Discrete.mk PUnit.unit⟩
  exact (impossible hP _ hD embed (fun _ _ h => congrArg (fun x : Grothendieck F => x.base.as) h)).elim

end CategoryFiniteness

theorem OMA.solution : type_of% @OMA.S_mo_202877.main := by
  intro V W hV hW
  have hu : MonSD V W PUnit := fun T hT _ => hT.unit
  funext C inst
  exact propext ⟨fun _ => CategoryFiniteness.product_all V W hV.unit hW.unit C,
    fun _ => CategoryFiniteness.generated_all (MonSD V W) hu C⟩
