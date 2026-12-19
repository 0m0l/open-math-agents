import Mathlib

/-!
# relation between extensions and $\mathrm{Hom}$ for an abelian subcategory of a triangulated category

Source: https://mathoverflow.net/questions/260700

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays unproved. A person reviews the translation before merging.
-/

namespace OMA.S_mo_260700

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe u v

/-- A Yoneda 1-extension of `X` by `Y` in an abelian category `A`, i.e. a short exact sequence
`0 ⟶ Y ⟶ mid ⟶ X ⟶ 0`. -/
structure YonedaExt1 (A : Type u) [Category.{v} A] [Abelian A] (X Y : A) where
  mid : A
  f : Y ⟶ mid
  g : mid ⟶ X
  zero : f ≫ g = 0
  shortExact : (ShortComplex.mk f g zero).ShortExact

/-- Equivalence of Yoneda 1-extensions fixing the endpoints `X` and `Y`. -/
def YonedaExt1Rel {A : Type u} [Category.{v} A] [Abelian A] {X Y : A}
    (e₁ e₂ : YonedaExt1 A X Y) : Prop :=
  ∃ h : e₁.mid ⟶ e₂.mid, e₁.f ≫ h = e₂.f ∧ h ≫ e₂.g = e₁.g

/-- The Yoneda 1-extension group `Ext^1_A(X, Y)` as equivalence classes of 1-extensions. -/
abbrev Ext1 (A : Type u) [Category.{v} A] [Abelian A] (X Y : A) : Type (max u v) :=
  Quot (@YonedaExt1Rel A _ _ X Y)

/-- `e₃` is a Baer sum of the 1-extensions `e₁` and `e₂` in `A`, constructed as the pushout along
the codiagonal of the pullback along the diagonal. -/
def IsBaerSum1 {A : Type u} [Category.{v} A] [Abelian A] {X Y : A}
    (e₁ e₂ e₃ : YonedaExt1 A X Y) : Prop :=
  ∃ (P : A) (p₁ : P ⟶ e₁.mid) (p₂ : P ⟶ e₂.mid)
    (j₁ j₂ : Y ⟶ P) (q : P ⟶ e₃.mid),
    p₁ ≫ e₁.g = p₂ ≫ e₂.g ∧
    (∀ {W : A} (u₁ : W ⟶ e₁.mid) (u₂ : W ⟶ e₂.mid),
      u₁ ≫ e₁.g = u₂ ≫ e₂.g → ∃! w : W ⟶ P, w ≫ p₁ = u₁ ∧ w ≫ p₂ = u₂) ∧
    j₁ ≫ p₁ = e₁.f ∧ j₁ ≫ p₂ = 0 ∧
    j₂ ≫ p₁ = 0 ∧ j₂ ≫ p₂ = e₂.f ∧
    (j₁ - j₂) ≫ q = 0 ∧
    (∀ {W : A} (h : P ⟶ W),
      (j₁ - j₂) ≫ h = 0 → ∃! h' : e₃.mid ⟶ W, q ≫ h' = h) ∧
    j₁ ≫ q = e₃.f ∧
    q ≫ e₃.g = p₁ ≫ e₁.g

/-- A Yoneda 2-extension of `X` by `Y` in an abelian category `A`, i.e. an exact sequence
`0 ⟶ Y ⟶ mid₁ ⟶ mid₂ ⟶ X ⟶ 0`. -/
structure YonedaExt2 (A : Type u) [Category.{v} A] [Abelian A] (X Y : A) where
  mid₁ : A
  mid₂ : A
  f₀ : Y ⟶ mid₁
  f₁ : mid₁ ⟶ mid₂
  f₂ : mid₂ ⟶ X
  zero₀₁ : f₀ ≫ f₁ = 0
  zero₁₂ : f₁ ≫ f₂ = 0
  mono_f₀ : Mono f₀
  epi_f₂ : Epi f₂
  exact₁ : (ShortComplex.mk f₀ f₁ zero₀₁).Exact
  exact₂ : (ShortComplex.mk f₁ f₂ zero₁₂).Exact

/-- A morphism of Yoneda 2-extensions fixing the endpoints `X` and `Y`. -/
def YonedaExt2Rel {A : Type u} [Category.{v} A] [Abelian A] {X Y : A}
    (e₁ e₂ : YonedaExt2 A X Y) : Prop :=
  ∃ (h₁ : e₁.mid₁ ⟶ e₂.mid₁) (h₂ : e₁.mid₂ ⟶ e₂.mid₂),
    e₁.f₀ ≫ h₁ = e₂.f₀ ∧ e₁.f₁ ≫ h₂ = h₁ ≫ e₂.f₁ ∧ h₂ ≫ e₂.f₂ = e₁.f₂

/-- The Yoneda 2-extension group `Ext^2_A(X, Y)` as equivalence classes of 2-extensions. -/
abbrev Ext2 (A : Type u) [Category.{v} A] [Abelian A] (X Y : A) : Type (max u v) :=
  Quot (@YonedaExt2Rel A _ _ X Y)

/-- `e₃` is a Baer sum of the 2-extensions `e₁` and `e₂` in `A`. -/
def IsBaerSum2 {A : Type u} [Category.{v} A] [Abelian A] {X Y : A}
    (e₁ e₂ e₃ : YonedaExt2 A X Y) : Prop :=
  ∃ (S : A) (in₁ : e₁.mid₁ ⟶ S) (in₂ : e₂.mid₁ ⟶ S)
    (pr₁ : S ⟶ e₁.mid₁) (pr₂ : S ⟶ e₂.mid₁)
    (q : S ⟶ e₃.mid₁)
    (p₁ : e₃.mid₂ ⟶ e₁.mid₂) (p₂ : e₃.mid₂ ⟶ e₂.mid₂),
    in₁ ≫ pr₁ = 𝟙 e₁.mid₁ ∧ in₁ ≫ pr₂ = 0 ∧
    in₂ ≫ pr₁ = 0 ∧ in₂ ≫ pr₂ = 𝟙 e₂.mid₁ ∧
    pr₁ ≫ in₁ + pr₂ ≫ in₂ = 𝟙 S ∧
    (e₁.f₀ ≫ in₁ - e₂.f₀ ≫ in₂) ≫ q = 0 ∧
    (∀ {W : A} (h : S ⟶ W),
      (e₁.f₀ ≫ in₁ - e₂.f₀ ≫ in₂) ≫ h = 0 → ∃! h' : e₃.mid₁ ⟶ W, q ≫ h' = h) ∧
    e₃.f₀ = e₁.f₀ ≫ in₁ ≫ q ∧
    p₁ ≫ e₁.f₂ = p₂ ≫ e₂.f₂ ∧
    (∀ {W : A} (u₁ : W ⟶ e₁.mid₂) (u₂ : W ⟶ e₂.mid₂),
      u₁ ≫ e₁.f₂ = u₂ ≫ e₂.f₂ → ∃! w : W ⟶ e₃.mid₂, w ≫ p₁ = u₁ ∧ w ≫ p₂ = u₂) ∧
    e₃.f₂ = p₁ ≫ e₁.f₂ ∧
    q ≫ e₃.f₁ ≫ p₁ = pr₁ ≫ e₁.f₁ ∧
    q ≫ e₃.f₁ ≫ p₂ = pr₂ ≫ e₂.f₁

/-- `A` is admissible in `T` if every short exact sequence in `A` comes from a distinguished
triangle in `T`. -/
def IsAdmissible {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (A : Type u) [Category.{v} A] [Abelian A] (ι : A ⥤ T) : Prop :=
  ∀ (S : ShortComplex A), S.ShortExact →
    ∃ δ : ι.obj S.X₃ ⟶ (ι.obj S.X₁)⟦(1 : ℤ)⟧,
      Pretriangulated.Triangle.mk (ι.map S.f) (ι.map S.g) δ ∈
        Pretriangulated.distinguishedTriangles

/-- `A` is stable under extension in `T` if the middle term of any distinguished triangle whose
outer terms lie in `A` also lies in `A` (up to isomorphism). -/
def IsStableUnderExtension {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (A : Type u) [Category.{v} A] [Abelian A] (ι : A ⥤ T) : Prop :=
  ∀ (X Y : A) (Z : T) (f : ι.obj X ⟶ Z) (g : Z ⟶ ι.obj Y)
    (h : ι.obj Y ⟶ (ι.obj X)⟦(1 : ℤ)⟧),
    Pretriangulated.Triangle.mk f g h ∈ Pretriangulated.distinguishedTriangles →
    ∃ Z' : A, Nonempty (ι.obj Z' ≅ Z)

/-- `δ : ι.obj X ⟶ (ι.obj Y)⟦1⟧` realizes the Yoneda 1-extension `e` via a distinguished
triangle in `T`. -/
def TriangleRealizes1 {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {A : Type u} [Category.{v} A] [Abelian A] (ι : A ⥤ T)
    {X Y : A} (e : YonedaExt1 A X Y)
    (δ : ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧) : Prop :=
  Pretriangulated.Triangle.mk (ι.map e.f) (ι.map e.g) δ ∈
    Pretriangulated.distinguishedTriangles

/-- `δ : ι.obj X ⟶ (ι.obj Y)⟦2⟧` realizes the Yoneda 2-extension `e` by factoring `e` into
two short exact sequences in `A` and composing the connecting morphisms of distinguished
triangles in `T` lifting them. -/
def TriangleRealizes2 {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ]
    [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    {A : Type u} [Category.{v} A] [Abelian A] (ι : A ⥤ T)
    {X Y : A} (e : YonedaExt2 A X Y)
    (δ : ι.obj X ⟶ (ι.obj Y)⟦(2 : ℤ)⟧) : Prop :=
  ∃ (K : A) (p : e.mid₁ ⟶ K) (i : K ⟶ e.mid₂)
    (z₁ : e.f₀ ≫ p = 0) (z₂ : i ≫ e.f₂ = 0),
    p ≫ i = e.f₁ ∧
    (ShortComplex.mk e.f₀ p z₁).ShortExact ∧
    (ShortComplex.mk i e.f₂ z₂).ShortExact ∧
    ∃ (δ₁ : ι.obj K ⟶ (ι.obj Y)⟦(1 : ℤ)⟧)
      (δ₂ : ι.obj X ⟶ (ι.obj K)⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk (ι.map e.f₀) (ι.map p) δ₁ ∈
        Pretriangulated.distinguishedTriangles ∧
      Pretriangulated.Triangle.mk (ι.map i) (ι.map e.f₂) δ₂ ∈
        Pretriangulated.distinguishedTriangles ∧
      δ = δ₂ ≫ (shiftFunctor T (1 : ℤ)).map δ₁ ≫
        (shiftFunctorAdd T (1 : ℤ) (1 : ℤ)).inv.app (ι.obj Y)

theorem main :
    ∀ (T : Type u) [Category.{v} T] [HasZeroObject T] [HasShift T ℤ]
      [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive]
      [Pretriangulated T] [IsTriangulated T]
      (A : Type u) [Category.{v} A] [Abelian A]
      (ι : A ⥤ T) [ι.Full] [ι.Faithful] [ι.Additive],
      IsAdmissible A ι →
      IsStableUnderExtension A ι →
      ∀ (X Y : A),
        ∃ (φ₁ : Ext1 A X Y → (ι.obj X ⟶ (ι.obj Y)⟦(1 : ℤ)⟧))
          (φ₂ : Ext2 A X Y → (ι.obj X ⟶ (ι.obj Y)⟦(2 : ℤ)⟧)),
          (∀ e : YonedaExt1 A X Y, TriangleRealizes1 ι e (φ₁ (Quot.mk _ e))) ∧
          (∀ e₁ e₂ e₃ : YonedaExt1 A X Y, IsBaerSum1 e₁ e₂ e₃ →
            φ₁ (Quot.mk _ e₃) = φ₁ (Quot.mk _ e₁) + φ₁ (Quot.mk _ e₂)) ∧
          (∀ e : YonedaExt2 A X Y, TriangleRealizes2 ι e (φ₂ (Quot.mk _ e))) ∧
          (∀ e₁ e₂ e₃ : YonedaExt2 A X Y, IsBaerSum2 e₁ e₂ e₃ →
            φ₂ (Quot.mk _ e₃) = φ₂ (Quot.mk _ e₁) + φ₂ (Quot.mk _ e₂)) ∧
          Function.Bijective φ₁ ∧
          Function.Injective φ₂ := by
  sorry

end OMA.S_mo_260700