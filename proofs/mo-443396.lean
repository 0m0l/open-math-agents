import OMAStatements.S_mo_443396
import Mathlib

/-!
# Disproof of mo-443396

We answer the question in the negative: for `p = 2` and the hyperbolic infinite-order element
`σ = diag(2, 2⁻¹) ∈ SL_2(ℚ_2)`, the Zariski sheafification `F = (Γ \ SL_2 / B)^+` on the big
Zariski site `Over (Spec ℚ_2)` exists and fails to satisfy descent for the big etale topology on
`Over (Spec ℚ_2)`. Since both representable functors (by subcanonicity of the big etale topology)
and algebraic spaces are etale sheaves on `Over (Spec ℚ_2)`, `F` is representable by neither a
scheme nor an algebraic space.

## Outline
1. We construct the big-Zariski sheafification `(sheafify P, toSheafify P)` in `Type` for any
   presheaf `P : (Over S)ᵒᵖ ⥤ Type` (`S : Scheme.{0}`) via compatible families of open-neighborhood
   germs, and verify its universal property `IsZariskiSheafification` together with injectivity of
   `toSheafify` on `Spec K` for every field `K`.
2. Over `k = ℚ_2`, we take the affine nodal cubic `X = Spec R` with `R = k[x, y]/(y² - x²(x + 1))`
   and the two-piece jointly surjective etale cover consisting of `U₁ = Spec(R[1/x])` and
   `U₂ = Spec((R[w]/(w² - (x + 1)))[1/(w(w + 1))])` (etale by Newton lifting since `2w` is a unit).
3. With `t = y / x ∈ R[1/x]`, `s₁ = 5/2 + (3/2) t` (so `s₁(1) = 4 = 2² s₁(-1)`), and
   `s₂ = 25/4 - (9/4) w + (15/4) y (w(w + 1))⁻¹`, the matrices `gᵢ = [[sᵢ, -1], [1, 0]] ∈ SL_2`
   define local sections of `F` on `U₁` and `U₂` whose pullbacks agree on all fiber products over
   `X` (on the branch `y = -x w`, `s₂ = 4 s₁` matches `σ · g₁ · diag(2, 2⁻¹)`).
4. Any global amalgamation `ξ ∈ F(X)` is represented near the node `(0, 0)` by a matrix
   `h ∈ SL_2(R[1/r])` with `ev₀(r) ≠ 0`. Comparing `h` and `g₁` at the generic point `k(t)` of the
   normalization `x = t² - 1, y = t(t² - 1)` yields `h₀₀ / h₁₀ = 2^(2n) (5/2 + (3/2) t)`, while
   evaluating at `t = 1` and `t = -1` forces `ev₀(h₁₀) = ev₀(h₀₀) = 0`, contradicting `det h = 1`.
-/

namespace OMA.P_mo_443396

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open OMA.S_mo_443396

/-! ### Section 1: Big-Zariski sheafification in `Type` on `Over S` -/

section ZariskiSheafification

variable {S : Scheme.{0}} (P : (Over S)ᵒᵖ ⥤ Type)

private noncomputable def openOver (T : Over S) (U : T.left.Opens) : Over S :=
  Over.mk (U.ι ≫ T.hom)

private noncomputable def openHom (T : Over S) (U : T.left.Opens) : openOver T U ⟶ T :=
  Over.homMk U.ι rfl

private noncomputable def openLE (T : Over S) {U V : T.left.Opens} (h : U ≤ V) :
    openOver T U ⟶ openOver T V :=
  Over.homMk (T.left.homOfLE h) (by
    change T.left.homOfLE h ≫ V.ι ≫ T.hom = U.ι ≫ T.hom
    rw [← Category.assoc, T.left.homOfLE_ι h])

private lemma openLE_id (T : Over S) (U : T.left.Opens) :
    openLE T (le_refl U) = 𝟙 (openOver T U) := by
  ext1
  exact T.left.homOfLE_rfl U

private lemma openLE_comp (T : Over S) {U V W : T.left.Opens} (h₁ : U ≤ V) (h₂ : V ≤ W) :
    openLE T h₁ ≫ openLE T h₂ = openLE T (h₁.trans h₂) := by
  ext1
  change T.left.homOfLE h₁ ≫ T.left.homOfLE h₂ = T.left.homOfLE (h₁.trans h₂)
  simp

private lemma openLE_openHom (T : Over S) {U V : T.left.Opens} (h : U ≤ V) :
    openLE T h ≫ openHom T V = openHom T U := by
  ext1
  exact T.left.homOfLE_ι h

private noncomputable def openMap {T' T : Over S} (f : T' ⟶ T) {V : T'.left.Opens}
    {U : T.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U) :
    openOver T' V ⟶ openOver T U :=
  Over.homMk (T'.left.homOfLE h ≫ f.left ∣_ U) (by
    change (T'.left.homOfLE h ≫ f.left ∣_ U) ≫ U.ι ≫ T.hom = V.ι ≫ T'.hom
    have h1 : (T'.left.homOfLE h ≫ f.left ∣_ U) ≫ U.ι = V.ι ≫ f.left := by
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, T'.left.homOfLE_ι]
    rw [← Category.assoc, h1, Category.assoc, Over.w f])

private lemma openMap_openHom {T' T : Over S} (f : T' ⟶ T) {V : T'.left.Opens}
    {U : T.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U) :
    openMap f h ≫ openHom T U = openHom T' V ≫ f := by
  ext1
  change (T'.left.homOfLE h ≫ f.left ∣_ U) ≫ U.ι = V.ι ≫ f.left
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, T'.left.homOfLE_ι]

private lemma openLE_openMap {T' T : Over S} (f : T' ⟶ T) {W V : T'.left.Opens}
    {U : T.left.Opens} (hWV : W ≤ V) (hVU : V ≤ f.left ⁻¹ᵁ U) :
    openLE T' hWV ≫ openMap f hVU = openMap f (hWV.trans hVU) := by
  ext1
  change T'.left.homOfLE hWV ≫ T'.left.homOfLE hVU ≫ f.left ∣_ U =
    T'.left.homOfLE (hWV.trans hVU) ≫ f.left ∣_ U
  rw [← Category.assoc]; simp

private lemma openMap_openLE {T' T : Over S} (f : T' ⟶ T) {V : T'.left.Opens}
    {U₁ U₂ : T.left.Opens} (hV : V ≤ f.left ⁻¹ᵁ U₁) (hU : U₁ ≤ U₂) :
    openMap f hV ≫ openLE T hU =
      openMap f (hV.trans (fun _ hz ↦ hU hz)) := by
  have : Mono (openHom T U₂) := ⟨fun g₁ g₂ hg ↦ Over.OverMorphism.ext
    ((cancel_mono U₂.ι).mp (congrArg CommaMorphism.left hg))⟩
  apply (cancel_mono (openHom T U₂)).mp
  rw [Category.assoc, openLE_openHom, openMap_openHom, openMap_openHom]

private lemma openMap_comp {T'' T' T : Over S} (g : T'' ⟶ T') (f : T' ⟶ T)
    {W : T''.left.Opens} {V : T'.left.Opens} {U : T.left.Opens}
    (hW : W ≤ g.left ⁻¹ᵁ V) (hV : V ≤ f.left ⁻¹ᵁ U) :
    openMap g hW ≫ openMap f hV =
      openMap (g ≫ f) (hW.trans (fun _ hz ↦ hV hz)) := by
  have : Mono (openHom T U) := ⟨fun a b h ↦ Over.OverMorphism.ext
    ((cancel_mono U.ι).mp (congrArg CommaMorphism.left h))⟩
  apply (cancel_mono (openHom T U)).mp
  rw [Category.assoc, openMap_openHom, ← Category.assoc, openMap_openHom,
    Category.assoc, openMap_openHom]

private lemma openMap_id (T : Over S) {V U : T.left.Opens} (h : V ≤ (𝟙 T : T ⟶ T).left ⁻¹ᵁ U) :
    openMap (𝟙 T) h = openLE T (show V ≤ U from fun _ hx ↦ h hx) := by
  have : Mono (openHom T U) := ⟨fun a b hab ↦ Over.OverMorphism.ext
    ((cancel_mono U.ι).mp (congrArg CommaMorphism.left hab))⟩
  apply (cancel_mono (openHom T U)).mp
  exact (openMap_openHom (𝟙 T) h).trans
    ((Category.comp_id _).trans (openLE_openHom T (show V ≤ U from fun _ hx ↦ h hx)).symm)

private lemma openPush_range_eq {T' T : Over S} (f : T' ⟶ T) [IsOpenImmersion f.left]
    (V : T'.left.Opens) :
    Set.range (V.ι ≫ f.left).base = Set.range (f.left ''ᵁ V).ι.base := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
    Scheme.Opens.range_ι, Scheme.Hom.coe_image]

private noncomputable def openPushIso {T' T : Over S} (f : T' ⟶ T) [hf : IsOpenImmersion f.left]
    (V : T'.left.Opens) :
    openOver T' V ≅ openOver T (f.left ''ᵁ V) :=
  let hcomp : IsOpenImmersion (V.ι ≫ f.left) :=
    MorphismProperty.comp_mem @IsOpenImmersion V.ι f.left
      (inferInstance : IsOpenImmersion (Scheme.Opens.ι V)) hf
  let hW : IsOpenImmersion (Scheme.Opens.ι (f.left ''ᵁ V)) := inferInstance
  Over.isoMk
    (@IsOpenImmersion.isoOfRangeEq _ _ _ (V.ι ≫ f.left) (f.left ''ᵁ V).ι
      hcomp hW (openPush_range_eq f V))
    (by
      have hfac := @IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _ (V.ι ≫ f.left) (f.left ''ᵁ V).ι
        hcomp hW (openPush_range_eq f V)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ T.hom) hfac).trans ((Category.assoc _ _ _).trans
          (congrArg (V.ι ≫ ·) (Over.w f)))))

private lemma openPushIso_hom_openHom {T' T : Over S} (f : T' ⟶ T) [hf : IsOpenImmersion f.left]
    (V : T'.left.Opens) :
    (openPushIso f V).hom ≫ openHom T (f.left ''ᵁ V) = openHom T' V ≫ f :=
  let hcomp : IsOpenImmersion (V.ι ≫ f.left) :=
    MorphismProperty.comp_mem @IsOpenImmersion V.ι f.left
      (inferInstance : IsOpenImmersion (Scheme.Opens.ι V)) hf
  let hW : IsOpenImmersion (Scheme.Opens.ι (f.left ''ᵁ V)) := inferInstance
  Over.OverMorphism.ext
    (@IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _ (V.ι ≫ f.left) (f.left ''ᵁ V).ι
      hcomp hW (openPush_range_eq f V))

private lemma openPushIso_hom_eq_openMap {T' T : Over S} (f : T' ⟶ T) [IsOpenImmersion f.left]
    (V : T'.left.Opens) :
    (openPushIso f V).hom =
      openMap f (show V ≤ f.left ⁻¹ᵁ (f.left ''ᵁ V) from fun x hx ↦ ⟨x, hx, rfl⟩) := by
  have : Mono (openHom T (f.left ''ᵁ V)) := ⟨fun a b h ↦ Over.OverMorphism.ext
    ((cancel_mono (f.left ''ᵁ V).ι).mp (congrArg CommaMorphism.left h))⟩
  apply (cancel_mono (openHom T (f.left ''ᵁ V))).mp
  rw [openPushIso_hom_openHom, openMap_openHom]

private abbrev RawGerm (T : Over S) (x : T.left) : Type :=
  Σ U : T.left.Opens, PLift (x ∈ U) × P.obj (op (openOver T U))

private def GermRel (T : Over S) (x : T.left) (a b : RawGerm P T x) : Prop :=
  ∃ (W : T.left.Opens) (_ : x ∈ W) (ha : W ≤ a.1) (hb : W ≤ b.1),
    P.map (openLE T ha).op a.2.2 = P.map (openLE T hb).op b.2.2

private lemma germRel_equivalence (T : Over S) (x : T.left) :
    Equivalence (GermRel P T x) where
  refl a := ⟨a.1, a.2.1.down, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨W, hx, ha, hb, h⟩ ↦ ⟨W, hx, hb, ha, h.symm⟩
  trans := fun ⟨W₁, hx₁, ha₁, hb₁, h₁⟩ ⟨W₂, hx₂, hb₂, hc₂, h₂⟩ ↦ by
    refine ⟨W₁ ⊓ W₂, ⟨hx₁, hx₂⟩, inf_le_left.trans ha₁, inf_le_right.trans hc₂, ?_⟩
    rw [← openLE_comp T inf_le_left ha₁, ← openLE_comp T inf_le_right hc₂,
      op_comp, P.map_comp, op_comp, P.map_comp]
    simp only [types_comp_apply, h₁, ← h₂]
    rw [← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, openLE_comp,
      ← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, openLE_comp]

private def Germ (T : Over S) (x : T.left) : Type :=
  Quot (GermRel P T x)

private def germMk {T : Over S} {x : T.left} (U : T.left.Opens) (hx : x ∈ U)
    (p : P.obj (op (openOver T U))) : Germ P T x :=
  Quot.mk (GermRel P T x) ⟨U, ⟨hx⟩, p⟩

private lemma germMk_eq_iff {T : Over S} {x : T.left} {U V : T.left.Opens}
    {hx : x ∈ U} {hy : x ∈ V} {p : P.obj (op (openOver T U))}
    {q : P.obj (op (openOver T V))} :
    germMk P U hx p = germMk P V hy q ↔
      ∃ (W : T.left.Opens) (_ : x ∈ W) (hU : W ≤ U) (hV : W ≤ V),
        P.map (openLE T hU).op p = P.map (openLE T hV).op q := by
  let s : Setoid (RawGerm P T x) := ⟨GermRel P T x, germRel_equivalence P T x⟩
  exact @Quotient.eq (RawGerm P T x) s ⟨U, ⟨hx⟩, p⟩ ⟨V, ⟨hy⟩, q⟩

private lemma germMk_res {T : Over S} {x : T.left} {W U : T.left.Opens}
    (h : W ≤ U) (hx : x ∈ W) (p : P.obj (op (openOver T U))) :
    germMk P W hx (P.map (openLE T h).op p) = germMk P U (h hx) p :=
  germMk_eq_iff P |>.mpr ⟨W, hx, le_rfl, h, by rw [openLE_id, op_id, P.map_id]; rfl⟩

private noncomputable def germPull {T' T : Over S} (f : T' ⟶ T) (x' : T'.left) :
    Germ P T (f.left.base x') → Germ P T' x' :=
  Quot.lift
    (fun a ↦ germMk P (f.left ⁻¹ᵁ a.1) a.2.1.down (P.map (openMap f le_rfl).op a.2.2))
    (fun a b ⟨W, hxW, ha, hb, h⟩ ↦
      (germMk_eq_iff P).mpr
        ⟨f.left ⁻¹ᵁ W, hxW, fun _ hz ↦ ha hz,
          fun _ hz ↦ hb hz, by
          have hl : P.map (openLE T' (fun _ hz ↦ ha hz)).op
              (P.map (openMap f le_rfl).op a.2.2) =
              P.map (openMap f le_rfl).op (P.map (openLE T ha).op a.2.2) := by
            rw [← types_comp_apply (P.map _), ← P.map_comp, ← op_comp,
              openLE_openMap f (fun _ hz ↦ ha hz) le_rfl,
              ← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, openMap_openLE]
          have hr : P.map (openLE T' (fun _ hz ↦ hb hz)).op
              (P.map (openMap f le_rfl).op b.2.2) =
              P.map (openMap f le_rfl).op (P.map (openLE T hb).op b.2.2) := by
            rw [← types_comp_apply (P.map _), ← P.map_comp, ← op_comp,
              openLE_openMap f (fun _ hz ↦ hb hz) le_rfl,
              ← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, openMap_openLE]
          rw [hl, hr, h]⟩)

private lemma germPull_id (T : Over S) (x : T.left) (g : Germ P T x) :
    germPull P (𝟙 T) x g = g := by
  refine Quot.inductionOn g fun a ↦ ?_
  have hle : a.1 ≤ (𝟙 T : T ⟶ T).left ⁻¹ᵁ a.1 := fun _ hx ↦ hx
  refine (germMk_eq_iff P).mpr ⟨a.1, a.2.1.down, hle, le_rfl, ?_⟩
  have hmor : openLE T hle ≫ openMap (𝟙 T) (le_refl ((𝟙 T : T ⟶ T).left ⁻¹ᵁ a.1)) =
      𝟙 (openOver T a.1) :=
    (openLE_openMap (𝟙 T) hle le_rfl).trans ((openMap_id T _).trans (openLE_id T a.1))
  rw [openLE_id, op_id, P.map_id, types_id_apply, ← types_comp_apply (P.map _),
    ← P.map_comp, ← op_comp, hmor, op_id, P.map_id, types_id_apply]

private lemma germPull_comp {T'' T' T : Over S} (g : T'' ⟶ T') (f : T' ⟶ T)
    (x'' : T''.left) (z : Germ P T ((g ≫ f).left.base x'')) :
    germPull P g x'' (germPull P f (g.left.base x'') z) = germPull P (g ≫ f) x'' z := by
  refine Quot.inductionOn z fun a ↦ ?_
  have hle : (g ≫ f).left ⁻¹ᵁ a.1 ≤ g.left ⁻¹ᵁ (f.left ⁻¹ᵁ a.1) := fun _ hz ↦ hz
  refine (germMk_eq_iff P).mpr ⟨(g ≫ f).left ⁻¹ᵁ a.1, a.2.1.down, hle, le_rfl, ?_⟩
  rw [openLE_id, op_id, P.map_id, types_id_apply, ← types_comp_apply (P.map _),
    ← P.map_comp, ← op_comp, openLE_openMap, ← types_comp_apply (P.map _),
    ← P.map_comp, ← op_comp, openMap_comp]

private noncomputable def germPush {T' T : Over S} (f : T' ⟶ T) [IsOpenImmersion f.left]
    (x' : T'.left) : Germ P T' x' → Germ P T (f.left.base x') :=
  Quot.lift
    (fun a ↦ germMk P (f.left ''ᵁ a.1) ⟨x', a.2.1.down, rfl⟩
      (P.map (openPushIso f a.1).inv.op a.2.2))
    (fun a b ⟨W, hxW, ha, hb, h⟩ ↦
      (germMk_eq_iff P).mpr
        ⟨f.left ''ᵁ W, ⟨x', hxW, rfl⟩, Scheme.Hom.image_mono f.left ha,
          Scheme.Hom.image_mono f.left hb, by
          have hcomm : ∀ {V : T'.left.Opens} (hWV : W ≤ V),
              openLE T (Scheme.Hom.image_mono f.left hWV) ≫ (openPushIso f V).inv =
                (openPushIso f W).inv ≫ openLE T' hWV := by
            intro V hWV
            have hmid : (openPushIso f W).hom ≫ openLE T (Scheme.Hom.image_mono f.left hWV) =
                openLE T' hWV ≫ (openPushIso f V).hom := by
              rw [openPushIso_hom_eq_openMap, openPushIso_hom_eq_openMap,
                openMap_openLE, openLE_openMap]
            apply (cancel_epi (openPushIso f W).hom).mp
            apply (cancel_mono (openPushIso f V).hom).mp
            simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            rw [← Category.assoc (openPushIso f W).hom (openPushIso f W).inv,
              Iso.hom_inv_id, Category.id_comp]
            exact hmid
          rw [← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, hcomm ha,
            op_comp, P.map_comp, types_comp_apply, h,
            ← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, ← hcomm hb,
            op_comp, P.map_comp, types_comp_apply]⟩)

private lemma germPull_germPush {T' T : Over S} (f : T' ⟶ T) [IsOpenImmersion f.left]
    (x' : T'.left) (z : Germ P T' x') :
    germPull P f x' (germPush P f x' z) = z := by
  refine Quot.inductionOn z fun a ↦ ?_
  have hle : a.1 ≤ f.left ⁻¹ᵁ (f.left ''ᵁ a.1) := fun y hy ↦ ⟨y, hy, rfl⟩
  refine (germMk_eq_iff P).mpr ⟨a.1, a.2.1.down, hle, le_rfl, ?_⟩
  rw [openLE_id, op_id, P.map_id, types_id_apply, ← types_comp_apply (P.map _),
    ← P.map_comp, ← op_comp, openLE_openMap, ← openPushIso_hom_eq_openMap,
    ← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, Iso.hom_inv_id,
    op_id, P.map_id, types_id_apply]

private lemma germPush_germPull {T' T : Over S} (f : T' ⟶ T) [IsOpenImmersion f.left]
    (x' : T'.left) (z : Germ P T (f.left.base x')) :
    germPush P f x' (germPull P f x' z) = z := by
  refine Quot.inductionOn z fun a ↦ ?_
  have hle : f.left ''ᵁ (f.left ⁻¹ᵁ a.1) ≤ a.1 := by
    rintro _ ⟨y, hy, rfl⟩; exact hy
  refine (germMk_eq_iff P).mpr
    ⟨f.left ''ᵁ (f.left ⁻¹ᵁ a.1), ⟨x', a.2.1.down, rfl⟩, le_rfl, hle, ?_⟩
  rw [openLE_id, op_id, P.map_id, types_id_apply, ← types_comp_apply (P.map _),
    ← P.map_comp, ← op_comp]
  have heq : (openPushIso f (f.left ⁻¹ᵁ a.1)).inv ≫ openMap f le_rfl = openLE T hle := by
    rw [(openPushIso f (f.left ⁻¹ᵁ a.1)).inv_comp_eq, openPushIso_hom_eq_openMap, openMap_openLE]
  rw [heq]

private lemma germPull_injective {T' T : Over S} (f : T' ⟶ T) [IsOpenImmersion f.left]
    (x' : T'.left) : Function.Injective (germPull P f x') :=
  Function.LeftInverse.injective (germPush_germPull P f x')

private def IsCoherent {T : Over S} (s : ∀ x : T.left, Germ P T x) : Prop :=
  ∀ x : T.left, ∃ (U : T.left.Opens) (_ : x ∈ U) (p : P.obj (op (openOver T U))),
    ∀ y (hy : y ∈ U), s y = germMk P U hy p

private noncomputable def sheafify : (Over S)ᵒᵖ ⥤ Type where
  obj T := { s : ∀ x : T.unop.left, Germ P T.unop x // IsCoherent P s }
  map f := TypeCat.ofHom fun s ↦
    ⟨fun x' ↦ germPull P f.unop x' (s.1 (f.unop.left.base x')), fun x' ↦ by
      obtain ⟨U, hxU, p, hp⟩ := s.2 (f.unop.left.base x')
      refine ⟨f.unop.left ⁻¹ᵁ U, hxU, P.map (openMap f.unop le_rfl).op p, fun y hy ↦ ?_⟩
      dsimp only
      rw [hp (f.unop.left.base y) hy]; rfl⟩
  map_id T := congrArg TypeCat.ofHom (funext fun s ↦
    Subtype.ext (funext fun x ↦ germPull_id P T.unop x (s.1 x)))
  map_comp f g := congrArg TypeCat.ofHom (funext fun s ↦ Subtype.ext (funext fun x ↦
    (germPull_comp P g.unop f.unop x (s.1 _)).symm))

private noncomputable def toSheafify : P ⟶ sheafify P where
  app T := TypeCat.ofHom fun p ↦
    ⟨fun x ↦ germMk P ⊤ trivial (P.map (openHom T.unop ⊤).op p),
      fun _ ↦ ⟨⊤, trivial, P.map (openHom T.unop ⊤).op p, fun _ _ ↦ rfl⟩⟩
  naturality {T T'} f := congrArg TypeCat.ofHom (funext fun p ↦ Subtype.ext (funext fun x' ↦ by
    change germMk P ⊤ trivial (P.map (openHom T'.unop ⊤).op (P.map f p)) =
      germMk P (f.unop.left ⁻¹ᵁ ⊤) trivial
        (P.map (openMap f.unop le_rfl).op (P.map (openHom T.unop ⊤).op p))
    have hle : (⊤ : T'.unop.left.Opens) ≤ f.unop.left ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
    have hmor : (openLE T'.unop hle ≫ openMap f.unop (le_refl (f.unop.left ⁻¹ᵁ ⊤))) ≫
        openHom T.unop ⊤ = openHom T'.unop ⊤ ≫ f.unop := by
      rw [openLE_openMap, openMap_openHom]
    refine (germMk_eq_iff P).mpr ⟨⊤, trivial, le_rfl, hle, ?_⟩
    have hR : P.map (openLE T'.unop hle).op
        (P.map (openMap f.unop (le_refl (f.unop.left ⁻¹ᵁ ⊤))).op
          (P.map (openHom T.unop ⊤).op p)) =
        P.map (openHom T'.unop ⊤ ≫ f.unop).op p := by
      rw [← types_comp_apply (P.map _), ← P.map_comp, ← op_comp,
        ← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, hmor]
    rw [hR, openLE_id, op_id, P.map_id, types_id_apply, op_comp, P.map_comp, types_comp_apply]
    rfl))

private lemma map_openHom_eq_toSheafify {T : Over S} (s : (sheafify P).obj (op T))
    (U : T.left.Opens) (p : P.obj (op (openOver T U)))
    (hs : ∀ y (hy : y ∈ U), s.1 y = germMk P U hy p) :
    (sheafify P).map (openHom T U).op s = (toSheafify P).app (op (openOver T U)) p := by
  apply Subtype.ext; funext y
  have h1 : ((sheafify P).map (openHom T U).op s).1 y =
      germPull P (openHom T U) y (s.1 ((openHom T U).left.base y)) := rfl
  have h2 : ((toSheafify P).app (op (openOver T U)) p).1 y =
      germMk P ⊤ trivial (P.map (openHom (openOver T U) ⊤).op p) := rfl
  have hyU : (openHom T U).left.base y ∈ U := y.2
  rw [h1, h2, hs ((openHom T U).left.base y) hyU]
  have hle : (⊤ : (openOver T U).left.Opens) ≤ (openHom T U).left ⁻¹ᵁ U := fun z _ ↦ z.2
  have hmor : openLE (openOver T U) hle ≫
      openMap (openHom T U) (le_refl ((openHom T U).left ⁻¹ᵁ U)) =
      openHom (openOver T U) ⊤ := by
    have : Mono (openHom T U) := ⟨fun a b h ↦ Over.OverMorphism.ext
      ((cancel_mono U.ι).mp (congrArg CommaMorphism.left h))⟩
    apply (cancel_mono (openHom T U)).mp
    rw [openLE_openMap, openMap_openHom]
  refine (germMk_eq_iff P).mpr ⟨⊤, trivial, hle, le_rfl, ?_⟩
  rw [openLE_id, op_id, P.map_id, types_id_apply, ← types_comp_apply (P.map _),
    ← P.map_comp, ← op_comp, hmor]

private lemma toSheafify_eq_iff {T : Over S} (p₁ p₂ : P.obj (op T)) :
    (toSheafify P).app (op T) p₁ = (toSheafify P).app (op T) p₂ ↔
      ∀ x : T.left, ∃ (U : T.left.Opens) (_ : x ∈ U),
        P.map (openHom T U).op p₁ = P.map (openHom T U).op p₂ := by
  constructor
  · intro h x
    have hx := congrFun (congrArg Subtype.val h) x
    dsimp [toSheafify] at hx
    obtain ⟨W, hxW, _, _, hW⟩ := (germMk_eq_iff P).mp hx
    refine ⟨W, hxW, ?_⟩
    have hcomp : ∀ q, P.map (openLE T (le_top : W ≤ ⊤)).op (P.map (openHom T ⊤).op q) =
        P.map (openHom T W).op q := fun q ↦ by
      rw [← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, openLE_openHom]
    rw [← hcomp p₁, ← hcomp p₂, hW]
  · intro h
    apply Subtype.ext; funext x
    obtain ⟨U, hxU, hU⟩ := h x
    dsimp [toSheafify]
    refine (germMk_eq_iff P).mpr ⟨U, hxU, le_top, le_top, ?_⟩
    rw [← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, openLE_openHom,
      ← types_comp_apply (P.map _), ← P.map_comp, ← op_comp, openLE_openHom, hU]

private lemma toSheafify_spec_field_injective {K : Type} [Field K]
    (T : Over S) (hT : T.left = Spec (CommRingCat.of K)) :
    Function.Injective ((toSheafify P).app (op T)) := by
  intro p₁ p₂ h
  have huniq : Unique T.left := hT ▸ (inferInstance : Unique (PrimeSpectrum K))
  obtain ⟨U, hxU, hU⟩ := (toSheafify_eq_iff P p₁ p₂).mp h huniq.default
  have hUtop : U = ⊤ := by
    ext y
    simpa [huniq.eq_default y] using hxU
  subst hUtop
  have : IsIso ((Over.forget S).map (openHom T ⊤)) := by
    change IsIso (⊤ : T.left.Opens).ι
    rw [← Scheme.topIso_hom]; infer_instance
  have : IsIso (openHom T ⊤) := isIso_of_reflects_iso (openHom T ⊤) (Over.forget S)
  exact ((ConcreteCategory.isIso_iff_bijective (P.map (openHom T ⊤).op)).mp inferInstance).1 hU

private lemma mem_zariski_over_elim {T : Over S}
    {R : Sieve T} (hR : R ∈ (Scheme.zariskiTopology.over S) T) (x : T.left) :
    ∃ (Z : Over S) (f : Z ⟶ T) (_ : IsOpenImmersion f.left) (_ : R f) (z : Z.left),
      f.left.base z = x := by
  rw [GrothendieckTopology.mem_over_iff, Scheme.zariskiTopology,
    Scheme.mem_grothendieckTopology_iff] at hR
  obtain ⟨𝒰, hsub⟩ := hR
  have hmem₀ := 𝒰.mem₀
  rw [Scheme.ofArrows_mem_precoverage_iff] at hmem₀
  obtain ⟨hcov, hopen⟩ := hmem₀
  obtain ⟨i, z, hz⟩ := hcov x
  obtain ⟨W, g, k, hRg, hkg⟩ := @hsub (𝒰.X i) (𝒰.f i) (Presieve.ofArrows.mk i)
  let Z : Over S := Over.mk (𝒰.f i ≫ T.hom)
  let f : Z ⟶ T := Over.homMk (𝒰.f i) rfl
  let kOver : Z ⟶ W := Over.homMk k
    ((congrArg (k ≫ ·) (Over.w g)).symm.trans
      ((Category.assoc k g.left T.hom).symm.trans (congrArg (· ≫ T.hom) hkg.symm)))
  have hkf : kOver ≫ g = f := by ext1; exact hkg.symm
  exact ⟨Z, f, hopen i, hkf ▸ R.downward_closed hRg kOver, z, hz⟩

private lemma openCover_mem_zariski_over {T : Over S} {ι : Type} (U : ι → T.left.Opens)
    (hcov : ∀ x : T.left, ∃ i : ι, x ∈ U i) :
    Sieve.ofArrows (fun i ↦ openOver T (U i)) (fun i ↦ openHom T (U i)) ∈
      (Scheme.zariskiTopology.over S) T := by
  rw [GrothendieckTopology.mem_over_iff]
  have hmem : Presieve.ofArrows (fun i ↦ (U i : Scheme.{0})) (fun i ↦ (U i).ι) ∈
      Scheme.precoverage @IsOpenImmersion T.left := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun x ↦ let ⟨i, hi⟩ := hcov x; ⟨i, ⟨x, hi⟩, rfl⟩, fun _ ↦ inferInstance⟩
  have hpre : Sieve.generate (Presieve.ofArrows (fun i ↦ (U i : Scheme.{0}))
      (fun i ↦ (U i).ι)) ∈ Scheme.zariskiTopology T.left :=
    Precoverage.generate_mem_toGrothendieck hmem
  refine Scheme.zariskiTopology.superset_covering ?_ hpre
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact ⟨openOver T (U i), openHom T (U i), 𝟙 _, Sieve.ofArrows_mk _ _ i,
    (Category.id_comp _).symm⟩

private lemma isSheaf_sheafify :
    Presheaf.IsSheaf (Scheme.zariskiTopology.over S) (sheafify P) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR fam hcompat
  have hex := fun x : T.left ↦ mem_zariski_over_elim hR x
  have hindep : ∀ {Z₁ Z₂ : Over S} (f₁ : Z₁ ⟶ T) (f₂ : Z₂ ⟶ T)
      [IsOpenImmersion f₁.left] [IsOpenImmersion f₂.left]
      (hf₁ : R f₁) (hf₂ : R f₂) (z₁ : Z₁.left) (z₂ : Z₂.left)
      (x : T.left) (h₁ : f₁.left.base z₁ = x) (h₂ : f₂.left.base z₂ = x),
      (h₁ ▸ germPush P f₁ z₁ ((fam f₁ hf₁).1 z₁) : Germ P T x) =
        h₂ ▸ germPush P f₂ z₂ ((fam f₂ hf₂).1 z₂) := by
    intro Z₁ Z₂ f₁ f₂ _ _ hf₁ hf₂ z₁ z₂ x h₁ h₂
    subst h₁
    obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback z₁ z₂ h₂.symm
    let Q : Over S := Over.mk ((pullback.fst f₁.left f₂.left) ≫ f₁.left ≫ T.hom)
    let p₁ : Q ⟶ Z₁ := Over.homMk (pullback.fst f₁.left f₂.left) (by
      change pullback.fst f₁.left f₂.left ≫ Z₁.hom =
        pullback.fst f₁.left f₂.left ≫ f₁.left ≫ T.hom
      rw [Over.w f₁])
    let p₂ : Q ⟶ Z₂ := Over.homMk (pullback.snd f₁.left f₂.left) (by
      change pullback.snd f₁.left f₂.left ≫ Z₂.hom =
        pullback.fst f₁.left f₂.left ≫ f₁.left ≫ T.hom
      rw [← Over.w f₂, ← Category.assoc, ← pullback.condition, Category.assoc])
    have hp : p₁ ≫ f₁ = p₂ ≫ f₂ := by ext1; exact pullback.condition
    have : IsOpenImmersion p₁.left := MorphismProperty.pullback_fst _ _ inferInstance
    have : IsOpenImmersion p₂.left := MorphismProperty.pullback_snd _ _ inferInstance
    have : IsOpenImmersion (p₁ ≫ f₁).left :=
      show IsOpenImmersion (p₁.left ≫ f₁.left) from inferInstance
    have hcw := congrFun (congrArg Subtype.val (hcompat p₁ p₂ hf₁ hf₂ hp)) w
    change germPull P p₁ w ((fam f₁ hf₁).1 (p₁.left.base w)) =
      germPull P p₂ w ((fam f₂ hf₂).1 (p₂.left.base w)) at hcw
    have hpf1 : (p₁ ≫ f₁).left.base w = f₁.left.base z₁ := congrArg f₁.left.base hw₁
    have hinj : ∀ (a b : Germ P T (f₁.left.base z₁)),
        germPull P (p₁ ≫ f₁) w (hpf1.symm ▸ a) = germPull P (p₁ ≫ f₁) w (hpf1.symm ▸ b) →
        a = b := fun a b hab ↦ by
      have heq := germPull_injective P (p₁ ≫ f₁) w hab
      exact (eq_of_heq ((eqRec_heq _ _).symm.trans (heq_of_eq heq |>.trans (eqRec_heq _ _))))
    apply hinj
    have hL' : germPull P (p₁ ≫ f₁) w
        (hpf1.symm ▸ germPush P f₁ z₁ ((fam f₁ hf₁).1 z₁)) =
        germPull P p₁ w ((fam f₁ hf₁).1 (p₁.left.base w)) := by
      have hpw : p₁.left.base w = z₁ := hw₁
      have hsub : ∀ (z : Z₁.left) (hz : p₁.left.base w = z)
          (hpf : (p₁ ≫ f₁).left.base w = f₁.left.base z),
          germPull P (p₁ ≫ f₁) w (hpf.symm ▸ germPush P f₁ z ((fam f₁ hf₁).1 z)) =
            germPull P p₁ w ((fam f₁ hf₁).1 (p₁.left.base w)) := by
        intro z hz _; subst hz
        rw [← germPull_comp, germPull_germPush]
      exact hsub z₁ hpw hpf1
    have hR'' : germPull P (p₁ ≫ f₁) w
        (hpf1.symm ▸ (h₂ ▸ germPush P f₂ z₂ ((fam f₂ hf₂).1 z₂))) =
        germPull P p₂ w ((fam f₂ hf₂).1 (p₂.left.base w)) := by
      have hpw : p₂.left.base w = z₂ := hw₂
      have hpf2 : (p₁ ≫ f₁).left.base w = f₂.left.base z₂ := hpf1.trans h₂.symm
      have hcomb : hpf1.symm ▸ (h₂ ▸ germPush P f₂ z₂ ((fam f₂ hf₂).1 z₂)) =
          hpf2.symm ▸ germPush P f₂ z₂ ((fam f₂ hf₂).1 z₂) := by
        apply eq_of_heq
        exact (eqRec_heq _ _).trans ((eqRec_heq _ _).trans (eqRec_heq _ _).symm)
      rw [hcomb]
      have hsub : ∀ (z : Z₂.left) (hz : p₂.left.base w = z)
          (hpf : (p₁ ≫ f₁).left.base w = f₂.left.base z),
          germPull P (p₁ ≫ f₁) w (hpf.symm ▸ germPush P f₂ z ((fam f₂ hf₂).1 z)) =
            germPull P p₂ w ((fam f₂ hf₂).1 (p₂.left.base w)) := by
        intro z hz hpf; subst hz
        have hsub2 : ∀ (m : Q ⟶ T) (hm : m = p₂ ≫ f₂)
            (hpf' : m.left.base w = (p₂ ≫ f₂).left.base w),
            germPull P m w (hpf'.symm ▸ germPush P f₂ (p₂.left.base w)
              ((fam f₂ hf₂).1 (p₂.left.base w))) =
              germPull P p₂ w ((fam f₂ hf₂).1 (p₂.left.base w)) := by
          intro m hm _; subst hm
          rw [← germPull_comp, germPull_germPush]
        exact hsub2 (p₁ ≫ f₁) hp hpf
      exact hsub z₂ hpw hpf2
    exact hL'.trans (hcw.trans hR''.symm)
  let gluedVal : ∀ x : T.left, Germ P T x := fun x ↦
    let d := (hex x).choose_spec
    let f := d.choose
    let d2 := d.choose_spec
    have : IsOpenImmersion f.left := d2.choose
    let hf := d2.choose_spec.choose
    let z := d2.choose_spec.choose_spec.choose
    let hz : f.left.base z = x := d2.choose_spec.choose_spec.choose_spec
    hz ▸ germPush P f z ((fam f hf).1 z)
  have hglued_eq : ∀ {Z : Over S} (f : Z ⟶ T) [IsOpenImmersion f.left]
      (hf : R f) (z : Z.left),
      gluedVal (f.left.base z) = germPush P f z ((fam f hf).1 z) := by
    intro Z f _ hf z
    let x := f.left.base z
    let d := (hex x).choose_spec
    let f₀ := d.choose
    let d2 := d.choose_spec
    have : IsOpenImmersion f₀.left := d2.choose
    let hf₀ := d2.choose_spec.choose
    let z₀ := d2.choose_spec.choose_spec.choose
    let hz₀ : f₀.left.base z₀ = x := d2.choose_spec.choose_spec.choose_spec
    exact hindep f₀ f hf₀ hf z₀ z x hz₀ rfl
  have hcoh : IsCoherent P gluedVal := by
    intro x
    obtain ⟨Z, f, hopen, hf, z, rfl⟩ := hex x
    have : IsOpenImmersion f.left := hopen
    obtain ⟨V, hzV, pV, hpV⟩ := (fam f hf).2 z
    refine ⟨f.left ''ᵁ V, ⟨z, hzV, rfl⟩, P.map (openPushIso f V).inv.op pV, ?_⟩
    rintro _ ⟨y, hyV, rfl⟩
    exact (hglued_eq f hf y).trans (by rw [hpV y hyV]; rfl)
  refine ⟨⟨gluedVal, hcoh⟩, ?_, ?_⟩
  · intro Z g hg
    apply Subtype.ext; funext z
    obtain ⟨W, f, hopen, hf, w, hfw⟩ := hex (g.left.base z)
    have : IsOpenImmersion f.left := hopen
    obtain ⟨q, hq₁, hq₂⟩ := Scheme.Pullback.exists_preimage_pullback z w hfw.symm
    let Q : Over S := Over.mk (pullback.fst g.left f.left ≫ g.left ≫ T.hom)
    let p₁ : Q ⟶ Z := Over.homMk (pullback.fst g.left f.left) (by
      change pullback.fst g.left f.left ≫ Z.hom =
        pullback.fst g.left f.left ≫ g.left ≫ T.hom
      rw [Over.w g])
    let p₂ : Q ⟶ W := Over.homMk (pullback.snd g.left f.left) (by
      change pullback.snd g.left f.left ≫ W.hom =
        pullback.fst g.left f.left ≫ g.left ≫ T.hom
      rw [← Over.w f, ← Category.assoc, ← pullback.condition, Category.assoc])
    have hp : p₁ ≫ g = p₂ ≫ f := by ext1; exact pullback.condition
    have : IsOpenImmersion p₁.left := MorphismProperty.pullback_fst _ _ inferInstance
    have hcw := congrFun (congrArg Subtype.val (hcompat p₁ p₂ hg hf hp)) q
    change germPull P p₁ q ((fam g hg).1 (p₁.left.base q)) =
      germPull P p₂ q ((fam f hf).1 (p₂.left.base q)) at hcw
    have hq₁' : p₁.left.base q = z := hq₁
    have _ := hq₂
    dsimp [sheafify]
    cases hq₁'
    apply germPull_injective P p₁ q
    have hcomp1 : germPull P p₁ q (germPull P g (p₁.left.base q)
        (gluedVal ((p₁ ≫ g).left.base q))) =
        germPull P (p₁ ≫ g) q (gluedVal ((p₁ ≫ g).left.base q)) :=
      germPull_comp P p₁ g q _
    have hcomp2 : germPull P (p₂ ≫ f) q (gluedVal ((p₂ ≫ f).left.base q)) =
        germPull P p₂ q (germPull P f (p₂.left.base q)
          (gluedVal (f.left.base (p₂.left.base q)))) :=
      (germPull_comp P p₂ f q _).symm
    have h12 : germPull P (p₁ ≫ g) q (gluedVal ((p₁ ≫ g).left.base q)) =
        germPull P (p₂ ≫ f) q (gluedVal ((p₂ ≫ f).left.base q)) := by rw [hp]
    exact hcomp1.trans (h12.trans (hcomp2.trans (by
      rw [hglued_eq f hf (p₂.left.base q), germPull_germPush, hcw])))
  · intro s' hs'
    apply Subtype.ext; funext x
    obtain ⟨Z, f, hopen, hf, z, rfl⟩ := hex x
    have : IsOpenImmersion f.left := hopen
    apply germPull_injective P f z
    have h1 := congrFun (congrArg Subtype.val (hs' f hf)) z
    dsimp [sheafify] at h1
    exact h1.trans (by
      dsimp only
      rw [hglued_eq f hf z, germPull_germPush])

private lemma isZariskiSheafification_sheafify :
    IsZariskiSheafification S P (sheafify P) (toSheafify P) := by
  refine ⟨isSheaf_sheafify P, fun G hG φ ↦ ?_⟩
  rw [isSheaf_iff_isSheaf_of_type] at hG
  have hlocal : ∀ (T : Over S) (s : (sheafify P).obj (op T)),
      ∃! g : G.obj (op T),
        ∀ (U : T.left.Opens) (p : P.obj (op (openOver T U))),
          (∀ y (hy : y ∈ U), s.1 y = germMk P U hy p) →
          G.map (openHom T U).op g = φ.app (op (openOver T U)) p := by
    intro T s
    have hagree : ∀ {U₁ U₂ : T.left.Opens}
        (p₁ : P.obj (op (openOver T U₁))) (p₂ : P.obj (op (openOver T U₂))),
        (∀ y (hy : y ∈ U₁), s.1 y = germMk P U₁ hy p₁) →
        (∀ y (hy : y ∈ U₂), s.1 y = germMk P U₂ hy p₂) →
        ∀ {Z : Over S} (a₁ : Z ⟶ openOver T U₁) (a₂ : Z ⟶ openOver T U₂),
          a₁ ≫ openHom T U₁ = a₂ ≫ openHom T U₂ →
          G.map a₁.op (φ.app _ p₁) = G.map a₂.op (φ.app _ p₂) := by
      intro U₁ U₂ p₁ p₂ h₁ h₂ Z a₁ a₂ ha
      have hloc : ∀ z : Z.left, ∃ (W : Z.left.Opens) (_ : z ∈ W),
          G.map (openHom Z W).op (G.map a₁.op (φ.app _ p₁)) =
            G.map (openHom Z W).op (G.map a₂.op (φ.app _ p₂)) := by
        intro z
        let y := (a₁ ≫ openHom T U₁).left.base z
        have hy₁ : y ∈ U₁ := (a₁.left.base z).2
        have hy₂ : y ∈ U₂ := by
          have hy : y = (a₂ ≫ openHom T U₂).left.base z := congrArg (fun m ↦ m.left.base z) ha
          rw [hy]; exact (a₂.left.base z).2
        have heq := (h₁ y hy₁).symm.trans (h₂ y hy₂)
        obtain ⟨V, hyV, hV₁, hV₂, hpV⟩ := (germMk_eq_iff P).mp heq
        let W : Z.left.Opens := (a₁ ≫ openHom T U₁).left ⁻¹ᵁ V
        have hzW : z ∈ W := hyV
        have hk₁ : openHom Z W ≫ a₁ = openMap (a₁ ≫ openHom T U₁) le_rfl ≫ openLE T hV₁ := by
          have : Mono (openHom T U₁) := ⟨fun u v h ↦ Over.OverMorphism.ext
            ((cancel_mono U₁.ι).mp (congrArg CommaMorphism.left h))⟩
          apply (cancel_mono (openHom T U₁)).mp
          rw [Category.assoc, Category.assoc, openLE_openHom, openMap_openHom]
        have hk₂ : openHom Z W ≫ a₂ = openMap (a₁ ≫ openHom T U₁) le_rfl ≫ openLE T hV₂ := by
          have : Mono (openHom T U₂) := ⟨fun u v h ↦ Over.OverMorphism.ext
            ((cancel_mono U₂.ι).mp (congrArg CommaMorphism.left h))⟩
          apply (cancel_mono (openHom T U₂)).mp
          rw [Category.assoc, ← ha, Category.assoc, openLE_openHom, openMap_openHom]
        refine ⟨W, hzW, ?_⟩
        have hnat : ∀ {U : T.left.Opens} (hVU : V ≤ U) (a : Z ⟶ openOver T U)
            (hk : openHom Z W ≫ a = openMap (a₁ ≫ openHom T U₁) le_rfl ≫ openLE T hVU)
            (p : P.obj (op (openOver T U))),
            G.map (openHom Z W).op (G.map a.op (φ.app _ p)) =
              G.map (openMap (a₁ ≫ openHom T U₁) le_rfl).op
                (φ.app _ (P.map (openLE T hVU).op p)) := by
          intro U hVU a hk p
          rw [← types_comp_apply (G.map a.op), ← G.map_comp, ← op_comp, hk, op_comp,
            G.map_comp, types_comp_apply]
          congr 1
          exact (ConcreteCategory.congr_hom (φ.naturality (openLE T hVU).op) p).symm
        rw [hnat hV₁ a₁ hk₁ p₁, hnat hV₂ a₂ hk₂ p₂, hpV]
      choose W hzW hW using hloc
      let Rz := Sieve.ofArrows (fun z ↦ openOver Z (W z)) (fun z ↦ openHom Z (W z))
      have hRz := openCover_mem_zariski_over W fun z ↦ ⟨z, hzW z⟩
      exact Presieve.IsSeparatedFor.ext
        ((Presieve.isSheafFor_iff_generate _).mpr (hG Rz hRz)).isSeparatedFor
        fun _ _ ⟨z⟩ ↦ hW z
    choose U hxU pU hpU using s.2
    let Rs := Sieve.ofArrows (fun x ↦ openOver T (U x)) (fun x ↦ openHom T (U x))
    have hRs := openCover_mem_zariski_over U fun x ↦ ⟨x, hxU x⟩
    have hpreSheaf : Presieve.IsSheafFor G
        (Presieve.ofArrows (fun x ↦ openOver T (U x)) (fun x ↦ openHom T (U x))) :=
      (Presieve.isSheafFor_iff_generate _).mpr (hG Rs hRs)
    have hpreCompat : Presieve.Arrows.Compatible G (fun x ↦ openHom T (U x))
        (fun x ↦ φ.app (op (openOver T (U x))) (pU x)) :=
      fun i j _ a₁ a₂ ha ↦ hagree (pU i) (pU j) (hpU i) (hpU j) a₁ a₂ ha
    rw [Presieve.isSheafFor_arrows_iff] at hpreSheaf
    obtain ⟨g, hg, hguniq⟩ := hpreSheaf _ hpreCompat
    refine ⟨g, ?_, ?_⟩
    · intro V pV hpV
      let RV := Sieve.ofArrows
        (fun y : V ↦ openOver (openOver T V) ((openHom T V).left ⁻¹ᵁ U y.1))
        (fun y : V ↦ openHom (openOver T V) ((openHom T V).left ⁻¹ᵁ U y.1))
      have hRV := openCover_mem_zariski_over
        (fun y : V ↦ (openHom T V).left ⁻¹ᵁ U y.1) fun y ↦ ⟨y, hxU y.1⟩
      refine Presieve.IsSeparatedFor.ext
        ((Presieve.isSheafFor_iff_generate _).mpr (hG RV hRV)).isSeparatedFor ?_
      rintro _ _ ⟨y⟩
      let a₁ := openHom (openOver T V) ((openHom T V).left ⁻¹ᵁ U y.1)
      let a₂ := openMap (openHom T V) (le_refl ((openHom T V).left ⁻¹ᵁ U y.1))
      have ha : a₁ ≫ openHom T V = a₂ ≫ openHom T (U y.1) := (openMap_openHom _ _).symm
      rw [← types_comp_apply (G.map (openHom T V).op), ← G.map_comp, ← op_comp, ha,
        op_comp, G.map_comp, types_comp_apply, hg y.1]
      exact (hagree pV (pU y.1) hpV (hpU y.1) a₁ a₂ ha).symm
    · intro g' hg'
      exact hguniq g' fun x ↦ hg' (U x) (pU x) (hpU x)
  let ψ : sheafify P ⟶ G :=
    { app := fun T ↦ TypeCat.ofHom fun s ↦ (hlocal T.unop s).choose
      naturality := fun {T T'} f ↦ congrArg TypeCat.ofHom (funext fun s ↦ by
        apply (hlocal T'.unop ((sheafify P).map f s)).unique
        · exact (hlocal T'.unop _).choose_spec.1
        · choose U hxU pU hpU using s.2
          intro V pV hpV
          let RV := Sieve.ofArrows
            (fun y : V.1 ↦ openOver (openOver T'.unop V)
              ((openHom T'.unop V ≫ f.unop).left ⁻¹ᵁ U (f.unop.left.base y.1)))
            (fun y : V.1 ↦ openHom (openOver T'.unop V)
              ((openHom T'.unop V ≫ f.unop).left ⁻¹ᵁ U (f.unop.left.base y.1)))
          have hRV := openCover_mem_zariski_over
            (fun y : V.1 ↦ (openHom T'.unop V ≫ f.unop).left ⁻¹ᵁ U (f.unop.left.base y.1))
            fun y ↦ ⟨y, hxU (f.unop.left.base y.1)⟩
          refine Presieve.IsSeparatedFor.ext
            ((Presieve.isSheafFor_iff_generate _).mpr (hG RV hRV)).isSeparatedFor ?_
          rintro _ _ ⟨y⟩
          let x := f.unop.left.base y.1
          let W : (openOver T'.unop V).left.Opens := (openHom T'.unop V ≫ f.unop).left ⁻¹ᵁ U x
          let k : openOver (openOver T'.unop V) W ⟶ openOver T.unop (U x) :=
            openMap (openHom T'.unop V ≫ f.unop) le_rfl
          have hk : openHom _ W ≫ openHom T'.unop V ≫ f.unop = k ≫ openHom T.unop (U x) :=
            (openMap_openHom _ _).symm
          have hLHS : G.map (openHom _ W).op
              (G.map (openHom T'.unop V).op (G.map f ((hlocal T.unop s).choose))) =
              G.map k.op (φ.app _ (pU x)) := by
            have hmor : (f ≫ (openHom T'.unop V).op) ≫ (openHom _ W).op =
                (openHom T.unop (U x)).op ≫ k.op := by
              rw [← op_comp, ← hk, op_comp, op_comp, Category.assoc]; rfl
            rw [← types_comp_apply (G.map f), ← G.map_comp,
              ← types_comp_apply (G.map _), ← G.map_comp, hmor,
              G.map_comp, types_comp_apply,
              (hlocal T.unop s).choose_spec.1 (U x) (pU x) (hpU x)]
          have hRHS : G.map (openHom _ W).op (φ.app _ pV) =
              G.map k.op (φ.app _ (pU x)) := by
            have hloc : ∀ z : (openOver (openOver T'.unop V) W).left,
                ∃ (M : (openOver (openOver T'.unop V) W).left.Opens) (_ : z ∈ M),
                  G.map (openHom _ M).op (G.map (openHom _ W).op (φ.app _ pV)) =
                    G.map (openHom _ M).op (G.map k.op (φ.app _ (pU x))) := by
              intro z
              let y' : T'.unop.left := z.1.1
              have hy'V : y' ∈ V := z.1.2
              have hy'U : y' ∈ f.unop.left ⁻¹ᵁ U x := z.2
              have h1 := hpV y' hy'V
              have h2 : ((sheafify P).map f s).1 y' =
                  germMk P (f.unop.left ⁻¹ᵁ U x) hy'U
                    (P.map (openMap f.unop le_rfl).op (pU x)) := by
                change germPull P f.unop y' (s.1 (f.unop.left.base y')) = _
                rw [hpU x (f.unop.left.base y') hy'U]; rfl
              obtain ⟨N, hy'N, hNV, hNU, hpN⟩ := (germMk_eq_iff P).mp (h1.symm.trans h2)
              let M : (openOver (openOver T'.unop V) W).left.Opens :=
                (openHom _ W ≫ openHom T'.unop V).left ⁻¹ᵁ N
              refine ⟨M, hy'N, ?_⟩
              let m : openOver _ M ⟶ openOver T'.unop N :=
                openMap (openHom _ W ≫ openHom T'.unop V) le_rfl
              have hm₁ : openHom _ M ≫ openHom _ W = m ≫ openLE T'.unop hNV := by
                have : Mono (openHom T'.unop V) := ⟨fun u v h ↦ Over.OverMorphism.ext
                  ((cancel_mono V.ι).mp (congrArg CommaMorphism.left h))⟩
                apply (cancel_mono (openHom T'.unop V)).mp
                rw [Category.assoc, Category.assoc, openLE_openHom, openMap_openHom]
              have hm₂ : openHom _ M ≫ k =
                  m ≫ openLE T'.unop hNU ≫ openMap f.unop le_rfl := by
                have : Mono (openHom T.unop (U x)) := ⟨fun u v h ↦ Over.OverMorphism.ext
                  ((cancel_mono (U x).ι).mp (congrArg CommaMorphism.left h))⟩
                apply (cancel_mono (openHom T.unop (U x))).mp
                calc (openHom _ M ≫ k) ≫ openHom T.unop (U x)
                      = openHom _ M ≫ openHom _ W ≫ openHom T'.unop V ≫ f.unop := by
                        rw [Category.assoc, ← hk]
                    _ = (openHom _ M ≫ openHom _ W ≫ openHom T'.unop V) ≫ f.unop := by
                        simp only [Category.assoc]
                    _ = (m ≫ openHom T'.unop N) ≫ f.unop := by
                        rw [openMap_openHom]
                    _ = m ≫ openLE T'.unop hNU ≫ openHom T'.unop (f.unop.left ⁻¹ᵁ U x) ≫
                          f.unop := by
                        rw [← openLE_openHom T'.unop hNU]; simp only [Category.assoc]
                    _ = (m ≫ openLE T'.unop hNU ≫ openMap f.unop le_rfl) ≫
                          openHom T.unop (U x) := by
                        rw [← openMap_openHom f.unop le_rfl]; simp only [Category.assoc]
              have hn1 : φ.app (op (openOver T'.unop N)) (P.map (openLE T'.unop hNV).op pV) =
                  G.map (openLE T'.unop hNV).op (φ.app (op (openOver T'.unop V)) pV) :=
                ConcreteCategory.congr_hom (φ.naturality (openLE T'.unop hNV).op) pV
              rw [← types_comp_apply (G.map (openHom _ W).op), ← G.map_comp, ← op_comp, hm₁,
                op_comp, G.map_comp, types_comp_apply, ← hn1, hpN,
                ← types_comp_apply (G.map k.op), ← G.map_comp, ← op_comp, hm₂,
                op_comp, G.map_comp, types_comp_apply]
              congr 1
              have hn : φ.app _ (P.map (openLE T'.unop hNU ≫ openMap f.unop le_rfl).op (pU x)) =
                  G.map (openLE T'.unop hNU ≫ openMap f.unop le_rfl).op (φ.app _ (pU x)) :=
                ConcreteCategory.congr_hom
                  (φ.naturality (openLE T'.unop hNU ≫ openMap f.unop le_rfl).op) (pU x)
              rw [op_comp, P.map_comp, types_comp_apply] at hn
              exact hn
            choose M hzM hM using hloc
            let RM := Sieve.ofArrows (fun z ↦ openOver _ (M z)) (fun z ↦ openHom _ (M z))
            have hRM := openCover_mem_zariski_over M fun z ↦ ⟨z, hzM z⟩
            exact Presieve.IsSeparatedFor.ext
              ((Presieve.isSheafFor_iff_generate _).mpr (hG RM hRM)).isSeparatedFor
              fun _ _ ⟨z⟩ ↦ hM z
          exact hLHS.trans hRHS.symm) }
  refine ⟨ψ, ?_, ?_⟩
  · ext T p
    have : IsIso ((Over.forget S).map (openHom T.unop ⊤)) := by
      change IsIso (⊤ : T.unop.left.Opens).ι
      rw [← Scheme.topIso_hom]; infer_instance
    have : IsIso (openHom T.unop ⊤) := isIso_of_reflects_iso (openHom T.unop ⊤) (Over.forget S)
    apply ((ConcreteCategory.isIso_iff_bijective (G.map (openHom T.unop ⊤).op)).mp
      inferInstance).1
    have hspec := (hlocal T.unop ((toSheafify P).app T p)).choose_spec.1
      ⊤ (P.map (openHom T.unop ⊤).op p) (fun _ _ ↦ rfl)
    have hnat : φ.app (op (openOver T.unop ⊤)) (P.map (openHom T.unop ⊤).op p) =
        G.map (openHom T.unop ⊤).op (φ.app T p) :=
      ConcreteCategory.congr_hom (φ.naturality (openHom T.unop ⊤).op) p
    exact hspec.trans hnat
  · intro ψ' hψ'
    ext T s
    apply (hlocal T.unop s).unique
    · intro U p hp
      have hnat : ψ'.app (op (openOver T.unop U)) ((sheafify P).map (openHom T.unop U).op s) =
          G.map (openHom T.unop U).op (ψ'.app (op T.unop) s) :=
        ConcreteCategory.congr_hom (ψ'.naturality (openHom T.unop U).op) s
      exact hnat.symm.trans ((congrArg (ψ'.app _) (map_openHom_eq_toSheafify P s U p hp)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hψ' (op (openOver T.unop U))) p))
    · exact (hlocal T.unop s).choose_spec.1

end ZariskiSheafification

/-! ### Section 2: Representable presheaves and algebraic spaces are etale sheaves -/

private lemma isSheaf_etale_over_yoneda {S : Scheme.{0}} (Y : Over S) :
    Presheaf.IsSheaf (Scheme.etaleTopology.over S) (yoneda.obj Y) := by
  have : Scheme.etaleTopology.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le (J := Scheme.etaleTopology)
      (K := Scheme.fppfTopology) fun X R hR ↦ by
        obtain ⟨𝒰, hle⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mp hR
        obtain ⟨hcov, het⟩ := (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).mp 𝒰.mem₀
        have hfppf : Presieve.ofArrows 𝒰.X 𝒰.f ∈
            (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) X :=
          (Scheme.ofArrows_mem_precoverage_iff
            (P := @Flat ⊓ @LocallyOfFinitePresentation)).mpr
            ⟨hcov, fun i ↦ by
              have : Etale (𝒰.f i) := het i
              exact ⟨inferInstance, inferInstance⟩⟩
        exact Scheme.fppfTopology.superset_covering (by rwa [Sieve.generate_le_iff])
          (Precoverage.generate_mem_toGrothendieck hfppf)
  have hY : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj Y.left) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y.left)
  have hS : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S)
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR fam hcompat
  rw [GrothendieckTopology.mem_over_iff] at hR
  let Rf : Sieve T.left := Sieve.functorPushforward (Over.forget S) R
  have hind : ∀ {W : Scheme.{0}} {Z₁ Z₂ : Over S} (g₁ : Z₁ ⟶ T) (g₂ : Z₂ ⟶ T)
      (k₁ : W ⟶ Z₁.left) (k₂ : W ⟶ Z₂.left),
      (hg₁ : R g₁) → (hg₂ : R g₂) → k₁ ≫ g₁.left = k₂ ≫ g₂.left →
      k₁ ≫ (fam g₁ hg₁).left = k₂ ≫ (fam g₂ hg₂).left := by
    intro W Z₁ Z₂ g₁ g₂ k₁ k₂ hg₁ hg₂ hk
    let W₀ : Over S := Over.mk (k₁ ≫ g₁.left ≫ T.hom)
    let m₁ : W₀ ⟶ Z₁ := Over.homMk k₁ (by
      change k₁ ≫ Z₁.hom = k₁ ≫ g₁.left ≫ T.hom; rw [Over.w g₁])
    let m₂ : W₀ ⟶ Z₂ := Over.homMk k₂ (by
      change k₂ ≫ Z₂.hom = k₁ ≫ g₁.left ≫ T.hom
      rw [← Over.w g₂, ← Category.assoc, ← hk, Category.assoc])
    have hm : m₁ ≫ g₁ = m₂ ≫ g₂ := Over.OverMorphism.ext hk
    exact congrArg CommaMorphism.left (hcompat m₁ m₂ hg₁ hg₂ hm)
  let famL : Rf.arrows.FamilyOfElements (yoneda.obj Y.left) := fun W u hu ↦
    let Z := hu.choose
    let g := hu.choose_spec.choose
    let k := hu.choose_spec.choose_spec.choose
    let hg := hu.choose_spec.choose_spec.choose_spec.1
    k ≫ (fam g hg).left
  have hfamL_eq : ∀ {W : Scheme.{0}} (u : W ⟶ T.left) (hu : Rf u)
      {Z : Over S} (g : Z ⟶ T) (k : W ⟶ Z.left) (hg : R g) (hk : u = k ≫ g.left),
      famL u hu = k ≫ (fam g hg).left := by
    intro W u hu Z g k hg hk
    exact hind _ g _ k hu.choose_spec.choose_spec.choose_spec.1 hg
      (hu.choose_spec.choose_spec.choose_spec.2.symm.trans hk)
  have hcompatL : famL.Compatible := by
    intro W₁ W₂ W₀ v₁ v₂ u₁ u₂ hu₁ hu₂ hv
    have h1 := hfamL_eq u₁ hu₁ _ _ hu₁.choose_spec.choose_spec.choose_spec.1
      hu₁.choose_spec.choose_spec.choose_spec.2
    have h2 := hfamL_eq u₂ hu₂ _ _ hu₂.choose_spec.choose_spec.choose_spec.1
      hu₂.choose_spec.choose_spec.choose_spec.2
    let hg₁ := hu₁.choose_spec.choose_spec.choose_spec.1
    let hg₂ := hu₂.choose_spec.choose_spec.choose_spec.1
    have hk₁ := hu₁.choose_spec.choose_spec.choose_spec.2
    have hk₂ := hu₂.choose_spec.choose_spec.choose_spec.2
    refine (congrArg (v₁ ≫ ·) h1).trans (Eq.trans ?_ (congrArg (v₂ ≫ ·) h2).symm)
    refine (Category.assoc v₁ _ _).symm.trans
      (Eq.trans (hind _ _ _ _ hg₁ hg₂ ?_) (Category.assoc v₂ _ _))
    exact (Category.assoc v₁ _ _).trans
      ((congrArg (v₁ ≫ ·) hk₁.symm).trans
        (hv.trans ((congrArg (v₂ ≫ ·) hk₂).trans (Category.assoc v₂ _ _).symm)))
  obtain ⟨φ, hφ, hφ_uniq⟩ := hY Rf hR famL hcompatL
  have hφ_over : φ ≫ Y.hom = T.hom := by
    refine Presieve.IsSeparatedFor.ext (hS Rf hR).isSeparatedFor ?_
    rintro W u ⟨Z, g, k, hg, rfl⟩
    have hu : Rf (k ≫ g.left) := ⟨Z, g, k, hg, rfl⟩
    have h1 : (k ≫ g.left) ≫ φ = k ≫ (fam g hg).left :=
      (hφ (k ≫ g.left) hu).trans (hfamL_eq _ hu g k hg rfl)
    have h2 : ((k ≫ g.left) ≫ φ) ≫ Y.hom = (k ≫ g.left) ≫ T.hom :=
      (congrArg (· ≫ Y.hom) h1).trans
        ((Category.assoc k (fam g hg).left Y.hom).trans
          ((congrArg (k ≫ ·) ((Over.w (fam g hg)).trans (Over.w g).symm)).trans
            (Category.assoc k g.left T.hom).symm))
    exact (Category.assoc _ _ _).symm.trans h2
  refine ⟨Over.homMk φ hφ_over, ?_, ?_⟩
  · intro Z g hg
    apply Over.OverMorphism.ext
    have hu : Rf g.left := ⟨Z, g, 𝟙 Z.left, hg, (Category.id_comp _).symm⟩
    exact (hφ g.left hu).trans
      ((hfamL_eq g.left hu g (𝟙 Z.left) hg (Category.id_comp _).symm).trans (Category.id_comp _))
  · intro ψ hψ
    apply Over.OverMorphism.ext
    refine hφ_uniq ψ.left fun W u hu ↦ ?_
    have heq := hfamL_eq u hu _ _ hu.choose_spec.choose_spec.choose_spec.1
      hu.choose_spec.choose_spec.choose_spec.2
    have hk := hu.choose_spec.choose_spec.choose_spec.2
    let hg := hu.choose_spec.choose_spec.choose_spec.1
    refine (Eq.trans ?_ heq.symm)
    exact (congrArg (· ≫ ψ.left) hk).trans
      ((Category.assoc _ _ ψ.left).trans
        (congrArg (_ ≫ ·) (congrArg CommaMorphism.left (hψ _ hg))))

private lemma isSheaf_etale_of_rep_or_algSpace {S : Scheme.{0}} {F : (Over S)ᵒᵖ ⥤ Type}
    (h : F.IsRepresentable ∨ IsAlgebraicSpace S F) :
    Presheaf.IsSheaf (Scheme.etaleTopology.over S) F := by
  rcases h with hrep | halg
  · have : F.IsRepresentable := hrep
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_iso (Scheme.etaleTopology.over S) F.reprW
      ((isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_etale_over_yoneda F.reprX))
  · exact halg.1

/-! ### Section 3: The affine nodal cubic and its etale cover over `ℚ_2` -/

private lemma isUnit_of_quot_sq_zero {C : Type} [CommRing C] {I : Ideal C} (hI : I ^ 2 = ⊥)
    {c : C} (hc : IsUnit (Ideal.Quotient.mk I c)) : IsUnit c := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (C ⧸ I)ˣ) : C ⧸ I)
  have hmem : c * d - 1 ∈ I := Ideal.Quotient.eq.mp (by
    rw [map_mul, ← hu, hd, Units.mul_inv, map_one])
  have hsq : (c * d - 1) ^ 2 = 0 := by
    have : (c * d - 1) ^ 2 ∈ I ^ 2 := by
      simp only [pow_two]; exact Ideal.mul_mem_mul hmem hmem
    rwa [hI, Ideal.mem_bot] at this
  refine IsUnit.of_mul_eq_one (d * (2 - c * d)) ?_
  have : c * (d * (2 - c * d)) = 1 - (c * d - 1) ^ 2 := by ring
  rw [this, hsq, sub_zero]

private lemma algebra_etale_sqrt_loc (R : Type) [CommRing R] (h2 : IsUnit (2 : R)) (a : R) :
    let P₀ : R[X] := X ^ 2 - C a
    let B₀ : Type := AdjoinRoot P₀
    let w₀ : B₀ := AdjoinRoot.root P₀
    let B : Type := Localization.Away (w₀ * (w₀ + 1))
    let _ : Algebra R B :=
      (algebraMap B₀ B).comp (algebraMap R B₀) |>.toAlgebra
    Algebra.Etale R B := by
  intro P₀ B₀ w₀ B instAlg
  let _ : Algebra R B := instAlg
  have : @IsScalarTower R B₀ B _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hfp₀ : Algebra.FinitePresentation R B₀ :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton P₀)
  have hfp₁ : Algebra.FinitePresentation B₀ B :=
    IsLocalization.Away.finitePresentation (w₀ * (w₀ + 1))
  have : Algebra.FinitePresentation R B := Algebra.FinitePresentation.trans R B₀ B
  have hfe : Algebra.FormallyEtale R B := by
    rw [Algebra.FormallyEtale.iff_comp_bijective]
    intro C _ _ I hI
    have hw_sq : (algebraMap B₀ B w₀) ^ 2 = algebraMap R B a := by
      have h0 : w₀ ^ 2 - algebraMap R B₀ a = 0 := by
        have hr : eval₂ (AdjoinRoot.of P₀) w₀ (X ^ 2 - Polynomial.C a) = 0 :=
          AdjoinRoot.eval₂_root P₀
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at hr
        exact hr
      have h1 : w₀ ^ 2 = algebraMap R B₀ a := sub_eq_zero.mp h0
      simpa [IsScalarTower.algebraMap_apply R B₀ B] using congrArg (algebraMap B₀ B) h1
    have hw_unit : IsUnit (algebraMap B₀ B w₀ * (algebraMap B₀ B w₀ + 1)) := by
      simpa [map_mul, map_add, map_one] using
        IsLocalization.Away.algebraMap_isUnit (S := B) (w₀ * (w₀ + 1))
    have h2C : IsUnit (2 : C) := by
      simpa only [map_ofNat] using h2.map (algebraMap R C)
    have hext_B : ∀ {φ₁ φ₂ : B →ₐ[R] C},
        φ₁ (algebraMap B₀ B w₀) = φ₂ (algebraMap B₀ B w₀) → φ₁ = φ₂ := by
      intro φ₁ φ₂ hw
      apply AlgHom.ext
      have hB₀ : φ₁.toRingHom.comp (algebraMap B₀ B) = φ₂.toRingHom.comp (algebraMap B₀ B) := by
        refine AdjoinRoot.ringHom_ext (RingHom.ext fun r ↦ ?_) hw
        have h1 := φ₁.commutes r
        have h2' := φ₂.commutes r
        exact h1.trans h2'.symm
      exact RingHom.congr_fun
        (IsLocalization.ringHom_ext (Submonoid.powers (w₀ * (w₀ + 1))) hB₀)
    constructor
    · intro φ₁ φ₂ hφ
      apply hext_B
      let c₁ := φ₁ (algebraMap B₀ B w₀)
      let c₂ := φ₂ (algebraMap B₀ B w₀)
      have hq : Ideal.Quotient.mk I c₁ = Ideal.Quotient.mk I c₂ :=
        AlgHom.congr_fun hφ (algebraMap B₀ B w₀)
      have hd : c₁ - c₂ ∈ I := Ideal.Quotient.eq.mp hq
      have hdsq : (c₁ - c₂) ^ 2 = 0 := by
        have : (c₁ - c₂) ^ 2 ∈ I ^ 2 := by simp only [pow_two]; exact Ideal.mul_mem_mul hd hd
        rwa [hI, Ideal.mem_bot] at this
      have hdiff : c₁ ^ 2 - c₂ ^ 2 = 0 := by
        simp only [c₁, c₂, ← map_pow, hw_sq, AlgHom.commutes, sub_self]
      have hlin : (2 * c₂) * (c₁ - c₂) = 0 := by
        have : (2 * c₂) * (c₁ - c₂) = (c₁ ^ 2 - c₂ ^ 2) - (c₁ - c₂) ^ 2 := by ring
        rw [this, hdiff, hdsq, sub_zero]
      have hc₂u : IsUnit c₂ := by
        have hu' := hw_unit.map φ₂.toRingHom
        rw [map_mul, map_add, map_one] at hu'
        exact isUnit_of_mul_isUnit_left hu'
      exact sub_eq_zero.mp ((h2C.mul hc₂u).mul_left_cancel (hlin.trans (mul_zero _).symm))
    · intro ψ
      obtain ⟨c₀, hc₀⟩ := Ideal.Quotient.mk_surjective (ψ (algebraMap B₀ B w₀))
      have hε : c₀ ^ 2 - algebraMap R C a ∈ I :=
        (Ideal.Quotient.eq_zero_iff_mem).mp (by
          rw [map_sub, map_pow, hc₀, ← map_pow, hw_sq, ψ.commutes]
          exact sub_self _)
      have hεsq : (c₀ ^ 2 - algebraMap R C a) ^ 2 = 0 := by
        have hmem2 : (c₀ ^ 2 - algebraMap R C a) * (c₀ ^ 2 - algebraMap R C a) ∈ I * I :=
          Ideal.mul_mem_mul hε hε
        rwa [← pow_two, ← pow_two, hI, Ideal.mem_bot] at hmem2
      have hc₀u : IsUnit c₀ := isUnit_of_quot_sq_zero hI (by
        rw [hc₀]
        have hu' := hw_unit.map ψ.toRingHom
        rw [map_mul, map_add, map_one] at hu'
        exact isUnit_of_mul_isUnit_left hu')
      obtain ⟨u2c, hu2c⟩ := h2C.mul hc₀u
      let ε : C := c₀ ^ 2 - algebraMap R C a
      let c : C := c₀ - ε * ↑(u2c⁻¹)
      have hinv : (2 * c₀) * ↑(u2c⁻¹) = 1 := by rw [← hu2c, Units.mul_inv]
      have hc_sq : c ^ 2 - algebraMap R C a = 0 := by
        have : c ^ 2 - algebraMap R C a =
            ε * (1 - (2 * c₀) * ↑(u2c⁻¹)) + ε ^ 2 * (↑(u2c⁻¹)) ^ 2 := by
          simp only [c, ε]; ring
        rw [this, hinv, sub_self, mul_zero, zero_add, hεsq, zero_mul]
      have hc_mk : Ideal.Quotient.mk I c = ψ (algebraMap B₀ B w₀) := by
        have hε0 : Ideal.Quotient.mk I ε = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hε
        rw [show c = c₀ - ε * ↑(u2c⁻¹) from rfl, map_sub, map_mul, hc₀, hε0, zero_mul, sub_zero]
      have hcu : IsUnit (c * (c + 1)) := isUnit_of_quot_sq_zero hI (by
        have hmk : Ideal.Quotient.mk I (c * (c + 1)) =
            ψ.toRingHom (algebraMap B₀ B w₀ * (algebraMap B₀ B w₀ + 1)) := by
          rw [map_mul, map_add, map_one, hc_mk, map_mul, map_add, map_one]; rfl
        rw [hmk]; exact hw_unit.map ψ.toRingHom)
      have hc_eval : eval₂ (algebraMap R C) c P₀ = 0 := by
        change eval₂ (algebraMap R C) c (X ^ 2 - Polynomial.C a) = 0
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]; exact hc_sq
      let φ₀ : B₀ →+* C := AdjoinRoot.lift (algebraMap R C) c hc_eval
      have hφ₀_w : φ₀ w₀ = c := AdjoinRoot.lift_root hc_eval
      have hφ₀_u : IsUnit (φ₀ (w₀ * (w₀ + 1))) := by
        rw [map_mul, map_add, map_one, hφ₀_w]; exact hcu
      let φr : B →+* C := IsLocalization.Away.lift (w₀ * (w₀ + 1)) hφ₀_u
      let φ : B →ₐ[R] C :=
        { toRingHom := φr
          commutes' := fun r ↦ by
            change φr (algebraMap B₀ B (AdjoinRoot.of P₀ r)) = algebraMap R C r
            rw [IsLocalization.Away.lift_eq]
            exact AdjoinRoot.lift_of hc_eval }
      refine ⟨φ, ?_⟩
      apply AlgHom.ext
      have hB₀ : ((Ideal.Quotient.mkₐ R I).comp φ).toRingHom.comp (algebraMap B₀ B) =
          ψ.toRingHom.comp (algebraMap B₀ B) := by
        refine AdjoinRoot.ringHom_ext (RingHom.ext fun r ↦ ?_) ?_
        · exact (((Ideal.Quotient.mkₐ R I).comp φ).commutes r).trans (ψ.commutes r).symm
        · change Ideal.Quotient.mk I (φr (algebraMap B₀ B w₀)) = ψ (algebraMap B₀ B w₀)
          rw [IsLocalization.Away.lift_eq, hφ₀_w]
          exact hc_mk
      exact RingHom.congr_fun
        (IsLocalization.ringHom_ext (Submonoid.powers (w₀ * (w₀ + 1))) hB₀)
  exact { formallyEtale := hfe, finitePresentation := inferInstance }

private lemma res_basicOpen_eq_zero {S : Scheme.{0}} (Z : Over S)
    {e c : Γ(Z.left, ⊤)} (h : e * c = 0) :
    (openHom Z (Z.left.basicOpen e)).left.appTop.hom c = 0 := by
  let U : Z.left.Opens := Z.left.basicOpen e
  let res := U.ι.appTop.hom
  have hu0 : IsUnit ((Z.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom e) :=
    Z.left.toRingedSpace.isUnit_res_basicOpen e
  have hle : U.ι ''ᵁ ⊤ ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hmor : homOfLE (x := U.ι ''ᵁ ⊤) (le_top : U.ι ''ᵁ ⊤ ≤ ⊤) =
      homOfLE hle ≫ homOfLE (le_top : U ≤ ⊤) := rfl
  have hu : IsUnit (res e) := by
    change IsUnit ((Z.left.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) le_top).op).hom e)
    rw [hmor, op_comp, Z.left.presheaf.map_comp]
    exact hu0.map (Z.left.presheaf.map (homOfLE hle).op).hom
  have hmul : res e * res c = 0 := by rw [← map_mul, h, map_zero]
  exact hu.mul_left_cancel (hmul.trans (mul_zero _).symm)

private lemma mem_basicOpen_of_add_eq_one {Z : Scheme.{0}} {e₁ e₂ : Γ(Z, ⊤)}
    (h : e₁ + e₂ = 1) (z : Z) : z ∈ Z.basicOpen e₁ ∨ z ∈ Z.basicOpen e₂ := by
  by_contra hnot
  push Not at hnot
  have hnu1 : ¬ IsUnit (Z.presheaf.germ ⊤ z trivial e₁) :=
    fun hu ↦ hnot.1 ((Z.toRingedSpace.mem_top_basicOpen e₁ z).mpr hu)
  have hnu2 : ¬ IsUnit (Z.presheaf.germ ⊤ z trivial e₂) :=
    fun hu ↦ hnot.2 ((Z.toRingedSpace.mem_top_basicOpen e₂ z).mpr hu)
  have h1 : Z.presheaf.germ ⊤ z trivial e₁ ∈
      IsLocalRing.maximalIdeal (Z.presheaf.stalk z) :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu1
  have h2 : Z.presheaf.germ ⊤ z trivial e₂ ∈
      IsLocalRing.maximalIdeal (Z.presheaf.stalk z) :=
    (IsLocalRing.mem_maximalIdeal _).mpr hnu2
  have hsum := Ideal.add_mem _ h1 h2
  rw [← map_add, h, map_one] at hsum
  exact ((IsLocalRing.mem_maximalIdeal _).mp hsum) isUnit_one

section NodalCounterexample

private abbrev k2 : Type := ℚ_[2]

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable def σ2 : SL2 k2 :=
  ⟨Matrix.diagonal ![(2 : k2), (2 : k2)⁻¹], by simp⟩

private lemma σ2_hyperbolic : IsHyperbolic σ2 := by
  let μ : k2ˣ := Units.mk0 (2 : k2) (by norm_num)
  refine ⟨1, μ, ?_, ?_⟩
  · have hn : ‖(2 : k2)‖ = (2 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 2))
    change ‖(2 : k2)‖ ≠ 1
    rw [hn]; norm_num
  · simp [σ2, μ]

private lemma σ2_not_isOfFinOrder : ¬ IsOfFinOrder σ2 := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, hpow⟩
  have h00 : ((σ2 ^ n).1 0 0) = (1 : k2) := by rw [hpow]; rfl
  have hdiag : ∀ m : ℕ, (σ2 ^ m).1 = Matrix.diagonal ![(2 : k2) ^ m, ((2 : k2)⁻¹) ^ m] := by
    intro m
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, σ2, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ]
  rw [hdiag n] at h00
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at h00
  have hnat : (2 : ℕ) ^ n = 1 := by exact_mod_cast h00
  have hge : 2 ≤ 2 ^ n := le_self_pow₀ (by norm_num) hn.ne'
  omega

private noncomputable def mkUnip {A : Type} [CommRing A] (s : A) : SL2 A :=
  ⟨!![s, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private lemma map_mkUnip {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (s : A) :
    Matrix.SpecialLinearGroup.map φ (mkUnip s) = mkUnip (φ s) := by
  ext i j
  change φ ((mkUnip s).1 i j) = (mkUnip (φ s)).1 i j
  fin_cases i <;> fin_cases j <;> simp [mkUnip]

private lemma doubleCosetRel_eq (Z : Over (baseScheme 2)) (s₁ s₂ : Γ(Z.left, ⊤))
    (hs : s₁ = s₂) :
    DoubleCosetRel 2 σ2 Z (mkUnip s₁) (mkUnip s₂) :=
  ⟨0, 1, rfl, by simp [hs]⟩

private lemma doubleCosetRel_mul4 (Z : Over (baseScheme 2)) (s₁ s₂ : Γ(Z.left, ⊤))
    (hs : s₂ = 4 * s₁) :
    DoubleCosetRel 2 σ2 Z (mkUnip s₁) (mkUnip s₂) := by
  let φ := structRingHom 2 Z
  have h2inv : φ 2 * φ (2 : k2)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  let b : SL2 Γ(Z.left, ⊤) :=
    ⟨!![φ 2, 0; 0, φ (2 : k2)⁻¹], by simpa [Matrix.det_fin_two] using h2inv⟩
  refine ⟨1, b, rfl, ?_⟩
  have hφ2 : φ 2 = 2 := map_ofNat φ 2
  have hmapσ : (Matrix.SpecialLinearGroup.map φ σ2).1 = !![φ 2, 0; 0, φ (2 : k2)⁻¹] := by
    ext i j; change φ (σ2.1 i j) = _
    fin_cases i <;> fin_cases j <;> simp [σ2]
  apply Subtype.ext
  rw [zpow_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hmapσ]
  change !![s₂, -1; 1, 0] = !![φ 2, 0; 0, φ (2 : k2)⁻¹] * !![s₁, -1; 1, 0] *
    !![φ 2, 0; 0, φ (2 : k2)⁻¹]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs, hφ2]
  · ring
  · simpa [hφ2] using h2inv.symm
  · simpa [hφ2, mul_comm] using h2inv.symm

private lemma doubleCosetRel_symm (Z : Over (baseScheme 2)) {g₁ g₂ : SL2 Γ(Z.left, ⊤)}
    (h : DoubleCosetRel 2 σ2 Z g₁ g₂) : DoubleCosetRel 2 σ2 Z g₂ g₁ := by
  obtain ⟨n, b, hb, rfl⟩ := h
  refine ⟨-n, b⁻¹, ?_, ?_⟩
  · have hinv : (b⁻¹).1 = Matrix.adjugate b.1 := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
    rw [IsUpperTriangular, hinv, Matrix.adjugate_fin_two]
    simp [IsUpperTriangular] at hb
    simp [hb]
  · simp [mul_assoc]

private noncomputable def cubicPoly : k2[X][X] :=
  X ^ 2 - C (X ^ 2 * (X + 1))

private abbrev NodalRing : Type :=
  AdjoinRoot cubicPoly

private noncomputable instance : Algebra k2 NodalRing :=
  ((algebraMap k2[X] NodalRing).comp Polynomial.C).toAlgebra

private noncomputable def xR : NodalRing :=
  AdjoinRoot.of cubicPoly X

private noncomputable def yR : NodalRing :=
  AdjoinRoot.root cubicPoly

private lemma nodal_rel : yR ^ 2 = xR ^ 2 * (xR + 1) := by
  have h0 : eval₂ (AdjoinRoot.of cubicPoly) yR (X ^ 2 - C (X ^ 2 * (X + 1))) = 0 :=
    AdjoinRoot.eval₂_root cubicPoly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_mul, map_pow, map_add, map_one] at h0
  exact sub_eq_zero.mp h0

private lemma liftNodal_aux {B : Type} [CommRing B] [Algebra k2 B] (bx by_ : B)
    (h : by_ ^ 2 = bx ^ 2 * (bx + 1)) :
    eval₂ (Polynomial.aeval bx).toRingHom by_ cubicPoly = 0 := by
  rw [cubicPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  change by_ ^ 2 - Polynomial.aeval bx (X ^ 2 * (X + 1)) = 0
  rw [map_mul, map_pow, map_add, map_one, Polynomial.aeval_X]
  exact sub_eq_zero.mpr h

private noncomputable def liftNodal {B : Type} [CommRing B] [Algebra k2 B] (bx by_ : B)
    (h : by_ ^ 2 = bx ^ 2 * (bx + 1)) : NodalRing →ₐ[k2] B :=
  { toRingHom := AdjoinRoot.lift (Polynomial.aeval bx).toRingHom by_ (liftNodal_aux bx by_ h)
    commutes' := fun c ↦ by
      change AdjoinRoot.lift (Polynomial.aeval bx).toRingHom by_ (liftNodal_aux bx by_ h)
        (AdjoinRoot.of cubicPoly (C c)) = algebraMap k2 B c
      rw [AdjoinRoot.lift_of]
      exact Polynomial.aeval_C bx c }

private lemma liftNodal_x {B : Type} [CommRing B] [Algebra k2 B] (bx by_ : B)
    (h : by_ ^ 2 = bx ^ 2 * (bx + 1)) : liftNodal bx by_ h xR = bx := by
  change AdjoinRoot.lift (Polynomial.aeval bx).toRingHom by_ (liftNodal_aux bx by_ h)
    (AdjoinRoot.of cubicPoly X) = bx
  rw [AdjoinRoot.lift_of]; exact Polynomial.aeval_X bx

private lemma liftNodal_y {B : Type} [CommRing B] [Algebra k2 B] (bx by_ : B)
    (h : by_ ^ 2 = bx ^ 2 * (bx + 1)) : liftNodal bx by_ h yR = by_ :=
  AdjoinRoot.lift_root (h := liftNodal_aux bx by_ h)

private lemma nodal_ringHom_ext {B : Type} [CommRing B] {f g : NodalRing →+* B}
    (hk : ∀ c : k2, f (algebraMap k2 NodalRing c) = g (algebraMap k2 NodalRing c))
    (hx : f xR = g xR) (hy : f yR = g yR) : f = g :=
  AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext hk hx) hy

private noncomputable def ev0 : NodalRing →ₐ[k2] k2 :=
  liftNodal 0 0 (by ring)

private noncomputable def normR : NodalRing →ₐ[k2] k2[X] :=
  liftNodal (X ^ 2 - 1) (X * (X ^ 2 - 1)) (by ring)

private lemma eval_normR (r : NodalRing) :
    (normR r).eval 1 = ev0 r ∧ (normR r).eval (-1) = ev0 r := by
  have heq : ∀ a : k2, a ^ 2 - 1 = 0 →
      (Polynomial.evalRingHom a).comp normR.toRingHom = ev0.toRingHom := fun a ha ↦ by
    refine nodal_ringHom_ext (fun c ↦ ?_) ?_ ?_
    · simp [RingHom.comp_apply, AlgHom.commutes]
    · simp [RingHom.comp_apply, normR, ev0, liftNodal_x, ha]
    · simp [RingHom.comp_apply, normR, ev0, liftNodal_y, ha]
  exact ⟨RingHom.congr_fun (heq 1 (by norm_num)) r,
    RingHom.congr_fun (heq (-1) (by norm_num)) r⟩

private noncomputable def specOver (A : Type) [CommRing A] [Algebra k2 A] :
    Over (baseScheme 2) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k2 A)))

private noncomputable def specHom {A B : Type} [CommRing A] [CommRing B]
    [Algebra k2 A] [Algebra k2 B] (φ : A →ₐ[k2] B) :
    specOver B ⟶ specOver A :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k2 A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k2 B))
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext φ.commutes)))

private noncomputable def toGamma {A : Type} [CommRing A] [Algebra k2 A] :
    A →+* Γ((specOver A).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

private lemma toGamma_specHom {A B : Type} [CommRing A] [CommRing B]
    [Algebra k2 A] [Algebra k2 B] (φ : A →ₐ[k2] B) :
    (specHom φ).left.appTop.hom.comp toGamma = toGamma.comp φ.toRingHom :=
  CommRingCat.hom_ext_iff.mp
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)).symm

private lemma toGamma_of_over {A : Type} [CommRing A] [Algebra k2 A]
    {Z : Over (baseScheme 2)} (h : Z ⟶ specOver A) (c : k2) :
    h.left.appTop.hom (toGamma (algebraMap k2 A c)) = structRingHom 2 Z c := by
  have hinv : CommRingCat.ofHom (algebraMap k2 A) ≫
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv =
      (Scheme.ΓSpecIso (CommRingCat.of k2)).inv ≫ (specOver A).hom.appTop :=
    Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k2 A))
  have hw : (specOver A).hom.appTop ≫ h.left.appTop = Z.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w h]
  have hcomp : (CommRingCat.ofHom (algebraMap k2 A) ≫
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv) ≫ h.left.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of k2)).inv ≫ Z.hom.appTop := by
    exact (congrArg (· ≫ h.left.appTop) hinv).trans
      ((Category.assoc _ _ _).trans (congrArg _ hw))
  exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp hcomp) c

private lemma toGamma_agree_of_comm {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂]
    [Algebra k2 A₁] [Algebra k2 A₂] (ι₁ : NodalRing →ₐ[k2] A₁) (ι₂ : NodalRing →ₐ[k2] A₂)
    {Z : Over (baseScheme 2)} (h₁ : Z ⟶ specOver A₁) (h₂ : Z ⟶ specOver A₂)
    (hcomm : h₁ ≫ specHom ι₁ = h₂ ≫ specHom ι₂) (r : NodalRing) :
    h₁.left.appTop.hom (toGamma (ι₁ r)) = h₂.left.appTop.hom (toGamma (ι₂ r)) := by
  have h1 := RingHom.congr_fun (toGamma_specHom ι₁) r
  have h2 := RingHom.congr_fun (toGamma_specHom ι₂) r
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h1 h2
  rw [← h1, ← h2]
  have hleft : h₁.left ≫ (specHom ι₁).left = h₂.left ≫ (specHom ι₂).left :=
    congrArg CommaMorphism.left hcomm
  have happ : (specHom ι₁).left.appTop ≫ h₁.left.appTop =
      (specHom ι₂).left.appTop ≫ h₂.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hleft]
  exact RingHom.congr_fun (CommRingCat.hom_ext_iff.mp happ) (toGamma r)

private lemma s2_branch_plus {C : Type} [CommRing C] (inv2 inv4 x y w wwi : C)
    (h2 : 2 * inv2 = 1) (h4 : 4 * inv4 = 1)
    (hws : w ^ 2 = x + 1) (hwwi : w * (w + 1) * wwi = 1) (hy : y = x * w) :
    25 * inv4 - 9 * inv4 * w + 15 * inv4 * y * wwi = 5 * inv2 + 3 * inv2 * w := by
  have hx : x = (w - 1) * (w + 1) := by linear_combination -hws
  have hyw : y * wwi = w - 1 := by
    calc y * wwi = (w - 1) * (w * (w + 1) * wwi) := by rw [hy, hx]; ring
      _ = w - 1 := by rw [hwwi, mul_one]
  have hinv2 : inv2 = 2 * inv4 := by
    calc inv2 = inv2 * (4 * inv4) := by rw [h4, mul_one]
      _ = (2 * inv2) * (2 * inv4) := by ring
      _ = 2 * inv4 := by rw [h2, one_mul]
  rw [mul_assoc (15 * inv4) y wwi, hyw, hinv2]; ring

private lemma s2_branch_minus {C : Type} [CommRing C] (inv2 inv4 x y w wwi : C)
    (h2 : 2 * inv2 = 1) (h4 : 4 * inv4 = 1)
    (hws : w ^ 2 = x + 1) (hwwi : w * (w + 1) * wwi = 1) (hy : y = -(x * w)) :
    25 * inv4 - 9 * inv4 * w + 15 * inv4 * y * wwi = 4 * (5 * inv2 + 3 * inv2 * (-w)) := by
  have hx : x = (w - 1) * (w + 1) := by linear_combination -hws
  have hyw : y * wwi = -(w - 1) := by
    calc y * wwi = -(w - 1) * (w * (w + 1) * wwi) := by rw [hy, hx]; ring
      _ = -(w - 1) := by rw [hwwi, mul_one]
  rw [mul_assoc (15 * inv4) y wwi, hyw]
  linear_combination (10 : C) * h4 - (10 : C) * h2 + (6 * w) * h2 - (6 * w) * h4

private abbrev NodalA1 : Type := Localization.Away xR

private noncomputable instance : Algebra k2 NodalA1 :=
  ((algebraMap NodalRing NodalA1).comp (algebraMap k2 NodalRing)).toAlgebra

private noncomputable def nodalI1 : NodalRing →ₐ[k2] NodalA1 :=
  { toRingHom := algebraMap NodalRing NodalA1, commutes' := fun _ ↦ rfl }

private noncomputable def nodalSqrtPoly : NodalRing[X] := X ^ 2 - C (xR + 1)

private abbrev NodalA20 : Type := AdjoinRoot nodalSqrtPoly

private noncomputable def nodalW0 : NodalA20 := AdjoinRoot.root nodalSqrtPoly

private abbrev NodalA2 : Type := Localization.Away (nodalW0 * (nodalW0 + 1))

private noncomputable instance : Algebra NodalRing NodalA2 :=
  ((algebraMap NodalA20 NodalA2).comp (algebraMap NodalRing NodalA20)).toAlgebra

private noncomputable instance : Algebra k2 NodalA2 :=
  ((algebraMap NodalRing NodalA2).comp (algebraMap k2 NodalRing)).toAlgebra

private noncomputable def nodalI2 : NodalRing →ₐ[k2] NodalA2 :=
  { toRingHom := algebraMap NodalRing NodalA2, commutes' := fun _ ↦ rfl }

private noncomputable def nodalT1 : NodalA1 :=
  nodalI1 yR * IsLocalization.Away.invSelf xR

private noncomputable def nodalS1 : NodalA1 :=
  algebraMap k2 NodalA1 (5 / 2) + algebraMap k2 NodalA1 (3 / 2) * nodalT1

private lemma nodalT1_mul_x : nodalT1 * nodalI1 xR = nodalI1 yR := by
  have hx : nodalI1 xR * IsLocalization.Away.invSelf xR = 1 :=
    IsLocalization.Away.mul_invSelf xR
  calc nodalT1 * nodalI1 xR = nodalI1 yR * (nodalI1 xR * IsLocalization.Away.invSelf xR) := by
        simp only [nodalT1]; ring
    _ = nodalI1 yR := by rw [hx, mul_one]

private lemma nodalT1_sq : nodalT1 ^ 2 = nodalI1 xR + 1 := by
  let xi : NodalA1 := IsLocalization.Away.invSelf xR
  have hx₁_mul : nodalI1 xR * xi = 1 := IsLocalization.Away.mul_invSelf xR
  have h : (nodalT1 * nodalI1 xR) ^ 2 = (nodalI1 yR) ^ 2 := by rw [nodalT1_mul_x]
  have hr : (nodalI1 yR) ^ 2 = (nodalI1 xR) ^ 2 * (nodalI1 xR + 1) := by
    have h0 := congrArg nodalI1 nodal_rel
    rwa [map_pow, map_mul, map_pow, map_add, map_one] at h0
  have hinv2 : (nodalI1 xR) ^ 2 * xi ^ 2 = 1 := by
    calc (nodalI1 xR) ^ 2 * xi ^ 2 = (nodalI1 xR * xi) ^ 2 := by ring
      _ = 1 := by rw [hx₁_mul, one_pow]
  calc nodalT1 ^ 2 = nodalT1 ^ 2 * ((nodalI1 xR) ^ 2 * xi ^ 2) := by rw [hinv2, mul_one]
    _ = (nodalT1 * nodalI1 xR) ^ 2 * xi ^ 2 := by ring
    _ = ((nodalI1 xR) ^ 2 * (nodalI1 xR + 1)) * xi ^ 2 := by rw [h, hr]
    _ = (nodalI1 xR + 1) * ((nodalI1 xR) ^ 2 * xi ^ 2) := by ring
    _ = nodalI1 xR + 1 := by rw [hinv2, mul_one]

private noncomputable def nodalW2 : NodalA2 := algebraMap NodalA20 NodalA2 nodalW0

private noncomputable def nodalWWInv : NodalA2 :=
  IsLocalization.Away.invSelf (nodalW0 * (nodalW0 + 1))

private lemma nodalWW_mul : nodalW2 * (nodalW2 + 1) * nodalWWInv = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := NodalA2) (nodalW0 * (nodalW0 + 1))
  simpa only [nodalW2, nodalWWInv, map_mul, map_add, map_one] using h

private lemma nodalW2_sq : nodalW2 ^ 2 = nodalI2 xR + 1 := by
  have hr : eval₂ (AdjoinRoot.of nodalSqrtPoly) nodalW0 (X ^ 2 - C (xR + 1)) = 0 :=
    AdjoinRoot.eval₂_root nodalSqrtPoly
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at hr
  have h1 := congrArg (algebraMap NodalA20 NodalA2) (sub_eq_zero.mp hr)
  rw [map_pow] at h1
  exact h1.trans (by
    change algebraMap NodalRing NodalA2 (xR + 1) = _
    rw [map_add, map_one]; rfl)

private noncomputable def nodalS2 : NodalA2 :=
  algebraMap k2 NodalA2 (25 / 4) - algebraMap k2 NodalA2 (9 / 4) * nodalW2 +
    algebraMap k2 NodalA2 (15 / 4) * nodalI2 yR * nodalWWInv

private lemma nodal_pull_unip {A : Type} [CommRing A] [Algebra k2 A] (s : A)
    {Z : Over (baseScheme 2)} (h : Z ⟶ specOver A) :
    (sheafify (doubleQuotPresheaf 2 σ2)).map h.op
      ((toSheafify (doubleQuotPresheaf 2 σ2)).app (op (specOver A))
        (Quot.mk (DoubleCosetRel 2 σ2 (specOver A)) (mkUnip (toGamma s)))) =
      (toSheafify (doubleQuotPresheaf 2 σ2)).app (op Z)
        (Quot.mk (DoubleCosetRel 2 σ2 Z) (mkUnip (h.left.appTop.hom (toGamma s)))) := by
  let P := doubleQuotPresheaf 2 σ2
  have hnat : (toSheafify P).app (op Z)
      (P.map h.op (Quot.mk (DoubleCosetRel 2 σ2 (specOver A)) (mkUnip (toGamma s)))) =
      (sheafify P).map h.op ((toSheafify P).app (op (specOver A))
        (Quot.mk (DoubleCosetRel 2 σ2 (specOver A)) (mkUnip (toGamma s)))) :=
    ConcreteCategory.congr_hom ((toSheafify P).naturality h.op) _
  refine hnat.symm.trans (congrArg ((toSheafify P).app (op Z)) ?_)
  change Quot.mk _ (Matrix.SpecialLinearGroup.map h.left.appTop.hom (mkUnip (toGamma s))) = _
  rw [map_mkUnip]

private lemma nodal_compat11 (Z : Over (baseScheme 2))
    (h₁ h₂ : Z ⟶ specOver NodalA2)
    (hcomm : h₁ ≫ specHom nodalI2 = h₂ ≫ specHom nodalI2) :
    (sheafify (doubleQuotPresheaf 2 σ2)).map h₁.op
      ((toSheafify (doubleQuotPresheaf 2 σ2)).app (op (specOver NodalA2))
        (Quot.mk (DoubleCosetRel 2 σ2 (specOver NodalA2)) (mkUnip (toGamma nodalS2)))) =
    (sheafify (doubleQuotPresheaf 2 σ2)).map h₂.op
      ((toSheafify (doubleQuotPresheaf 2 σ2)).app (op (specOver NodalA2))
        (Quot.mk (DoubleCosetRel 2 σ2 (specOver NodalA2)) (mkUnip (toGamma nodalS2)))) := by
  let P := doubleQuotPresheaf 2 σ2
  let A₂ := NodalA2
  let ι₂ := nodalI2
  let w₂ := nodalW2
  let ww_inv := nodalWWInv
  let s₂ := nodalS2
  have hww_mul : w₂ * (w₂ + 1) * ww_inv = 1 := nodalWW_mul
  have hw₂_sq : w₂ ^ 2 = ι₂ xR + 1 := nodalW2_sq
  rw [nodal_pull_unip s₂ h₁, nodal_pull_unip s₂ h₂]
  refine (toSheafify_eq_iff P _ _).mpr ?_
  let φ₁ : A₂ →+* Γ(Z.left, ⊤) := h₁.left.appTop.hom.comp toGamma
  let φ₂ : A₂ →+* Γ(Z.left, ⊤) := h₂.left.appTop.hom.comp toGamma
  let φk : k2 →+* Γ(Z.left, ⊤) := structRingHom 2 Z
  have hR : ∀ r : NodalRing, φ₁ (ι₂ r) = φ₂ (ι₂ r) :=
    toGamma_agree_of_comm (A₁ := NodalA2) (A₂ := NodalA2) nodalI2 nodalI2 h₁ h₂ hcomm
  have hk₁ : ∀ c : k2, φ₁ (algebraMap k2 A₂ c) = φk c := toGamma_of_over h₁
  have hk₂ : ∀ c : k2, φ₂ (algebraMap k2 A₂ c) = φk c := toGamma_of_over h₂
  let inv2 := φk (2 : k2)⁻¹
  let inv4 := φk (4 : k2)⁻¹
  have h2 : 2 * inv2 = 1 := by
    change (2 : Γ(Z.left, ⊤)) * φk (2 : k2)⁻¹ = 1
    rw [← map_ofNat φk 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h4 : 4 * inv4 = 1 := by
    change (4 : Γ(Z.left, ⊤)) * φk (4 : k2)⁻¹ = 1
    rw [← map_ofNat φk 4, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  let x := φ₁ (ι₂ xR)
  let y := φ₁ (ι₂ yR)
  have hys : y ^ 2 = x ^ 2 * (x + 1) := by
    simpa [x, y, map_pow, map_mul, map_add, map_one] using congrArg φ₁ (congrArg ι₂ nodal_rel)
  let w₁ := φ₁ w₂; let wwi₁ := φ₁ ww_inv
  let w₂' := φ₂ w₂; let wwi₂ := φ₂ ww_inv
  have hwwi₁ : w₁ * (w₁ + 1) * wwi₁ = 1 := by
    simpa [w₁, wwi₁, map_mul, map_add, map_one] using congrArg φ₁ hww_mul
  have hwwi₂ : w₂' * (w₂' + 1) * wwi₂ = 1 := by
    simpa [w₂', wwi₂, map_mul, map_add, map_one] using congrArg φ₂ hww_mul
  have hws₁ : w₁ ^ 2 = x + 1 := by
    simpa [w₁, x, map_pow, map_add, map_one] using congrArg φ₁ hw₂_sq
  have hws₂ : w₂' ^ 2 = x + 1 := by
    have := congrArg φ₂ hw₂_sq
    simpa [w₂', x, ← hR xR, map_pow, map_add, map_one] using this
  let winv₂ := (w₂' + 1) * wwi₂
  have hw₂inv : w₂' * winv₂ = 1 := by simp only [winv₂]; rw [← mul_assoc, hwwi₂]
  let fp := inv2 * (1 + w₁ * winv₂)
  let fm := inv2 * (1 - w₁ * winv₂)
  have hfsum : fp + fm = 1 := by
    have : fp + fm = 2 * inv2 := by simp only [fp, fm]; ring
    rw [this, h2]
  have hfp_kill : fp * (w₁ - w₂') = 0 := by
    have hw12 : w₁ ^ 2 - w₂' ^ 2 = 0 := by rw [hws₁, hws₂, sub_self]
    calc fp * (w₁ - w₂') =
          inv2 * (w₁ - w₂') * (1 - w₂' * winv₂) + inv2 * winv₂ * (w₁ ^ 2 - w₂' ^ 2) := by
          simp only [fp]; ring
      _ = 0 := by rw [hw₂inv, sub_self, mul_zero, hw12, mul_zero, add_zero]
  have hfm_kill : fm * (w₁ + w₂') = 0 := by
    have hw12 : w₁ ^ 2 - w₂' ^ 2 = 0 := by rw [hws₁, hws₂, sub_self]
    calc fm * (w₁ + w₂') =
          inv2 * (w₁ + w₂') * (1 - w₂' * winv₂) - inv2 * winv₂ * (w₁ ^ 2 - w₂' ^ 2) := by
          simp only [fm]; ring
      _ = 0 := by rw [hw₂inv, sub_self, mul_zero, hw12, mul_zero, sub_zero]
  have hφ₁s₂ : φ₁ s₂ = 25 * inv4 - 9 * inv4 * w₁ + 15 * inv4 * y * wwi₁ := by
    simp only [s₂, nodalS2, div_eq_mul_inv, map_add, map_sub, map_mul, map_ofNat]
    rw [hk₁ (4 : k2)⁻¹]
  have hφ₂s₂ : φ₂ s₂ = 25 * inv4 - 9 * inv4 * w₂' + 15 * inv4 * y * wwi₂ := by
    simp only [s₂, nodalS2, div_eq_mul_inv, map_add, map_sub, map_mul, map_ofNat]
    rw [hk₂ (4 : k2)⁻¹, ← hR yR]
  -- On `D(fm)`, `w₁ = -w₂'` makes `x = -(w₁ + 1)(w₂' + 1)` invertible with inverse `xinv`.
  let xinv := -(w₁ * wwi₁ * (w₂' * wwi₂))
  let q := y * xinv * (w₁ + 1) * wwi₁
  let gp := fm * (inv2 * (1 + q))
  let gm := fm * (inv2 * (1 - q))
  have hgsum : gp + gm = fm := by
    calc gp + gm = fm * (2 * inv2) := by simp only [gp, gm]; ring
      _ = fm := by rw [h2, mul_one]
  intro z
  rcases mem_basicOpen_of_add_eq_one hfsum z with hzp | hzm
  · let V := Z.left.basicOpen fp
    refine ⟨V, hzp, Quot.sound ?_⟩
    let res := (openHom Z V).left.appTop.hom
    have hw12 : res w₁ = res w₂' := sub_eq_zero.mp (by
      rw [← map_sub]; exact res_basicOpen_eq_zero Z hfp_kill)
    have hww12 : res wwi₁ = res wwi₂ := by
      have h1 : res w₁ * (res w₁ + 1) * res wwi₁ = 1 := by simpa using congrArg res hwwi₁
      have h2' : res w₁ * (res w₁ + 1) * res wwi₂ = 1 := by
        have := congrArg res hwwi₂
        simpa [← hw12] using this
      calc res wwi₁ = res wwi₁ * (res w₁ * (res w₁ + 1) * res wwi₂) := by rw [h2', mul_one]
        _ = (res w₁ * (res w₁ + 1) * res wwi₁) * res wwi₂ := by ring
        _ = res wwi₂ := by rw [h1, one_mul]
    rw [map_mkUnip, map_mkUnip]
    refine doubleCosetRel_eq (openOver Z V) _ _ ?_
    change res (φ₁ s₂) = res (φ₂ s₂)
    rw [hφ₁s₂, hφ₂s₂]
    simp only [map_add, map_sub, map_mul, map_ofNat, hw12, hww12]
  · have hgp_or_gm : z ∈ Z.left.basicOpen gp ∨ z ∈ Z.left.basicOpen gm := by
      by_contra hboth
      push Not at hboth
      have hnu1 : ¬ IsUnit (Z.left.presheaf.germ ⊤ z trivial gp) :=
        fun hu ↦ hboth.1 ((Z.left.toRingedSpace.mem_top_basicOpen gp z).mpr hu)
      have hnu2 : ¬ IsUnit (Z.left.presheaf.germ ⊤ z trivial gm) :=
        fun hu ↦ hboth.2 ((Z.left.toRingedSpace.mem_top_basicOpen gm z).mpr hu)
      have hufm : IsUnit (Z.left.presheaf.germ ⊤ z trivial fm) :=
        (Z.left.toRingedSpace.mem_top_basicOpen fm z).mp hzm
      have hs := Ideal.add_mem (IsLocalRing.maximalIdeal (Z.left.presheaf.stalk z))
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu1)
        ((IsLocalRing.mem_maximalIdeal _).mpr hnu2)
      rw [← map_add, hgsum] at hs
      exact ((IsLocalRing.mem_maximalIdeal _).mp hs) hufm
    -- Algebraic check on any restriction where `w₁ + w₂' = 0`.
    have hx_unit : ∀ {B : Type} [CommRing B] (f : Γ(Z.left, ⊤) →+* B),
        f (w₁ + w₂') = 0 → f x * f xinv = 1 ∧ f q ^ 2 = 1 := by
      intro B _ f hw0
      have hw' : f w₂' = -f w₁ := eq_neg_of_add_eq_zero_right (by rwa [map_add] at hw0)
      have hx1 : f x = (f w₁ + 1) * (f w₁ - 1) := by
        have := congrArg f hws₁
        simp only [map_pow, map_add, map_one] at this
        linear_combination -this
      have hu1 : (f w₁ + 1) * (f w₁ * f wwi₁) = 1 := by
        have := congrArg f hwwi₁
        simp only [map_mul, map_add, map_one] at this
        linear_combination this
      have hu2 : (f w₁ - 1) * -(f w₂' * f wwi₂) = 1 := by
        have := congrArg f hwwi₂
        simp only [map_mul, map_add, map_one] at this
        rw [hw'] at this ⊢
        linear_combination this
      have hxx : f x * f xinv = 1 := by
        have hxi : f xinv = -(f w₁ * f wwi₁ * (f w₂' * f wwi₂)) := by
          simp only [xinv, map_neg, map_mul]
        rw [hx1, hxi]
        calc (f w₁ + 1) * (f w₁ - 1) * -(f w₁ * f wwi₁ * (f w₂' * f wwi₂)) =
              ((f w₁ + 1) * (f w₁ * f wwi₁)) * ((f w₁ - 1) * -(f w₂' * f wwi₂)) := by ring
          _ = 1 := by rw [hu1, hu2, mul_one]
      have hq2 : f q ^ 2 = 1 := by
        have hfq : f q = f y * f xinv * ((f w₁ + 1) * f wwi₁) := by
          simp only [q, map_mul, map_add, map_one]; ring
        have hys' : f y ^ 2 = f x ^ 2 * f w₁ ^ 2 := by
          have h1 := congrArg f hys
          have h2' := congrArg f hws₁
          simp only [map_pow, map_mul, map_add, map_one] at h1 h2'
          rw [← h2'] at h1; exact h1
        have hw1i : f w₁ * ((f w₁ + 1) * f wwi₁) = 1 := by
          linear_combination hu1
        rw [hfq]
        calc (f y * f xinv * ((f w₁ + 1) * f wwi₁)) ^ 2 =
              f y ^ 2 * f xinv ^ 2 * ((f w₁ + 1) * f wwi₁) ^ 2 := by ring
          _ = (f x * f xinv) ^ 2 * (f w₁ * ((f w₁ + 1) * f wwi₁)) ^ 2 := by rw [hys']; ring
          _ = 1 := by rw [hxx, hw1i, one_pow, mul_one]
      exact ⟨hxx, hq2⟩
    rcases hgp_or_gm with hzgp | hzgm
    · let V := Z.left.basicOpen gp
      refine ⟨V, hzgp, Quot.sound ?_⟩
      let res := (openHom Z V).left.appTop.hom
      have hw0 : res (w₁ + w₂') = 0 := res_basicOpen_eq_zero Z (by
        calc gp * (w₁ + w₂') = inv2 * (1 + q) * (fm * (w₁ + w₂')) := by simp only [gp]; ring
          _ = 0 := by rw [hfm_kill, mul_zero])
      have hw' : res w₂' = -res w₁ := eq_neg_of_add_eq_zero_right (by rwa [map_add] at hw0)
      obtain ⟨hxx, hq2⟩ := hx_unit res hw0
      have hq1 : res q = 1 := by
        have hk : res gp * (1 - res q) = 0 := by
          have hgp_eq : res gp = res fm * res inv2 * (1 + res q) := by
            simp only [gp, map_mul, map_add, map_one]; ring
          rw [hgp_eq]
          calc res fm * res inv2 * (1 + res q) * (1 - res q) =
                res fm * res inv2 * (1 - res q ^ 2) := by ring
            _ = 0 := by rw [hq2, sub_self, mul_zero]
        have h0 : 1 - res q = 0 := by
          have hu0 := Z.left.toRingedSpace.isUnit_res_basicOpen gp
          have hle : V.ι ''ᵁ ⊤ ≤ V := by rintro _ ⟨y', _, rfl⟩; exact y'.2
          have hmor : homOfLE (x := V.ι ''ᵁ ⊤) (le_top : V.ι ''ᵁ ⊤ ≤ ⊤) =
              homOfLE hle ≫ homOfLE (le_top : V ≤ ⊤) := rfl
          have hu : IsUnit (res gp) := by
            change IsUnit ((Z.left.presheaf.map (homOfLE (x := V.ι ''ᵁ ⊤) le_top).op).hom gp)
            rw [hmor, op_comp, Z.left.presheaf.map_comp]
            exact hu0.map (Z.left.presheaf.map (homOfLE hle).op).hom
          exact hu.mul_left_cancel (hk.trans (mul_zero _).symm)
        exact (sub_eq_zero.mp h0).symm
      have hy1 : res y = res x * res w₁ := by
        have hfq : res q = res y * res xinv * ((res w₁ + 1) * res wwi₁) := by
          simp only [q, map_mul, map_add, map_one]; ring
        have hmul : res x * res w₁ * res q = res y := by
          have hu1 : res w₁ * (res w₁ + 1) * res wwi₁ = 1 := by simpa using congrArg res hwwi₁
          rw [hfq]
          calc res x * res w₁ * (res y * res xinv * ((res w₁ + 1) * res wwi₁)) =
                res y * (res x * res xinv) * (res w₁ * (res w₁ + 1) * res wwi₁) := by ring
            _ = res y := by rw [hxx, hu1, mul_one, mul_one]
        rw [hq1, mul_one] at hmul; exact hmul.symm
      have hy2 : res y = -(res x * res w₂') := by rw [hw', hy1]; ring
      rw [map_mkUnip, map_mkUnip]
      refine doubleCosetRel_mul4 (openOver Z V) _ _ ?_
      change res (φ₂ s₂) = 4 * res (φ₁ s₂)
      rw [hφ₁s₂, hφ₂s₂]
      simp only [map_add, map_sub, map_mul, map_ofNat]
      have he1 := s2_branch_plus (res inv2) (res inv4) (res x) (res y) (res w₁) (res wwi₁)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h2)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h4)
        (by simpa only [map_pow, map_add, map_one] using congrArg res hws₁)
        (by simpa only [map_mul, map_add, map_one] using congrArg res hwwi₁) hy1
      have he2 := s2_branch_minus (res inv2) (res inv4) (res x) (res y) (res w₂') (res wwi₂)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h2)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h4)
        (by simpa only [map_pow, map_add, map_one] using congrArg res hws₂)
        (by simpa only [map_mul, map_add, map_one] using congrArg res hwwi₂) hy2
      rw [he1, he2, hw', neg_neg]
    · let V := Z.left.basicOpen gm
      refine ⟨V, hzgm, Quot.sound ?_⟩
      let res := (openHom Z V).left.appTop.hom
      have hw0 : res (w₁ + w₂') = 0 := res_basicOpen_eq_zero Z (by
        calc gm * (w₁ + w₂') = inv2 * (1 - q) * (fm * (w₁ + w₂')) := by simp only [gm]; ring
          _ = 0 := by rw [hfm_kill, mul_zero])
      have hw' : res w₂' = -res w₁ := eq_neg_of_add_eq_zero_right (by rwa [map_add] at hw0)
      obtain ⟨hxx, hq2⟩ := hx_unit res hw0
      have hq1 : res q = -1 := by
        have hk : res gm * (1 + res q) = 0 := by
          have hgm_eq : res gm = res fm * res inv2 * (1 - res q) := by
            simp only [gm, map_mul, map_sub, map_one]; ring
          rw [hgm_eq]
          calc res fm * res inv2 * (1 - res q) * (1 + res q) =
                res fm * res inv2 * (1 - res q ^ 2) := by ring
            _ = 0 := by rw [hq2, sub_self, mul_zero]
        have h0 : 1 + res q = 0 := by
          have hu0 := Z.left.toRingedSpace.isUnit_res_basicOpen gm
          have hle : V.ι ''ᵁ ⊤ ≤ V := by rintro _ ⟨y', _, rfl⟩; exact y'.2
          have hmor : homOfLE (x := V.ι ''ᵁ ⊤) (le_top : V.ι ''ᵁ ⊤ ≤ ⊤) =
              homOfLE hle ≫ homOfLE (le_top : V ≤ ⊤) := rfl
          have hu : IsUnit (res gm) := by
            change IsUnit ((Z.left.presheaf.map (homOfLE (x := V.ι ''ᵁ ⊤) le_top).op).hom gm)
            rw [hmor, op_comp, Z.left.presheaf.map_comp]
            exact hu0.map (Z.left.presheaf.map (homOfLE hle).op).hom
          exact hu.mul_left_cancel (hk.trans (mul_zero _).symm)
        exact eq_neg_of_add_eq_zero_right h0
      have hy1 : res y = -(res x * res w₁) := by
        have hfq : res q = res y * res xinv * ((res w₁ + 1) * res wwi₁) := by
          simp only [q, map_mul, map_add, map_one]; ring
        have hmul : res x * res w₁ * res q = res y := by
          have hu1 : res w₁ * (res w₁ + 1) * res wwi₁ = 1 := by simpa using congrArg res hwwi₁
          rw [hfq]
          calc res x * res w₁ * (res y * res xinv * ((res w₁ + 1) * res wwi₁)) =
                res y * (res x * res xinv) * (res w₁ * (res w₁ + 1) * res wwi₁) := by ring
            _ = res y := by rw [hxx, hu1, mul_one, mul_one]
        rw [hq1] at hmul; linear_combination -hmul
      have hy2 : res y = res x * res w₂' := by rw [hw', hy1]; ring
      rw [map_mkUnip, map_mkUnip]
      refine doubleCosetRel_symm (openOver Z V) (doubleCosetRel_mul4 (openOver Z V) _ _ ?_)
      change res (φ₁ s₂) = 4 * res (φ₂ s₂)
      rw [hφ₁s₂, hφ₂s₂]
      simp only [map_add, map_sub, map_mul, map_ofNat]
      have he1 := s2_branch_minus (res inv2) (res inv4) (res x) (res y) (res w₁) (res wwi₁)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h2)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h4)
        (by simpa only [map_pow, map_add, map_one] using congrArg res hws₁)
        (by simpa only [map_mul, map_add, map_one] using congrArg res hwwi₁) hy1
      have he2 := s2_branch_plus (res inv2) (res inv4) (res x) (res y) (res w₂') (res wwi₂)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h2)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h4)
        (by simpa only [map_pow, map_add, map_one] using congrArg res hws₂)
        (by simpa only [map_mul, map_add, map_one] using congrArg res hwwi₂) hy2
      rw [he1, he2, hw']

private lemma nodal_ratio_contradiction (r : NodalRing) (hr0 : ev0 r ≠ 0)
    (h : SL2 (Localization.Away r)) (n : ℤ)
    (hr_K : IsUnit (((IsScalarTower.toAlgHom k2 k2[X] (FractionRing k2[X])).comp normR) r))
    (hratio : IsLocalization.Away.lift r hr_K (h.1 0 0) =
      algebraMap k2 (FractionRing k2[X]) ((2 : k2) ^ (2 * n)) *
        algebraMap k2[X] (FractionRing k2[X]) (C (5 / 2 : k2) + C (3 / 2 : k2) * X) *
        IsLocalization.Away.lift r hr_K (h.1 1 0)) :
    False := by
  let Ar : Type := Localization.Away r
  let K : Type := FractionRing k2[X]
  let toK : NodalRing →ₐ[k2] K := (IsScalarTower.toAlgHom k2 k2[X] K).comp normR
  let ψr : Ar →+* K := IsLocalization.Away.lift r hr_K
  let sPoly : k2[X] := C (5 / 2 : k2) + C (3 / 2 : k2) * X
  obtain ⟨⟨a₁, s_m₁⟩, ha₁'⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) (h.1 0 0)
  obtain ⟨m₁, hm₁⟩ := s_m₁.2
  let powR : ℕ → Submonoid.powers r := fun m ↦ ⟨r ^ m, ⟨m, rfl⟩⟩
  have ha₁ : IsLocalization.mk' Ar a₁ (powR m₁) = h.1 0 0 :=
    (congrArg (IsLocalization.mk' Ar a₁) (Subtype.ext hm₁ : powR m₁ = s_m₁)).trans ha₁'
  obtain ⟨⟨c₁, s_m₂⟩, hc₁'⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) (h.1 1 0)
  obtain ⟨m₂, hm₂⟩ := s_m₂.2
  have hc₁ : IsLocalization.mk' Ar c₁ (powR m₂) = h.1 1 0 :=
    (congrArg (IsLocalization.mk' Ar c₁) (Subtype.ext hm₂ : powR m₂ = s_m₂)).trans hc₁'
  have hmk : ∀ (q : NodalRing) (m : ℕ),
      ψr (IsLocalization.mk' Ar q (powR m)) * (toK r) ^ m = toK q := by
    intro q m
    have hsp := congrArg ψr (IsLocalization.mk'_spec' Ar q (powR m))
    rw [map_mul] at hsp
    have hrm : ψr ((powR m : NodalRing) |> algebraMap NodalRing Ar) = (toK r) ^ m := by
      change ψr (algebraMap NodalRing Ar (r ^ m)) = (toK r) ^ m
      rw [map_pow (algebraMap NodalRing Ar), map_pow ψr]
      exact congrArg (· ^ m) (IsLocalization.Away.lift_eq (S := Ar) (x := r) hr_K r)
    have hqm : ψr (algebraMap NodalRing Ar q) = toK q :=
      IsLocalization.Away.lift_eq (x := r) hr_K q
    exact (mul_comm _ _).trans ((congrArg (· * _) hrm.symm).trans (hsp.trans hqm))
  have hpolyK : toK a₁ * (toK r) ^ m₂ =
      algebraMap k2 K ((2 : k2) ^ (2 * n)) * algebraMap k2[X] K sPoly *
        toK c₁ * (toK r) ^ m₁ := by
    calc toK a₁ * (toK r) ^ m₂ =
          (ψr (h.1 0 0) * (toK r) ^ m₁) * (toK r) ^ m₂ := by rw [← ha₁, hmk]
      _ = algebraMap k2 K ((2 : k2) ^ (2 * n)) * algebraMap k2[X] K sPoly *
            (ψr (h.1 1 0) * (toK r) ^ m₂) * (toK r) ^ m₁ := by
          change (IsLocalization.Away.lift r hr_K (h.1 0 0) * (toK r) ^ m₁) * (toK r) ^ m₂ = _
          rw [hratio]; ring
      _ = _ := by rw [← hc₁, hmk]
  have hpoly : normR a₁ * (normR r) ^ m₂ =
      C ((2 : k2) ^ (2 * n)) * sPoly * normR c₁ * (normR r) ^ m₁ := by
    apply IsFractionRing.injective k2[X] K
    have hc : algebraMap k2[X] K (C ((2 : k2) ^ (2 * n))) =
        algebraMap k2 K ((2 : k2) ^ (2 * n)) :=
      (IsScalarTower.algebraMap_apply k2 k2[X] K ((2 : k2) ^ (2 * n))).symm
    simp only [map_mul, map_pow, hc]
    exact hpolyK
  have hev_pos := congrArg (Polynomial.eval 1) hpoly
  have hev_neg := congrArg (Polynomial.eval (-1)) hpoly
  simp only [eval_mul, eval_pow, eval_C, sPoly, eval_add, eval_X,
    (eval_normR a₁).1, (eval_normR a₁).2, (eval_normR c₁).1, (eval_normR c₁).2,
    (eval_normR r).1, (eval_normR r).2] at hev_pos hev_neg
  have hdiff : (3 : k2) * (2 : k2) ^ (2 * n) * ev0 c₁ * (ev0 r) ^ m₁ = 0 := by
    have hsub := congrArg₂ (· - ·) hev_pos hev_neg
    rw [sub_self] at hsub
    have hring : (2 : k2) ^ (2 * n) * (5 / 2 + 3 / 2 * 1) * ev0 c₁ * (ev0 r) ^ m₁ -
        (2 : k2) ^ (2 * n) * (5 / 2 + 3 / 2 * -1) * ev0 c₁ * (ev0 r) ^ m₁ =
        (3 : k2) * (2 : k2) ^ (2 * n) * ev0 c₁ * (ev0 r) ^ m₁ := by ring
    exact hring.symm.trans hsub.symm
  have h2nz : (2 : k2) ^ (2 * n) ≠ 0 := zpow_ne_zero (2 * n) (by norm_num)
  have hc0 : ev0 c₁ = 0 := by
    have h1 := (mul_eq_zero.mp hdiff).resolve_right (pow_ne_zero m₁ hr0)
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) h2nz)
  have ha0 : ev0 a₁ = 0 := by
    rw [hc0, mul_zero, zero_mul] at hev_pos
    exact (mul_eq_zero.mp hev_pos).resolve_right (pow_ne_zero m₂ hr0)
  let ev0r : Ar →+* k2 := IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr hr0)
  have hev0_mk : ∀ (q : NodalRing) (m : ℕ), ev0 q = 0 →
      ev0r (IsLocalization.mk' Ar q (powR m)) = 0 := by
    intro q m hq
    have hsp := congrArg ev0r (IsLocalization.mk'_spec' Ar q (powR m))
    have hsp' : ev0r (algebraMap NodalRing Ar r) ^ m *
        ev0r (IsLocalization.mk' Ar q (powR m)) = ev0r (algebraMap NodalRing Ar q) := by
      have hm : (powR m : NodalRing) = r ^ m := rfl
      rw [← map_pow ev0r, ← map_pow (algebraMap NodalRing Ar), ← hm, ← map_mul]
      exact hsp
    have her : ev0r (algebraMap NodalRing Ar r) = ev0 r :=
      IsLocalization.Away.lift_eq (x := r) (isUnit_iff_ne_zero.mpr hr0) r
    have heq : ev0r (algebraMap NodalRing Ar q) = 0 :=
      (IsLocalization.Away.lift_eq (x := r) (isUnit_iff_ne_zero.mpr hr0) q).trans hq
    rw [her, heq] at hsp'
    exact (mul_eq_zero.mp hsp').resolve_left (pow_ne_zero m hr0)
  have hh00 : ev0r (h.1 0 0) = 0 := by rw [← ha₁]; exact hev0_mk a₁ m₁ ha0
  have hh10 : ev0r (h.1 1 0) = 0 := by rw [← hc₁]; exact hev0_mk c₁ m₂ hc0
  have hdet := congrArg ev0r h.2
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one, hh00, hh10,
    zero_mul, mul_zero, sub_self] at hdet
  exact zero_ne_one hdet

private lemma nodal_no_global_section
    (ξ : (sheafify (doubleQuotPresheaf 2 σ2)).obj (op (specOver NodalRing)))
    (hξ₁ : (sheafify (doubleQuotPresheaf 2 σ2)).map (specHom nodalI1).op ξ =
      (toSheafify (doubleQuotPresheaf 2 σ2)).app (op (specOver NodalA1))
        (Quot.mk (DoubleCosetRel 2 σ2 (specOver NodalA1)) (mkUnip (toGamma nodalS1)))) :
    False := by
  let P := doubleQuotPresheaf 2 σ2
  let A₁ := NodalA1
  let ι₁ := nodalI1
  let X₀ : Over (baseScheme 2) := specOver NodalRing
  let U₁ : Over (baseScheme 2) := specOver NodalA1
  let u₁ : U₁ ⟶ X₀ := specHom nodalI1
  let t₁ : NodalA1 := nodalT1
  let s₁ : NodalA1 := nodalS1
  have ht₁_x : t₁ * ι₁ xR = ι₁ yR := nodalT1_mul_x
  let p₁ : P.obj (op U₁) := Quot.mk (DoubleCosetRel 2 σ2 U₁) (mkUnip (toGamma s₁))
  -- Represent `ξ` on a basic open `D(r) ⊆ X₀` containing the node `z₀ = ker(ev0)`.
  let z₀ : X₀.left := PrimeSpectrum.comap ev0.toRingHom ⊥
  obtain ⟨V₀, hz₀V, pV₀, hpV₀⟩ := ξ.2 z₀
  have hξV : (sheafify P).map (openHom X₀ V₀).op ξ =
      (toSheafify P).app (op (openOver X₀ V₀)) pV₀ :=
    map_openHom_eq_toSheafify P ξ V₀ pV₀ hpV₀
  obtain ⟨_, ⟨r, rfl⟩, hz₀r, hrV⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz₀V V₀.2
  have hr0 : ev0 r ≠ 0 := by
    change r ∉ (PrimeSpectrum.comap ev0.toRingHom ⊥).asIdeal at hz₀r
    simpa [Ideal.mem_bot] using hz₀r
  let Ar : Type := Localization.Away r
  let _ : Algebra k2 Ar := ((algebraMap NodalRing Ar).comp (algebraMap k2 NodalRing)).toAlgebra
  have : @IsScalarTower k2 NodalRing Ar Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  let ιr : NodalRing →ₐ[k2] Ar :=
    { toRingHom := algebraMap NodalRing Ar, commutes' := fun _ ↦ rfl }
  let Ur : Over (baseScheme 2) := specOver Ar
  let ur : Ur ⟶ X₀ := specHom ιr
  have hur_range : Set.range ur.left ⊆ Set.range V₀.ι := by
    rw [Scheme.Opens.range_ι]
    refine Set.Subset.trans ?_ hrV
    change Set.range (PrimeSpectrum.comap (algebraMap NodalRing Ar)) ⊆
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum NodalRing))
    rw [PrimeSpectrum.localization_away_comap_range Ar r]
  let urV_left : Ur.left ⟶ V₀ :=
    @IsOpenImmersion.lift _ _ _ V₀.ι ur.left inferInstance hur_range
  have hurV_left_fac : urV_left ≫ V₀.ι = ur.left :=
    @IsOpenImmersion.lift_fac _ _ _ V₀.ι ur.left inferInstance hur_range
  let urV : Ur ⟶ openOver X₀ V₀ :=
    Over.homMk urV_left (by
      change urV_left ≫ V₀.ι ≫ X₀.hom = Ur.hom
      rw [← Category.assoc, hurV_left_fac, Over.w ur])
  have hurV_fac : urV ≫ openHom X₀ V₀ = ur := Over.OverMorphism.ext hurV_left_fac
  obtain ⟨hΓ, hhΓ⟩ := Quot.exists_rep (P.map urV.op pV₀)
  let h : SL2 Ar := Matrix.SpecialLinearGroup.map
    (Scheme.ΓSpecIso (CommRingCat.of Ar)).hom.hom hΓ
  have hh_back : Matrix.SpecialLinearGroup.map toGamma h = hΓ := by
    ext i j
    change ((Scheme.ΓSpecIso (CommRingCat.of Ar)).hom ≫
      (Scheme.ΓSpecIso (CommRingCat.of Ar)).inv).hom (hΓ.1 i j) = hΓ.1 i j
    rw [Iso.hom_inv_id]; rfl
  have hξr : (sheafify P).map ur.op ξ = (toSheafify P).app (op Ur) (Quot.mk _ hΓ) := by
    rw [← hurV_fac, op_comp, (sheafify P).map_comp, types_comp_apply, hξV,
      ← types_comp_apply ((toSheafify P).app _), ← (toSheafify P).naturality,
      types_comp_apply, hhΓ]
  -- Pull back along the generic point `Spec(Frac k2[X]) ⟶ X₀` through both `Ur` and `U₁`.
  let K : Type := FractionRing k2[X]
  let toK : NodalRing →ₐ[k2] K := (IsScalarTower.toAlgHom k2 k2[X] K).comp normR
  have hr_ne : normR r ≠ 0 := fun h0 ↦ hr0 (by rw [← (eval_normR r).1, h0, eval_zero])
  have hr_K : IsUnit (toK r) :=
    isUnit_iff_ne_zero.mpr (fun h0 ↦ hr_ne (IsFractionRing.injective k2[X] K (by
      simpa [toK] using h0)))
  have hx_ne : normR xR ≠ 0 := by
    have hev : (normR xR).eval 0 = -1 := by simp [normR, liftNodal_x]
    intro h0; rw [h0, eval_zero] at hev; norm_num at hev
  have hx_K : IsUnit (toK xR) :=
    isUnit_iff_ne_zero.mpr (fun h0 ↦ hx_ne (IsFractionRing.injective k2[X] K (by
      simpa [toK] using h0)))
  let ψr : Ar →ₐ[k2] K :=
    { toRingHom := IsLocalization.Away.lift r hr_K
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift r hr_K
          (algebraMap NodalRing Ar (algebraMap k2 NodalRing c)) =
          algebraMap k2 K c
        rw [IsLocalization.Away.lift_eq]; exact toK.commutes c }
  let ψx : A₁ →ₐ[k2] K :=
    { toRingHom := IsLocalization.Away.lift xR hx_K
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift xR hx_K
          (algebraMap NodalRing A₁ (algebraMap k2 NodalRing c)) =
          algebraMap k2 K c
        rw [IsLocalization.Away.lift_eq]; exact toK.commutes c }
  have hψ_eq : specHom ψr ≫ ur = specHom ψx ≫ u₁ := by
    have hcomp : ψr.comp ιr = ψx.comp ι₁ := AlgHom.ext fun q ↦ by
      change IsLocalization.Away.lift r hr_K (algebraMap NodalRing Ar q) =
        IsLocalization.Away.lift xR hx_K (algebraMap NodalRing A₁ q)
      rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    ext1
    change Spec.map (CommRingCat.ofHom ψr.toRingHom) ≫ Spec.map (CommRingCat.ofHom ιr.toRingHom) =
      Spec.map (CommRingCat.ofHom ψx.toRingHom) ≫ Spec.map (CommRingCat.ofHom ι₁.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (AlgHom.congr_fun hcomp)))
  let UK : Over (baseScheme 2) := specOver K
  have hK_eq : (toSheafify P).app (op UK) (P.map (specHom ψr).op (Quot.mk _ hΓ)) =
      (toSheafify P).app (op UK) (P.map (specHom ψx).op p₁) := by
    have hn1 : (toSheafify P).app (op UK) (P.map (specHom ψr).op (Quot.mk _ hΓ)) =
        (sheafify P).map (specHom ψr).op ((toSheafify P).app (op Ur) (Quot.mk _ hΓ)) :=
      ConcreteCategory.congr_hom ((toSheafify P).naturality (specHom ψr).op) _
    have hn2 : (toSheafify P).app (op UK) (P.map (specHom ψx).op p₁) =
        (sheafify P).map (specHom ψx).op ((toSheafify P).app (op U₁) p₁) :=
      ConcreteCategory.congr_hom ((toSheafify P).naturality (specHom ψx).op) p₁
    have hmid : (sheafify P).map (specHom ψr).op ((sheafify P).map ur.op ξ) =
        (sheafify P).map (specHom ψx).op ((sheafify P).map u₁.op ξ) := by
      have hm := ConcreteCategory.congr_hom
        (congrArg (fun m ↦ (sheafify P).map m.op) hψ_eq) ξ
      simpa only [op_comp, (sheafify P).map_comp, types_comp_apply] using hm
    rw [hn1, ← hξr, hmid, hξ₁, ← hn2]
  have hP_eq : P.map (specHom ψr).op (Quot.mk _ hΓ) = P.map (specHom ψx).op p₁ :=
    toSheafify_spec_field_injective P UK rfl hK_eq
  have hrelK : DoubleCosetRel 2 σ2 UK
      (Matrix.SpecialLinearGroup.map (toGamma.comp ψx.toRingHom) (mkUnip s₁))
      (Matrix.SpecialLinearGroup.map (toGamma.comp ψr.toRingHom) h) := by
    have hl : P.map (specHom ψr).op (Quot.mk _ hΓ) =
        Quot.mk _ (Matrix.SpecialLinearGroup.map (toGamma.comp ψr.toRingHom) h) := by
      rw [← hh_back]
      change Quot.mk _ (Matrix.SpecialLinearGroup.map (specHom ψr).left.appTop.hom
        (Matrix.SpecialLinearGroup.map toGamma h)) = _
      congr 1; ext i j
      exact RingHom.congr_fun (toGamma_specHom ψr) (h.1 i j)
    have hr : P.map (specHom ψx).op p₁ =
        Quot.mk _ (Matrix.SpecialLinearGroup.map (toGamma.comp ψx.toRingHom) (mkUnip s₁)) := by
      change Quot.mk _ (Matrix.SpecialLinearGroup.map (specHom ψx).left.appTop.hom
        (mkUnip (toGamma s₁))) = _
      congr 1; ext i j
      change (specHom ψx).left.appTop.hom ((mkUnip (toGamma s₁)).1 i j) =
        (toGamma.comp ψx.toRingHom) ((mkUnip s₁).1 i j)
      fin_cases i <;> fin_cases j
      · exact RingHom.congr_fun (toGamma_specHom ψx) s₁
      · simp [mkUnip]
      · simp [mkUnip]
      · simp [mkUnip]
    rw [hl, hr] at hP_eq
    have heqv : Equivalence (DoubleCosetRel 2 σ2 UK) :=
      { refl := fun g ↦ ⟨0, 1, rfl, by simp⟩
        symm := fun h' ↦ doubleCosetRel_symm UK h'
        trans := fun ⟨n₁, b₁, hb₁, h₁'⟩ ⟨n₂, b₂, hb₂, h₂'⟩ ↦
          ⟨n₂ + n₁, b₁ * b₂, by
            simp only [IsUpperTriangular, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
              Fin.sum_univ_two] at hb₁ hb₂ ⊢
            simp [hb₁, hb₂], by
            rw [h₂', h₁', zpow_add, map_mul]; simp [mul_assoc]⟩ }
    let setd : Setoid (SL2 Γ(UK.left, ⊤)) := ⟨DoubleCosetRel 2 σ2 UK, heqv⟩
    exact (@Quotient.eq _ setd _ _).mp hP_eq.symm
  obtain ⟨n, b, hb, hmat⟩ := hrelK
  -- Pull `hmat` back from `Γ(Spec K, ⊤)` to `K` via `ΓSpecIso`.
  let fromΓ : Γ(UK.left, ⊤) →+* K := (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
  have hfrom_to : ∀ z : K, fromΓ (toGamma z) = z := fun z ↦ by
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).hom).hom z = z
    rw [Iso.inv_hom_id]; rfl
  have hfrom_struct : ∀ c : k2, fromΓ (structRingHom 2 UK c) = algebraMap k2 K c := fun c ↦ by
    have h0 := toGamma_of_over (𝟙 UK) c
    have hid : (𝟙 UK : UK ⟶ UK).left.appTop.hom (toGamma (algebraMap k2 K c)) =
        toGamma (algebraMap k2 K c) :=
      RingHom.congr_fun (CommRingCat.hom_ext_iff.mp Scheme.Hom.id_appTop) _
    rw [← h0, hid, hfrom_to]
  have hσ_pow : ∀ m : ℤ, (σ2 ^ m).1 = Matrix.diagonal ![(2 : k2) ^ m, (2 : k2) ^ (-m)] := by
    have hnat : ∀ d : ℕ, (σ2 ^ d).1 =
        Matrix.diagonal ![(2 : k2) ^ (d : ℤ), (2 : k2) ^ (-(d : ℤ))] := by
      intro d
      induction d with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ d ih =>
        rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, σ2, Matrix.diagonal_mul_diagonal]
        ext i j; fin_cases i <;> fin_cases j
        · change (2 : k2) ^ (d : ℤ) * 2 = (2 : k2) ^ ((d + 1 : ℕ) : ℤ)
          rw [Nat.cast_succ, zpow_add_one₀ (by norm_num : (2 : k2) ≠ 0)]
        · simp
        · simp
        · change (2 : k2) ^ (-(d : ℤ)) * (2 : k2)⁻¹ = (2 : k2) ^ (-((d + 1 : ℕ) : ℤ))
          have he : -((d + 1 : ℕ) : ℤ) = -(d : ℤ) + (-1) := by push_cast; ring
          rw [he, zpow_add₀ (by norm_num : (2 : k2) ≠ 0), zpow_neg_one]
    intro m
    cases m with
    | ofNat d => simpa using hnat d
    | negSucc d =>
      rw [zpow_negSucc]
      have hd := hnat (d + 1)
      have hinv : ((σ2 ^ (d + 1))⁻¹).1 = Matrix.adjugate (σ2 ^ (d + 1)).1 := by
        rw [Matrix.SpecialLinearGroup.coe_inv]
      rw [hinv, hd, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Int.negSucc_eq]
  have h00 : ψr (h.1 0 0) = algebraMap k2 K ((2 : k2) ^ n) * ψx s₁ * fromΓ (b.1 0 0) := by
    have raw := congrArg fromΓ (congrFun (congrFun (congrArg Subtype.val hmat) 0) 0)
    have hL : fromΓ ((Matrix.SpecialLinearGroup.map
        (toGamma.comp ψr.toRingHom) h).1 0 0) = ψr (h.1 0 0) := hfrom_to (ψr (h.1 0 0))
    have hR : fromΓ ((Matrix.SpecialLinearGroup.map (structRingHom 2 UK) (σ2 ^ n) *
        Matrix.SpecialLinearGroup.map (toGamma.comp ψx.toRingHom) (mkUnip s₁) * b).1 0 0) =
        algebraMap k2 K ((2 : k2) ^ n) * ψx s₁ * fromΓ (b.1 0 0) := by
      have hent : (Matrix.SpecialLinearGroup.map (structRingHom 2 UK) (σ2 ^ n) *
          Matrix.SpecialLinearGroup.map (toGamma.comp ψx.toRingHom) (mkUnip s₁) * b).1 0 0 =
          structRingHom 2 UK ((2 : k2) ^ n) * toGamma (ψx s₁) * b.1 0 0 := by
        have hb0 : b.1 1 0 = 0 := hb
        rw [map_mkUnip]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue, hb0, mul_zero, add_zero, Matrix.SpecialLinearGroup.map_apply_coe,
          RingHom.mapMatrix_apply, Matrix.map_apply, hσ_pow n]
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ Fin.zero_ne_one,
          map_zero, zero_mul, add_zero]
        rfl
      rw [hent, map_mul, map_mul, hfrom_struct, hfrom_to]
    exact hL.symm.trans (raw.trans hR)
  have h10 : ψr (h.1 1 0) = algebraMap k2 K ((2 : k2) ^ (-n)) * fromΓ (b.1 0 0) := by
    have raw := congrArg fromΓ (congrFun (congrFun (congrArg Subtype.val hmat) 1) 0)
    have hL : fromΓ ((Matrix.SpecialLinearGroup.map
        (toGamma.comp ψr.toRingHom) h).1 1 0) = ψr (h.1 1 0) := hfrom_to (ψr (h.1 1 0))
    have hR : fromΓ ((Matrix.SpecialLinearGroup.map (structRingHom 2 UK) (σ2 ^ n) *
        Matrix.SpecialLinearGroup.map (toGamma.comp ψx.toRingHom) (mkUnip s₁) * b).1 1 0) =
        algebraMap k2 K ((2 : k2) ^ (-n)) * fromΓ (b.1 0 0) := by
      have hent : (Matrix.SpecialLinearGroup.map (structRingHom 2 UK) (σ2 ^ n) *
          Matrix.SpecialLinearGroup.map (toGamma.comp ψx.toRingHom) (mkUnip s₁) * b).1 1 0 =
          structRingHom 2 UK ((2 : k2) ^ (-n)) * b.1 0 0 := by
        have hb0 : b.1 1 0 = 0 := hb
        rw [map_mkUnip]
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue, hb0, mul_zero, add_zero, Matrix.SpecialLinearGroup.map_apply_coe,
          RingHom.mapMatrix_apply, Matrix.map_apply, hσ_pow n]
        rw [Matrix.diagonal_apply_ne _ Fin.zero_ne_one.symm, Matrix.diagonal_apply_eq,
          map_zero, zero_mul, zero_add]
        exact congrArg (· * b.1 0 0) (mul_one (structRingHom 2 UK ((2 : k2) ^ (-n))))
      rw [hent, map_mul, hfrom_struct]
    exact hL.symm.trans (raw.trans hR)
  -- Deduce `ψr (h 0 0) = (2 ^ (2n)) * ψx s₁ * ψr (h 1 0)` in `K`.
  have hratio : ψr (h.1 0 0) =
      algebraMap k2 K ((2 : k2) ^ (2 * n)) * ψx s₁ * ψr (h.1 1 0) := by
    rw [h00, h10]
    have hpow : algebraMap k2 K ((2 : k2) ^ (2 * n)) * algebraMap k2 K ((2 : k2) ^ (-n)) =
        algebraMap k2 K ((2 : k2) ^ n) := by
      rw [← map_mul, ← zpow_add₀ (by norm_num : (2 : k2) ≠ 0)]
      congr 2; omega
    calc algebraMap k2 K ((2 : k2) ^ n) * ψx s₁ * fromΓ (b.1 0 0) =
          (algebraMap k2 K ((2 : k2) ^ (2 * n)) * algebraMap k2 K ((2 : k2) ^ (-n))) *
            ψx s₁ * fromΓ (b.1 0 0) := by rw [hpow]
      _ = algebraMap k2 K ((2 : k2) ^ (2 * n)) * ψx s₁ *
            (algebraMap k2 K ((2 : k2) ^ (-n)) * fromΓ (b.1 0 0)) := by ring
  have hψx_t : ψx t₁ = algebraMap k2[X] K X := by
    apply hx_K.mul_right_cancel
    have hl : ψx t₁ * toK xR = toK yR := by
      have h0 := congrArg ψx ht₁_x
      rw [map_mul] at h0
      have hx' : ψx (ι₁ xR) = toK xR := IsLocalization.Away.lift_eq (x := xR) hx_K xR
      have hy' : ψx (ι₁ yR) = toK yR := IsLocalization.Away.lift_eq (x := xR) hx_K yR
      rwa [hx', hy'] at h0
    rw [hl]
    simp [toK, normR, liftNodal_x, liftNodal_y, map_mul]
  let sPoly : k2[X] := C (5 / 2 : k2) + C (3 / 2 : k2) * X
  have hψx_s : ψx s₁ = algebraMap k2[X] K sPoly := by
    change ψx (algebraMap k2 A₁ (5 / 2) + algebraMap k2 A₁ (3 / 2) * t₁) =
      algebraMap k2[X] K (C (5 / 2 : k2) + C (3 / 2 : k2) * X)
    rw [map_add, map_mul, ψx.commutes, ψx.commutes, hψx_t, map_add, map_mul]
    rfl
  rw [hψx_s] at hratio
  exact nodal_ratio_contradiction r hr0 h n hr_K hratio

private lemma not_isSheaf_etale_doubleQuot :
    let P := doubleQuotPresheaf 2 σ2
    ¬ Presheaf.IsSheaf (Scheme.etaleTopology.over (baseScheme 2)) (sheafify P) := by
  intro P hEt
  let A₁ := NodalA1
  let ι₁ := nodalI1
  let P₀ := nodalSqrtPoly
  let A₂₀ := NodalA20
  let w₀ := nodalW0
  let A₂ := NodalA2
  let ι₂ := nodalI2
  let X₀ : Over (baseScheme 2) := specOver NodalRing
  let U₁ : Over (baseScheme 2) := specOver A₁
  let U₂ : Over (baseScheme 2) := specOver A₂
  let u₁ : U₁ ⟶ X₀ := specHom ι₁
  let u₂ : U₂ ⟶ X₀ := specHom ι₂
  -- `u₁` and `u₂` are etale and jointly surjective onto `X₀`.
  have het₁ : Etale u₁.left := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap NodalRing A₁)))
    rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway xR)
  have het₂ : Etale u₂.left := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap NodalRing A₂)))
    rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
    have h2R : IsUnit (2 : NodalRing) := by
      simpa only [map_ofNat] using
        (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k2) ≠ 0)).map (algebraMap k2 NodalRing)
    exact RingHom.etale_algebraMap.mpr (algebra_etale_sqrt_loc NodalRing h2R (xR + 1))
  have hsurj : ∀ q : X₀.left, (∃ q₁ : U₁.left, u₁.left.base q₁ = q) ∨
      (∃ q₂ : U₂.left, u₂.left.base q₂ = q) := by
    intro q
    by_cases hxq : xR ∈ q.asIdeal
    · right
      have : q.asIdeal.IsPrime := q.isPrime
      let Qq := NodalRing ⧸ q.asIdeal
      let κ := FractionRing Qq
      let toκ : NodalRing →+* κ := (algebraMap Qq κ).comp (Ideal.Quotient.mk q.asIdeal)
      have htoκ_zero : ∀ r : NodalRing, toκ r = 0 ↔ r ∈ q.asIdeal := fun r ↦ by
        change algebraMap Qq κ (Ideal.Quotient.mk q.asIdeal r) = 0 ↔ r ∈ q.asIdeal
        rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
      have hx0 : toκ xR = 0 := (htoκ_zero xR).mpr hxq
      have hroot : eval₂ toκ (1 : κ) P₀ = 0 := by
        change eval₂ toκ (1 : κ) (X ^ 2 - C (xR + 1)) = 0
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_add, hx0, zero_add,
          map_one, one_pow, sub_self]
      let ψ₀ : A₂₀ →+* κ := AdjoinRoot.lift toκ 1 hroot
      have h2κ : (2 : κ) ≠ 0 := by
        have h2u : IsUnit (2 : κ) := by
          simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : k2) ≠ 0)).map
            (toκ.comp (algebraMap k2 NodalRing))
        exact h2u.ne_zero
      have hψu : IsUnit (ψ₀ (w₀ * (w₀ + 1))) := by
        have : ψ₀ (w₀ * (w₀ + 1)) = 2 := by
          rw [map_mul, map_add, map_one, show ψ₀ w₀ = 1 from AdjoinRoot.lift_root hroot]
          norm_num
        rw [this]; exact isUnit_iff_ne_zero.mpr h2κ
      let ψ : A₂ →+* κ := IsLocalization.Away.lift (w₀ * (w₀ + 1)) hψu
      have hψ_comp : ψ.comp (algebraMap NodalRing A₂) = toκ :=
        RingHom.ext fun r ↦ by
        change ψ (algebraMap A₂₀ A₂ (algebraMap NodalRing A₂₀ r)) = toκ r
        rw [IsLocalization.Away.lift_eq]
        exact AdjoinRoot.lift_of hroot
      let q₂ : PrimeSpectrum A₂ := PrimeSpectrum.comap ψ ⊥
      refine ⟨q₂, PrimeSpectrum.ext ?_⟩
      ext r
      change ψ (algebraMap NodalRing A₂ r) = 0 ↔ r ∈ q.asIdeal
      rw [← RingHom.comp_apply, hψ_comp]
      exact htoκ_zero r
    · left
      have hmem : q ∈ (PrimeSpectrum.basicOpen xR : Set (PrimeSpectrum NodalRing)) := hxq
      rw [← PrimeSpectrum.localization_away_comap_range A₁ xR] at hmem
      exact hmem
  -- Build the etale covering sieve generated by `u₁` and `u₂`.
  let Uf : Fin 2 → Over (baseScheme 2) := fun i ↦ Fin.cases U₁ (fun _ ↦ U₂) i
  let uf : ∀ i : Fin 2, Uf i ⟶ X₀ := fun i ↦ Fin.cases u₁ (fun _ ↦ u₂) i
  let R_et : Sieve X₀ := Sieve.ofArrows Uf uf
  have hR_et : R_et ∈ (Scheme.etaleTopology.over (baseScheme 2)) X₀ := by
    rw [GrothendieckTopology.mem_over_iff]
    have hmem : Presieve.ofArrows (fun i : Fin 2 ↦ (Uf i).left)
        (fun i : Fin 2 ↦ (uf i).left) ∈ (Scheme.precoverage @Etale) X₀.left := by
      refine (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).mpr ?_
      refine ⟨fun q ↦ ?_, fun i ↦ by fin_cases i; exacts [het₁, het₂]⟩
      rcases hsurj q with ⟨q₁, hq₁⟩ | ⟨q₂, hq₂⟩
      · exact ⟨0, q₁, hq₁⟩
      · exact ⟨1, q₂, hq₂⟩
    have hpre : Sieve.generate (Presieve.ofArrows (fun i : Fin 2 ↦ (Uf i).left)
        (fun i : Fin 2 ↦ (uf i).left)) ∈ Scheme.etaleTopology X₀.left :=
      Precoverage.generate_mem_toGrothendieck hmem
    refine Scheme.etaleTopology.superset_covering ?_ hpre
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact ⟨Uf i, uf i, 𝟙 _, Sieve.ofArrows_mk Uf uf i, (Category.id_comp _).symm⟩
  -- Construct the two local sections `ξ₁ ∈ F(U₁)` and `ξ₂ ∈ F(U₂)`.
  let t₁ : A₁ := nodalT1
  have ht₁_x : t₁ * ι₁ xR = ι₁ yR := nodalT1_mul_x
  have ht₁_sq : t₁ ^ 2 = ι₁ xR + 1 := nodalT1_sq
  let s₁ : A₁ := nodalS1
  let w₂ : A₂ := nodalW2
  let ww_inv : A₂ := nodalWWInv
  have hww_mul : w₂ * (w₂ + 1) * ww_inv = 1 := nodalWW_mul
  have hw₂_sq : w₂ ^ 2 = ι₂ xR + 1 := nodalW2_sq
  let s₂ : A₂ := nodalS2
  let p₁ : P.obj (op U₁) := Quot.mk (DoubleCosetRel 2 σ2 U₁) (mkUnip (toGamma s₁))
  let p₂ : P.obj (op U₂) := Quot.mk (DoubleCosetRel 2 σ2 U₂) (mkUnip (toGamma s₂))
  let ξf : ∀ i : Fin 2, (sheafify P).obj (op (Uf i)) :=
    fun i ↦ Fin.cases (motive := fun j ↦ (sheafify P).obj (op (Uf j)))
      ((toSheafify P).app (op U₁) p₁)
      (fun _ ↦ (toSheafify P).app (op U₂) p₂) i
  -- Compatibility on `(0, 1)`: `U₁ ×_{X₀} U₂`.
  have hcompat01 : ∀ (Z : Over (baseScheme 2)) (h₁ : Z ⟶ U₁) (h₂ : Z ⟶ U₂),
      h₁ ≫ u₁ = h₂ ≫ u₂ →
      (sheafify P).map h₁.op (ξf 0) = (sheafify P).map h₂.op (ξf 1) := by
    intro Z h₁ h₂ hcomm
    change (sheafify P).map h₁.op ((toSheafify P).app (op U₁) p₁) =
      (sheafify P).map h₂.op ((toSheafify P).app (op U₂) p₂)
    rw [nodal_pull_unip s₁ h₁, nodal_pull_unip s₂ h₂]
    refine (toSheafify_eq_iff P _ _).mpr ?_
    let φ₁ : A₁ →+* Γ(Z.left, ⊤) := h₁.left.appTop.hom.comp toGamma
    let φ₂ : A₂ →+* Γ(Z.left, ⊤) := h₂.left.appTop.hom.comp toGamma
    let φk : k2 →+* Γ(Z.left, ⊤) := structRingHom 2 Z
    have hR : ∀ r : NodalRing, φ₁ (ι₁ r) = φ₂ (ι₂ r) :=
      toGamma_agree_of_comm (A₁ := NodalA1) (A₂ := NodalA2) nodalI1 nodalI2 h₁ h₂ hcomm
    have hk₁ : ∀ c : k2, φ₁ (algebraMap k2 A₁ c) = φk c := toGamma_of_over h₁
    have hk₂ : ∀ c : k2, φ₂ (algebraMap k2 A₂ c) = φk c := toGamma_of_over h₂
    let inv2 := φk (2 : k2)⁻¹
    let inv4 := φk (4 : k2)⁻¹
    have h2 : 2 * inv2 = 1 := by
      change (2 : Γ(Z.left, ⊤)) * φk (2 : k2)⁻¹ = 1
      rw [← map_ofNat φk 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    have h4 : 4 * inv4 = 1 := by
      change (4 : Γ(Z.left, ⊤)) * φk (4 : k2)⁻¹ = 1
      rw [← map_ofNat φk 4, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
    let x := φ₂ (ι₂ xR)
    let y := φ₂ (ι₂ yR)
    let t := φ₁ t₁
    let w := φ₂ w₂
    let wwi := φ₂ ww_inv
    let winv := (w + 1) * wwi
    have hwwi : w * (w + 1) * wwi = 1 := by
      simpa [w, wwi, map_mul, map_add, map_one] using congrArg φ₂ hww_mul
    have hwinv : w * winv = 1 := by simp only [winv]; rw [← mul_assoc, hwwi]
    have hws : w ^ 2 = x + 1 := by
      simpa [w, x, map_pow, map_add, map_one] using congrArg φ₂ hw₂_sq
    have hts : t ^ 2 = x + 1 := by
      have := congrArg φ₁ ht₁_sq
      simpa [t, x, hR xR, map_pow, map_add, map_one] using this
    have htx : t * x = y := by
      have := congrArg φ₁ ht₁_x
      simpa [t, x, y, hR xR, hR yR, map_mul] using this
    let ep := inv2 * (1 + t * winv)
    let em := inv2 * (1 - t * winv)
    have hsum : ep + em = 1 := by
      have : ep + em = 2 * inv2 := by simp only [ep, em]; ring
      rw [this, h2]
    have hep_kill : ep * (t - w) = 0 := by
      have htw : t ^ 2 - w ^ 2 = 0 := by rw [hts, hws, sub_self]
      calc ep * (t - w) = inv2 * (t - w) * (1 - w * winv) + inv2 * winv * (t ^ 2 - w ^ 2) := by
            simp only [ep]; ring
        _ = 0 := by rw [hwinv, sub_self, mul_zero, htw, mul_zero, add_zero]
    have hem_kill : em * (t + w) = 0 := by
      have htw : t ^ 2 - w ^ 2 = 0 := by rw [hts, hws, sub_self]
      calc em * (t + w) = inv2 * (t + w) * (1 - w * winv) - inv2 * winv * (t ^ 2 - w ^ 2) := by
            simp only [em]; ring
        _ = 0 := by rw [hwinv, sub_self, mul_zero, htw, mul_zero, sub_zero]
    have hφs₁ : φ₁ s₁ = 5 * inv2 + 3 * inv2 * t := by
      simp only [s₁, nodalS1, div_eq_mul_inv, map_add, map_mul, map_ofNat]
      rw [hk₁ (2 : k2)⁻¹]
    have hφs₂ : φ₂ s₂ = 25 * inv4 - 9 * inv4 * w + 15 * inv4 * y * wwi := by
      simp only [s₂, nodalS2, div_eq_mul_inv, map_add, map_sub, map_mul, map_ofNat]
      rw [hk₂ (4 : k2)⁻¹]
    intro z
    rcases mem_basicOpen_of_add_eq_one hsum z with hzp | hzm
    · let V := Z.left.basicOpen ep
      refine ⟨V, hzp, Quot.sound ?_⟩
      let res := (openHom Z V).left.appTop.hom
      have htw : res t = res w := sub_eq_zero.mp (by
        rw [← map_sub]; exact res_basicOpen_eq_zero Z hep_kill)
      have hy_eq : res y = res x * res w := by
        rw [← htx, map_mul, htw, mul_comm]
      rw [map_mkUnip, map_mkUnip]
      refine doubleCosetRel_eq (openOver Z V) _ _ ?_
      change res (φ₁ s₁) = res (φ₂ s₂)
      rw [hφs₁, hφs₂]
      simp only [map_add, map_sub, map_mul, map_ofNat, htw]
      exact (s2_branch_plus (res inv2) (res inv4) (res x) (res y) (res w) (res wwi)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h2)
          (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h4)
        (by simpa only [map_pow, map_add, map_one] using congrArg res hws)
          (by simpa only [map_mul, map_add, map_one] using congrArg res hwwi) hy_eq).symm
    · let V := Z.left.basicOpen em
      refine ⟨V, hzm, Quot.sound ?_⟩
      let res := (openHom Z V).left.appTop.hom
      have htw : res t = -res w := eq_neg_of_add_eq_zero_left (by
        rw [← map_add]; exact res_basicOpen_eq_zero Z hem_kill)
      have hy_eq : res y = -(res x * res w) := by
        rw [← htx, map_mul, htw]; ring
      rw [map_mkUnip, map_mkUnip]
      refine doubleCosetRel_mul4 (openOver Z V) _ _ ?_
      change res (φ₂ s₂) = 4 * res (φ₁ s₁)
      rw [hφs₁, hφs₂]
      simp only [map_add, map_sub, map_mul, map_ofNat, htw]
      exact s2_branch_minus (res inv2) (res inv4) (res x) (res y) (res w) (res wwi)
        (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h2)
          (by simpa only [map_mul, map_ofNat, map_one] using congrArg res h4)
        (by simpa only [map_pow, map_add, map_one] using congrArg res hws)
          (by simpa only [map_mul, map_add, map_one] using congrArg res hwwi) hy_eq
  -- Compatibility on `(0, 0)`: `u₁` is a monomorphism.
  have hcompat00 : ∀ (Z : Over (baseScheme 2)) (h₁ h₂ : Z ⟶ U₁),
      h₁ ≫ u₁ = h₂ ≫ u₁ →
      (sheafify P).map h₁.op (ξf 0) = (sheafify P).map h₂.op (ξf 0) := by
    intro Z h₁ h₂ hcomm
    change (sheafify P).map h₁.op ((toSheafify P).app (op U₁) p₁) =
      (sheafify P).map h₂.op ((toSheafify P).app (op U₁) p₁)
    rw [nodal_pull_unip s₁ h₁, nodal_pull_unip s₁ h₂]
    have hR : (h₁.left.appTop.hom.comp toGamma).comp (algebraMap NodalRing A₁) =
        (h₂.left.appTop.hom.comp toGamma).comp (algebraMap NodalRing A₁) :=
      RingHom.ext
        (toGamma_agree_of_comm (A₁ := NodalA1) (A₂ := NodalA1) nodalI1 nodalI1 h₁ h₂ hcomm)
    have hφ := IsLocalization.ringHom_ext (Submonoid.powers xR) hR
    rw [show h₁.left.appTop.hom (toGamma s₁) = h₂.left.appTop.hom (toGamma s₁) from
      RingHom.congr_fun hφ s₁]
  have hcompat11 : ∀ (Z : Over (baseScheme 2)) (h₁ h₂ : Z ⟶ U₂),
      h₁ ≫ u₂ = h₂ ≫ u₂ →
      (sheafify P).map h₁.op (ξf 1) = (sheafify P).map h₂.op (ξf 1) :=
    fun Z h₁ h₂ hc ↦ nodal_compat11 Z h₁ h₂ hc
  -- Assemble the compatible family on `Presieve.ofArrows Uf uf` and apply etale descent.
  rw [isSheaf_iff_isSheaf_of_type] at hEt
  have hpreSheaf : Presieve.IsSheafFor (sheafify P) (Presieve.ofArrows Uf uf) :=
    (Presieve.isSheafFor_iff_generate _).mpr (hEt R_et hR_et)
  have hfamA : Presieve.Arrows.Compatible (sheafify P) uf ξf := by
    intro i j Z h₁ h₂ hcomm
    fin_cases i <;> fin_cases j
    · exact hcompat00 Z h₁ h₂ hcomm
    · exact hcompat01 Z h₁ h₂ hcomm
    · exact (hcompat01 Z h₂ h₁ hcomm.symm).symm
    · exact hcompat11 Z h₁ h₂ hcomm
  rw [Presieve.isSheafFor_arrows_iff] at hpreSheaf
  obtain ⟨ξ, hξ, _⟩ := hpreSheaf ξf hfamA
  have hξ₁ : (sheafify P).map u₁.op ξ = (toSheafify P).app (op U₁) p₁ := hξ 0
  exact nodal_no_global_section ξ hξ₁
end NodalCounterexample

end OMA.P_mo_443396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443396.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := OMA.S_mo_443396.doubleQuotPresheaf 2 OMA.P_mo_443396.σ2
  have hrep := hmain 2 Nat.prime_two OMA.P_mo_443396.σ2
    OMA.P_mo_443396.σ2_hyperbolic OMA.P_mo_443396.σ2_not_isOfFinOrder
    (OMA.P_mo_443396.sheafify P) (OMA.P_mo_443396.toSheafify P)
    (OMA.P_mo_443396.isZariskiSheafification_sheafify P)
  exact OMA.P_mo_443396.not_isSheaf_etale_doubleQuot
    (OMA.P_mo_443396.isSheaf_etale_of_rep_or_algSpace hrep)
