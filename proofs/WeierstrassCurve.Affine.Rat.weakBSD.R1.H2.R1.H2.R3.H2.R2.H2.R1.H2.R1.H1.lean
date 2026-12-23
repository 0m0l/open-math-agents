import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Functoriality of Tate–Shafarevich Groups under Elliptic Curve Automorphisms

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1.H1`:
for every number field `K` and elliptic curve `W : WeierstrassCurve K`, the stabilizer of `W`
under `VariableChange K` acts by group automorphisms on `W.toAffine.tateShafarevich`, with
the inversion variable change `⟨-1, 0, -W.a₁, -W.a₃⟩` acting as negation `x ↦ -x`.
-/

namespace ShaAutomorphisms

open CategoryTheory ContinuousCohomology TopRep ContRepresentation WeierstrassCurve
open NumberField IsDedekindDomain

/- ### Part 1: Left action of `MulAction.stabilizer (VariableChange F) W` on `W.toAffine.Point` -/

section PointAction

variable {F : Type*} [Field F]

/-- Transformed `x`-coordinate under `C : VariableChange F`. -/
private def vcX (C : VariableChange F) (x : F) : F :=
  (C.u : F)⁻¹ ^ 2 * (x - C.r)

/-- Transformed `y`-coordinate under `C : VariableChange F`. -/
private def vcY (C : VariableChange F) (x y : F) : F :=
  (C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma vcX_one (x : F) : vcX (1 : VariableChange F) x = x := by
  simp [vcX, VariableChange.one_def]

private lemma vcY_one (x y : F) : vcY (1 : VariableChange F) x y = y := by
  simp [vcY, VariableChange.one_def]

private lemma vcX_mul (C D : VariableChange F) (x : F) :
    vcX (C * D) x = vcX C (vcX D x) := by
  simp only [vcX, VariableChange.mul_def, Units.val_mul]
  have hC : (C.u : F) ≠ 0 := C.u.ne_zero
  have hD : (D.u : F) ≠ 0 := D.u.ne_zero
  field_simp [hC, hD]
  ring

private lemma vcY_mul (C D : VariableChange F) (x y : F) :
    vcY (C * D) x y = vcY C (vcX D x) (vcY D x y) := by
  simp only [vcX, vcY, VariableChange.mul_def, Units.val_mul]
  have hC : (C.u : F) ≠ 0 := C.u.ne_zero
  have hD : (D.u : F) ≠ 0 := D.u.ne_zero
  field_simp [hC, hD]
  ring

private lemma vcX_inj (C : VariableChange F) {x₁ x₂ : F} :
    vcX C x₁ = vcX C x₂ ↔ x₁ = x₂ := by
  simp only [vcX]
  have hu : (C.u : F)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero C.u.ne_zero)
  constructor
  · intro h
    have h1 := mul_left_cancel₀ hu h
    exact sub_left_inj.mp h1
  · rintro rfl; rfl

private lemma vcY_inj (C : VariableChange F) {x y₁ y₂ : F} :
    vcY C x y₁ = vcY C x y₂ ↔ y₁ = y₂ := by
  simp only [vcY]
  have hu : (C.u : F)⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero C.u.ne_zero)
  constructor
  · intro h
    have h1 := mul_left_cancel₀ hu h
    linear_combination h1
  · rintro rfl; rfl

/-- If `C • W = W`, then `vcX C`, `vcY C` preserve `W.toAffine.Equation`. -/
private lemma vc_equation {W : WeierstrassCurve F} {C : VariableChange F} (hCW : C • W = W)
    {x y : F} (heq : W.toAffine.Equation x y) :
    W.toAffine.Equation (vcX C x) (vcY C x y) := by
  have ha₁ : W.a₁ = (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) := by
    have h := congrArg WeierstrassCurve.a₁ hCW
    simpa [WeierstrassCurve.variableChange_a₁] using h.symm
  have ha₂ : W.a₂ = (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by
    have h := congrArg WeierstrassCurve.a₂ hCW
    simpa [WeierstrassCurve.variableChange_a₂] using h.symm
  have ha₃ : W.a₃ = (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) := by
    have h := congrArg WeierstrassCurve.a₃ hCW
    simpa [WeierstrassCurve.variableChange_a₃] using h.symm
  have ha₄ : W.a₄ = (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
      (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) := by
    have h := congrArg WeierstrassCurve.a₄ hCW
    simpa [WeierstrassCurve.variableChange_a₄] using h.symm
  have ha₆ : W.a₆ = (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
      C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) := by
    have h := congrArg WeierstrassCurve.a₆ hCW
    simpa [WeierstrassCurve.variableChange_a₆] using h.symm
  rw [Affine.equation_iff] at heq ⊢
  dsimp only [vcX, vcY]
  have h1 : W.toAffine.a₁ = W.a₁ := rfl
  have h2 : W.toAffine.a₂ = W.a₂ := rfl
  have h3 : W.toAffine.a₃ = W.a₃ := rfl
  have h4 : W.toAffine.a₄ = W.a₄ := rfl
  have h6 : W.toAffine.a₆ = W.a₆ := rfl
  rw [h1, h2, h3, h4, h6] at heq ⊢
  rw [ha₁, ha₂, ha₃, ha₄, ha₆]
  linear_combination (C.u : F)⁻¹ ^ 6 * heq

private lemma vc_negY {W : WeierstrassCurve F} {C : VariableChange F} (hCW : C • W = W)
    (x y : F) : W.toAffine.negY (vcX C x) (vcY C x y) = vcY C x (W.toAffine.negY x y) := by
  have ha₁ : W.a₁ = (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) := by
    have h := congrArg WeierstrassCurve.a₁ hCW
    simpa [WeierstrassCurve.variableChange_a₁] using h.symm
  have ha₃ : W.a₃ = (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) := by
    have h := congrArg WeierstrassCurve.a₃ hCW
    simpa [WeierstrassCurve.variableChange_a₃] using h.symm
  dsimp only [Affine.negY, vcX, vcY]
  change -((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
      W.a₁ * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) - W.a₃ =
    (C.u : F)⁻¹ ^ 3 * ((-y - W.a₁ * x - W.a₃) - C.s * (x - C.r) - C.t)
  conv_lhs => rw [ha₁, ha₃]
  ring

private lemma vc_slope [DecidableEq F] {W : WeierstrassCurve F} {C : VariableChange F}
    (hCW : C • W = W) {x₁ x₂ y₁ y₂ : F}
    (hxy : x₁ = x₂ → y₁ = y₂ ∧ y₁ ≠ W.toAffine.negY x₁ y₁) :
    W.toAffine.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (C.u : F)⁻¹ * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have ha₁ : W.a₁ = (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) := by
    have h := congrArg WeierstrassCurve.a₁ hCW
    simpa [WeierstrassCurve.variableChange_a₁] using h.symm
  have ha₂ : W.a₂ = (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by
    have h := congrArg WeierstrassCurve.a₂ hCW
    simpa [WeierstrassCurve.variableChange_a₂] using h.symm
  have ha₄ : W.a₄ = (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
      (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) := by
    have h := congrArg WeierstrassCurve.a₄ hCW
    simpa [WeierstrassCurve.variableChange_a₄] using h.symm
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    obtain ⟨rfl, hy⟩ := hxy rfl
    have hy' : vcY C x₁ y₁ ≠ W.toAffine.negY (vcX C x₁) (vcY C x₁ y₁) := by
      rw [vc_negY hCW]; exact mt (vcY_inj C).mp hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden' : vcY C x₁ y₁ - W.toAffine.negY (vcX C x₁) (vcY C x₁ y₁) =
        (C.u : F)⁻¹ ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      rw [vc_negY hCW]; dsimp only [vcY]; ring
    have hnum : 3 * vcX C x₁ ^ 2 + 2 * W.toAffine.a₂ * vcX C x₁ + W.toAffine.a₄ -
        W.toAffine.a₁ * vcY C x₁ y₁ =
      (C.u : F)⁻¹ ^ 4 * (3 * x₁ ^ 2 + 2 * W.toAffine.a₂ * x₁ + W.toAffine.a₄ -
        W.toAffine.a₁ * y₁ - C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      have h1 : W.toAffine.a₁ = W.a₁ := rfl
      have h2 : W.toAffine.a₂ = W.a₂ := rfl
      have h3 : W.toAffine.a₃ = W.a₃ := rfl
      have h4 : W.toAffine.a₄ = W.a₄ := rfl
      dsimp only [Affine.negY, vcX, vcY]
      rw [h1, h2, h3, h4]
      conv_lhs => rw [ha₁, ha₂, ha₄]
      ring
    rw [hden', hnum]
    field_simp [hu, hden]
  · have hx' : vcX C x₁ ≠ vcX C x₂ := mt (vcX_inj C).mp hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    dsimp only [vcX, vcY]
    field_simp [hu, hdx]
    ring

private lemma vc_addX {W : WeierstrassCurve F} {C : VariableChange F} (hCW : C • W = W)
    (x₁ x₂ ℓ : F) :
    W.toAffine.addX (vcX C x₁) (vcX C x₂) ((C.u : F)⁻¹ * (ℓ - C.s)) =
      vcX C (W.toAffine.addX x₁ x₂ ℓ) := by
  have ha₁ : W.a₁ = (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) := by
    have h := congrArg WeierstrassCurve.a₁ hCW
    simpa [WeierstrassCurve.variableChange_a₁] using h.symm
  have ha₂ : W.a₂ = (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) := by
    have h := congrArg WeierstrassCurve.a₂ hCW
    simpa [WeierstrassCurve.variableChange_a₂] using h.symm
  dsimp only [Affine.addX, vcX]
  change ((C.u : F)⁻¹ * (ℓ - C.s)) ^ 2 + W.a₁ * ((C.u : F)⁻¹ * (ℓ - C.s)) - W.a₂ -
      (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) - (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) =
    (C.u : F)⁻¹ ^ 2 * (ℓ ^ 2 + W.a₁ * ℓ - W.a₂ - x₁ - x₂ - C.r)
  conv_lhs => rw [ha₁, ha₂]
  ring

private lemma vc_addY {W : WeierstrassCurve F} {C : VariableChange F} (hCW : C • W = W)
    (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : F)⁻¹ * (ℓ - C.s)) =
      vcY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  dsimp only [Affine.addY]
  have h1 : W.toAffine.negAddY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : F)⁻¹ * (ℓ - C.s)) =
      vcY C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.negAddY x₁ x₂ y₁ ℓ) := by
    dsimp only [Affine.negAddY]
    rw [vc_addX hCW]
    dsimp only [vcX, vcY]
    ring
  rw [vc_addX hCW, h1, vc_negY hCW]

/-- The point map `W.toAffine.Point → W.toAffine.Point` induced by `C ∈ stabilizer W`. -/
private def vcPointFun {W : WeierstrassCurve F} [W.IsElliptic]
    {C : VariableChange F} (hCW : C • W = W) :
    W.toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h =>
      .some (vcX C x) (vcY C x y)
        (W.toAffine.equation_iff_nonsingular.mp
          (vc_equation hCW (W.toAffine.equation_iff_nonsingular.mpr h)))

private lemma vcPointFun_add [DecidableEq F] {W : WeierstrassCurve F} [W.IsElliptic]
    {C : VariableChange F} (hCW : C • W = W) (P Q : W.toAffine.Point) :
    vcPointFun hCW (P + Q) = vcPointFun hCW P + vcPointFun hCW Q := by
  cases P with
  | zero =>
    cases Q <;> rfl
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
      · rcases hxy with ⟨hx, hy⟩
        rw [Affine.Point.add_of_Y_eq hx hy]
        dsimp only [vcPointFun]
        have hx' : vcX C x₁ = vcX C x₂ := by rw [hx]
        have hy' : vcY C x₁ y₁ = W.toAffine.negY (vcX C x₂) (vcY C x₂ y₂) := by
          rw [vc_negY hCW, hx, hy]
        rw [Affine.Point.add_of_Y_eq hx' hy']
        rfl
      · have hxy' : ¬ (vcX C x₁ = vcX C x₂ ∧
            vcY C x₁ y₁ = W.toAffine.negY (vcX C x₂) (vcY C x₂ y₂)) := by
          rintro ⟨hx', hy'⟩
          have hx : x₁ = x₂ := (vcX_inj C).mp hx'
          subst hx
          rw [vc_negY hCW] at hy'
          exact hxy ⟨rfl, (vcY_inj C).mp hy'⟩
        rw [Affine.Point.add_some hxy]
        dsimp only [vcPointFun]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq]
        have hslope_hyp : x₁ = x₂ → y₁ = y₂ ∧ y₁ ≠ W.toAffine.negY x₁ y₁ := by
          intro hx
          subst hx
          have hy : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
          have he₁ : W.toAffine.Equation x₁ y₁ := h₁.left
          have he₂ : W.toAffine.Equation x₁ y₂ := h₂.left
          have hfac : (y₁ - y₂) * (y₁ - W.toAffine.negY x₁ y₂) = 0 := by
            rw [Affine.equation_iff] at he₁ he₂
            dsimp only [Affine.negY]
            linear_combination he₁ - he₂
          have hy12 : y₁ = y₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hy))
          exact ⟨hy12, hy12 ▸ hy⟩
        rw [vc_slope hCW hslope_hyp]
        exact ⟨(vc_addX hCW _ _ _).symm, (vc_addY hCW _ _ _ _).symm⟩

/-- `vcPointFun hCW` bundled as an `AddMonoidHom`. -/
private def vcPointHom [DecidableEq F] {W : WeierstrassCurve F} [W.IsElliptic]
    {C : VariableChange F} (hCW : C • W = W) :
    W.toAffine.Point →+ W.toAffine.Point where
  toFun := vcPointFun hCW
  map_zero' := rfl
  map_add' := vcPointFun_add hCW

private lemma vcPointHom_one [DecidableEq F] {W : WeierstrassCurve F} [W.IsElliptic]
    (h1 : (1 : VariableChange F) • W = W) (P : W.toAffine.Point) :
    vcPointHom h1 P = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some (vcX 1 x) (vcY 1 x y) _ = Affine.Point.some x y h
    exact (Affine.Point.some.injEq ..).mpr ⟨vcX_one x, vcY_one x y⟩

private lemma vcPointHom_mul [DecidableEq F] {W : WeierstrassCurve F} [W.IsElliptic]
    {C D : VariableChange F} (hC : C • W = W) (hD : D • W = W) (hCD : (C * D) • W = W)
    (P : W.toAffine.Point) :
    vcPointHom hCD P = vcPointHom hC (vcPointHom hD P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Affine.Point.some (vcX (C * D) x) (vcY (C * D) x y) _ =
      Affine.Point.some (vcX C (vcX D x)) (vcY C (vcX D x) (vcY D x y)) _
    exact (Affine.Point.some.injEq ..).mpr ⟨vcX_mul C D x, vcY_mul C D x y⟩

private lemma vcPointHom_neg [DecidableEq F] {W : WeierstrassCurve F} [W.IsElliptic]
    {C : VariableChange F} (hCW : C • W = W) (hC : C = ⟨-1, 0, -W.a₁, -W.a₃⟩)
    (P : W.toAffine.Point) :
    vcPointHom hCW P = -P := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Affine.Point.neg_some]
    change Affine.Point.some (vcX C x) (vcY C x y) _ =
      Affine.Point.some x (W.toAffine.negY x y) _
    rw [Affine.Point.some.injEq]
    subst hC
    have hu : ((-1 : Fˣ) : F)⁻¹ = -1 := by simp
    dsimp only [vcX, vcY, Affine.negY]
    rw [hu]
    constructor <;> ring

end PointAction

/- ### Part 2: Transparency-safe `ContinuousCohomology.map (id _)` helpers -/

/-- View a morphism `f : A ⟶ B` in `TopRep ℤ G` as a morphism `res (id G) A ⟶ B`
without relying on semireducible unfolding of `TopRep.res`. -/
private def resIdHom {k G : Type} [Ring k] [TopologicalSpace k]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B : TopRep k G} (f : A ⟶ B) :
    TopRep.res (ContinuousMonoidHom.id G : G →* G) A ⟶ B :=
  TopRep.ofHom
    (show (TopRep.res (ContinuousMonoidHom.id G : G →* G) A).ρ →ⁱL B.ρ from
      ⟨f.hom.toContinuousLinearMap, f.hom.isIntertwining'⟩)

private lemma resolutionMap_id_ptwise {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : TopRep ℤ G) (i : ℕ) (F : TopRep.resolutionX A i) :
    (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (resIdHom (𝟙 A)) i).hom F =
      F := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext x
    exact ih (F x)

private lemma cochainsMap_id_resId {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : TopRep ℤ G) :
    ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (resIdHom (𝟙 A)) =
      𝟙 (TopRep.homogeneousCochains A) := by
  ext i v
  exact Subtype.ext (resolutionMap_id_ptwise A (i + 1) v.1)

private lemma continuousCohomology_map_id_resId {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : TopRep ℤ G) (n : ℕ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (resIdHom (𝟙 A)) n =
      𝟙 (continuousCohomology n A) := by
  unfold ContinuousCohomology.map
  rw [cochainsMap_id_resId A, HomologicalComplex.homologyMap_id]

private lemma resolutionMap_neg_id {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : TopRep ℤ G) (i : ℕ) (F : TopRep.resolutionX A i) :
    (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) (resIdHom (-𝟙 A)) i).hom F =
      -F := by
  induction i with
  | zero => rfl
  | succ i ih =>
    ext x
    exact ih (F x)

private lemma cochainsMap_neg_id {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : TopRep ℤ G) :
    ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (resIdHom (-𝟙 A)) =
      -(𝟙 (TopRep.homogeneousCochains A)) := by
  ext i v
  exact Subtype.ext (resolutionMap_neg_id A (i + 1) v.1)

private lemma continuousCohomology_map_neg_id {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : TopRep ℤ G) (n : ℕ) (x : continuousCohomology n A) :
    (ContinuousCohomology.map (ContinuousMonoidHom.id G) (resIdHom (-𝟙 A)) n).hom x = -x := by
  have h : ContinuousCohomology.map (ContinuousMonoidHom.id G) (resIdHom (-𝟙 A)) n =
      -(𝟙 (continuousCohomology n A)) := by
    unfold ContinuousCohomology.map
    rw [cochainsMap_neg_id A, HomologicalComplex.homologyMap_neg, HomologicalComplex.homologyMap_id]
  have happ := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) h) x
  exact happ

/- ### Part 3: Main Theorem (`H1`) -/

/-- Main theorem proving `H1`: `MulAction.stabilizer (VariableChange K) W` acts by
automorphisms on `W.toAffine.tateShafarevich` with inversion acting as `-1`. -/
theorem sha_automorphisms :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro K _ _ W _
  classical
  let G := Field.absoluteGaloisGroup K
  let Kbar := AlgebraicClosure K
  let Wbar : WeierstrassCurve Kbar := W.baseChange Kbar
  have hWbar_ell : Wbar.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    dsimp only [Wbar, WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff (algebraMap K Kbar) (algebraMap K Kbar).injective).mpr
      (W.coe_Δ' ▸ W.Δ'.ne_zero)
  let baseC (C : MulAction.stabilizer (VariableChange K) W) : VariableChange Kbar :=
    C.val.map (algebraMap K Kbar)
  have hbaseC_stab : ∀ C : MulAction.stabilizer (VariableChange K) W,
      baseC C • Wbar = Wbar := fun C ↦ by
    dsimp only [baseC, Wbar, WeierstrassCurve.baseChange]
    rw [WeierstrassCurve.map_variableChange, C.property]
  -- Galois equivariance of `vcPointHom (hbaseC_stab C)`.
  have hgal_eq : ∀ (C : MulAction.stabilizer (VariableChange K) W)
      (σ : G) (P : Wbar.toAffine.Point),
      vcPointHom (hbaseC_stab C) (W.toAffine.galoisRepresentation.ρ σ P) =
        W.toAffine.galoisRepresentation.ρ σ (vcPointHom (hbaseC_stab C) P) := by
    intro C σ P
    cases P with
    | zero => rfl
    | some x y h =>
      change Affine.Point.some (vcX (baseC C) (σ.toAlgHom x))
          (vcY (baseC C) (σ.toAlgHom x) (σ.toAlgHom y)) _ =
        Affine.Point.some (σ.toAlgHom (vcX (baseC C) x))
          (σ.toAlgHom (vcY (baseC C) x y)) _
      rw [Affine.Point.some.injEq]
      have hu : σ.toAlgHom ((baseC C).u : Kbar)⁻¹ = ((baseC C).u : Kbar)⁻¹ := by
        rw [map_inv₀]
        congr 1
        exact σ.toAlgHom.commutes (C.val.u : K)
      have hr : σ.toAlgHom (baseC C).r = (baseC C).r := σ.toAlgHom.commutes C.val.r
      have hs : σ.toAlgHom (baseC C).s = (baseC C).s := σ.toAlgHom.commutes C.val.s
      have ht : σ.toAlgHom (baseC C).t = (baseC C).t := σ.toAlgHom.commutes C.val.t
      constructor
      · dsimp only [vcX]
        rw [map_mul, map_pow, map_sub, hu, hr]
      · dsimp only [vcY]
        rw [map_mul, map_pow, map_sub, map_sub, map_mul, map_sub, hu, hr, hs, ht]
  -- Build the `TopRep ℤ G` endomorphism `F_C`.
  have : DiscreteTopology W.toAffine.galoisRepresentation := ⟨rfl⟩
  let FC (C : MulAction.stabilizer (VariableChange K) W) :
      W.toAffine.galoisRepresentation ⟶ W.toAffine.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ G)
      (X := W.toAffine.galoisRepresentation) (Y := W.toAffine.galoisRepresentation)
      { toContinuousLinearMap :=
          { toLinearMap := (vcPointHom (hbaseC_stab C)).toIntLinearMap
            cont := continuous_of_discreteTopology }
        isIntertwining' := fun σ ↦ by
          ext P
          exact hgal_eq C σ P }
  have hFC_one : FC 1 = 𝟙 W.toAffine.galoisRepresentation := by
    ext P
    have h1 : baseC 1 = 1 := by
      dsimp only [baseC]
      exact map_one (VariableChange.mapHom (algebraMap K Kbar))
    change vcPointHom (hbaseC_stab 1) P = P
    have : ∀ (D : VariableChange Kbar) (hD : D • Wbar = Wbar), D = 1 → vcPointHom hD P = P := by
      rintro _ hD rfl; exact vcPointHom_one hD P
    exact this (baseC 1) (hbaseC_stab 1) h1
  have hFC_mul : ∀ C D : MulAction.stabilizer (VariableChange K) W,
      FC (C * D) = CategoryStruct.comp (FC D) (FC C) := by
    intro C D
    ext P
    have hmul : baseC (C * D) = baseC C * baseC D := by
      dsimp only [baseC]
      exact map_mul (VariableChange.mapHom (algebraMap K Kbar)) C.val D.val
    change vcPointHom (hbaseC_stab (C * D)) P =
      vcPointHom (hbaseC_stab C) (vcPointHom (hbaseC_stab D) P)
    have haux : ∀ (E : VariableChange Kbar) (hE : E • Wbar = Wbar),
        E = baseC C * baseC D →
        vcPointHom hE P = vcPointHom (hbaseC_stab C) (vcPointHom (hbaseC_stab D) P) := by
      rintro _ hE rfl
      exact vcPointHom_mul (hbaseC_stab C) (hbaseC_stab D) hE P
    exact haux (baseC (C * D)) (hbaseC_stab (C * D)) hmul
  have hFC_neg : ∀ C : MulAction.stabilizer (VariableChange K) W,
      C.val = ⟨-1, 0, -W.a₁, -W.a₃⟩ → FC C = -𝟙 W.toAffine.galoisRepresentation := by
    intro C hC
    ext P
    have hCbar : baseC C = ⟨-1, 0, -Wbar.a₁, -Wbar.a₃⟩ := by
      dsimp only [baseC, Wbar, WeierstrassCurve.baseChange, WeierstrassCurve.map]
      rw [hC]
      ext <;> simp [VariableChange.map]
    exact vcPointHom_neg (hbaseC_stab C) hCbar P
  -- Induced endomorphism `H1Map C` on `H¹_cont(G_K, W(K̄))`.
  let H1Map (C : MulAction.stabilizer (VariableChange K) W) :
      continuousCohomology 1 W.toAffine.galoisRepresentation ⟶
        continuousCohomology 1 W.toAffine.galoisRepresentation :=
    ContinuousCohomology.map (ContinuousMonoidHom.id G) (resIdHom (FC C)) 1
  have hH1_one : H1Map 1 = 𝟙 _ := by
    dsimp only [H1Map]
    rw [hFC_one, continuousCohomology_map_id_resId]
  have hH1_mul : ∀ C D : MulAction.stabilizer (VariableChange K) W,
      H1Map (C * D) = CategoryStruct.comp (H1Map D) (H1Map C) := by
    intro C D
    dsimp only [H1Map]
    have hcomp : resIdHom (FC (C * D)) =
        CategoryStruct.comp
          ((resFunctor (ContinuousMonoidHom.id G : G →* G)).map (resIdHom (FC D)))
          (resIdHom (FC C)) := by
      ext P
      exact congrFun (congrArg (fun f ↦ (f.hom : _ → _)) (hFC_mul C D)) P
    rw [hcomp]
    exact ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G)
      (resIdHom (FC D)) (resIdHom (FC C)) 1
  -- Naturality: `H1Map C` preserves `ker (map ι_v (𝟙 _) 1)` for every place `v`.
  have hpres_ker : ∀ (C : MulAction.stabilizer (VariableChange K) W)
      {L : Type} [Field L] (ι : Field.absoluteGaloisGroup L →ₜ* G)
      (x : continuousCohomology 1 W.toAffine.galoisRepresentation),
      (ContinuousCohomology.map ι (𝟙 _) 1).hom x = 0 →
      (ContinuousCohomology.map ι (𝟙 _) 1).hom ((H1Map C).hom x) = 0 := by
    intro C L _ ι x hx
    have h1 : CategoryStruct.comp (H1Map C) (ContinuousCohomology.map ι (𝟙 _) 1) =
        ContinuousCohomology.map ι ((resFunctor ι.toMonoidHom).map (FC C)) 1 := by
      have h := ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) ι
        (resIdHom (FC C)) (𝟙 _) 1
      refine Eq.trans h.symm ?_
      congr 1
    have h2 : CategoryStruct.comp (ContinuousCohomology.map ι (𝟙 _) 1)
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (resIdHom ((resFunctor ι.toMonoidHom).map (FC C))) 1) =
        ContinuousCohomology.map ι ((resFunctor ι.toMonoidHom).map (FC C)) 1 := by
      have h := ContinuousCohomology.map_comp ι (ContinuousMonoidHom.id _)
        (𝟙 (res ι.toMonoidHom W.toAffine.galoisRepresentation))
        (resIdHom ((resFunctor ι.toMonoidHom).map (FC C))) 1
      refine Eq.trans h.symm ?_
      congr 1
    have heq := h1.trans h2.symm
    have happ := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) heq) x
    have happ' : (ContinuousCohomology.map ι (𝟙 _) 1).hom ((H1Map C).hom x) =
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (resIdHom ((resFunctor ι.toMonoidHom).map (FC C))) 1).hom
          ((ContinuousCohomology.map ι (𝟙 _) 1).hom x) := happ
    rw [happ', hx]
    exact map_zero _
  have hpres_sha : ∀ (C : MulAction.stabilizer (VariableChange K) W)
      (x : W.toAffine.tateShafarevich),
      (H1Map C).hom x.val ∈ W.toAffine.tateShafarevich := by
    intro C x
    have hx_inf : x.val ∈ ContinuousCohomology.tateShafarevich
        (fun v : InfinitePlace K ↦ v.Completion) W.toAffine.galoisRepresentation 1 := x.property.1
    have hx_fin : x.val ∈ ContinuousCohomology.tateShafarevich
        (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K) W.toAffine.galoisRepresentation 1 :=
      x.property.2
    rw [ContinuousCohomology.mem_tateShafarevich] at hx_inf hx_fin
    exact AddSubgroup.mem_inf.mpr ⟨
      (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun v ↦
        hpres_ker C _ x.val (hx_inf v),
      (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun v ↦
        hpres_ker C _ x.val (hx_fin v)⟩
  -- Package `ρ C : W.toAffine.tateShafarevich ≃+ W.toAffine.tateShafarevich`.
  let ρ (C : MulAction.stabilizer (VariableChange K) W) :
      W.toAffine.tateShafarevich ≃+ W.toAffine.tateShafarevich :=
    { toFun := fun x ↦ ⟨(H1Map C).hom x.val, hpres_sha C x⟩
      invFun := fun x ↦ ⟨(H1Map C⁻¹).hom x.val, hpres_sha C⁻¹ x⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have h := congrFun (congrArg (fun f ↦ (f.hom : _ → _))
          ((hH1_mul C⁻¹ C).symm.trans (by rw [inv_mul_cancel, hH1_one]))) x.val
        exact h
      right_inv := fun x ↦ by
        apply Subtype.ext
        have h := congrFun (congrArg (fun f ↦ (f.hom : _ → _))
          ((hH1_mul C C⁻¹).symm.trans (by rw [mul_inv_cancel, hH1_one]))) x.val
        exact h
      map_add' := fun x y ↦ by
        apply Subtype.ext
        exact map_add (H1Map C).hom x.val y.val }
  refine ⟨ρ, ?_, ?_⟩
  · intro C D x
    apply Subtype.ext
    have h := congrFun (congrArg (fun f ↦ (f.hom : _ → _)) (hH1_mul C D)) x.val
    exact h
  · intro C hC x
    apply Subtype.ext
    change (ContinuousCohomology.map (ContinuousMonoidHom.id G) (resIdHom (FC C)) 1).hom x.val = -x.val
    rw [hFC_neg C hC]
    exact continuousCohomology_map_neg_id W.toAffine.galoisRepresentation 1 x.val

end ShaAutomorphisms

/-- Final solution closing `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R1.H2.R1.H1`. -/
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1.H1 :=
  ShaAutomorphisms.sha_automorphisms
