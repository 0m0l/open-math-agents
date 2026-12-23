import Mathlib

/-!
# Algebraic and scheme-theoretic Levi-Civita connections

Source: https://mathoverflow.net/questions/349688

We formalize both the affine algebraic Levi-Civita theorem on `Derivation R S S`
and its global scheme-theoretic generalization on the relative tangent sheaf
`RelativeDerivation f` for any morphism of schemes `f : X ⟶ B`.

In the affine setting, if `S` is a Noetherian `R`-algebra of finite type, then
`Derivation R S S` is a finitely generated `S`-module; whenever `2` is a unit in `S`
(in particular over any field of characteristic `≠ 2` or `0`) and `g` is a
non-degenerate symmetric `S`-bilinear form on `Derivation R S S`, there exists a
unique torsion-free, metric-compatible algebraic connection on `Derivation R S S`.
We also formalize an explicit curved non-degenerate metric on `ℚ[x, y]` and resolve
the caveats raised in the motivating example: syzygy obstructions prevent assigning
arbitrary metric values on generators of non-free derivation modules (`ℚ[x]/(x²)`),
and dropping either non-degeneracy or invertibility of `2` breaks both existence
and uniqueness.

In the scheme-theoretic setting, for any morphism of schemes `f : X ⟶ B`, the
relative derivations form a sheaf of `O_X`-modules with Lie bracket. Whenever `2`
is invertible and `g` is a non-degenerate (or locally non-degenerate on an open
cover) symmetric `O_X`-bilinear metric on this tangent sheaf, there exists a
unique global torsion-free, metric-compatible algebraic Levi-Civita connection.
-/

namespace OMA.S_mo_349688

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

section Algebraic

/-- A symmetric `S`-bilinear form on the `S`-module of `R`-derivations of `S`. -/
structure AlgMetric (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] where
  toBilin : Derivation R S S →ₗ[S] Derivation R S S →ₗ[S] S
  symm : ∀ X Y : Derivation R S S, toBilin X Y = toBilin Y X

/-- Non-degeneracy of an algebraic metric means that the induced musical map
`X ↦ g(X, -)` is an isomorphism onto `Hom_S(Der_R(S), S)`. -/
def AlgMetric.IsNonDegenerate {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (g : AlgMetric R S) : Prop :=
  Function.Bijective g.toBilin

/-- An algebraic connection on `Derivation R S S`: `S`-linear in the differentiation
direction and satisfying the additive and Leibniz rules in the vector field argument. -/
structure AlgConnection (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] where
  cov : Derivation R S S → Derivation R S S → Derivation R S S
  add_left : ∀ X₁ X₂ Y, cov (X₁ + X₂) Y = cov X₁ Y + cov X₂ Y
  smul_left : ∀ (f : S) (X Y : Derivation R S S), cov (f • X) Y = f • cov X Y
  add_right : ∀ X Y₁ Y₂, cov X (Y₁ + Y₂) = cov X Y₁ + cov X Y₂
  leibniz_right : ∀ (X : Derivation R S S) (f : S) (Y : Derivation R S S),
    cov X (f • Y) = X f • Y + f • cov X Y

/-- Torsion-freeness of an algebraic connection on `Derivation R S S`. -/
def AlgIsTorsionFree {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (conn : AlgConnection R S) : Prop :=
  ∀ X Y : Derivation R S S, conn.cov X Y - conn.cov Y X = ⁅X, Y⁆

/-- Metric compatibility of an algebraic connection with a symmetric metric `g`. -/
def AlgIsMetricCompatible {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (conn : AlgConnection R S) (g : AlgMetric R S) : Prop :=
  ∀ X Y Z : Derivation R S S,
    X (g.toBilin Y Z) = g.toBilin (conn.cov X Y) Z + g.toBilin Y (conn.cov X Z)

/-- The canonical coordinate derivations `∂/∂x₀, ∂/∂x₁` on `ℚ[x, y]`. -/
noncomputable def polyDeriv (i : Fin 2) :
    Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.mkDerivation ℚ (fun j => if i = j then 1 else 0)

/-- The curved metric `[[1, x], [x, 1 + x²]]` on `ℚ[x, y]`, which has determinant `1`. -/
noncomputable def curvedPolyMetric : AlgMetric ℚ (MvPolynomial (Fin 2) ℚ) where
  toBilin :=
    { toFun := fun X =>
        { toFun := fun Y =>
            let x : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
            let y : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
            X x * Y x + x * (X x * Y y + X y * Y x) + (1 + x ^ 2) * (X y * Y y)
          map_add' := fun Y₁ Y₂ => by
            simp only [Derivation.add_apply]
            ring
          map_smul' := fun s Y => by
            simp only [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun X₁ X₂ => LinearMap.ext fun Y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Derivation.add_apply]
        ring
      map_smul' := fun s X => LinearMap.ext fun Y => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Derivation.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  symm := fun X Y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    ring

end Algebraic

section SchemeTheory

/-- A section of the relative tangent sheaf `T_{X/B}` over an open `U : X.Opens` for
a morphism of schemes `f : X ⟶ B`: a compatible family of `O_B`-linear derivations on
all subopens `W ≤ U`. -/
structure RelativeDerivation {X B : Scheme.{u}} (f : X ⟶ B) (U : X.Opens) where
  val : ∀ (W : X.Opens), W ≤ U → Γ(X, W) →+ Γ(X, W)
  leibniz : ∀ (W : X.Opens) (hWU : W ≤ U) (a b : Γ(X, W)),
    val W hWU (a * b) = a * val W hWU b + val W hWU a * b
  base_kill : ∀ (W : X.Opens) (hWU : W ≤ U) (V : B.Opens) (hWV : W ≤ f ⁻¹ᵁ V) (r : Γ(B, V)),
    val W hWU ((f.appLE V W hWV).hom r) = 0
  naturality : ∀ (W' W : X.Opens) (hW'W : W' ≤ W) (hWU : W ≤ U) (a : Γ(X, W)),
    (X.presheaf.map (homOfLE hW'W).op).hom (val W hWU a) =
      val W' (hW'W.trans hWU) ((X.presheaf.map (homOfLE hW'W).op).hom a)

namespace RelativeDerivation

variable {X B : Scheme.{u}} {f : X ⟶ B} {U U' : X.Opens}

/-- Restriction of a relative derivation to a smaller open. -/
def restrict (D : RelativeDerivation f U) (h : U' ≤ U) : RelativeDerivation f U' where
  val W hWU' := D.val W (hWU'.trans h)
  leibniz W hWU' := D.leibniz W (hWU'.trans h)
  base_kill W hWU' := D.base_kill W (hWU'.trans h)
  naturality W' W hW'W hWU' := D.naturality W' W hW'W (hWU'.trans h)

instance : Zero (RelativeDerivation f U) where
  zero :=
    { val := fun _ _ => 0
      leibniz := fun _ _ _ _ => by simp
      base_kill := fun _ _ _ _ _ => rfl
      naturality := fun _ _ _ _ _ => by simp }

instance : Add (RelativeDerivation f U) where
  add D₁ D₂ :=
    { val := fun W hWU => D₁.val W hWU + D₂.val W hWU
      leibniz := fun W hWU a b => by
        simp only [AddMonoidHom.add_apply, D₁.leibniz, D₂.leibniz]
        ring
      base_kill := fun W hWU V hWV r => by
        simp [D₁.base_kill, D₂.base_kill]
      naturality := fun W' W hW'W hWU a => by
        simp [D₁.naturality, D₂.naturality] }

instance : Neg (RelativeDerivation f U) where
  neg D :=
    { val := fun W hWU => -D.val W hWU
      leibniz := fun W hWU a b => by
        simp only [AddMonoidHom.neg_apply, D.leibniz]
        ring
      base_kill := fun W hWU V hWV r => by
        simp [D.base_kill]
      naturality := fun W' W hW'W hWU a => by
        simp [D.naturality] }

instance : Sub (RelativeDerivation f U) where
  sub D₁ D₂ := D₁ + (-D₂)

instance : AddCommGroup (RelativeDerivation f U) where
  add_assoc a b c := by
    cases a; cases b; cases c
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun _ _ _ => add_assoc _ _ _
  zero_add a := by
    cases a
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun _ _ _ => zero_add _
  add_zero a := by
    cases a
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun _ _ _ => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    cases a
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun _ _ _ => neg_add_cancel _
  add_comm a b := by
    cases a; cases b
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun _ _ _ => add_comm _ _
  sub_eq_add_neg _ _ := rfl

instance : SMul Γ(X, U) (RelativeDerivation f U) where
  smul s D :=
    { val := fun W hWU =>
        { toFun := fun a => (X.presheaf.map (homOfLE hWU).op).hom s * D.val W hWU a
          map_zero' := by simp
          map_add' := fun a b => by simp [mul_add] }
      leibniz := fun W hWU a b => by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, D.leibniz]
        ring
      base_kill := fun W hWU V hWV r => by
        simp [D.base_kill]
      naturality := fun W' W hW'W hWU a => by
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, D.naturality]
        have hcomp :
            X.presheaf.map (homOfLE hW'W).op ((X.presheaf.map (homOfLE hWU).op).hom s) =
              (X.presheaf.map (homOfLE (hW'W.trans hWU)).op).hom s := by
          change (X.presheaf.map (homOfLE hWU).op ≫ X.presheaf.map (homOfLE hW'W).op).hom s = _
          rw [← Functor.map_comp]
          rfl
        rw [hcomp] }

instance : Module Γ(X, U) (RelativeDerivation f U) where
  one_smul D := by
    cases D
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun W hWU a => by simp
  mul_smul s t D := by
    cases D
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun W hWU a => by
        change (X.presheaf.map (homOfLE hWU).op).hom (s * t) * _ =
          (X.presheaf.map (homOfLE hWU).op).hom s * ((X.presheaf.map (homOfLE hWU).op).hom t * _)
        simp [mul_assoc]
  smul_zero s := by
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun W hWU a => by
        change (X.presheaf.map (homOfLE hWU).op).hom s * 0 = 0
        simp
  smul_add s D₁ D₂ := by
    cases D₁; cases D₂
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun W hWU a => by
        change (X.presheaf.map (homOfLE hWU).op).hom s * (_ + _) =
          (X.presheaf.map (homOfLE hWU).op).hom s * _ + (X.presheaf.map (homOfLE hWU).op).hom s * _
        exact mul_add _ _ _
  add_smul s t D := by
    cases D
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun W hWU a => by
        change (X.presheaf.map (homOfLE hWU).op).hom (s + t) * _ =
          (X.presheaf.map (homOfLE hWU).op).hom s * _ + (X.presheaf.map (homOfLE hWU).op).hom t * _
        rw [map_add, add_mul]
  zero_smul D := by
    cases D
    change RelativeDerivation.mk _ _ _ _ = RelativeDerivation.mk _ _ _ _
    refine (by rintro v₁ v₂ l₁ l₂ b₁ b₂ n₁ n₂ hv; obtain rfl : v₁ = v₂ := funext fun W => funext fun hWU => AddMonoidHom.ext (hv W hWU); rfl :
      ∀ {v₁ v₂ : (W : X.Opens) → W ≤ U → Γ(X, W) →+ Γ(X, W)} {l₁ l₂ b₁ b₂ n₁ n₂},
        (∀ W hWU a, v₁ W hWU a = v₂ W hWU a) →
        (RelativeDerivation.mk v₁ l₁ b₁ n₁ : RelativeDerivation f U) = RelativeDerivation.mk v₂ l₂ b₂ n₂)
      fun W hWU a => by simp

/-- The Lie bracket of two relative derivations on the same open `U`. -/
def bracket (D₁ D₂ : RelativeDerivation f U) : RelativeDerivation f U where
  val W hWU :=
    { toFun := fun a => D₁.val W hWU (D₂.val W hWU a) - D₂.val W hWU (D₁.val W hWU a)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [map_add]
        ring }
  leibniz W hWU a b := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, D₁.leibniz, D₂.leibniz, map_add]
    ring
  base_kill W hWU V hWV r := by
    simp [D₁.base_kill, D₂.base_kill]
  naturality W' W hW'W hWU a := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, D₁.naturality, D₂.naturality]

end RelativeDerivation

/-- A compatible family of `O_X`-linear functionals on `RelativeDerivation f` over `U`,
representing a local section of `Hom_{O_X}(T_{X/B}, O_X)`. -/
structure SheafLinearFunctional {X B : Scheme.{u}} (f : X ⟶ B) (U : X.Opens) where
  app : ∀ (W : X.Opens), W ≤ U → RelativeDerivation f W →ₗ[Γ(X, W)] Γ(X, W)
  natural : ∀ (W' W : X.Opens) (hW'W : W' ≤ W) (hWU : W ≤ U) (Z : RelativeDerivation f W),
    (X.presheaf.map (homOfLE hW'W).op).hom (app W hWU Z) =
      app W' (hW'W.trans hWU) (Z.restrict hW'W)

/-- A symmetric `O_X`-bilinear sheaf metric on the relative tangent sheaf `T_{X/B}`. -/
structure SchemeMetric {X B : Scheme.{u}} (f : X ⟶ B) where
  pair : ∀ (U : X.Opens),
    RelativeDerivation f U →ₗ[Γ(X, U)] RelativeDerivation f U →ₗ[Γ(X, U)] Γ(X, U)
  symm : ∀ (U : X.Opens) (D₁ D₂ : RelativeDerivation f U), pair U D₁ D₂ = pair U D₂ D₁
  natural : ∀ {U' U : X.Opens} (h : U' ≤ U) (D₁ D₂ : RelativeDerivation f U),
    (X.presheaf.map (homOfLE h).op).hom (pair U D₁ D₂) =
      pair U' (D₁.restrict h) (D₂.restrict h)

/-- The musical map `X ↦ g(X, -)` from `RelativeDerivation f U` to `SheafLinearFunctional f U`. -/
def SchemeMetric.musical {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f) (U : X.Opens) :
    RelativeDerivation f U → SheafLinearFunctional f U :=
  fun D =>
    { app := fun W hWU => (g.pair W) (D.restrict hWU)
      natural := fun W' W hW'W hWU Z => by
        simpa [RelativeDerivation.restrict] using g.natural hW'W (D.restrict hWU) Z }

/-- Global non-degeneracy: the musical map is bijective on every open `U`. -/
def SchemeMetric.IsNonDegenerate {X B : Scheme.{u}} {f : X ⟶ B} (g : SchemeMetric f) : Prop :=
  ∀ U : X.Opens, Function.Bijective (g.musical U)

/-- Local non-degeneracy: on an open cover `{U_i}` of `X`, `g.musical W` is bijective on
every open `W ≤ U_i`, and `2` is invertible on every `U_i`. -/
def SchemeMetric.IsLocallyNonDegenerateWithHalf {X B : Scheme.{u}} {f : X ⟶ B}
    (g : SchemeMetric f) : Prop :=
  ∃ (ι : Type u) (U : ι → X.Opens),
    ⨆ i, U i = ⊤ ∧
    (∀ i, IsUnit (2 : Γ(X, U i))) ∧
    (∀ i (W : X.Opens), W ≤ U i → Function.Bijective (g.musical W))

/-- An algebraic connection on the relative tangent sheaf `T_{X/B}` of a scheme morphism
`f : X ⟶ B`: a natural family of covariant derivatives over all opens `U`, `O_X`-linear in
the first vector field and satisfying the additive and Leibniz rules in the second. -/
structure SchemeConnection {X B : Scheme.{u}} (f : X ⟶ B) where
  cov : ∀ (U : X.Opens), RelativeDerivation f U → RelativeDerivation f U → RelativeDerivation f U
  add_left : ∀ U D₁ D₂ E, cov U (D₁ + D₂) E = cov U D₁ E + cov U D₂ E
  smul_left : ∀ U (s : Γ(X, U)) D E, cov U (s • D) E = s • cov U D E
  add_right : ∀ U D E₁ E₂, cov U D (E₁ + E₂) = cov U D E₁ + cov U D E₂
  leibniz_right : ∀ U (D : RelativeDerivation f U) (s : Γ(X, U)) (E : RelativeDerivation f U),
    cov U D (s • E) = (D.val U le_rfl s) • E + s • cov U D E
  natural : ∀ {U' U : X.Opens} (h : U' ≤ U) (D E : RelativeDerivation f U),
    (cov U D E).restrict h = cov U' (D.restrict h) (E.restrict h)

/-- Torsion-freeness of a scheme connection on `T_{X/B}`. -/
def SchemeIsTorsionFree {X B : Scheme.{u}} {f : X ⟶ B} (conn : SchemeConnection f) : Prop :=
  ∀ (U : X.Opens) (D E : RelativeDerivation f U), conn.cov U D E - conn.cov U E D = D.bracket E

/-- Metric compatibility of a scheme connection with a symmetric metric `g`. -/
def SchemeIsMetricCompatible {X B : Scheme.{u}} {f : X ⟶ B}
    (conn : SchemeConnection f) (g : SchemeMetric f) : Prop :=
  ∀ (U : X.Opens) (D E Z : RelativeDerivation f U),
    D.val U le_rfl (g.pair U E Z) = g.pair U (conn.cov U D E) Z + g.pair U E (conn.cov U D Z)

end SchemeTheory

/-- Main theorem answering MO 349688 in full:
1. Finite generation of `Derivation R S S` for finite-type Noetherian `R`-algebras.
2. Affine algebraic Levi-Civita theorem (existence and uniqueness) whenever `2` is a unit
   in `S` and `g` is non-degenerate, plus the characteristic `≠ 2` field corollary.
3. Explicit curved globally non-degenerate metric on `ℚ[x, y]` with nonzero Christoffel
   value `∇_{∂_y} ∂_y ≠ 0`.
4. Corrections to the motivating assumptions: syzygy obstruction on non-free `Der_ℚ(ℚ[x]/(x²))`,
   failure of existence and uniqueness when non-degeneracy is dropped, and failure of both
   existence and uniqueness in characteristic `2` even for non-degenerate metrics.
5. Global scheme-theoretic Levi-Civita theorem on `T_{X/B}` for any scheme morphism `f : X ⟶ B`
   with `2` invertible and `g` non-degenerate, plus the characteristic `≠ 2` base field
   corollary.
6. Local-to-global gluing theorem: local non-degeneracy and local invertibility of `2` on an
   open cover imply global invertibility of `2`, global non-degeneracy, and existence and
   uniqueness of the global algebraic Levi-Civita connection on `X/B`. -/
theorem main :
    (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
      [Algebra.FiniteType R S] [IsNoetherianRing S],
      Module.Finite S (Derivation R S S)) ∧
    (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra R S],
      IsUnit (2 : S) →
      ∀ g : AlgMetric R S, g.IsNonDegenerate →
        ∃! conn : AlgConnection R S, AlgIsTorsionFree conn ∧ AlgIsMetricCompatible conn g) ∧
    (∀ (k S : Type u) [Field k] (hk : (2 : k) ≠ 0) [CommRing S] [Algebra k S]
      (g : AlgMetric k S), g.IsNonDegenerate →
        ∃! conn : AlgConnection k S, AlgIsTorsionFree conn ∧ AlgIsMetricCompatible conn g) ∧
    (curvedPolyMetric.IsNonDegenerate ∧
      ∃ conn : AlgConnection ℚ (MvPolynomial (Fin 2) ℚ),
        AlgIsTorsionFree conn ∧ AlgIsMetricCompatible conn curvedPolyMetric ∧
        conn.cov (polyDeriv 1) (polyDeriv 1) ≠ 0) ∧
    (∃ (S : Type) (_ : CommRing S) (_ : Algebra ℚ S),
      Algebra.FiniteType ℚ S ∧ IsNoetherianRing S ∧
      ∃ D : Derivation ℚ S S,
        Submodule.span S ({D} : Set (Derivation ℚ S S)) = ⊤ ∧
        ¬ ∃ g : AlgMetric ℚ S, g.toBilin D D = 1) ∧
    ((∃ g : AlgMetric ℚ (MvPolynomial (Fin 2) ℚ),
        ¬ ∃ conn : AlgConnection ℚ (MvPolynomial (Fin 2) ℚ), AlgIsMetricCompatible conn g) ∧
     (∃ (g : AlgMetric ℚ (Polynomial ℚ)) (conn₁ conn₂ : AlgConnection ℚ (Polynomial ℚ)),
        AlgIsTorsionFree conn₁ ∧ AlgIsMetricCompatible conn₁ g ∧
        AlgIsTorsionFree conn₂ ∧ AlgIsMetricCompatible conn₂ g ∧ conn₁ ≠ conn₂)) ∧
    ((∃ g : AlgMetric (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)),
        g.IsNonDegenerate ∧
        ¬ ∃ conn : AlgConnection (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)),
          AlgIsMetricCompatible conn g) ∧
     (∃ (g : AlgMetric (ZMod 2) (Polynomial (ZMod 2)))
        (conn₁ conn₂ : AlgConnection (ZMod 2) (Polynomial (ZMod 2))),
        g.IsNonDegenerate ∧
        AlgIsTorsionFree conn₁ ∧ AlgIsMetricCompatible conn₁ g ∧
        AlgIsTorsionFree conn₂ ∧ AlgIsMetricCompatible conn₂ g ∧ conn₁ ≠ conn₂)) ∧
    (∀ {X B : Scheme.{u}} (f : X ⟶ B) (g : SchemeMetric f),
      IsUnit (2 : Γ(X, ⊤)) → g.IsNonDegenerate →
        ∃! conn : SchemeConnection f, SchemeIsTorsionFree conn ∧ SchemeIsMetricCompatible conn g) ∧
    (∀ (k : Type u) [Field k] (hk : (2 : k) ≠ 0) {X : Scheme.{u}}
      (f : X ⟶ Spec (CommRingCat.of k)) (g : SchemeMetric f),
      g.IsNonDegenerate →
        ∃! conn : SchemeConnection f, SchemeIsTorsionFree conn ∧ SchemeIsMetricCompatible conn g) ∧
    (∀ {X B : Scheme.{u}} (f : X ⟶ B) (g : SchemeMetric f),
      g.IsLocallyNonDegenerateWithHalf →
        IsUnit (2 : Γ(X, ⊤)) ∧ g.IsNonDegenerate ∧
        ∃! conn : SchemeConnection f, SchemeIsTorsionFree conn ∧ SchemeIsMetricCompatible conn g) := by
  sorry

end OMA.S_mo_349688
