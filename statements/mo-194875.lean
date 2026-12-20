import Mathlib

/-!
# Representability of Pic^0 for a semistable curve

Source: https://mathoverflow.net/questions/194875
Credit: @chenyangsu

Original question: Does a semistable curve f : X -> S of genus g >= 0 descend Zariski locally
on S to a semistable curve over a regular base? That original question is answered negatively
on MathOverflow via a non-locally-projective smooth genus 1 fibration over a nodal curve.

Author's EDIT (the real question): For a semistable curve f : X -> S of genus g >= 0
(proper, flat, and of finite presentation, whose geometric fibers are reduced, connected,
one-dimensional, of arithmetic genus g, and smooth away from finitely many ordinary double
points), is the relative Picard functor Pic^0_{X/S} representable by a scheme over S,
as claimed in Proposition 9.4/1 of Bosch-Lutkebohmert-Raynaud, Neron Models?
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

namespace OMA.S_mo_194875

/-- Restriction ring homomorphism on the structure sheaf of a scheme. -/
abbrev res (Y : Scheme.{u}) {U V : Y.Opens} (h : V ≤ U) : Γ(Y, U) →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom

/-- The K-algebra structure on sections over an open subset of a K-scheme. -/
abbrev algebraOverFieldOpen {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (U : Z.Opens) : Algebra K Γ(Z, U) :=
  ((res Z le_top).comp (p.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)).toAlgebra

/-- The K-algebra structure on the stalk at a point of a K-scheme. -/
abbrev algebraOverFieldStalk {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (x : Z) : Algebra K (Z.presheaf.stalk x) :=
  ((Z.presheaf.germ ⊤ x trivial).hom.comp
    (p.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)).toAlgebra

/-- The K-linear restriction map between sections on opens of a K-scheme. -/
def resLinear {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) {U V : Z.Opens} (h : V ≤ U) :
    letI : Module K Γ(Z, U) := (algebraOverFieldOpen p U).toModule
    letI : Module K Γ(Z, V) := (algebraOverFieldOpen p V).toModule
    Γ(Z, U) →ₗ[K] Γ(Z, V) :=
  letI : Algebra K Γ(Z, U) := algebraOverFieldOpen p U
  letI : Algebra K Γ(Z, V) := algebraOverFieldOpen p V
  { toFun := res Z h
    map_add' := map_add (res Z h)
    map_smul' := fun c x => by
      change res Z h ((res Z le_top (p.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))) * x) =
        res Z le_top (p.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) * res Z h x
      rw [map_mul]
      congr 1
      change (Z.presheaf.map (homOfLE le_top).op ≫ Z.presheaf.map (homOfLE h).op) _ = _
      rw [← Functor.map_comp]
      rfl }

/-- First Cech differential d^0 for the structure sheaf on a finite open cover. -/
def cechD0 {K : Type u} [Field K] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K))
    {n : ℕ} (U : Fin n → Z.Opens) :
    letI : ∀ i, Module K Γ(Z, U i) := fun i => (algebraOverFieldOpen p (U i)).toModule
    letI : ∀ i j, Module K Γ(Z, U i ⊓ U j) :=
      fun i j => (algebraOverFieldOpen p (U i ⊓ U j)).toModule
    (∀ i : Fin n, Γ(Z, U i)) →ₗ[K] (∀ i j : Fin n, Γ(Z, U i ⊓ U j)) :=
  letI : ∀ i, Module K Γ(Z, U i) := fun i => (algebraOverFieldOpen p (U i)).toModule
  letI : ∀ i j, Module K Γ(Z, U i ⊓ U j) :=
    fun i j => (algebraOverFieldOpen p (U i ⊓ U j)).toModule
  { toFun := fun s i j => resLinear p inf_le_right (s j) - resLinear p inf_le_left (s i)
    map_add' := fun s t => by
      ext i j
      simp [map_add]
      ring
    map_smul' := fun c s => by
      ext i j
      simp [map_smul, smul_sub] }

/-- Second Cech differential d^1 for the structure sheaf on a finite open cover. -/
def cechD1 {K : Type u} [Field K] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K))
    {n : ℕ} (U : Fin n → Z.Opens) :
    letI : ∀ i j, Module K Γ(Z, U i ⊓ U j) :=
      fun i j => (algebraOverFieldOpen p (U i ⊓ U j)).toModule
    letI : ∀ i j k, Module K Γ(Z, (U i ⊓ U j) ⊓ U k) :=
      fun i j k => (algebraOverFieldOpen p ((U i ⊓ U j) ⊓ U k)).toModule
    (∀ i j : Fin n, Γ(Z, U i ⊓ U j)) →ₗ[K] (∀ i j k : Fin n, Γ(Z, (U i ⊓ U j) ⊓ U k)) :=
  letI : ∀ i j, Module K Γ(Z, U i ⊓ U j) :=
    fun i j => (algebraOverFieldOpen p (U i ⊓ U j)).toModule
  letI : ∀ i j k, Module K Γ(Z, (U i ⊓ U j) ⊓ U k) :=
    fun i j k => (algebraOverFieldOpen p ((U i ⊓ U j) ⊓ U k)).toModule
  { toFun := fun t i j k =>
      resLinear p (inf_le_inf_right (U k) inf_le_right) (t j k) -
      resLinear p (inf_le_inf_right (U k) inf_le_left) (t i k) +
      resLinear p inf_le_left (t i j)
    map_add' := fun s t => by
      ext i j k
      simp [map_add]
      ring
    map_smul' := fun c t => by
      ext i j k
      simp [map_smul, smul_add, smul_sub] }

/-- First Cech cohomology group H^1(U, O_Z) of the structure sheaf on a finite open cover. -/
abbrev CechH1 {K : Type u} [Field K] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K))
    {n : ℕ} (U : Fin n → Z.Opens) : Type u :=
  letI : ∀ i, Module K Γ(Z, U i) := fun i => (algebraOverFieldOpen p (U i)).toModule
  letI : ∀ i j, Module K Γ(Z, U i ⊓ U j) :=
    fun i j => (algebraOverFieldOpen p (U i ⊓ U j)).toModule
  letI : ∀ i j k, Module K Γ(Z, (U i ⊓ U j) ⊓ U k) :=
    fun i j k => (algebraOverFieldOpen p ((U i ⊓ U j) ⊓ U k)).toModule
  LinearMap.ker (cechD1 p U) ⧸
    (LinearMap.range (cechD0 p U)).comap (LinearMap.ker (cechD1 p U)).subtype

/-- For a proper reduced connected 1-dimensional curve over an algebraically closed field K,
the arithmetic genus 1 - chi(O_Z) equals dim_K H^1(Z, O_Z), computed by Cech cohomology on
any finite affine open cover (Leray's theorem). -/
def HasArithmeticGenus {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (g : ℕ) : Prop :=
  ∀ (n : ℕ) (U : Fin n → Z.Opens),
    (∀ i, IsAffineOpen (U i)) →
    (⨆ i, U i) = ⊤ →
    letI : ∀ i, Module K Γ(Z, U i) := fun i => (algebraOverFieldOpen p (U i)).toModule
    letI : ∀ i j, Module K Γ(Z, U i ⊓ U j) :=
      fun i j => (algebraOverFieldOpen p (U i ⊓ U j)).toModule
    letI : ∀ i j k, Module K Γ(Z, (U i ⊓ U j) ⊓ U k) :=
      fun i j k => (algebraOverFieldOpen p ((U i ⊓ U j) ⊓ U k)).toModule
    Module.rank K (CechH1 p U) = (g : Cardinal.{u})

/-- A point x of a curve Z over an algebraically closed field K is an ordinary double point
if the m_x-adic completion of O_{Z,x} is K-isomorphic to K[[u, v]] / (u * v). -/
def IsOrdinaryDoublePoint {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K)) (x : Z) : Prop :=
  letI : Algebra K (Z.presheaf.stalk x) := algebraOverFieldStalk p x
  Nonempty
    (AdicCompletion (IsLocalRing.maximalIdeal (Z.presheaf.stalk x)) (Z.presheaf.stalk x) ≃ₐ[K]
      MvPowerSeries (Fin 2) K ⧸
        Ideal.span
          {(MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) * MvPowerSeries.X (1 : Fin 2)})

/-- A morphism f : X -> S is a semistable curve of genus g >= 0 if it is proper, flat,
of finite presentation, and every geometric fiber is reduced, connected, one-dimensional,
of arithmetic genus g, and smooth away from finitely many ordinary double points. -/
def IsSemistableCurve {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f]
    [LocallyOfFinitePresentation f] (g : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
    let Z : Scheme.{u} := pullback f s
    let p : Z ⟶ Spec (.of K) := pullback.snd f s
    IsReduced Z ∧
    ConnectedSpace Z ∧
    topologicalKrullDim Z = 1 ∧
    HasArithmeticGenus p g ∧
    Set.Finite ((p.smoothLocus : Set Z)ᶜ) ∧
    ∀ x : Z, x ∉ p.smoothLocus → IsOrdinaryDoublePoint p x

/-- A Zariski 1-cocycle of O_Y^* indexed by the points of Y, presenting an invertible sheaf. -/
structure LineBundleCocycle (Y : Scheme.{u}) : Type u where
  U : Y → Y.Opens
  mem_U : ∀ y : Y, y ∈ U y
  g : ∀ x y : Y, (Γ(Y, U x ⊓ U y))ˣ
  cocycle : ∀ x y z : Y,
    res Y (inf_le_left : (U x ⊓ U y) ⊓ U z ≤ U x ⊓ U y) (g x y).1 *
    res Y (inf_le_inf_right (U z) inf_le_right : (U x ⊓ U y) ⊓ U z ≤ U y ⊓ U z) (g y z).1 =
    res Y (inf_le_inf_right (U z) inf_le_left : (U x ⊓ U y) ⊓ U z ≤ U x ⊓ U z) (g x z).1

/-- Two line bundle cocycles are equivalent if they become coboundary-equivalent on a common
refining open cover indexed by points of Y (equivalently, their glued invertible sheaves are
isomorphic). -/
def LineBundleCocycle.Equiv {Y : Scheme.{u}} (L₁ L₂ : LineBundleCocycle Y) : Prop :=
  ∃ (W : Y → Y.Opens) (_ : ∀ y : Y, y ∈ W y)
    (h₁ : ∀ y : Y, W y ≤ L₁.U y) (h₂ : ∀ y : Y, W y ≤ L₂.U y)
    (t : ∀ y : Y, (Γ(Y, W y))ˣ),
    ∀ x y : Y,
      res Y (inf_le_left : W x ⊓ W y ≤ W x) (t x).1 *
      res Y (inf_le_inf (h₁ x) (h₁ y)) (L₁.g x y).1 =
      res Y (inf_le_inf (h₂ x) (h₂ y)) (L₂.g x y).1 *
      res Y (inf_le_right : W x ⊓ W y ≤ W y) (t y).1

/-- Setoid of line bundle cocycles on Y up to isomorphism. -/
def LineBundleCocycle.setoid (Y : Scheme.{u}) : Setoid (LineBundleCocycle Y) where
  r := LineBundleCocycle.Equiv
  iseqv :=
    { refl := fun L =>
        ⟨L.U, L.mem_U, fun _ => le_rfl, fun _ => le_rfl, fun _ => 1, fun x y => by
          simp [res]⟩
      symm := fun {L₁ L₂} ⟨W, hW, h₁, h₂, t, ht⟩ =>
        ⟨W, hW, h₂, h₁, fun y => (t y)⁻¹, fun x y => by
          have hxy := ht x y
          have hxinv :
              res Y (inf_le_left : W x ⊓ W y ≤ W x) ((t x)⁻¹).1 *
                res Y (inf_le_left : W x ⊓ W y ≤ W x) (t x).1 = 1 := by
            rw [← map_mul, Units.inv_mul, map_one]
          have hyinv :
              res Y (inf_le_right : W x ⊓ W y ≤ W y) (t y).1 *
                res Y (inf_le_right : W x ⊓ W y ≤ W y) ((t y)⁻¹).1 = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          calc
            res Y (inf_le_left : W x ⊓ W y ≤ W x) ((t x)⁻¹).1 *
                res Y (inf_le_inf (h₂ x) (h₂ y)) (L₂.g x y).1
              = res Y (inf_le_left : W x ⊓ W y ≤ W x) ((t x)⁻¹).1 *
                  (res Y (inf_le_inf (h₂ x) (h₂ y)) (L₂.g x y).1 *
                    (res Y (inf_le_right : W x ⊓ W y ≤ W y) (t y).1 *
                      res Y (inf_le_right : W x ⊓ W y ≤ W y) ((t y)⁻¹).1)) := by
                  rw [hyinv, mul_one]
            _ = res Y (inf_le_left : W x ⊓ W y ≤ W x) ((t x)⁻¹).1 *
                  ((res Y (inf_le_inf (h₂ x) (h₂ y)) (L₂.g x y).1 *
                      res Y (inf_le_right : W x ⊓ W y ≤ W y) (t y).1) *
                    res Y (inf_le_right : W x ⊓ W y ≤ W y) ((t y)⁻¹).1) := by
                  rw [mul_assoc]
            _ = (res Y (inf_le_left : W x ⊓ W y ≤ W x) ((t x)⁻¹).1 *
                  res Y (inf_le_left : W x ⊓ W y ≤ W x) (t x).1) *
                  res Y (inf_le_inf (h₁ x) (h₁ y)) (L₁.g x y).1 *
                  res Y (inf_le_right : W x ⊓ W y ≤ W y) ((t y)⁻¹).1 := by
                  rw [← hxy]; ring
            _ = res Y (inf_le_inf (h₁ x) (h₁ y)) (L₁.g x y).1 *
                  res Y (inf_le_right : W x ⊓ W y ≤ W y) ((t y)⁻¹).1 := by
                  rw [hxinv, one_mul]⟩
      trans := fun {L₁ L₂ L₃} ⟨W₁, hW₁, h₁, h₂, t₁, ht₁⟩ ⟨W₂, hW₂, h₂', h₃, t₂, ht₂⟩ =>
        ⟨fun y => W₁ y ⊓ W₂ y, fun y => ⟨hW₁ y, hW₂ y⟩,
          fun y => inf_le_left.trans (h₁ y),
          fun y => inf_le_right.trans (h₃ y),
          fun y =>
            Units.map (res Y (inf_le_right : W₁ y ⊓ W₂ y ≤ W₂ y)).toMonoidHom (t₂ y) *
            Units.map (res Y (inf_le_left : W₁ y ⊓ W₂ y ≤ W₁ y)).toMonoidHom (t₁ y),
          fun x y => by
            have h1 := congrArg (res Y (inf_le_inf inf_le_left inf_le_left :
              (W₁ x ⊓ W₂ x) ⊓ (W₁ y ⊓ W₂ y) ≤ W₁ x ⊓ W₁ y)) (ht₁ x y)
            have h2 := congrArg (res Y (inf_le_inf inf_le_right inf_le_right :
              (W₁ x ⊓ W₂ x) ⊓ (W₁ y ⊓ W₂ y) ≤ W₂ x ⊓ W₂ y)) (ht₂ x y)
            have hres : ∀ {A B C : Y.Opens} (hab : B ≤ A) (hbc : C ≤ B) (r : Γ(Y, A)),
                res Y hbc (res Y hab r) = res Y (hbc.trans hab) r := fun {A B C} hab hbc r => by
              change (Y.presheaf.map (homOfLE hab).op ≫ Y.presheaf.map (homOfLE hbc).op) r = _
              rw [← Functor.map_comp]
              rfl
            simp only [map_mul, hres] at h1 h2
            change res Y _ (res Y _ (t₂ x).1 * res Y _ (t₁ x).1) * res Y _ (L₁.g x y).1 =
              res Y _ (L₃.g x y).1 * res Y _ (res Y _ (t₂ y).1 * res Y _ (t₁ y).1)
            simp only [map_mul, hres]
            calc
              res Y _ (t₂ x).1 * res Y _ (t₁ x).1 * res Y _ (L₁.g x y).1
                = res Y _ (t₂ x).1 * (res Y _ (t₁ x).1 * res Y _ (L₁.g x y).1) := mul_assoc _ _ _
              _ = res Y _ (t₂ x).1 * (res Y _ (L₂.g x y).1 * res Y _ (t₁ y).1) := by rw [h1]
              _ = (res Y _ (t₂ x).1 * res Y _ (L₂.g x y).1) * res Y _ (t₁ y).1 :=
                  (mul_assoc _ _ _).symm
              _ = (res Y _ (L₃.g x y).1 * res Y _ (t₂ y).1) * res Y _ (t₁ y).1 := by rw [h2]
              _ = res Y _ (L₃.g x y).1 * (res Y _ (t₂ y).1 * res Y _ (t₁ y).1) :=
                  mul_assoc _ _ _⟩ }

/-- Pullback of a line bundle cocycle along a morphism of schemes. -/
def LineBundleCocycle.pullback {X Y : Scheme.{u}} (q : X ⟶ Y) (L : LineBundleCocycle Y) :
    LineBundleCocycle X where
  U x := q ⁻¹ᵁ L.U (q.base x)
  mem_U x := L.mem_U (q.base x)
  g x y := Units.map
    (q.appLE (L.U (q.base x) ⊓ L.U (q.base y))
      (q ⁻¹ᵁ L.U (q.base x) ⊓ q ⁻¹ᵁ L.U (q.base y)) le_rfl).hom.toMonoidHom
    (L.g (q.base x) (q.base y))
  cocycle x y z := by
    have h := congrArg
      (q.appLE ((L.U (q.base x) ⊓ L.U (q.base y)) ⊓ L.U (q.base z))
        ((q ⁻¹ᵁ L.U (q.base x) ⊓ q ⁻¹ᵁ L.U (q.base y)) ⊓ q ⁻¹ᵁ L.U (q.base z)) le_rfl).hom
      (L.cocycle (q.base x) (q.base y) (q.base z))
    rw [map_mul] at h
    have hnat : ∀ {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens} (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁)
        (e₁ : V₁ ≤ q ⁻¹ᵁ U₁) (e₂ : V₂ ≤ q ⁻¹ᵁ U₂) (r : Γ(Y, U₁)),
        res X hV ((q.appLE U₁ V₁ e₁).hom r) = (q.appLE U₂ V₂ e₂).hom (res Y hU r) :=
      fun hU hV e₁ e₂ r => by
        change (q.appLE _ _ e₁ ≫ X.presheaf.map (homOfLE hV).op) r =
          (Y.presheaf.map (homOfLE hU).op ≫ q.appLE _ _ e₂) r
        rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    exact (congrArg₂ (· * ·)
        (hnat (inf_le_left : (L.U (q.base x) ⊓ L.U (q.base y)) ⊓ L.U (q.base z) ≤
            L.U (q.base x) ⊓ L.U (q.base y))
          (inf_le_left : (q ⁻¹ᵁ L.U (q.base x) ⊓ q ⁻¹ᵁ L.U (q.base y)) ⊓ q ⁻¹ᵁ L.U (q.base z) ≤
            q ⁻¹ᵁ L.U (q.base x) ⊓ q ⁻¹ᵁ L.U (q.base y))
          le_rfl le_rfl (L.g (q.base x) (q.base y)).1)
        (hnat (inf_le_inf_right (L.U (q.base z)) inf_le_right)
          (inf_le_inf_right (q ⁻¹ᵁ L.U (q.base z)) inf_le_right)
          le_rfl le_rfl (L.g (q.base y) (q.base z)).1)).trans
      (h.trans (hnat (inf_le_inf_right (L.U (q.base z)) inf_le_left)
        (inf_le_inf_right (q ⁻¹ᵁ L.U (q.base z)) inf_le_left)
        le_rfl le_rfl (L.g (q.base x) (q.base z)).1).symm)

/-- The Picard set (isomorphism classes of invertible sheaves) of a scheme Y. -/
def PicardGroup (Y : Scheme.{u}) : Type u :=
  Quotient (LineBundleCocycle.setoid Y)

/-- Pullback of isomorphism classes of invertible sheaves along a morphism of schemes. -/
def PicardGroup.pullback {X Y : Scheme.{u}} (q : X ⟶ Y) : PicardGroup Y → PicardGroup X :=
  Quotient.map (LineBundleCocycle.pullback q) fun L₁ L₂ h => by
    rcases h with ⟨W, hW, h₁, h₂, t, ht⟩
    refine ⟨fun x => q ⁻¹ᵁ W (q.base x), fun x => hW (q.base x),
      fun x _ hx => h₁ (q.base x) hx,
      fun x _ hx => h₂ (q.base x) hx,
      fun x => Units.map (q.appLE (W (q.base x)) (q ⁻¹ᵁ W (q.base x)) le_rfl).hom.toMonoidHom
        (t (q.base x)),
      fun x y => ?_⟩
    have hq := congrArg
      (q.appLE (W (q.base x) ⊓ W (q.base y))
        (q ⁻¹ᵁ W (q.base x) ⊓ q ⁻¹ᵁ W (q.base y)) le_rfl).hom
      (ht (q.base x) (q.base y))
    rw [map_mul, map_mul] at hq
    have hnat : ∀ {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens} (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁)
        (e₁ : V₁ ≤ q ⁻¹ᵁ U₁) (e₂ : V₂ ≤ q ⁻¹ᵁ U₂) (r : Γ(Y, U₁)),
        res X hV ((q.appLE U₁ V₁ e₁).hom r) = (q.appLE U₂ V₂ e₂).hom (res Y hU r) :=
      fun hU hV e₁ e₂ r => by
        change (q.appLE _ _ e₁ ≫ X.presheaf.map (homOfLE hV).op) r =
          (Y.presheaf.map (homOfLE hU).op ≫ q.appLE _ _ e₂) r
        rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    exact (congrArg₂ (· * ·)
        (hnat (inf_le_left : W (q.base x) ⊓ W (q.base y) ≤ W (q.base x))
          (inf_le_left : q ⁻¹ᵁ W (q.base x) ⊓ q ⁻¹ᵁ W (q.base y) ≤ q ⁻¹ᵁ W (q.base x))
          le_rfl le_rfl (t (q.base x)).1)
        (hnat (inf_le_inf (h₁ (q.base x)) (h₁ (q.base y)))
          (inf_le_inf (fun _ hx => h₁ (q.base x) hx) (fun _ hy => h₁ (q.base y) hy))
          le_rfl le_rfl (L₁.g (q.base x) (q.base y)).1)).trans
      (hq.trans (congrArg₂ (· * ·)
        (hnat (inf_le_inf (h₂ (q.base x)) (h₂ (q.base y)))
          (inf_le_inf (fun _ hx => h₂ (q.base x) hx) (fun _ hy => h₂ (q.base y) hy))
          le_rfl le_rfl (L₂.g (q.base x) (q.base y)).1).symm
        (hnat (inf_le_right : W (q.base x) ⊓ W (q.base y) ≤ W (q.base y))
          (inf_le_right : q ⁻¹ᵁ W (q.base x) ⊓ q ⁻¹ᵁ W (q.base y) ≤ q ⁻¹ᵁ W (q.base y))
          le_rfl le_rfl (t (q.base y)).1).symm))

/-- The induced morphism X_{T'} -> X_T for a morphism u : T' -> T of S-schemes. -/
def pullbackMap {S X : Scheme.{u}} (f : X ⟶ S) {T' T : Over S} (u : T' ⟶ T) :
    pullback f T'.hom ⟶ pullback f T.hom :=
  pullback.lift (pullback.fst f T'.hom) (pullback.snd f T'.hom ≫ u.left)
    (by rw [Category.assoc, Over.w u, pullback.condition])

/-- The canonical morphism from the geometric fiber X x_S Spec K into X_T = X x_S T. -/
def fiberToPullback {S X : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ T.left) :
    pullback f (t ≫ T.hom) ⟶ pullback f T.hom :=
  pullback.lift (pullback.fst f (t ≫ T.hom)) (pullback.snd f (t ≫ T.hom) ≫ t)
    (by rw [Category.assoc, pullback.condition])

/-- Sum of orders of vanishing of the transition functions of a line bundle cocycle on an
integral locally Noetherian curve C (equals minus the degree of the line bundle). -/
def cocycleOrderSum (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (c : LineBundleCocycle C) (x₀ : C) : ℤ :=
  ∑ᶠ p : C,
    haveI : Nonempty ↑(c.U x₀ ⊓ c.U p) := by
      obtain ⟨z, hz⟩ :=
        PreirreducibleSpace.isPreirreducible_univ (X := C) _ _ (c.U x₀).isOpen (c.U p).isOpen
          ⟨x₀, Set.mem_univ _, c.mem_U x₀⟩ ⟨p, Set.mem_univ _, c.mem_U p⟩
      exact ⟨⟨z, hz.2⟩⟩
    C.ord (C.germToFunctionField (c.U x₀ ⊓ c.U p) (c.g x₀ p).1) p

/-- An invertible sheaf L on X_T has multidegree zero if its restriction to every irreducible
component C of every geometric fiber of X_T -> T has degree zero. -/
def HasMultidegreeZero {S X : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    (L : PicardGroup (pullback f T.hom)) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ T.left)
    (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C]
    (ι : C ⟶ pullback f (t ≫ T.hom)) [IsClosedImmersion ι],
    Set.range ι.base ∈ irreducibleComponents ↥(pullback f (t ≫ T.hom)) →
    ∀ (c : LineBundleCocycle C),
      Quotient.mk (LineBundleCocycle.setoid C) c =
        PicardGroup.pullback (ι ≫ fiberToPullback f T t) L →
      ∀ (x₀ : C), cocycleOrderSum C c x₀ = 0

/-- The naive relative multidegree-zero Picard presheaf on Over S. Its fppf sheafification
is the relative Picard functor Pic^0_{X/S} (the quotient by pullbacks from T is absorbed by
Zariski/fppf sheafification). -/
def picZeroPresheaf {S X : Scheme.{u}} (f : X ⟶ S) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := { L : PicardGroup (pullback f T.unop.hom) // HasMultidegreeZero f T.unop L }
  map {T T'} u := TypeCat.ofHom fun ⟨L, hL⟩ =>
    ⟨PicardGroup.pullback (pullbackMap f u.unop) L, by
      intro K _ _ t' C _ _ ι _ hι c hc x₀
      have hcomp : ∀ (s₁ s₂ : Spec (.of K) ⟶ S) (hs : s₁ = s₂)
          (g₁ : pullback f s₁ ⟶ pullback f T.unop.hom)
          (g₂ : pullback f s₂ ⟶ pullback f T.unop.hom),
          eqToHom (by rw [hs] : pullback f s₁ = pullback f s₂) ≫ g₂ = g₁ →
          ∀ (ι' : C ⟶ pullback f s₁) [IsClosedImmersion ι'],
            Set.range ι'.base ∈ irreducibleComponents ↥(pullback f s₁) →
            ∀ (c' : LineBundleCocycle C),
              Quotient.mk (LineBundleCocycle.setoid C) c' =
                PicardGroup.pullback (ι' ≫ g₁) L →
              (∀ (ι₂ : C ⟶ pullback f s₂) [IsClosedImmersion ι₂],
                Set.range ι₂.base ∈ irreducibleComponents ↥(pullback f s₂) →
                ∀ (c₂ : LineBundleCocycle C),
                  Quotient.mk (LineBundleCocycle.setoid C) c₂ =
                    PicardGroup.pullback (ι₂ ≫ g₂) L →
                  cocycleOrderSum C c₂ x₀ = 0) →
              cocycleOrderSum C c' x₀ = 0 := by
        rintro s₁ _ rfl g₁ g₂ hg ι' _ hι' c' hc' h2
        rw [eqToHom_refl, Category.id_comp] at hg
        subst hg
        exact h2 ι' hι' c' hc'
      have hs : t' ≫ T'.unop.hom = (t' ≫ u.unop.left) ≫ T.unop.hom := by
        rw [Category.assoc, Over.w u.unop]
      have hpb_comp : ∀ {A B D : Scheme.{u}} (p₁ : A ⟶ B) (p₂ : B ⟶ D) (M : PicardGroup D),
          PicardGroup.pullback p₁ (PicardGroup.pullback p₂ M) =
            PicardGroup.pullback (p₁ ≫ p₂) M := by
        intro A B D p₁ p₂ M
        refine Quotient.inductionOn M fun L₀ => Quotient.sound ?_
        refine ⟨fun a => (p₁ ≫ p₂) ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base a),
          fun a => L₀.mem_U ((p₁ ≫ p₂).base a),
          fun _ => le_rfl, fun _ => le_rfl, fun _ => 1, fun x y => ?_⟩
        simp only [Units.val_one, map_one, one_mul, mul_one]
        have hEq := Scheme.Hom.appLE_comp_appLE p₁ p₂
          (L₀.U ((p₁ ≫ p₂).base x) ⊓ L₀.U ((p₁ ≫ p₂).base y))
          (p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base x) ⊓ p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base y))
          (p₁ ⁻¹ᵁ p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base x) ⊓ p₁ ⁻¹ᵁ p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base y))
          le_rfl le_rfl
        exact congrArg
          (fun φ => (φ ≫ A.presheaf.map (homOfLE le_rfl).op)
            (L₀.g ((p₁ ≫ p₂).base x) ((p₁ ≫ p₂).base y)).1) hEq
      have heq_fst : ∀ {s₁ s₂ : Spec (.of K) ⟶ S} (h : s₁ = s₂),
          eqToHom (by rw [h] : pullback f s₁ = pullback f s₂) ≫ pullback.fst f s₂ =
            pullback.fst f s₁ := by
        rintro s₁ _ rfl; simp
      have heq_snd : ∀ {s₁ s₂ : Spec (.of K) ⟶ S} (h : s₁ = s₂),
          eqToHom (by rw [h] : pullback f s₁ = pullback f s₂) ≫ pullback.snd f s₂ =
            pullback.snd f s₁ := by
        rintro s₁ _ rfl; simp
      refine hcomp (t' ≫ T'.unop.hom) ((t' ≫ u.unop.left) ≫ T.unop.hom) hs
        (fiberToPullback f T'.unop t' ≫ pullbackMap f u.unop)
        (fiberToPullback f T.unop (t' ≫ u.unop.left)) ?_ ι hι c ?_
        (fun ι₂ _ hι₂ c₂ hc₂ => hL K (t' ≫ u.unop.left) C ι₂ hι₂ c₂ hc₂ x₀)
      · apply pullback.hom_ext
        · simp only [Category.assoc, fiberToPullback, pullbackMap, pullback.lift_fst]
          exact heq_fst hs
        · simp only [Category.assoc, fiberToPullback, pullbackMap, pullback.lift_snd,
            pullback.lift_snd_assoc]
          rw [← Category.assoc, heq_snd hs]
      · rw [hc, hpb_comp, Category.assoc]⟩
  map_id T := by
    apply ConcreteCategory.ext_apply
    rintro ⟨L, hL⟩
    apply Subtype.ext
    have hid : pullbackMap f (𝟙 T.unop) = 𝟙 (pullback f T.unop.hom) := by
      apply pullback.hom_ext <;> simp [pullbackMap]
    change PicardGroup.pullback (pullbackMap f (𝟙 T.unop)) L = L
    rw [hid]
    refine Quotient.inductionOn L fun L₀ => Quotient.sound ?_
    refine ⟨L₀.U, L₀.mem_U, fun _ => le_rfl, fun _ => le_rfl, fun _ => 1, fun x y => ?_⟩
    simp only [Units.val_one, map_one, one_mul, mul_one]
    change (Scheme.Hom.appLE (𝟙 (pullback f T.unop.hom)) (L₀.U x ⊓ L₀.U y) (L₀.U x ⊓ L₀.U y)
        le_rfl ≫
      (pullback f T.unop.hom).presheaf.map (homOfLE le_rfl).op) (L₀.g x y).1 =
      ((pullback f T.unop.hom).presheaf.map (homOfLE le_rfl).op) (L₀.g x y).1
    simp [Scheme.Hom.appLE, homOfLE_refl]
    change (𝟙 Γ(pullback f T.unop.hom, L₀.U x ⊓ L₀.U y) ≫
      (pullback f T.unop.hom).presheaf.map (𝟙 (op (L₀.U x ⊓ L₀.U y)))) (L₀.g x y).1 =
      (L₀.g x y).1
    simp
  map_comp {T₁ T₂ T₃} u v := by
    apply ConcreteCategory.ext_apply
    rintro ⟨L, hL⟩
    apply Subtype.ext
    have hcomp_map :
        pullbackMap f (v.unop ≫ u.unop) =
          pullbackMap f v.unop ≫ pullbackMap f u.unop := by
      apply pullback.hom_ext <;>
        simp [pullbackMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
          pullback.lift_snd_assoc]
    change PicardGroup.pullback (pullbackMap f (v.unop ≫ u.unop)) L =
      PicardGroup.pullback (pullbackMap f v.unop) (PicardGroup.pullback (pullbackMap f u.unop) L)
    rw [hcomp_map]
    let p₁ := pullbackMap f v.unop
    let p₂ := pullbackMap f u.unop
    refine Quotient.inductionOn L fun L₀ => Quotient.sound ?_
    refine ⟨fun a => (p₁ ≫ p₂) ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base a),
      fun a => L₀.mem_U ((p₁ ≫ p₂).base a), fun _ => le_rfl, fun _ => le_rfl, fun _ => 1,
      fun x y => ?_⟩
    simp only [Units.val_one, map_one, one_mul, mul_one]
    have hEq := (Scheme.Hom.appLE_comp_appLE p₁ p₂
      (L₀.U ((p₁ ≫ p₂).base x) ⊓ L₀.U ((p₁ ≫ p₂).base y))
      (p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base x) ⊓ p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base y))
      (p₁ ⁻¹ᵁ p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base x) ⊓ p₁ ⁻¹ᵁ p₂ ⁻¹ᵁ L₀.U ((p₁ ≫ p₂).base y))
      le_rfl le_rfl).symm
    exact congrArg
      (fun φ => (φ ≫ (pullback f T₃.unop.hom).presheaf.map (homOfLE le_rfl).op)
        (L₀.g ((p₁ ≫ p₂).base x) ((p₁ ≫ p₂).base y)).1) hEq

/-- The fppf sheafification of a presheaf P on Over S is representable by an S-scheme if and
only if there exist an S-scheme G and a locally bijective morphism P -> yoneda.obj G for the
fppf topology on Over S (which is subcanonical, so yoneda.obj G is already an fppf sheaf). -/
def IsPicZeroRepresentableByScheme {S X : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (G : Over S) (α : picZeroPresheaf f ⟶ yoneda.obj G),
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) α ∧
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) α

/-- For every semistable curve f : X -> S of genus g >= 0, is Pic^0_{X/S} representable by
a scheme over S (as claimed in Proposition 9.4/1 of Bosch-Lutkebohmert-Raynaud)? -/
theorem main :
    ∀ {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
      (g : ℕ), IsSemistableCurve f g → IsPicZeroRepresentableByScheme f := by
  sorry

end OMA.S_mo_194875
