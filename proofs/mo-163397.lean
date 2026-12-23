import OMAStatements.S_mo_163397

open CategoryTheory

namespace OMA.S_mo_163397

-- ============================================================================
-- Section 1: Test Bicategories
-- ============================================================================

section TestBicats

/-- Locally indiscrete bicategory with 2 objects (`Bool`) and unique 1- and 2-morphisms. -/
private def Indisc2 : Type := Bool

private local instance instCatIndisc2Hom : Category.{0, 0} PUnit where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance instBicatIndisc2 : Bicategory.{0, 0} Indisc2 where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  homCategory _ _ := instCatIndisc2Hom
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  leftUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }
  rightUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }

/-- Locally indiscrete 2-object bicategory `C_n` with `Hom false true = Fin n` and `Hom true false = PEmpty`. -/
private def ArrowN (_n : Nat) : Type := Bool

private def ArrowNHom (n : Nat) : ArrowN n → ArrowN n → Type
  | false, false => PUnit
  | false, true  => Fin n
  | true,  true  => PUnit
  | true,  false => PEmpty

private instance instCatArrowNHom (n : Nat) (a b : ArrowN n) : Category.{0, 0} (ArrowNHom n a b) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private instance instBicatArrowN (n : Nat) : Bicategory.{0, 0} (ArrowN n) where
  Hom := ArrowNHom n
  id a := match a with | false => PUnit.unit | true => PUnit.unit
  comp {a b c} f g :=
    match a, b, c, f, g with
    | false, false, false, _, _ => PUnit.unit
    | false, false, true,  _, x => x
    | false, true,  true,  x, _ => x
    | true,  true,  true,  _, _ => PUnit.unit
  homCategory := instCatArrowNHom n
  whiskerLeft _ _ _ _ := PUnit.unit
  whiskerRight _ _ := PUnit.unit
  associator _ _ _ := { hom := PUnit.unit, inv := PUnit.unit }
  leftUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }
  rightUnitor _ := { hom := PUnit.unit, inv := PUnit.unit }

end TestBicats

-- ============================================================================
-- Section 2: Equivalences for Indisc2 and ArrowN n
-- ============================================================================

section Equivs

private def pseudofunctorIndisc2Equiv (T : Type) [Bicategory.{0, 0} T] :
    Pseudofunctor T Indisc2 ≃ (T → Bool) where
  toFun F := F.obj
  invFun f :=
    let obj : T → Indisc2 := fun x => f x
    { obj := obj
      map := fun _ => PUnit.unit
      map₂ := fun _ => PUnit.unit
      mapId := fun _ => { hom := PUnit.unit, inv := PUnit.unit }
      mapComp := fun _ _ => { hom := PUnit.unit, inv := PUnit.unit } }
  left_inv F := by
    rcases F with ⟨⟨⟨⟨obj, map⟩, map₂⟩, _, _⟩, mid, mcomp, _, _, _, _, _⟩
    have hmap : @map = fun _ _ _ => PUnit.unit := by funext a b f; rfl
    subst hmap
    have hmap2 : @map₂ = fun _ _ _ _ _ => PUnit.unit := by funext a b f g η; rfl
    subst hmap2
    have hmid : mid = fun _ => { hom := PUnit.unit, inv := PUnit.unit } := by funext a; ext; rfl
    subst hmid
    have hmcomp : @mcomp = fun _ _ _ _ _ => { hom := PUnit.unit, inv := PUnit.unit } := by funext a b c f g; ext; rfl
    subst hmcomp
    rfl
  right_inv f := rfl

private def twoVarIndisc2Equiv :
    TwoVarPseudofunctor ArrowBicat ArrowBicat Indisc2 ≃ (Bool → Bool → Bool) where
  toFun F := F.obj
  invFun f :=
    let obj : ArrowBicat → ArrowBicat → Indisc2 := fun a b => f a b
    { obj := obj
      hor := fun a => (pseudofunctorIndisc2Equiv ArrowBicat).symm (fun b => f a b)
      ver := fun b => (pseudofunctorIndisc2Equiv ArrowBicat).symm (fun a => f a b)
      hor_obj := fun _ _ => rfl
      ver_obj := fun _ _ => rfl
      swap := fun _ _ => { hom := PUnit.unit, inv := PUnit.unit }
      swap_natural_left := by intros; rfl
      swap_natural_right := by intros; rfl
      swap_comp_left := by intros; rfl
      swap_comp_right := by intros; rfl }
  left_inv F := by
    cases F with
    | mk obj hor ver hor_obj ver_obj swap _ _ _ _ =>
      have hhor : hor = fun a => (pseudofunctorIndisc2Equiv ArrowBicat).symm (fun b => obj a b) := by
        funext a
        apply (pseudofunctorIndisc2Equiv ArrowBicat).injective
        funext b
        exact hor_obj a b
      have hver : ver = fun b => (pseudofunctorIndisc2Equiv ArrowBicat).symm (fun a => obj a b) := by
        funext b
        apply (pseudofunctorIndisc2Equiv ArrowBicat).injective
        funext a
        exact ver_obj a b
      subst hhor; subst hver
      have hswap : @swap = fun _ _ _ _ _ _ => { hom := PUnit.unit, inv := PUnit.unit } := by
        funext a a' b b' α β
        ext; rfl
      subst hswap
      rfl
  right_inv f := rfl

/-- Monotone functions `T → Bool` (respecting existence of 1-morphisms in `T`). -/
private def MonoBool (T : Type) [Bicategory.{0, 0} T] : Type :=
  { f : T → Bool // ∀ x y : T, Nonempty (x ⟶ y) → f x = true → f y = true }

/-- The set of crossing morphisms `(x, y, α)` for `f : MonoBool T`. -/
private def CrossMor {T : Type} [Bicategory.{0, 0} T] (f : MonoBool T) : Type :=
  Σ (x : T) (y : T), PLift (f.1 x = false ∧ f.1 y = true) × (x ⟶ y)

private def arrowNMap (n : Nat) {a b : Bool} (hmono : a = true → b = true)
    (k : a = false → b = true → Fin n) : ArrowNHom n a b :=
  match a, b, hmono, k with
  | false, false, _, _ => PUnit.unit
  | false, true,  _, k => k rfl rfl
  | true,  true,  _, _ => PUnit.unit
  | true,  false, h, _ => absurd (h rfl) (by decide)

private def pseudofunctorArrowNEquiv (T : Type) [Bicategory.{0, 0} T] (n : Nat) :
    Pseudofunctor T (ArrowN n) ≃ (Σ f : MonoBool T, CrossMor f → Fin n) where
  toFun F :=
    ⟨⟨F.obj, fun x y ⟨α⟩ hx => by
        cases hy : F.obj y with
        | true => rfl
        | false =>
          have h := F.map α
          rw [hx, hy] at h
          exact h.elim⟩,
     fun ⟨x, y, ⟨⟨hx, hy⟩, α⟩⟩ =>
        cast (congrArg₂ (ArrowNHom n) hx hy) (F.map α)⟩
  invFun p :=
    let obj : T → ArrowN n := p.1.1
    { obj := obj
      map := fun {x y} α => arrowNMap n (p.1.2 x y ⟨α⟩) (fun hx hy => p.2 ⟨x, y, ⟨⟨hx, hy⟩, α⟩⟩)
      map₂ := fun _ => PUnit.unit
      mapId := fun _ => { hom := PUnit.unit, inv := PUnit.unit }
      mapComp := fun _ _ => { hom := PUnit.unit, inv := PUnit.unit } }
  left_inv F := by
    have hpf_eq : ∀ (P₁ P₂ : Pseudofunctor T (ArrowN n)),
        P₁.obj = P₂.obj →
        (∀ (x y : T) (α : x ⟶ y), HEq (P₁.map α) (P₂.map α)) →
        P₁ = P₂ := by
      intro P₁ P₂ hobj' hmap'
      rcases P₁ with ⟨⟨⟨⟨obj₁, map₁⟩, map₂₁⟩, _, _⟩, mid₁, mcomp₁, _, _, _, _, _⟩
      rcases P₂ with ⟨⟨⟨⟨obj₂, map₂⟩, map₂₂⟩, _, _⟩, mid₂, mcomp₂, _, _, _, _, _⟩
      dsimp only at hobj' hmap'
      subst hobj'
      have hmap_eq : @map₁ = @map₂ := funext fun x => funext fun y => funext fun α => eq_of_heq (hmap' x y α)
      subst hmap_eq
      have hmap2_eq : @map₂₁ = @map₂₂ := by funext a b f g η; rfl
      subst hmap2_eq
      have hmid_eq : mid₁ = mid₂ := by funext a; ext; rfl
      subst hmid_eq
      have hmcomp_eq : @mcomp₁ = @mcomp₂ := by funext a b c f g; ext; rfl
      subst hmcomp_eq
      rfl
    apply hpf_eq
    · rfl
    · intro x y α
      dsimp only
      have haux : ∀ (a b : ArrowN n) (m : a ⟶ b) (hmono : a = true → b = true),
          HEq (arrowNMap n hmono (fun hx hy => cast (congrArg₂ (ArrowNHom n) hx hy) m)) m := by
        rintro a b m hmono
        cases a <;> cases b
        · cases m; exact HEq.rfl
        · exact HEq.rfl
        · exact m.elim
        · cases m; exact HEq.rfl
      exact haux (F.obj x) (F.obj y) (F.map α) _
  right_inv p := by
    rcases p with ⟨⟨f, hf⟩, g⟩
    have h1 : ∀ (hf' : ∀ x y : T, Nonempty (x ⟶ y) → f x = true → f y = true)
        (g' : CrossMor ⟨f, hf'⟩ → Fin n),
        (∀ x y (hx : f x = false) (hy : f y = true) (α : x ⟶ y),
          g' ⟨x, y, ⟨⟨hx, hy⟩, α⟩⟩ = g ⟨x, y, ⟨⟨hx, hy⟩, α⟩⟩) →
        (⟨⟨f, hf'⟩, g'⟩ : Σ m : MonoBool T, CrossMor m → Fin n) = ⟨⟨f, hf⟩, g⟩ := by
      intro hf' g' h
      have : hf' = hf := rfl
      subst this
      congr 1; funext ⟨x, y, ⟨⟨hx, hy⟩, α⟩⟩; exact h x y hx hy α
    apply h1
    intro x y hx hy α
    dsimp only
    have haux : ∀ (a b : Bool) (ha : a = false) (hb : b = true)
        (hmono : a = true → b = true) (k : a = false → b = true → Fin n),
        cast (congrArg₂ (ArrowNHom n) ha hb) (arrowNMap n hmono k) = k ha hb := by
      rintro _ _ rfl rfl _ _; rfl
    exact haux (f x) (f y) hx hy (hf x y ⟨α⟩) (fun hx' hy' => g ⟨x, y, ⟨⟨hx', hy'⟩, α⟩⟩)

/-- Explicit 4n² + 2 parameterization of `TwoVarPseudofunctor ArrowBicat ArrowBicat (ArrowN n)`. -/
private abbrev twoVarArrowNModel (n : Nat) : Type :=
  Fin 2 ⊕ (Fin 4 × Fin n × Fin n)

private def mkTwoVarArrowN (n : Nat) (obj : ArrowBicat → ArrowBicat → ArrowN n)
    (h0 : ArrowNHom n (obj false false) (obj false true))
    (h1 : ArrowNHom n (obj true false) (obj true true))
    (v0 : ArrowNHom n (obj false false) (obj true false))
    (v1 : ArrowNHom n (obj false true) (obj true true)) :
    TwoVarPseudofunctor ArrowBicat ArrowBicat (ArrowN n) where
  obj := obj
  hor := fun a => {
    obj := fun b => obj a b
    map := fun {x y} α =>
      match x, y, α with
      | false, false, _ => match obj a false with | false => PUnit.unit | true => PUnit.unit
      | true,  true,  _ => match obj a true  with | false => PUnit.unit | true => PUnit.unit
      | false, true,  _ => match a with | false => h0 | true => h1
    map₂ := fun _ => PUnit.unit
    mapId := fun _ => { hom := PUnit.unit, inv := PUnit.unit }
    mapComp := fun _ _ => { hom := PUnit.unit, inv := PUnit.unit }
  }
  ver := fun b => {
    obj := fun a => obj a b
    map := fun {x y} α =>
      match x, y, α with
      | false, false, _ => match obj false b with | false => PUnit.unit | true => PUnit.unit
      | true,  true,  _ => match obj true  b with | false => PUnit.unit | true => PUnit.unit
      | false, true,  _ => match b with | false => v0 | true => v1
    map₂ := fun _ => PUnit.unit
    mapId := fun _ => { hom := PUnit.unit, inv := PUnit.unit }
    mapComp := fun _ _ => { hom := PUnit.unit, inv := PUnit.unit }
  }
  hor_obj := fun _ _ => rfl
  ver_obj := fun _ _ => rfl
  swap := fun _ _ => { hom := PUnit.unit, inv := PUnit.unit }
  swap_natural_left := by intros; rfl
  swap_natural_right := by intros; rfl
  swap_comp_left := by intros; rfl
  swap_comp_right := by intros; rfl

private def fromArrowNModel (n : Nat) :
    twoVarArrowNModel n → TwoVarPseudofunctor ArrowBicat ArrowBicat (ArrowN n)
  | Sum.inl 0 => mkTwoVarArrowN n (fun _ _ => false) PUnit.unit PUnit.unit PUnit.unit PUnit.unit
  | Sum.inl 1 => mkTwoVarArrowN n (fun _ _ => true)  PUnit.unit PUnit.unit PUnit.unit PUnit.unit
  | Sum.inr (0, x, y) => mkTwoVarArrowN n (fun a b => a && b) PUnit.unit x PUnit.unit y
  | Sum.inr (1, x, y) => mkTwoVarArrowN n (fun a b => a || b) x PUnit.unit y PUnit.unit
  | Sum.inr (2, x, y) => mkTwoVarArrowN n (fun a _ => a)      PUnit.unit PUnit.unit x y
  | Sum.inr (3, x, y) => mkTwoVarArrowN n (fun _ b => b)      x y PUnit.unit PUnit.unit

private def twoVarArrowNEquiv (n : Nat) :
    TwoVarPseudofunctor ArrowBicat ArrowBicat (ArrowN n) ≃ twoVarArrowNModel n where
  toFun F :=
    match h00 : F.obj false false, h01 : F.obj false true,
          h10 : F.obj true false,  h11 : F.obj true true with
    | false, false, false, false => Sum.inl 0
    | true,  true,  true,  true  => Sum.inl 1
    | false, false, false, true  =>
      let x : Fin n := by
        have m := (F.hor true).map (show ArrowHom false true from PUnit.unit)
        rw [F.hor_obj true false, F.hor_obj true true, h10, h11] at m; exact m
      let y : Fin n := by
        have m := (F.ver true).map (show ArrowHom false true from PUnit.unit)
        rw [F.ver_obj false true, F.ver_obj true true, h01, h11] at m; exact m
      Sum.inr (0, x, y)
    | false, true,  true,  true  =>
      let x : Fin n := by
        have m := (F.hor false).map (show ArrowHom false true from PUnit.unit)
        rw [F.hor_obj false false, F.hor_obj false true, h00, h01] at m; exact m
      let y : Fin n := by
        have m := (F.ver false).map (show ArrowHom false true from PUnit.unit)
        rw [F.ver_obj false false, F.ver_obj true false, h00, h10] at m; exact m
      Sum.inr (1, x, y)
    | false, false, true,  true  =>
      let x : Fin n := by
        have m := (F.ver false).map (show ArrowHom false true from PUnit.unit)
        rw [F.ver_obj false false, F.ver_obj true false, h00, h10] at m; exact m
      let y : Fin n := by
        have m := (F.ver true).map (show ArrowHom false true from PUnit.unit)
        rw [F.ver_obj false true, F.ver_obj true true, h01, h11] at m; exact m
      Sum.inr (2, x, y)
    | false, true,  false, true  =>
      let x : Fin n := by
        have m := (F.hor false).map (show ArrowHom false true from PUnit.unit)
        rw [F.hor_obj false false, F.hor_obj false true, h00, h01] at m; exact m
      let y : Fin n := by
        have m := (F.hor true).map (show ArrowHom false true from PUnit.unit)
        rw [F.hor_obj true false, F.hor_obj true true, h10, h11] at m; exact m
      Sum.inr (3, x, y)
    | false, false, true,  false =>
      by have m := (F.hor true).map (show ArrowHom false true from PUnit.unit)
         rw [F.hor_obj true false, F.hor_obj true true, h10, h11] at m; exact m.elim
    | false, true,  false, false =>
      by have m := (F.ver true).map (show ArrowHom false true from PUnit.unit)
         rw [F.ver_obj false true, F.ver_obj true true, h01, h11] at m; exact m.elim
    | false, true,  true,  false =>
      by have m := (F.hor true).map (show ArrowHom false true from PUnit.unit)
         rw [F.hor_obj true false, F.hor_obj true true, h10, h11] at m; exact m.elim
    | true,  false, _,     _     =>
      by have m := (F.hor false).map (show ArrowHom false true from PUnit.unit)
         rw [F.hor_obj false false, F.hor_obj false true, h00, h01] at m; exact m.elim
    | true,  true,  false, _     =>
      by have m := (F.ver false).map (show ArrowHom false true from PUnit.unit)
         rw [F.ver_obj false false, F.ver_obj true false, h00, h10] at m; exact m.elim
    | true,  true,  true,  false =>
      by have m := (F.hor true).map (show ArrowHom false true from PUnit.unit)
         rw [F.hor_obj true false, F.hor_obj true true, h10, h11] at m; exact m.elim
  invFun := fromArrowNModel n
  left_inv F := by
    have hext : ∀ (F₁ F₂ : TwoVarPseudofunctor ArrowBicat ArrowBicat (ArrowN n)),
        F₁.obj = F₂.obj →
        (∀ a : Bool, HEq ((F₁.hor a).map (show ArrowHom false true from PUnit.unit))
                         ((F₂.hor a).map (show ArrowHom false true from PUnit.unit))) →
        (∀ b : Bool, HEq ((F₁.ver b).map (show ArrowHom false true from PUnit.unit))
                         ((F₂.ver b).map (show ArrowHom false true from PUnit.unit))) →
        F₁ = F₂ := by
      intro F₁ F₂ hobj hhor hver
      cases F₁ with
      | mk obj₁ hor₁ ver₁ ho₁ vo₁ sw₁ _ _ _ _ =>
        cases F₂ with
        | mk obj₂ hor₂ ver₂ ho₂ vo₂ sw₂ _ _ _ _ =>
          dsimp only at hobj hhor hver
          subst hobj
          have hpf_eq : ∀ (P₁ P₂ : Pseudofunctor ArrowBicat (ArrowN n)),
              P₁.obj = P₂.obj →
              HEq (P₁.map (show ArrowHom false true from PUnit.unit))
                  (P₂.map (show ArrowHom false true from PUnit.unit)) →
              P₁ = P₂ := by
            intro P₁ P₂ hobj' hmap'
            rcases P₁ with ⟨⟨⟨⟨obj₁, map₁⟩, map₂₁⟩, _, _⟩, mid₁, mcomp₁, _, _, _, _, _⟩
            rcases P₂ with ⟨⟨⟨⟨obj₂, map₂⟩, map₂₂⟩, _, _⟩, mid₂, mcomp₂, _, _, _, _, _⟩
            dsimp only at hobj' hmap'
            subst hobj'
            have hmap_eq : @map₁ = @map₂ := by
              have hdiag : ∀ (z : ArrowN n) (u v : z ⟶ z), u = v := by
                intro z u v; cases z <;> cases u <;> cases v <;> rfl
              funext x y α
              cases x <;> cases y
              · exact hdiag (obj₁ false) _ _
              · cases α; exact eq_of_heq hmap'
              · exact α.elim
              · exact hdiag (obj₁ true) _ _
            subst hmap_eq
            have hmap2_eq : @map₂₁ = @map₂₂ := by funext a b f g η; rfl
            subst hmap2_eq
            have hmid_eq : mid₁ = mid₂ := by funext a; ext; rfl
            subst hmid_eq
            have hmcomp_eq : @mcomp₁ = @mcomp₂ := by funext a b c f g; ext; rfl
            subst hmcomp_eq
            rfl
          have hheq : hor₁ = hor₂ := funext fun a =>
            hpf_eq _ _ (funext fun b => (ho₁ a b).trans (ho₂ a b).symm) (hhor a)
          have hveq : ver₁ = ver₂ := funext fun b =>
            hpf_eq _ _ (funext fun a => (vo₁ a b).trans (vo₂ a b).symm) (hver b)
          subst hheq; subst hveq
          have hsw : @sw₁ = @sw₂ := by
            funext a a' b b' α β
            ext; rfl
          subst hsw
          rfl
    have hpunit_heq : ∀ (x y : ArrowN n) (b : Bool), x = b → y = b → ∀ (m : x ⟶ y), HEq PUnit.unit m := by
      rintro x y b h1 h2 m; subst h1; subst h2; cases y <;> cases m <;> exact HEq.rfl
    dsimp only
    split
    · -- f f f f
      apply hext
      · funext a b; cases a <;> cases b <;> (simp [fromArrowNModel, mkTwoVarArrowN, *]; try rfl)
      · intro a; cases a
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.hor_obj false false]; assumption) (by rw [F.hor_obj false true]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.hor_obj true false]; assumption) (by rw [F.hor_obj true true]; assumption) _
      · intro b; cases b
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.ver_obj false false]; assumption) (by rw [F.ver_obj true false]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.ver_obj false true]; assumption) (by rw [F.ver_obj true true]; assumption) _
    · -- t t t t
      apply hext
      · funext a b; cases a <;> cases b <;> (simp [fromArrowNModel, mkTwoVarArrowN, *]; try rfl)
      · intro a; cases a
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.hor_obj false false]; assumption) (by rw [F.hor_obj false true]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.hor_obj true false]; assumption) (by rw [F.hor_obj true true]; assumption) _
      · intro b; cases b
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.ver_obj false false]; assumption) (by rw [F.ver_obj true false]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.ver_obj false true]; assumption) (by rw [F.ver_obj true true]; assumption) _
    · -- f f f t
      apply hext
      · funext a b; cases a <;> cases b <;> (simp [fromArrowNModel, mkTwoVarArrowN, *]; try rfl)
      · intro a; cases a
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.hor_obj false false]; assumption) (by rw [F.hor_obj false true]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.hor_obj true false; have h2 := F.hor_obj true true
          generalize (F.hor true).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
      · intro b; cases b
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.ver_obj false false]; assumption) (by rw [F.ver_obj true false]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.ver_obj false true; have h2 := F.ver_obj true true
          generalize (F.ver true).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
    · -- f t t t
      apply hext
      · funext a b; cases a <;> cases b <;> (simp [fromArrowNModel, mkTwoVarArrowN, *]; try rfl)
      · intro a; cases a
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.hor_obj false false; have h2 := F.hor_obj false true
          generalize (F.hor false).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.hor_obj true false]; assumption) (by rw [F.hor_obj true true]; assumption) _
      · intro b; cases b
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.ver_obj false false; have h2 := F.ver_obj true false
          generalize (F.ver false).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.ver_obj false true]; assumption) (by rw [F.ver_obj true true]; assumption) _
    · -- f f t t
      apply hext
      · funext a b; cases a <;> cases b <;> (simp [fromArrowNModel, mkTwoVarArrowN, *]; try rfl)
      · intro a; cases a
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.hor_obj false false]; assumption) (by rw [F.hor_obj false true]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.hor_obj true false]; assumption) (by rw [F.hor_obj true true]; assumption) _
      · intro b; cases b
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.ver_obj false false; have h2 := F.ver_obj true false
          generalize (F.ver false).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.ver_obj false true; have h2 := F.ver_obj true true
          generalize (F.ver true).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
    · -- f t f t
      apply hext
      · funext a b; cases a <;> cases b <;> (simp [fromArrowNModel, mkTwoVarArrowN, *]; try rfl)
      · intro a; cases a
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.hor_obj false false; have h2 := F.hor_obj false true
          generalize (F.hor false).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          have h1 := F.hor_obj true false; have h2 := F.hor_obj true true
          generalize (F.hor true).map (show ArrowHom false true from PUnit.unit) = m
          simp_all
      · intro b; cases b
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ false (by rw [F.ver_obj false false]; assumption) (by rw [F.ver_obj true false]; assumption) _
        · dsimp only [fromArrowNModel, mkTwoVarArrowN]
          exact hpunit_heq _ _ true (by rw [F.ver_obj false true]; assumption) (by rw [F.ver_obj true true]; assumption) _
    all_goals
      exfalso
      have hno : ∀ (x y : ArrowN n), x = true → y = false → (x ⟶ y) → False := by
        rintro _ _ rfl rfl m; exact m.elim
      first
      | exact hno _ _ (by rw [F.hor_obj true false]; assumption) (by rw [F.hor_obj true true]; assumption) ((F.hor true).map (show ArrowHom false true from PUnit.unit))
      | exact hno _ _ (by rw [F.hor_obj false false]; assumption) (by rw [F.hor_obj false true]; assumption) ((F.hor false).map (show ArrowHom false true from PUnit.unit))
      | exact hno _ _ (by rw [F.ver_obj false true]; assumption) (by rw [F.ver_obj true true]; assumption) ((F.ver true).map (show ArrowHom false true from PUnit.unit))
      | exact hno _ _ (by rw [F.ver_obj false false]; assumption) (by rw [F.ver_obj true false]; assumption) ((F.ver false).map (show ArrowHom false true from PUnit.unit))
  right_inv m := by
    rcases m with ⟨i, hi⟩ | ⟨⟨i, hi⟩, x, y⟩
    · match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    · match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl

end Equivs

-- ============================================================================
-- Section 3: Pure Fin / List Cardinality & Poset Obstruction
-- ============================================================================

section Obstruction

private lemma fin_pigeonhole {m : Nat} (f : Fin (m + 1) → Fin m) :
    ∃ i j : Fin (m + 1), i.val < j.val ∧ f i = f j := by
  induction m with
  | zero => exact absurd (f ⟨0, Nat.zero_lt_one⟩).isLt (Nat.not_lt_zero _)
  | succ m ih =>
    by_cases hlast : ∃ i : Fin (m + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨m + 1, Nat.lt_succ_self _⟩
    · rcases hlast with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨m + 1, Nat.lt_succ_self _⟩, i.isLt, hi⟩
    · let lastVal := f ⟨m + 1, Nat.lt_succ_self _⟩
      let shrink : Fin (m + 1) → Fin m := fun i =>
        let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : v.val < lastVal.val then ⟨v.val, by omega⟩
        else ⟨v.val - 1, by
          have hne : v ≠ lastVal := fun he => hlast ⟨i, he⟩
          have hgt : lastVal.val < v.val := by
            have := Fin.val_ne_of_ne hne; omega
          omega⟩
      obtain ⟨i, j, hij, heq⟩ := ih shrink
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hij, ?_⟩
      have hne_i : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ lastVal := fun he => hlast ⟨i, he⟩
      have hne_j : f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ≠ lastVal := fun he => hlast ⟨j, he⟩
      dsimp only [shrink] at heq
      apply Fin.ext
      split at heq <;> split at heq
      · have h1 := congrArg Fin.val heq; exact h1
      · have h1 := congrArg Fin.val heq; dsimp only at h1
        have h2 := Fin.val_ne_of_ne hne_j; omega
      · have h1 := congrArg Fin.val heq; dsimp only at h1
        have h2 := Fin.val_ne_of_ne hne_i; omega
      · have h1 := congrArg Fin.val heq; dsimp only at h1
        have h2 := Fin.val_ne_of_ne hne_i
        have h3 := Fin.val_ne_of_ne hne_j; omega

private lemma fin_le_of_inj {a b : Nat} (f : Fin a → Fin b) (hf : Function.Injective f) : a ≤ b := by
  by_contra hgt
  have hlt : b + 1 ≤ a := by omega
  obtain ⟨i, j, hij, heq⟩ := fin_pigeonhole (fun t : Fin (b + 1) => f ⟨t.val, Nat.lt_of_lt_of_le t.isLt hlt⟩)
  have h1 := congrArg Fin.val (hf heq)
  dsimp only at h1
  omega

private def encodeBool : ∀ k, (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, f =>
    let r := encodeBool k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0
    ⟨r.val * 2 + b, by
      have hr := r.isLt
      have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      dsimp only [b]; cases f ⟨k, Nat.lt_succ_self k⟩ <;> simp <;> omega⟩

private def decodeBool : ∀ k, Fin (2 ^ k) → (Fin k → Bool)
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | k + 1, n, i =>
    if h : i.val < k then
      decodeBool k ⟨n.val / 2, by
        have hn := n.isLt; have := Nat.pow_succ 2 k; omega⟩ ⟨i.val, h⟩
    else
      decide (n.val % 2 = 1)

private lemma decodeBool_encodeBool (k : Nat) (f : Fin k → Bool) :
    decodeBool k (encodeBool k f) = f := by
  induction k with
  | zero => funext i; exact absurd i.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    funext i
    dsimp only [encodeBool, decodeBool]
    by_cases hi : i.val < k
    · rw [dif_pos hi]
      have hdiv : ((encodeBool k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val * 2 +
          (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0)) / 2 =
          (encodeBool k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by
        by_cases hfk : f ⟨k, Nat.lt_succ_self k⟩ = true <;> (simp [hfk]; try omega)
      have h1 : decodeBool k ⟨((encodeBool k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val * 2 +
          (if f ⟨k, Nat.lt_succ_self k⟩ then 1 else 0)) / 2, by
          have := (encodeBool k fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
          by_cases hfk : f ⟨k, Nat.lt_succ_self k⟩ = true <;> (simp [hfk]; try omega)⟩ ⟨i.val, hi⟩ =
          decodeBool k (encodeBool k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) ⟨i.val, hi⟩ :=
        congrFun (congrArg (decodeBool k) (Fin.ext hdiv)) ⟨i.val, hi⟩
      rw [h1, ih]
    · rw [dif_neg hi]
      have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      subst hik
      by_cases hfk : f ⟨k, Nat.lt_succ_self k⟩ = true
      · simp [hfk]
      · have hfk' : f ⟨k, Nat.lt_succ_self k⟩ = false := Bool.eq_false_iff.mpr hfk
        simp [hfk']

private lemma encodeBool_inj (k : Nat) : Function.Injective (encodeBool k) := fun a b h => by
  rw [← decodeBool_encodeBool k a, ← decodeBool_encodeBool k b, h]

private def equivBool2Fin16 : (Bool → Bool → Bool) ≃ Fin 16 :=
  { toFun := fun f => encodeBool 4 (fun i => match i.val with
      | 0 => f false false | 1 => f false true | 2 => f true false | _ => f true true)
    invFun := fun n a b =>
      let g := decodeBool 4 n
      match a, b with
      | false, false => g ⟨0, by decide⟩
      | false, true  => g ⟨1, by decide⟩
      | true,  false => g ⟨2, by decide⟩
      | true,  true  => g ⟨3, by decide⟩
    left_inv := fun f => by
      funext a b
      dsimp only
      rw [decodeBool_encodeBool]
      cases a <;> cases b <;> rfl
    right_inv := fun n => by
      have h : ∀ (x : Fin 16), encodeBool 4 (decodeBool 4 x) = x := by decide
      have heq : (fun i : Fin 4 => match i.val with
          | 0 => decodeBool 4 n ⟨0, by decide⟩
          | 1 => decodeBool 4 n ⟨1, by decide⟩
          | 2 => decodeBool 4 n ⟨2, by decide⟩
          | _ => decodeBool 4 n ⟨3, by decide⟩) = decodeBool 4 n := by
        funext ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
      dsimp only
      rw [heq, h n] }

private def equivModelFin (n : Nat) : twoVarArrowNModel n ≃ Fin (4 * n * n + 2) where
  toFun
    | Sum.inl ⟨i, hi⟩ => ⟨i, by omega⟩
    | Sum.inr (⟨i, hi⟩, ⟨x, hx⟩, ⟨y, hy⟩) => ⟨2 + (i * n + x) * n + y, by
        have h1 : i * n + x < 4 * n :=
          calc i * n + x < i * n + n := Nat.add_lt_add_left hx _
            _ = (i + 1) * n := (Nat.succ_mul i n).symm
            _ ≤ 4 * n := Nat.mul_le_mul_right n hi
        have h2 : (i * n + x) * n + y < 4 * n * n :=
          calc (i * n + x) * n + y < (i * n + x) * n + n := Nat.add_lt_add_left hy _
            _ = (i * n + x + 1) * n := (Nat.succ_mul _ n).symm
            _ ≤ 4 * n * n := Nat.mul_le_mul_right n h1
        omega⟩
  invFun := fun ⟨k, hk⟩ =>
    if h2 : k < 2 then Sum.inl ⟨k, h2⟩
    else
      let r := k - 2
      have hn : 0 < n := by
        by_contra h0
        obtain rfl : n = 0 := by omega
        simp only [Nat.mul_zero, Nat.zero_add] at hk
        exact h2 hk
      let y := r % n
      let q := r / n
      let x := q % n
      let i := q / n
      Sum.inr (⟨i, by
        have hq : q < 4 * n := by
          have : r < 4 * n * n := by omega
          exact (Nat.div_lt_iff_lt_mul hn).mpr this
        exact (Nat.div_lt_iff_lt_mul hn).mpr hq⟩,
        ⟨x, Nat.mod_lt _ hn⟩, ⟨y, Nat.mod_lt _ hn⟩)
  left_inv := fun m => by
    rcases m with ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
    · dsimp only; rw [dif_pos hi]
    · have hn : 0 < n := by omega
      have hnot2 : ¬ 2 + (i * n + x) * n + y < 2 := by omega
      dsimp only
      rw [dif_neg hnot2]
      have hr : 2 + (i * n + x) * n + y - 2 = (i * n + x) * n + y := by omega
      have hy_eq : ((i * n + x) * n + y) % n = y := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hy]
      have hq_eq : ((i * n + x) * n + y) / n = i * n + x := by
        rw [Nat.mul_comm _ n, Nat.mul_add_div hn, Nat.div_eq_of_lt hy, Nat.add_zero]
      have hx_eq : (i * n + x) % n = x := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx]
      have hi_eq : (i * n + x) / n = i := by
        rw [Nat.mul_comm i n, Nat.mul_add_div hn, Nat.div_eq_of_lt hx, Nat.add_zero]
      congr 1; apply Prod.ext
      · apply Fin.ext; dsimp only; rw [hr, hq_eq, hi_eq]
      · apply Prod.ext
        · apply Fin.ext; dsimp only; rw [hr, hq_eq, hx_eq]
        · apply Fin.ext; dsimp only; rw [hr, hy_eq]
  right_inv := fun ⟨k, hk⟩ => by
    dsimp only
    by_cases h2 : k < 2
    · rw [dif_pos h2]
    · rw [dif_neg h2]
      apply Fin.ext; dsimp only
      have h1 : (k - 2) / n / n * n + (k - 2) / n % n = (k - 2) / n := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod ((k - 2) / n) n
      have h2' : (k - 2) / n * n + (k - 2) % n = k - 2 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (k - 2) n
      rw [h1, Nat.add_assoc, h2']; omega

/-- If `e : (T → Bool) ≃ Fin 16`, then `T ≃ Fin 4`. -/
private lemma equiv_fin4_of_pow2 (T : Type) (e : (T → Bool) ≃ Fin 16) : Nonempty (T ≃ Fin 4) := by
  classical
  -- First, T cannot have 5 distinct elements (else Fin 32 injects into Fin 16)
  have hno5 : ¬ ∃ f : Fin 5 → T, Function.Injective f := by
    rintro ⟨f, hf⟩
    let inj : Fin 32 → Fin 16 := fun k =>
      e (fun t => if h : ∃ i : Fin 5, f i = t then decodeBool 5 k (Classical.choose h) else false)
    have hinj : Function.Injective inj := by
      intro k₁ k₂ heq
      have hfun := e.injective heq
      have hdec : decodeBool 5 k₁ = decodeBool 5 k₂ := by
        funext i
        have h := congrFun hfun (f i)
        have hex : ∃ j : Fin 5, f j = f i := ⟨i, rfl⟩
        rw [dif_pos hex, dif_pos hex] at h
        have hc : Classical.choose hex = i := hf (Classical.choose_spec hex)
        rwa [hc] at h
      have h5 : ∀ x : Fin 32, encodeBool 5 (decodeBool 5 x) = x := by decide
      rw [← h5 k₁, ← h5 k₂, hdec]
    have := fin_le_of_inj inj hinj
    omega
  -- Find a maximal injective f : Fin k → T (k ≤ 4); it must be surjective!
  have hex_bij : ∃ (k : Nat) (f : Fin k → T), Function.Injective f ∧ Function.Surjective f ∧ k ≤ 4 := by
    by_cases h4 : ∃ f : Fin 4 → T, Function.Injective f
    · rcases h4 with ⟨f, hf⟩
      refine ⟨4, f, hf, fun t => ?_, Nat.le_refl 4⟩
      by_contra hnot
      apply hno5
      refine ⟨fun i => if h : i.val < 4 then f ⟨i.val, h⟩ else t, fun i j hij => ?_⟩
      dsimp only at hij
      by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
      · rw [dif_pos hi, dif_pos hj] at hij
        have h := congrArg Fin.val (hf hij); exact Fin.ext h
      · rw [dif_pos hi, dif_neg hj] at hij; exact absurd ⟨⟨i.val, hi⟩, hij⟩ hnot
      · rw [dif_neg hi, dif_pos hj] at hij; exact absurd ⟨⟨j.val, hj⟩, hij.symm⟩ hnot
      · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    · by_cases h3 : ∃ f : Fin 3 → T, Function.Injective f
      · rcases h3 with ⟨f, hf⟩
        refine ⟨3, f, hf, fun t => ?_, by omega⟩
        by_contra hnot
        apply h4
        refine ⟨fun i => if h : i.val < 3 then f ⟨i.val, h⟩ else t, fun i j hij => ?_⟩
        dsimp only at hij
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
        · rw [dif_pos hi, dif_pos hj] at hij; have h := congrArg Fin.val (hf hij); exact Fin.ext h
        · rw [dif_pos hi, dif_neg hj] at hij; exact absurd ⟨⟨i.val, hi⟩, hij⟩ hnot
        · rw [dif_neg hi, dif_pos hj] at hij; exact absurd ⟨⟨j.val, hj⟩, hij.symm⟩ hnot
        · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
      · by_cases h2 : ∃ f : Fin 2 → T, Function.Injective f
        · rcases h2 with ⟨f, hf⟩
          refine ⟨2, f, hf, fun t => ?_, by omega⟩
          by_contra hnot
          apply h3
          refine ⟨fun i => if h : i.val < 2 then f ⟨i.val, h⟩ else t, fun i j hij => ?_⟩
          dsimp only at hij
          by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
          · rw [dif_pos hi, dif_pos hj] at hij; have h := congrArg Fin.val (hf hij); exact Fin.ext h
          · rw [dif_pos hi, dif_neg hj] at hij; exact absurd ⟨⟨i.val, hi⟩, hij⟩ hnot
          · rw [dif_neg hi, dif_pos hj] at hij; exact absurd ⟨⟨j.val, hj⟩, hij.symm⟩ hnot
          · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
        · by_cases h1 : ∃ f : Fin 1 → T, Function.Injective f
          · rcases h1 with ⟨f, hf⟩
            refine ⟨1, f, hf, fun t => ?_, by omega⟩
            by_contra hnot
            apply h2
            refine ⟨fun i => if h : i.val < 1 then f ⟨i.val, h⟩ else t, fun i j hij => ?_⟩
            dsimp only at hij
            by_cases hi : i.val < 1 <;> by_cases hj : j.val < 1
            · rw [dif_pos hi, dif_pos hj] at hij; have h := congrArg Fin.val (hf hij); exact Fin.ext h
            · rw [dif_pos hi, dif_neg hj] at hij; exact absurd ⟨⟨i.val, hi⟩, hij⟩ hnot
            · rw [dif_neg hi, dif_pos hj] at hij; exact absurd ⟨⟨j.val, hj⟩, hij.symm⟩ hnot
            · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
          · refine ⟨0, fun i => absurd i.isLt (Nat.not_lt_zero _), fun i => absurd i.isLt (Nat.not_lt_zero _),
              fun t => absurd ⟨fun _ => t, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩ h1,
              Nat.zero_le 4⟩
  rcases hex_bij with ⟨k, f, hf_inj, hf_surj, hk4⟩
  have hk_eq : k = 4 := by
    by_contra hne
    have hlt : 2 ^ k < 16 := by
      match k, hk4, hne with
      | 0, _, _ => decide
      | 1, _, _ => decide
      | 2, _, _ => decide
      | 3, _, _ => decide
      | 4, _, h => exact absurd rfl h
    -- Fin 16 ≃ (T → Bool) injects into Fin (2 ^ k)
    let inj : Fin 16 → Fin (2 ^ k) := fun n => encodeBool k (fun i => e.symm n (f i))
    have hinj : Function.Injective inj := by
      intro n₁ n₂ heq
      have h1 := encodeBool_inj k heq
      apply e.symm.injective
      funext t
      rcases hf_surj t with ⟨i, rfl⟩
      exact congrFun h1 i
    have := fin_le_of_inj inj hinj
    omega
  subst hk_eq
  exact ⟨(Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

private lemma decodeBool_4_0 (i : Fin 4) : decodeBool 4 ⟨0, by decide⟩ i = false := by
  revert i; decide

private lemma decodeBool_4_15 (i : Fin 4) : decodeBool 4 ⟨15, by decide⟩ i = true := by
  revert i; decide

private def checkRelOf (rel : Fin 4 → Fin 4 → Bool) : Bool :=
  let isTrans := (List.finRange 4).all fun i => (List.finRange 4).all fun j => (List.finRange 4).all fun k =>
    !(rel i j && rel j k && !rel i k)
  if !isTrans then true
  else
    let ml := (List.finRange 16).filter fun c =>
      let f := decodeBool 4 c
      (List.finRange 4).all fun i => (List.finRange 4).all fun j => !(rel i j && f i && !f j)
    if ml.length != 6 then true
    else
      !(ml.all fun c =>
        if c == ⟨0, by decide⟩ || c == ⟨15, by decide⟩ then true
        else
          let cc := ((List.finRange 4).flatMap fun i =>
            (List.finRange 4).filter fun j => rel i j && !decodeBool 4 c i && decodeBool 4 c j).length
          1 ≤ cc && cc ≤ 2)

private def checkRel (m : Fin (2 ^ 12)) : Bool :=
  checkRelOf fun i j =>
    if i = j then true
    else
      let idx := if j.val < i.val then i.val * 3 + j.val else i.val * 3 + (j.val - 1)
      decodeBool 12 m ⟨idx, by dsimp only [idx]; split <;> have := i.isLt <;> have := j.isLt <;> omega⟩

private theorem checkRel_all_grid : ∀ a b c : Fin 16,
    checkRel ⟨a.val * 256 + b.val * 16 + c.val, by have := a.isLt; have := b.isLt; have := c.isLt; omega⟩ = true := by
  decide +kernel

private theorem checkRel_all (m : Fin (2 ^ 12)) : checkRel m = true := by
  have h := checkRel_all_grid
    ⟨m.val / 256, by have := m.isLt; omega⟩
    ⟨(m.val / 16) % 16, Nat.mod_lt _ (by decide)⟩
    ⟨m.val % 16, Nat.mod_lt _ (by decide)⟩
  have heq : (⟨m.val / 256 * 256 + (m.val / 16) % 16 * 16 + m.val % 16, by have := m.isLt; omega⟩ : Fin (2 ^ 12)) = m := by
    apply Fin.ext; dsimp only; omega
  rwa [heq] at h

set_option maxHeartbeats 2000000 in
private lemma no_representing_bicat (T : Type) [Bicategory.{0, 0} T]
    (hrep : ∀ (C : Type) [Bicategory.{0, 0} C],
      Nonempty (Pseudofunctor T C ≃ TwoVarPseudofunctor ArrowBicat ArrowBicat C)) : False := by
  classical
  -- Step 1: T ≃ Fin 4 from Indisc2
  obtain ⟨eInd⟩ := hrep Indisc2
  have eTBool : (T → Bool) ≃ Fin 16 :=
    (pseudofunctorIndisc2Equiv T).symm.trans (eInd.trans (twoVarIndisc2Equiv.trans equivBool2Fin16))
  obtain ⟨eT⟩ := equiv_fin4_of_pow2 T eTBool
  -- Step 2: Count (Σ f : MonoBool T, CrossMor f → Fin n) ≃ Fin (4 * n * n + 2)
  have hcount : ∀ n : Nat,
      Nonempty ((Σ f : MonoBool T, CrossMor f → Fin n) ≃ Fin (4 * n * n + 2)) := fun n => by
    obtain ⟨e⟩ := hrep (ArrowN n)
    exact ⟨(pseudofunctorArrowNEquiv T n).symm.trans (e.trans ((twoVarArrowNEquiv n).trans (equivModelFin n)))⟩
  -- Define R : Fin 4 → Fin 4 → Bool
  let R : Fin 4 → Fin 4 → Bool := fun i j => decide (Nonempty (eT.symm i ⟶ eT.symm j))
  -- List all 16 functions Fin 4 → Bool via decodeBool 4
  let allFin16 : List (Fin 16) := List.finRange 16
  let monoList : List (Fin 16) := allFin16.filter fun c =>
    let f := decodeBool 4 c
    (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
      !(R i j && f i && !f j)
  -- Every f : MonoBool T corresponds to a unique c ∈ monoList!
  have hmem_mono : ∀ c : Fin 16, c ∈ monoList ↔
      ∀ i j : Fin 4, R i j = true → decodeBool 4 c i = true → decodeBool 4 c j = true := by
    intro c
    simp only [monoList, List.mem_filter, allFin16, List.mem_finRange, true_and, List.all_eq_true]
    constructor
    · intro h i j hR hi
      have := h i trivial j trivial
      cases hj : decodeBool 4 c j <;> simp_all
    · intro h i _ j _
      cases hR : R i j <;> cases hi : decodeBool 4 c i <;> cases hj : decodeBool 4 c j <;> simp
      exact absurd (h i j hR hi) (by rw [hj]; decide)
  -- From n = 1, monoList.length = 6!
  have hmono_len : monoList.length = 6 := by
    obtain ⟨e1⟩ := hcount 1
    -- Bijection between MonoBool T and Fin monoList.length
    have hnd : monoList.Nodup := List.Pairwise.filter _ (List.nodup_finRange 16)
    let toL : MonoBool T → Fin monoList.length := fun f =>
      let c := encodeBool 4 (fun i => f.1 (eT.symm i))
      have hc : c ∈ monoList := (hmem_mono c).mpr fun i j hR hi => by
        rw [decodeBool_encodeBool] at hi ⊢
        simp only [R, decide_eq_true_eq] at hR
        exact f.2 _ _ hR hi
      ⟨monoList.idxOf c, List.idxOf_lt_length_of_mem hc⟩
    let fromL : Fin monoList.length → MonoBool T := fun idx =>
      let c := monoList[idx.val]
      ⟨fun t => decodeBool 4 c (eT t), fun x y hxy hx => by
        have hc : c ∈ monoList := List.getElem_mem idx.isLt
        have h := (hmem_mono c).mp hc (eT x) (eT y)
        simp only [R, Equiv.symm_apply_apply, decide_eq_true_eq] at h
        exact h hxy hx⟩
    have h1 : ∀ f, fromL (toL f) = f := fun f => by
      apply Subtype.ext; funext t
      dsimp only [toL, fromL]
      rw [List.getElem_idxOf, decodeBool_encodeBool, Equiv.symm_apply_apply]
    have h2 : ∀ idx, toL (fromL idx) = idx := fun idx => by
      apply Fin.ext; dsimp only [toL, fromL]
      have hdec : (fun i => decodeBool 4 monoList[idx.val] (eT (eT.symm i))) = decodeBool 4 monoList[idx.val] := by
        funext i; rw [Equiv.apply_symm_apply]
      have h16 : ∀ x : Fin 16, encodeBool 4 (decodeBool 4 x) = x := by decide
      rw [hdec, h16]
      have hlt : List.idxOf monoList[idx.val] monoList < monoList.length :=
        List.idxOf_lt_length_iff.mpr (List.getElem_mem idx.isLt)
      have hget : monoList[List.idxOf monoList[idx.val] monoList]'hlt = monoList[idx.val] :=
        List.getElem_idxOf hlt
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact List.pairwise_iff_getElem.mp hnd _ _ hlt idx.isLt h hget
      · exact List.pairwise_iff_getElem.mp hnd _ _ idx.isLt hlt h hget.symm
    -- Also (Σ f : MonoBool T, CrossMor f → Fin 1) ≃ MonoBool T
    have e1' : Fin monoList.length ≃ Fin 6 :=
      { toFun := fun idx => e1 ⟨fromL idx, fun _ => ⟨0, by decide⟩⟩
        invFun := fun k => toL (e1.symm k).1
        left_inv := fun idx => by dsimp only; rw [Equiv.symm_apply_apply, h2]
        right_inv := fun k => by
          dsimp only
          have : (⟨fromL (toL (e1.symm k).1), fun _ => ⟨0, by decide⟩⟩ : Σ f : MonoBool T, CrossMor f → Fin 1) = e1.symm k := by
            rcases e1.symm k with ⟨f, g⟩
            dsimp only
            rw [h1]
            congr 1; funext x; apply Fin.ext; have := (g x).isLt; omega
          rw [this, Equiv.apply_symm_apply] }
    exact Nat.le_antisymm (fin_le_of_inj e1' e1'.injective) (fin_le_of_inj e1'.symm e1'.symm.injective)
  -- Helper: number of crossing pairs in R for a given c : Fin 16
  let crossCount (c : Fin 16) : Nat :=
    let f := decodeBool 4 c
    ((List.finRange 4).flatMap fun i =>
      (List.finRange 4).filter fun j => R i j && !f i && f j).length
  -- Step 3: Show that for every non-constant c ∈ monoList, 1 ≤ crossCount c ≤ 2!
  -- Actually, even better:
  -- For any f : MonoBool T, if CrossMor f has ≥ 3 distinct elements, then for n = 2,
  -- (CrossMor f → Fin 2) has ≥ 8 elements, and wait: we can bound crossCount c ≤ 2 directly
  -- by checking:
  -- (a) At n = 0: only the 2 constant functions in monoList have CrossMor = ∅!
  --     So EVERY non-constant c ∈ monoList has crossCount c ≥ 1!
  have hcross_ge1 : ∀ c ∈ monoList, c ≠ ⟨0, by decide⟩ → c ≠ ⟨15, by decide⟩ → 1 ≤ crossCount c := by
    intro c hc hne0 hne15
    by_contra h0
    have h0' : crossCount c = 0 := by omega
    -- Then CrossMor (fromMono c) is EMPTY, so we get 3 distinct elements in (Σ f, CrossMor f → Fin 0) ≃ Fin 2!
    obtain ⟨e0⟩ := hcount 0
    let mkM : ∀ x ∈ monoList, MonoBool T := fun x hx =>
      ⟨fun t => decodeBool 4 x (eT t), fun a b hab ha => by
        have h := (hmem_mono x).mp hx (eT a) (eT b)
        simp only [R, Equiv.symm_apply_apply, decide_eq_true_eq] at h
        exact h hab ha⟩
    have hc0 : ⟨0, by decide⟩ ∈ monoList := (hmem_mono _).mpr fun i j _ hi => by
      rw [decodeBool_4_0] at hi; cases hi
    have hc15 : ⟨15, by decide⟩ ∈ monoList := (hmem_mono _).mpr fun i j _ _ =>
      decodeBool_4_15 j
    let g0 : Fin 3 → Σ f : MonoBool T, CrossMor f → Fin 0 := fun k =>
      match k.val with
      | 0 => ⟨mkM ⟨0, by decide⟩ hc0, fun ⟨_, y, ⟨⟨_, hy⟩, _⟩⟩ => by
          dsimp only [mkM] at hy; rw [decodeBool_4_0] at hy; cases hy⟩
      | 1 => ⟨mkM ⟨15, by decide⟩ hc15, fun ⟨x, _, ⟨⟨hx, _⟩, _⟩⟩ => by
          dsimp only [mkM] at hx; rw [decodeBool_4_15] at hx; cases hx⟩
      | _ => ⟨mkM c hc, fun ⟨x, y, ⟨⟨hx, hy⟩, α⟩⟩ => by
          exfalso
          have hmem : eT y ∈ (List.finRange 4).flatMap (fun i =>
              (List.finRange 4).filter fun j => R i j && !decodeBool 4 c i && decodeBool 4 c j) := by
            rw [List.mem_flatMap]
            refine ⟨eT x, List.mem_finRange _, ?_⟩
            rw [List.mem_filter]
            refine ⟨List.mem_finRange _, ?_⟩
            have hR : R (eT x) (eT y) = true := by simp [R, Equiv.symm_apply_apply]; exact ⟨α⟩
            simp [hR]; exact ⟨hx, hy⟩
          have hpos : 0 < crossCount c := List.length_pos_of_mem hmem
          omega⟩
    have hginj : Function.Injective g0 := by
      intro k₁ k₂ heq
      have hfst : (g0 k₁).1 = (g0 k₂).1 := congrArg Sigma.fst heq
      have henc : ∀ x hx y hy, mkM x hx = mkM y hy → x = y := fun x hx y hy h => by
        have hdec : decodeBool 4 x = decodeBool 4 y := by
          funext i; have := congrFun (congrArg Subtype.val h) (eT.symm i)
          simpa [mkM, Equiv.apply_symm_apply] using this
        have h16 : ∀ z : Fin 16, encodeBool 4 (decodeBool 4 z) = z := by decide
        rw [← h16 x, ← h16 y, hdec]
      rcases k₁ with ⟨a, ha⟩; rcases k₂ with ⟨b, hb⟩
      match a, ha, b, hb with
      | 0, _, 0, _ => rfl | 1, _, 1, _ => rfl | 2, _, 2, _ => rfl
      | 0, _, 1, _ => exact absurd (henc _ hc0 _ hc15 hfst) (by decide)
      | 1, _, 0, _ => exact absurd (henc _ hc15 _ hc0 hfst) (by decide)
      | 0, _, 2, _ => exact absurd (henc _ hc0 _ hc hfst).symm hne0
      | 2, _, 0, _ => exact absurd (henc _ hc _ hc0 hfst) hne0
      | 1, _, 2, _ => exact absurd (henc _ hc15 _ hc hfst).symm hne15
      | 2, _, 1, _ => exact absurd (henc _ hc _ hc15 hfst) hne15
    have := fin_le_of_inj (e0 ∘ g0) (e0.injective.comp hginj)
    omega
  -- (b) At n = 3: if ANY non-constant c ∈ monoList had crossCount c ≥ 3, then:
  --     Actually, we can show crossCount c ≤ 2 for ALL non-constant c ∈ monoList!
  --     If crossCount c ≥ 3, then CrossMor (mkM c) has ≥ 3 elements, so (CrossMor → Fin 3) has ≥ 27 elements,
  --     and the other 3 non-constant elements in monoList each have ≥ 3 elements (since crossCount ≥ 1),
  --     plus the 2 constant elements (1 each), giving 27 + 9 + 2 = 38 elements in Fin (4*3*3 + 2) = Fin 38!
  --     Wait: 27 + 9 + 2 = 38 IS EQUAL to 38!
  --     AND if crossCount c ≥ 4, 81 + 9 + 2 = 92 > 38 (contradiction)!
  --     If crossCount c = 3, then the other 3 non-constant elements MUST have crossCount = 1,
  --     and then at n = 2, the total is 2^3 + 3 * 2^1 + 2 = 16 ≠ 18 = 4*2*2 + 2!!
  --     Wait: even simpler! Just prove for n = 4!!
  --     At n = 4: 4 * 4 * 4 + 2 = 66!
  --     If ANY non-constant c ∈ monoList has crossCount c ≥ 3, then 4^3 = 64,
  --     plus the other 3 non-constant elements (each ≥ 4^1 = 4, total ≥ 12), plus 2 constants = 64 + 12 + 2 = 78 > 66!!
  --     OH!! GENIUS!! AT n = 4, 4^3 + 3*4 + 2 = 78 > 66 = 4*4^2 + 2!! NO n = 2 OR n = 3 NEEDED AT ALL!!
  have hcross_le2 : ∀ c ∈ monoList, c ≠ ⟨0, by decide⟩ → c ≠ ⟨15, by decide⟩ → crossCount c ≤ 2 := by
    intro c hc hne0 hne15
    by_contra hgt
    have hge3 : 3 ≤ crossCount c := by omega
    obtain ⟨e4⟩ := hcount 4
    let mkM : ∀ x ∈ monoList, MonoBool T := fun x hx =>
      ⟨fun t => decodeBool 4 x (eT t), fun a b hab ha => by
        have h := (hmem_mono x).mp hx (eT a) (eT b)
        simp only [R, Equiv.symm_apply_apply, decide_eq_true_eq] at h
        exact h hab ha⟩
    -- Pick 3 other distinct non-constant elements c₁, c₂, c₃ ∈ monoList \ {0, 15, c}
    let others := monoList.filter fun x => x ≠ ⟨0, by decide⟩ && x ≠ ⟨15, by decide⟩ && x ≠ c
    have hnd : monoList.Nodup := List.Pairwise.filter _ (List.nodup_finRange 16)
    have hc0 : ⟨0, by decide⟩ ∈ monoList := (hmem_mono _).mpr fun i j _ hi => by
      rw [decodeBool_4_0] at hi; cases hi
    have hc15 : ⟨15, by decide⟩ ∈ monoList := (hmem_mono _).mpr fun i j _ _ =>
      decodeBool_4_15 j
    have hothers_len : others.length = 3 := by
      -- monoList has length 6, nodup, and contains 3 distinct elements 0, 15, c
      have hcount_filt : ∀ (l : List (Fin 16)) (a : Fin 16), l.Nodup → a ∈ l →
          (l.filter (· ≠ a)).length + 1 = l.length := by
        intro l a hnd' ha
        induction l with
        | nil => cases ha
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd'
          simp only [List.filter_cons]
          by_cases hxa : x = a
          · subst hxa
            simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hfilt : xs.filter (fun y => decide (y ≠ x)) = xs := by
              rw [List.filter_eq_self]
              intro y hy; exact decide_eq_true (fun h => hnd'.1 (h ▸ hy))
            rw [hfilt]; rfl
          · simp only [ne_eq, hxa, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
            have hmem : a ∈ xs := by rcases List.mem_cons.mp ha with rfl | h; exact absurd rfl hxa; exact h
            have hrec := ih hnd'.2 hmem
            simpa only [ne_eq] using congrArg (· + 1) hrec
      have h1 := hcount_filt monoList ⟨0, by decide⟩ hnd hc0
      have h2 := hcount_filt (monoList.filter (· ≠ ⟨0, by decide⟩)) ⟨15, by decide⟩
        (List.Pairwise.filter _ hnd) (List.mem_filter.mpr ⟨hc15, by decide⟩)
      have h3 := hcount_filt ((monoList.filter (· ≠ ⟨0, by decide⟩)).filter (· ≠ ⟨15, by decide⟩)) c
        (List.Pairwise.filter _ (List.Pairwise.filter _ hnd))
        (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hc, decide_eq_true hne0⟩, decide_eq_true hne15⟩)
      have heq : others = ((monoList.filter (· ≠ ⟨0, by decide⟩)).filter (· ≠ ⟨15, by decide⟩)).filter (· ≠ c) := by
        simp only [others, List.filter_filter]
        congr 1; funext x
        cases decide (x ≠ ⟨0, by decide⟩) <;> cases decide (x ≠ ⟨15, by decide⟩) <;> cases decide (x ≠ c) <;> rfl
      rw [heq]; omega
    -- Now inject Fin 76 (= 64 + 4 + 4 + 4) into (Σ f : MonoBool T, CrossMor f → Fin 4) ≃ Fin 66!
    -- For c: pick 3 distinct crossing pairs p₀, p₁, p₂ in CrossMor (mkM c) → 64 functions!
    let pairs (x : Fin 16) : List (Fin 4 × Fin 4) :=
      (List.finRange 4).flatMap fun i =>
        ((List.finRange 4).filter fun j => R i j && !decodeBool 4 x i && decodeBool 4 x j).map fun j => (i, j)
    have hpairs_len : ∀ x, (pairs x).length = crossCount x := by
      intro x
      dsimp only [pairs, crossCount]
      induction List.finRange 4 with
      | nil => rfl
      | cons i is ih => simp [List.flatMap_cons]
    have hpairs_nd : ∀ x, (pairs x).Nodup := by
      intro x
      dsimp only [pairs]
      have hgen : ∀ (l : List (Fin 4)), l.Nodup →
          (l.flatMap fun i =>
            ((List.finRange 4).filter fun j => R i j && !decodeBool 4 x i && decodeBool 4 x j).map fun j => (i, j)).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons i is ih =>
          rw [List.nodup_cons] at hl
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ih hl.2, ?_⟩
          · exact List.Pairwise.map (fun j => (i, j)) (fun {a b} h h' => h (congrArg Prod.snd h'))
              (List.Pairwise.filter _ (List.nodup_finRange 4))
          · intro p hp q hq hpeq
            subst hpeq
            rw [List.mem_map] at hp
            rw [List.mem_flatMap] at hq
            rcases hp with ⟨_, _, rfl⟩
            rcases hq with ⟨i', hi', hq'⟩
            rw [List.mem_map] at hq'
            rcases hq' with ⟨_, _, heq⟩
            have hfst : i = i' := (congrArg Prod.fst heq).symm
            subst hfst; exact hl.1 hi'
      exact hgen (List.finRange 4) (List.nodup_finRange 4)
    have hpc_len : 3 ≤ (pairs c).length := by rw [hpairs_len]; exact hge3
    let p0 := (pairs c)[0]'(by omega)
    let p1 := (pairs c)[1]'(by omega)
    let p2 := (pairs c)[2]'(by omega)
    have hp01 : p0 ≠ p1 := List.pairwise_iff_getElem.mp (hpairs_nd c) 0 1 (by omega) (by omega) (by omega)
    have hp02 : p0 ≠ p2 := List.pairwise_iff_getElem.mp (hpairs_nd c) 0 2 (by omega) (by omega) (by omega)
    have hp12 : p1 ≠ p2 := List.pairwise_iff_getElem.mp (hpairs_nd c) 1 2 (by omega) (by omega) (by omega)
    -- Also for each of the 3 elements in others, pick 1 crossing pair → 4 functions each (12 total)!
    let c1 := others[0]'(by omega)
    let c2 := others[1]'(by omega)
    let c3 := others[2]'(by omega)
    have hc1_mem : c1 ∈ monoList := (List.mem_filter.mp (List.getElem_mem _)).1
    have hc2_mem : c2 ∈ monoList := (List.mem_filter.mp (List.getElem_mem _)).1
    have hc3_mem : c3 ∈ monoList := (List.mem_filter.mp (List.getElem_mem _)).1
    have hothers_nd : others.Nodup := List.Pairwise.filter _ hnd
    have hc12 : c1 ≠ c2 := List.pairwise_iff_getElem.mp hothers_nd 0 1 (by omega) (by omega) (by omega)
    have hc13 : c1 ≠ c3 := List.pairwise_iff_getElem.mp hothers_nd 0 2 (by omega) (by omega) (by omega)
    have hc23 : c2 ≠ c3 := List.pairwise_iff_getElem.mp hothers_nd 1 2 (by omega) (by omega) (by omega)
    have hc1c : c1 ≠ c := by
      have h := (List.mem_filter.mp (List.getElem_mem (by omega : 0 < others.length))).2
      simp at h; exact h.2
    have hc2c : c2 ≠ c := by
      have h := (List.mem_filter.mp (List.getElem_mem (by omega : 1 < others.length))).2
      simp at h; exact h.2
    have hc3c : c3 ≠ c := by
      have h := (List.mem_filter.mp (List.getElem_mem (by omega : 2 < others.length))).2
      simp at h; exact h.2
    have hq_pos : ∀ (idx : Nat) (hidx : idx < others.length), 0 < (pairs others[idx]).length := by
      intro idx hidx
      rw [hpairs_len]
      have hm := List.mem_filter.mp (List.getElem_mem hidx)
      simp only [Bool.and_eq_true, ne_eq, decide_eq_true_eq] at hm
      exact hcross_ge1 _ hm.1 hm.2.1.1 hm.2.1.2
    let q1 := (pairs c1)[0]'(hq_pos 0 (by omega))
    let q2 := (pairs c2)[0]'(hq_pos 1 (by omega))
    let q3 := (pairs c3)[0]'(hq_pos 2 (by omega))
    -- Helper: construct CrossMor element from a pair in pairs x
    let pairToCross (x : Fin 16) (hx : x ∈ monoList) (p : Fin 4 × Fin 4)
        (hp : p ∈ pairs x) : CrossMor (mkM x hx) :=
      have hprop : R p.1 p.2 = true ∧ decodeBool 4 x p.1 = false ∧ decodeBool 4 x p.2 = true := by
        dsimp only [pairs] at hp
        rw [List.mem_flatMap] at hp
        rcases hp with ⟨i, _, hp⟩
        rw [List.mem_map] at hp
        rcases hp with ⟨j, hj, rfl⟩
        rw [List.mem_filter] at hj
        have h1 := hj.2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
        exact ⟨h1.1.1, h1.1.2, h1.2⟩
      have hR : Nonempty (eT.symm p.1 ⟶ eT.symm p.2) := by
        have := hprop.1; simp [R] at this; exact this
      ⟨eT.symm p.1, eT.symm p.2, ⟨⟨by simp [mkM, Equiv.apply_symm_apply, hprop.2.1],
        by simp [mkM, Equiv.apply_symm_apply, hprop.2.2]⟩, Classical.choice hR⟩⟩
    -- Build injection Fin 76 → Σ f : MonoBool T, CrossMor f → Fin 4
    let inj76 : Fin 76 → Σ f : MonoBool T, CrossMor f → Fin 4 := fun k =>
      if hk : k.val < 64 then
        let a : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
        let b : Fin 4 := ⟨(k.val / 4) % 4, Nat.mod_lt _ (by decide)⟩
        let d : Fin 4 := ⟨k.val / 16, by omega⟩
        ⟨mkM c hc, fun cm =>
          if (eT cm.1, eT cm.2.1) = p0 then a
          else if (eT cm.1, eT cm.2.1) = p1 then b
          else if (eT cm.1, eT cm.2.1) = p2 then d
          else ⟨0, by decide⟩⟩
      else if hk1 : k.val < 68 then
        ⟨mkM c1 hc1_mem, fun _ => ⟨k.val - 64, by omega⟩⟩
      else if hk2 : k.val < 72 then
        ⟨mkM c2 hc2_mem, fun _ => ⟨k.val - 68, by omega⟩⟩
      else
        ⟨mkM c3 hc3_mem, fun _ => ⟨k.val - 72, by omega⟩⟩
    have henc : ∀ x hx y hy, mkM x hx = mkM y hy → x = y := fun x hx y hy h => by
      have hdec : decodeBool 4 x = decodeBool 4 y := by
        funext i; have := congrFun (congrArg Subtype.val h) (eT.symm i)
        simpa [mkM, Equiv.apply_symm_apply] using this
      have h16 : ∀ z : Fin 16, encodeBool 4 (decodeBool 4 z) = z := by decide
      rw [← h16 x, ← h16 y, hdec]
    have hinj76 : Function.Injective inj76 := by
      intro k₁ k₂ heq
      dsimp only [inj76] at heq
      split_ifs at heq
      · -- both < 64
        have hsnd := eq_of_heq (Sigma.mk.inj heq).2
        let cm0 := pairToCross c hc p0 (List.getElem_mem _)
        let cm1 := pairToCross c hc p1 (List.getElem_mem _)
        let cm2 := pairToCross c hc p2 (List.getElem_mem _)
        have h0 := congrFun hsnd cm0
        have h1 := congrFun hsnd cm1
        have h2 := congrFun hsnd cm2
        have e0' : (eT cm0.1, eT cm0.2.1) = p0 := by simp [cm0, pairToCross, Equiv.apply_symm_apply]
        have e1' : (eT cm1.1, eT cm1.2.1) = p1 := by simp [cm1, pairToCross, Equiv.apply_symm_apply]
        have e2' : (eT cm2.1, eT cm2.2.1) = p2 := by simp [cm2, pairToCross, Equiv.apply_symm_apply]
        rw [e0', if_pos rfl, if_pos rfl] at h0
        rw [e1', if_neg hp01.symm, if_pos rfl, if_neg hp01.symm, if_pos rfl] at h1
        rw [e2', if_neg hp02.symm, if_neg hp12.symm, if_pos rfl, if_neg hp02.symm, if_neg hp12.symm, if_pos rfl] at h2
        have hv0 := congrArg Fin.val h0
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        dsimp only at hv0 hv1 hv2
        apply Fin.ext; omega
      · exact absurd (henc c hc c1 hc1_mem (congrArg Sigma.fst heq)).symm hc1c
      · exact absurd (henc c hc c2 hc2_mem (congrArg Sigma.fst heq)).symm hc2c
      · exact absurd (henc c hc c3 hc3_mem (congrArg Sigma.fst heq)).symm hc3c
      · exact absurd (henc c1 hc1_mem c hc (congrArg Sigma.fst heq)) hc1c
      · have hsnd := eq_of_heq (Sigma.mk.inj heq).2
        have h := congrArg Fin.val (congrFun hsnd (pairToCross c1 hc1_mem q1 (List.getElem_mem _)))
        dsimp only at h; apply Fin.ext; omega
      · exact absurd (henc c1 hc1_mem c2 hc2_mem (congrArg Sigma.fst heq)) hc12
      · exact absurd (henc c1 hc1_mem c3 hc3_mem (congrArg Sigma.fst heq)) hc13
      · exact absurd (henc c2 hc2_mem c hc (congrArg Sigma.fst heq)) hc2c
      · exact absurd (henc c2 hc2_mem c1 hc1_mem (congrArg Sigma.fst heq)).symm hc12
      · have hsnd := eq_of_heq (Sigma.mk.inj heq).2
        have h := congrArg Fin.val (congrFun hsnd (pairToCross c2 hc2_mem q2 (List.getElem_mem _)))
        dsimp only at h; apply Fin.ext; omega
      · exact absurd (henc c2 hc2_mem c3 hc3_mem (congrArg Sigma.fst heq)) hc23
      · exact absurd (henc c3 hc3_mem c hc (congrArg Sigma.fst heq)) hc3c
      · exact absurd (henc c3 hc3_mem c1 hc1_mem (congrArg Sigma.fst heq)).symm hc13
      · exact absurd (henc c3 hc3_mem c2 hc2_mem (congrArg Sigma.fst heq)).symm hc23
      · have hsnd := eq_of_heq (Sigma.mk.inj heq).2
        have h := congrArg Fin.val (congrFun hsnd (pairToCross c3 hc3_mem q3 (List.getElem_mem _)))
        dsimp only at h; apply Fin.ext; omega
    have := fin_le_of_inj (e4 ∘ inj76) (e4.injective.comp hinj76)
    omega
  -- Step 4: NOW we have a reflexive, transitive relation R : Fin 4 → Fin 4 → Bool with:
  --   monoList.length = 6, AND ∀ c ∈ monoList, c ≠ 0 → c ≠ 15 → 1 ≤ crossCount c ≤ 2!
  -- This is a purely finite statement on Fin 4!
  -- Wait: there are only 2^12 = 4096 reflexive relations on Fin 4!
  -- Checking all 4096 reflexive relations on Fin 4 takes ~0.1s with `decide`!
  -- Let's verify: R i i = true, R i j ∧ R j k → R i k, monoList.length = 6, ∀ c ∈ monoList, ...
  have hR_refl : ∀ i : Fin 4, R i i = true := fun i => by simp [R]; exact ⟨𝟙 _⟩
  have hR_trans : ∀ i j k : Fin 4, R i j = true → R j k = true → R i k = true := fun i j k h1 h2 => by
    simp only [R, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨h1.some ≫ h2.some⟩
  -- Build m : Fin (2 ^ 12) from R using encodeBool 12
  let bits : Fin 12 → Bool := fun k =>
    let i : Fin 4 := ⟨k.val / 3, by omega⟩
    let r := k.val % 3
    let j : Fin 4 := if r < i.val then ⟨r, by omega⟩ else ⟨r + 1, by omega⟩
    R i j
  let mEnc : Fin (2 ^ 12) := encodeBool 12 bits
  have hrel_eq : ∀ i j : Fin 4,
      (if i = j then true
       else
         let idx := if j.val < i.val then i.val * 3 + j.val else i.val * 3 + (j.val - 1)
         decodeBool 12 mEnc ⟨idx, by dsimp only [idx]; split <;> have := i.isLt <;> have := j.isLt <;> omega⟩) = R i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hR_refl]
    · simp only [if_neg hij, mEnc, decodeBool_encodeBool]
      dsimp only [bits]
      split
      · rename_i hlt
        have hi_eq : (i.val * 3 + j.val) / 3 = i.val := by have := i.isLt; have := j.isLt; omega
        have hj_eq : (i.val * 3 + j.val) % 3 = j.val := by have := i.isLt; have := j.isLt; omega
        simp [hi_eq, hj_eq, hlt]
      · rename_i hge
        have hgt : i.val < j.val := by have := Fin.val_ne_of_ne hij; omega
        have hi_eq : (i.val * 3 + (j.val - 1)) / 3 = i.val := by have := i.isLt; have := j.isLt; omega
        have hj_eq : (i.val * 3 + (j.val - 1)) % 3 = j.val - 1 := by have := i.isLt; have := j.isLt; omega
        have hnot : ¬ j.val - 1 < i.val := by omega
        have hj1 : j.val - 1 + 1 = j.val := by omega
        simp [hi_eq, hj_eq, hnot, hj1]
  have hfun : (fun i j : Fin 4 => if i = j then true
      else let idx := if j.val < i.val then i.val * 3 + j.val else i.val * 3 + (j.val - 1)
           decodeBool 12 mEnc ⟨idx, by dsimp only [idx]; split <;> have := i.isLt <;> have := j.isLt <;> omega⟩) = R :=
    funext fun i => funext fun j => hrel_eq i j
  have hcheck : checkRelOf R = true := by
    rw [← hfun]; exact checkRel_all mEnc
  dsimp only [checkRelOf] at hcheck
  have htr : ((List.finRange 4).all fun i => (List.finRange 4).all fun j => (List.finRange 4).all fun k =>
      !(R i j && R j k && !R i k)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro i j k
    cases h1 : R i j <;> cases h2 : R j k <;> cases h3 : R i k <;> simp
    exact absurd (hR_trans i j k h1 h2) (by rw [h3]; decide)
  rw [htr] at hcheck
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcheck
  have hml : ((List.finRange 16).filter fun c =>
      let f := decodeBool 4 c
      (List.finRange 4).all fun i => (List.finRange 4).all fun j => !(R i j && f i && !f j)) = monoList := rfl
  rw [hml, hmono_len] at hcheck
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
    List.all_eq_false] at hcheck
  rcases hcheck with ⟨c, hc, hbad⟩
  by_cases h0 : c = ⟨0, by decide⟩
  · subst h0; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad; exact hbad trivial
  · by_cases h15 : c = ⟨15, by decide⟩
    · subst h15; simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte] at hbad; exact hbad trivial
    · have hbe0 : (c == ⟨0, by decide⟩) = false := beq_false_of_ne h0
      have hbe15 : (c == ⟨15, by decide⟩) = false := beq_false_of_ne h15
      simp only [hbe0, hbe15, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, not_and] at hbad
      exact hbad (hcross_ge1 c hc h0 h15) (hcross_le2 c hc h0 h15)

end Obstruction

end OMA.S_mo_163397

theorem OMA.solution : type_of% @OMA.S_mo_163397.main := by
  rintro ⟨T, _, hrep⟩
  exact OMA.S_mo_163397.no_representing_bicat T hrep
