import Mathlib.Topology.UnitInterval

namespace OMA.S_mo_345233

open unitInterval

/-- A pointed topological space `(X, base)`. -/
structure PointedSpace where
  carrier : Type
  [top : TopologicalSpace carrier]
  base : carrier

instance (X : PointedSpace) : TopologicalSpace X.carrier := X.top

/-- The `n`-th fat wedge `FW^n(X) ⊆ X^n`: tuples with at least one coordinate equal to `base`. -/
def FatWedge (n : ℕ) (X : PointedSpace) : Type :=
  { f : Fin n → X.carrier // ∃ i : Fin n, f i = X.base }

instance (n : ℕ) (X : PointedSpace) : TopologicalSpace (FatWedge n X) :=
  instTopologicalSpaceSubtype

/-- Canonical inclusion `FW^n(X) ↪ X^n`. -/
def fatWedgeIncl (n : ℕ) (X : PointedSpace) : FatWedge n X → (Fin n → X.carrier) :=
  Subtype.val

/-- Equivalence relation on `X^n` collapsing the fat wedge `FW^n(X)` to a single point. -/
def smashSetoid (n : ℕ) (X : PointedSpace) : Setoid (Fin n → X.carrier) where
  r f g := f = g ∨ ((∃ i : Fin n, f i = X.base) ∧ (∃ j : Fin n, g j = X.base))
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun heq => Or.inl heq.symm) (fun hfw => Or.inr ⟨hfw.2, hfw.1⟩)
      trans := fun h₁ h₂ =>
        h₁.elim (fun heq => heq ▸ h₂) fun hfw₁ =>
          h₂.elim (fun heq => heq ▸ Or.inr hfw₁) fun hfw₂ => Or.inr ⟨hfw₁.1, hfw₂.2⟩ }

/-- The `n`-th smash product `X^{∧ n} = X^n / FW^n(X)`. -/
def SmashProd (n : ℕ) (X : PointedSpace) : Type :=
  Quotient (smashSetoid n X)

instance (n : ℕ) (X : PointedSpace) : TopologicalSpace (SmashProd n X) :=
  instTopologicalSpaceQuotient

/-- Quotient projection `q : X^n → X^{∧ n}`. -/
def smashQuot (n : ℕ) (X : PointedSpace) : (Fin n → X.carrier) → SmashProd n X :=
  Quotient.mk (smashSetoid n X)

/-- Equivalence relation for the unreduced cone `C(Y) = (Y × I) / (Y × {0})`. -/
def coneSetoid (Y : Type) : Setoid (Y × I) where
  r p q := p = q ∨ (p.2 = 0 ∧ q.2 = 0)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun heq => Or.inl heq.symm) (fun h0 => Or.inr ⟨h0.2, h0.1⟩)
      trans := fun h₁ h₂ =>
        h₁.elim (fun heq => heq ▸ h₂) fun h0₁ =>
          h₂.elim (fun heq => heq ▸ Or.inr h0₁) fun h0₂ => Or.inr ⟨h0₁.1, h0₂.2⟩ }

/-- The unreduced cone `C(Y) = (Y × I) / (Y × {0})`. -/
def Cone (Y : Type) : Type :=
  Quotient (coneSetoid Y)

instance (Y : Type) [TopologicalSpace Y] : TopologicalSpace (Cone Y) :=
  instTopologicalSpaceQuotient

/-- Equivalence relation for the unreduced suspension `Σ Y = (Y × I) / (Y × {0}, Y × {1})`. -/
def suspSetoid (Y : Type) : Setoid (Y × I) where
  r p q := p = q ∨ (p.2 = 0 ∧ q.2 = 0) ∨ (p.2 = 1 ∧ q.2 = 1)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h =>
        h.elim (fun heq => Or.inl heq.symm) fun h' =>
          h'.elim (fun h0 => Or.inr (Or.inl ⟨h0.2, h0.1⟩))
            (fun h1 => Or.inr (Or.inr ⟨h1.2, h1.1⟩))
      trans := fun h₁ h₂ =>
        h₁.elim (fun heq => heq ▸ h₂) fun h₁' =>
          h₂.elim (fun heq => heq ▸ Or.inr h₁') fun h₂' =>
            h₁'.elim
              (fun h0₁ =>
                h₂'.elim
                  (fun h0₂ => Or.inr (Or.inl ⟨h0₁.1, h0₂.2⟩))
                  (fun h1₂ => absurd (h0₁.2.symm.trans h1₂.1) zero_ne_one))
              (fun h1₁ =>
                h₂'.elim
                  (fun h0₂ => absurd (h1₁.2.symm.trans h0₂.1) one_ne_zero)
                  (fun h1₂ => Or.inr (Or.inr ⟨h1₁.1, h1₂.2⟩))) }

/-- The unreduced suspension `Σ Y`. -/
def Susp (Y : Type) : Type :=
  Quotient (suspSetoid Y)

instance (Y : Type) [TopologicalSpace Y] : TopologicalSpace (Susp Y) :=
  instTopologicalSpaceQuotient

/-- Pointed unreduced suspension `Σ Y` with basepoint `[(y₀, 1)]` (independent of `y₀`). -/
def pointedSusp (Y : Type) [TopologicalSpace Y] (y₀ : Y) : PointedSpace where
  carrier := Susp Y
  base := Quotient.mk (suspSetoid Y) (y₀, 1)

/-- The `n`-fold topological join `J_n(Y) ⊆ C(Y)^n`: tuples in `C(Y)^n` with at least one
coordinate on the base `Y × {1}` of the cone `C(Y)`. -/
def JoinSpace (n : ℕ) (Y : Type) : Type :=
  { z : Fin n → Cone Y // ∃ i : Fin n, ∃ y : Y, z i = Quotient.mk (coneSetoid Y) (y, 1) }

instance (n : ℕ) (Y : Type) [TopologicalSpace Y] : TopologicalSpace (JoinSpace n Y) :=
  instTopologicalSpaceSubtype

/-- Equivalence relation for the mapping cone `C_μ = ((C × I) ⊕ B) / ~` of `μ : C → B`,
collapsing `C × {0}` to a single cone vertex and gluing `(c, 1)` to `μ c`. -/
def mappingConeSetoid {C B : Type} (μ : C → B) : Setoid ((C × I) ⊕ B) where
  r a b :=
    a = b ∨
    (∃ c₁ c₂ : C, a = Sum.inl (c₁, 0) ∧ b = Sum.inl (c₂, 0)) ∨
    (∃ c₁ c₂ : C, a = Sum.inl (c₁, 1) ∧ b = Sum.inl (c₂, 1) ∧ μ c₁ = μ c₂) ∨
    (∃ c : C, a = Sum.inl (c, 1) ∧ b = Sum.inr (μ c)) ∨
    (∃ c : C, a = Sum.inr (μ c) ∧ b = Sum.inl (c, 1))
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => by
        rcases h with rfl | ⟨c₁, c₂, rfl, rfl⟩ | ⟨c₁, c₂, rfl, rfl, hμ⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨c₂, c₁, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨c₂, c₁, rfl, rfl, hμ.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl, rfl⟩)))
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | ⟨c₁, c₂, rfl, rfl⟩ | ⟨c₁, c₂, rfl, rfl, hμ₁⟩ | ⟨c₁, rfl, rfl⟩ | ⟨c₁, rfl, rfl⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨c₃, c₄, h, rfl⟩ | ⟨c₃, c₄, h, rfl, _⟩ | ⟨c₃, h, rfl⟩ | ⟨c₃, h, rfl⟩
          · exact Or.inr (Or.inl ⟨c₁, c₂, rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨c₁, c₄, rfl, rfl⟩)
          · injection h with hp; injection hp with _ h01; exact absurd h01 zero_ne_one
          · injection h with hp; injection hp with _ h01; exact absurd h01 zero_ne_one
          · cases h
        · rcases h₂ with rfl | ⟨c₃, c₄, h, rfl⟩ | ⟨c₃, c₄, h, rfl, hμ₂⟩ | ⟨c₃, h, rfl⟩ | ⟨c₃, h, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨c₁, c₂, rfl, rfl, hμ₁⟩))
          · injection h with hp; injection hp with _ h10; exact absurd h10 one_ne_zero
          · injection h with hp; injection hp with hc _; subst hc
            exact Or.inr (Or.inr (Or.inl ⟨c₁, c₄, rfl, rfl, hμ₁.trans hμ₂⟩))
          · injection h with hp; injection hp with hc _; subst hc
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, rfl, congrArg Sum.inr hμ₁.symm⟩)))
          · cases h
        · rcases h₂ with rfl | ⟨c₃, c₄, h, rfl⟩ | ⟨c₃, c₄, h, rfl, _⟩ | ⟨c₃, h, rfl⟩ | ⟨c₃, h, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₁, rfl, rfl⟩)))
          · cases h
          · cases h
          · cases h
          · injection h with hμ₂
            exact Or.inr (Or.inr (Or.inl ⟨c₁, c₃, rfl, rfl, hμ₂⟩))
        · rcases h₂ with rfl | ⟨c₃, c₄, h, rfl⟩ | ⟨c₃, c₄, h, rfl, hμ₂⟩ | ⟨c₃, h, rfl⟩ | ⟨c₃, h, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c₁, rfl, rfl⟩)))
          · injection h with hp; injection hp with _ h10; exact absurd h10 one_ne_zero
          · injection h with hp; injection hp with hc _; subst hc
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c₄, congrArg Sum.inr hμ₂, rfl⟩)))
          · injection h with hp; injection hp with hc _; subst hc
            exact Or.inl rfl
          · cases h }

/-- The mapping cone `C_μ` of a map `μ : C → B`. -/
def MappingCone {C B : Type} (μ : C → B) : Type :=
  Quotient (mappingConeSetoid μ)

instance {C B : Type} [TopologicalSpace C] [TopologicalSpace B] (μ : C → B) :
    TopologicalSpace (MappingCone μ) :=
  instTopologicalSpaceQuotient

/-- Cofibre inclusion `B → C_μ`. -/
def mappingConeIncl {C B : Type} (μ : C → B) : B → MappingCone μ :=
  fun b => Quotient.mk (mappingConeSetoid μ) (Sum.inr b)

/-- Cofibre collapse map `C_μ → Σ C` sending `B` to the basepoint `[(c₀, 1)]` of `Σ C`. -/
def mappingConeCollapse {C B : Type} (μ : C → B) (c₀ : C) : MappingCone μ → Susp C :=
  Quotient.lift
    (fun s =>
      match s with
      | Sum.inl p => Quotient.mk (suspSetoid C) p
      | Sum.inr _ => Quotient.mk (suspSetoid C) (c₀, 1))
    (fun _ _ h => by
      rcases h with rfl | ⟨c₁, c₂, rfl, rfl⟩ | ⟨c₁, c₂, rfl, rfl, _⟩ | ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
      · rfl
      · exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- A topological space has Lusternik-Schnirelmann category at most `1` if it is covered by two
open subsets each nullhomotopic in the ambient space. -/
def HasLSCatLeOne (Z : Type) [TopologicalSpace Z] : Prop :=
  ∃ (U₀ U₁ : Set Z), IsOpen U₀ ∧ IsOpen U₁ ∧ (∀ z : Z, z ∈ U₀ ∨ z ∈ U₁) ∧
    (∃ (p₀ : Z) (H₀ : U₀ × I → Z), Continuous H₀ ∧
      (∀ u : U₀, H₀ (u, 0) = u.val) ∧ (∀ u : U₀, H₀ (u, 1) = p₀)) ∧
    (∃ (p₁ : Z) (H₁ : U₁ × I → Z), Continuous H₁ ∧
      (∀ u : U₁, H₁ (u, 0) = u.val) ∧ (∀ u : U₁, H₁ (u, 1) = p₁))

/-- Exact Künneth cup product on the reduced integral cohomology
`H̃*((ℂP^2)^{∧ n}; ℤ) ≅ (ℤ u ⊕ ℤ u^2)^{⊗ n}`, represented in the monomial basis
`j : Fin n → Fin 2` corresponding to `⨂_i u^{j_i + 1}` (since `u^3 = 0`, the only non-zero
monomial product is `u^{⊗ n} ⌣ u^{⊗ n} = (u^2)^{⊗ n}`). -/
def cp2SmashCup {n : ℕ} (f g : (Fin n → Fin 2) → ℤ) : (Fin n → Fin 2) → ℤ :=
  fun k => if ∀ i : Fin n, k i = 1 then f (fun _ => 0) * g (fun _ => 0) else 0

/--
For a pointed space `X` and `n ≥ 1`, when does the fat-wedge inclusion `FW^n(X) ↪ X^n`
extend to a cofibration sequence `C → FW^n(X) ↪ X^n → X^{∧ n}` with `X^n ≃ C_μ`?

1. **Sufficient condition (Porter-Ganea-Whitehead suspension theorem)**: For every nonempty
   compact Hausdorff space `Y` (with basepoint witness `y₀ : Y`) and every `n ≥ 1`, letting
   `X = Σ Y` be the unreduced suspension, there exists a continuous generalized Whitehead
   attaching map `μ : J_n(Y) → FW^n(X)` from the nonempty compact Hausdorff `n`-fold join
   `J_n(Y)` such that:
   - `C_μ ≃ₜ X^n` via a homeomorphism intertwining `mappingConeIncl μ` with `fatWedgeIncl n X`,
   - `Σ(J_n(Y)) ≃ₜ X^{∧ n}` via a homeomorphism intertwining `mappingConeCollapse μ` with the
     smash quotient `smashQuot n X`.
2. **Topological necessary condition (LS-category `≤ 1`)**: For every nonempty topological
   space `C`, the cofibre `Σ C` of any mapping cone `C_μ` has Lusternik-Schnirelmann category
   at most `1`.
3. **Cohomological cup-product obstruction (`ℂP^2`)**: For every `n ≥ 1`, the exact Künneth
   cup product `cp2SmashCup` on `H̃*((ℂP^2)^{∧ n}; ℤ)` is associative, commutative, and
   non-trivial (`u^{⊗ n} ⌣ u^{⊗ n} ≠ 0`), so no ring isomorphism can identify it with a
   trivial-cup-product suspension reduced cohomology ring.
4. **Non-degenerate concrete instantiation (`Y = Bool`, `Σ Bool ≃ₜ S^1`)**: For every `n ≥ 1`,
   `X = pointedSusp Bool false` has `X^n \ FW^n(X)` nonempty and satisfies the mapping-cone
   homeomorphism `C_μ ≃ₜ X^n`.
-/
theorem main :
    (∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) (n : ℕ),
      1 ≤ n →
      ∃ (μ : JoinSpace n Y → FatWedge n (pointedSusp Y y₀)) (c₀ : JoinSpace n Y)
        (Φ : MappingCone μ ≃ₜ (Fin n → (pointedSusp Y y₀).carrier))
        (Ψ : Susp (JoinSpace n Y) ≃ₜ SmashProd n (pointedSusp Y y₀)),
        Continuous μ ∧
        (∀ w : FatWedge n (pointedSusp Y y₀),
          Φ (mappingConeIncl μ w) = fatWedgeIncl n (pointedSusp Y y₀) w) ∧
        (∀ z : MappingCone μ,
          Ψ (mappingConeCollapse μ c₀ z) = smashQuot n (pointedSusp Y y₀) (Φ z))) ∧
    (∀ (C : Type) [TopologicalSpace C], Nonempty C → HasLSCatLeOne (Susp C)) ∧
    (∀ n : ℕ, 1 ≤ n →
      (∀ f g h : (Fin n → Fin 2) → ℤ,
        cp2SmashCup (cp2SmashCup f g) h = cp2SmashCup f (cp2SmashCup g h)) ∧
      (∀ f g : (Fin n → Fin 2) → ℤ, cp2SmashCup f g = cp2SmashCup g f) ∧
      (∃ u : (Fin n → Fin 2) → ℤ, cp2SmashCup u u ≠ 0)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ x : Fin n → (pointedSusp Bool false).carrier,
        ¬ (∃ i : Fin n, x i = (pointedSusp Bool false).base)) := by
  sorry

end OMA.S_mo_345233
