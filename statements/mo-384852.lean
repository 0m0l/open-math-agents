import Mathlib

/-!
# Twisted forms of a point of a stack are classified by nonabelian H^1
Source: https://mathoverflow.net/questions/384852

The asker considers a stack `𝔛` and the map `|𝔛(k)| → |𝔛(k̄)|` on isomorphism classes of
points, notes that in examples its fibres are Galois cohomology sets (`H^1(k, Aut(E))` for
`𝔛 = M_{1,1}`, kernels `ker (H^1(k, Stab_v) → H^1(k, G))` for orbits of a group acting on `V`),
and asks for a unified explanation of the fibres.

The unified explanation is Galois descent plus the general twisting lemma. For a finite Galois
extension `K/k` with group `Γ`, the Galois group acts on the groupoid `C = 𝔛(K)` by a
pseudo-action (functors `act σ` with comparison isomorphisms `μ σ τ : act σ ∘ act τ ≅ act (σ τ)`),
and because `𝔛` is a stack, `𝔛(k)` is the groupoid of descent data: objects `y` of `C` with
isomorphisms `ψ σ : act σ y ⟶ y` satisfying the cocycle condition (`IsDescentDatum`), morphisms
being the morphisms of `C` compatible with the `ψ` (`DescentIso`). The map `|𝔛(k)| → |𝔛(K)|`
forgets `ψ`.

We prove, for an arbitrary group `Γ` acting in this way on an arbitrary groupoid `C`: if
`(x, φ)` is a descent datum (a `k`-point), then the fibre of `|descent data| → |C|` over the
class of `x` (the classes of descent data whose underlying object is isomorphic to `x`) is in
bijection with the nonabelian cohomology set `H^1(Γ, Aut x)`, where `Γ` acts on `Aut x` through
`φ` by `σ ⋆ c = φ σ ∘ act σ c ∘ (φ σ)⁻¹` (`twist`): `1`-cocycles are maps `a : Γ → Aut x` with
`a (σ τ) = a σ ∘ (σ ⋆ a τ)` (`Cocycle`), modulo `a ~ b` iff `b σ = c ∘ a σ ∘ (σ ⋆ c)⁻¹` for
some `c ∈ Aut x` (`Cohomologous`). (Compositions are written `≫`, in diagrammatic order, in
the Lean code.) The bijection is one of pointed sets: the class of `(x, φ)` itself goes to the
class of the trivial cocycle. No coherence axioms on `μ` are needed. For `𝔛 = M_{1,1}` this gives
`H^1(Γ, Aut E)`; for `𝔛 = [V/G]` the automorphism group of `v` is `Stab_v`, and the points of
`[V/G](k)` coming from `V(k)` are those with trivial underlying `G`-torsor, which gives the
kernel description quoted by the asker. (Twisting is classical: Serre, Galois Cohomology,
I.5 and III.1.)
-/

namespace OMA.S_mo_384852

open CategoryTheory

universe w u v

/-- `ψ` is a descent datum on `y` for the pseudo-action `(act, μ)`:
`ψ (σ τ) ∘ μ σ τ = ψ σ ∘ act σ (ψ τ)` as maps `act σ (act τ y) ⟶ y`. -/
def IsDescentDatum {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C)
    (μ : ∀ σ τ : Γ, act τ ⋙ act σ ≅ act (σ * τ)) (y : C)
    (ψ : ∀ σ : Γ, (act σ).obj y ⟶ y) : Prop :=
  ∀ σ τ : Γ, (μ σ τ).hom.app y ≫ ψ (σ * τ) = (act σ).map (ψ τ) ≫ ψ σ

/-- Descent data (the `k`-points): an object with a descent datum. -/
def DescentDatum {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C)
    (μ : ∀ σ τ : Γ, act τ ⋙ act σ ≅ act (σ * τ)) : Type (max w u v) :=
  {p : (y : C) × (∀ σ : Γ, (act σ).obj y ⟶ y) // IsDescentDatum act μ p.1 p.2}

/-- Two descent data are isomorphic: there is a morphism of `C` compatible with the data. -/
def DescentIso {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C)
    (μ : ∀ σ τ : Γ, act τ ⋙ act σ ≅ act (σ * τ)) (d d' : DescentDatum act μ) : Prop :=
  ∃ g : d.1.1 ⟶ d'.1.1, ∀ σ : Γ, d.1.2 σ ≫ g = (act σ).map g ≫ d'.1.2 σ

/-- The descent data whose underlying object is isomorphic to `x`. -/
def Fibre {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C)
    (μ : ∀ σ τ : Γ, act τ ⋙ act σ ≅ act (σ * τ)) (x : C) : Type (max w u v) :=
  {d : DescentDatum act μ // Nonempty (d.1.1 ⟶ x)}

/-- The action of `σ` on `Aut x` twisted by the descent datum `φ`. -/
noncomputable def twist {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C) (x : C)
    (φ : ∀ σ : Γ, (act σ).obj x ⟶ x) (σ : Γ) (c : x ⟶ x) : x ⟶ x :=
  inv (φ σ) ≫ (act σ).map c ≫ φ σ

/-- Nonabelian `1`-cocycles of `Γ` with values in `Aut x` (twisted action). -/
def Cocycle {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C) (x : C)
    (φ : ∀ σ : Γ, (act σ).obj x ⟶ x) : Type (max w v) :=
  {a : Γ → (x ⟶ x) // ∀ σ τ : Γ, a (σ * τ) = twist act x φ σ (a τ) ≫ a σ}

/-- Cohomologous cocycles. -/
def Cohomologous {Γ : Type w} [Group Γ] {C : Type u} [Groupoid.{v} C] (act : Γ → C ⥤ C)
    (x : C) (φ : ∀ σ : Γ, (act σ).obj x ⟶ x) (a b : Cocycle act x φ) : Prop :=
  ∃ c : x ⟶ x, ∀ σ : Γ, b.1 σ = inv (twist act x φ σ c) ≫ a.1 σ ≫ c

theorem main : ∀ (Γ : Type w) [Group Γ] (C : Type u) [Groupoid.{v} C] (act : Γ → C ⥤ C)
    (μ : ∀ σ τ : Γ, act τ ⋙ act σ ≅ act (σ * τ)) (x : C) (φ : ∀ σ : Γ, (act σ).obj x ⟶ x)
    (hφ : IsDescentDatum act μ x φ),
    ∃ e : Quot (fun d d' : Fibre act μ x => DescentIso act μ d.1 d'.1) ≃
      Quot (Cohomologous act x φ),
      ∀ a : Cocycle act x φ, (∀ σ : Γ, a.1 σ = 𝟙 x) →
        e (Quot.mk _ ⟨⟨⟨x, φ⟩, hφ⟩, ⟨𝟙 x⟩⟩) = Quot.mk _ a := by
  sorry

end OMA.S_mo_384852
