import Mathlib

/-!
# Invariant Direct Image of a G-Equivariant Sheaf and Failure of Injectivity/Surjectivity

Source: https://mathoverflow.net/q/249538 (comments [0], [0], and [0] on the question)
Credit: @yhay81

The question asks about descending `G`-equivariant sheaves along a quotient morphism
`π : X → Y`. In the comments, the commenters clarify that for any `G`-equivariant sheaf
`F` on `X`, one can form the invariant direct image `F' := (π_* F)^G` on `Y`; it is a
sheaf on `Y`, and there is a canonical morphism `π^* F' → F`. One comment initially
claims that `π^* F' → F` is injective but not surjective, and the immediately following
P.S. comment corrects this: the morphism need not be injective either.

Conventions in Mathlib:
- A `G`-equivariant sheaf of abelian groups on a topological space `X` with continuous
  `G`-action (`MulAction G X`, `ContinuousConstSMul G X`) is bundled as `EquivSheaf G X`:
  a sheaf of abelian groups `F` (`sec : Opens X → Type u` with `AddCommGroup`, functorial
  restriction `res`, and unique gluing for open covers) together with additive action maps
  `act g U : F.sec U →+ F.sec (g⁻¹ • U)` compatible with `1`, multiplication, and `res`.
  (Here `g⁻¹ • U` is the preimage `(g • ·)⁻¹' U` as an open set.)
- Given a `G`-invariant continuous map `π : C(X, Y)` (`∀ g x, π (g • x) = π x`), the
  invariant direct image `invPushforward π F` assigns to `V : Opens Y` the additive
  subgroup of `G`-invariant sections in `F.sec (Opens.comap π V)`.
- The canonical stalk morphism at `x : X` maps the stalk `(π^* F')_x = F'_{π(x)}`
  (the filtered colimit of `F'(V)` over open neighborhoods `V` of `π(x)`) to the stalk
  `F_x` (the filtered colimit of `F(U)` over open neighborhoods `U` of `x`) by sending
  the germ of `s ∈ F'(V)` to the germ of `s.1` on `π⁻¹(V)`.
- `theorem main` proves that:
  1. For every `(G, X, Y, π, F)`, there is a sheaf of abelian groups `F'` on `Y` whose
     sections over `V` are `InvSec π hπ F V` and whose restriction maps are induced by
     `F.res`.
  2. For every `x : X`, there is a canonical map
     `φ : Stalk F' (π x) → Stalk F x` sending the germ of any `s ∈ F'(V)` (`π x ∈ V`)
     to the germ of `s.1 ∈ F(π⁻¹ V)` (with `x ∈ π⁻¹ V`).
  3. There exists a `G`-equivariant sheaf (with `G = Multiplicative (ZMod 2)` and
     non-trivial `ℤ`-valued sections on the Sierpiński space `Fin 2`, `Y = PUnit`) for
     which `stalkMap` fails to be injective at some `x : X` (correcting the claim that
     `π^* F' → F` is always injective).
  4. There exists a `G`-equivariant sheaf (with `G = Multiplicative (ZMod 2)` acting on
     `ℤ` by sign on `X = PUnit`, `Y = PUnit`, matching a nontrivial stabilizer action on
     a fiber) for which `stalkMap` fails to be surjective.

We do not formalize GIT stability or projective bundles.
-/

open TopologicalSpace

namespace OMA.S_mo_249538

universe w u v

/-- Open set preimage under left multiplication by `g`. -/
def smulPreimage {G : Type w} [Group G] {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) (U : Opens X) : Opens X :=
  ⟨(fun x => g • x) ⁻¹' (U : Set X), U.isOpen.preimage (continuous_const_smul g)⟩

/-- A sheaf of abelian groups on a topological space `X`. -/
structure AbSheaf (X : Type u) [TopologicalSpace X] where
  sec : Opens X → Type v
  addComm : ∀ U, AddCommGroup (sec U)
  res : ∀ {U V : Opens X}, V ≤ U → (let _ := addComm U; let _ := addComm V; sec U →+ sec V)
  res_id : ∀ {U : Opens X} (s : sec U), res le_rfl s = s
  res_comp : ∀ {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : sec U),
    res h₂ (res h₁ s) = res (h₂.trans h₁) s
  glue : ∀ {V : Opens X} {ι : Type u} (U : ι → Opens X) (hU : ∀ i, U i ≤ V),
    (⨆ i, U i = V) → ∀ s : ∀ i, sec (U i),
    (∀ i j, res inf_le_left (s i) = res inf_le_right (s j)) →
    ∃! t : sec V, ∀ i, res (hU i) t = s i

instance {X : Type u} [TopologicalSpace X] (F : AbSheaf.{u, v} X) (U : Opens X) :
    AddCommGroup (F.sec U) := F.addComm U

/-- A `G`-equivariant sheaf of abelian groups on `X`. -/
structure EquivSheaf (G : Type w) [Group G] (X : Type u) [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] extends AbSheaf.{u, v} X where
  act : ∀ (g : G) (U : Opens X), sec U →+ sec (smulPreimage g U)
  act_one : ∀ {U : Opens X} (s : sec U),
    act 1 U s = toAbSheaf.res (show smulPreimage (1 : G) U ≤ U from fun _ hx => by simpa [smulPreimage] using hx) s
  act_mul : ∀ (g₁ g₂ : G) {U : Opens X} (s : sec U),
    act g₂ (smulPreimage g₁ U) (act g₁ U s) =
      toAbSheaf.res (show smulPreimage g₂ (smulPreimage g₁ U) ≤ smulPreimage (g₁ * g₂) U from fun _ hx => by simpa [smulPreimage, mul_smul] using hx) (act (g₁ * g₂) U s)
  act_res : ∀ (g : G) {U V : Opens X} (h : V ≤ U) (s : sec U),
    toAbSheaf.res (show smulPreimage g V ≤ smulPreimage g U from fun _ hx => h hx) (act g U s) =
      act g V (toAbSheaf.res h s)

/-- Equivalence relation defining germs at `x : X`. -/
def germSetoid {X : Type u} [TopologicalSpace X] (F : AbSheaf.{u, v} X) (x : X) :
    Setoid (Σ U : { U : Opens X // x ∈ U }, F.sec U.1) where
  r p q := ∃ (W : Opens X) (_ : x ∈ W) (hp : W ≤ p.1.1) (hq : W ≤ q.1.1),
    F.res hp p.2 = F.res hq q.2
  iseqv :=
    ⟨fun p => ⟨p.1.1, p.1.2, le_rfl, le_rfl, rfl⟩,
     fun ⟨W, hx, hp, hq, he⟩ => ⟨W, hx, hq, hp, he.symm⟩,
     fun ⟨W₁, hx₁, hp₁, hq₁, h₁⟩ ⟨W₂, hx₂, hp₂, hq₂, h₂⟩ =>
       ⟨W₁ ⊓ W₂, ⟨hx₁, hx₂⟩, inf_le_left.trans hp₁, inf_le_right.trans hq₂, by
         rw [← F.res_comp hp₁ inf_le_left, h₁, F.res_comp,
           ← F.res_comp hq₂ inf_le_right, ← h₂, F.res_comp]⟩⟩

/-- The stalk of `F` at `x : X` as the quotient of sections on open neighborhoods of `x`. -/
def Stalk {X : Type u} [TopologicalSpace X] (F : AbSheaf.{u, v} X) (x : X) : Type (max u v) :=
  Quotient (germSetoid F x)

/-- The germ of a section `s ∈ F(U)` at `x ∈ U`. -/
def germ {X : Type u} [TopologicalSpace X] (F : AbSheaf.{u, v} X) {x : X}
    (U : Opens X) (hx : x ∈ U) (s : F.sec U) : Stalk F x :=
  Quotient.mk (germSetoid F x) ⟨⟨U, hx⟩, s⟩

instance {X : Type u} [TopologicalSpace X] (F : AbSheaf.{u, v} X) (x : X) :
    Zero (Stalk F x) :=
  ⟨germ F ⊤ trivial 0⟩

/-- Invariant sections over `π⁻¹ V`. -/
def InvSec {G : Type w} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [ContinuousConstSMul G X]
    (π : C(X, Y)) (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (F : EquivSheaf.{w, u, v} G X) (V : Opens Y) : Type v :=
  { s : F.sec (Opens.comap π V) //
    ∀ g : G, F.act g (Opens.comap π V) s =
      F.res (show smulPreimage g (Opens.comap π V) ≤ Opens.comap π V from fun _ hx => by change π _ ∈ V; change π (_ • _) ∈ V at hx; rwa [hπ] at hx) s }

/-- The `G`-invariant direct image `(π_* F)^G` on `Y`. -/
def invPushforward {G : Type w} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [ContinuousConstSMul G X]
    (π : C(X, Y)) (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x)
    (F : EquivSheaf.{w, u, v} G X) :
    (Opens Y → Type v) :=
  InvSec π hπ F

theorem main : ∀ {G : Type w} [Group G] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [ContinuousConstSMul G X] (π : C(X, Y)) (hπ : ∀ g : G, ∀ x : X, π (g • x) = π x) (F : EquivSheaf.{w, u, v} G X), (∃ F' : AbSheaf.{u, v} Y, (∀ V : Opens Y, F'.sec V = InvSec π hπ F V) ∧ (∀ {U V : Opens Y} (h : V ≤ U) (s : F'.sec U), ∃ (s' : InvSec π hπ F U) (s'' : InvSec π hπ F V), HEq s s' ∧ HEq (F'.res h s) s'' ∧ s''.1 = F.res (Opens.comap_mono π h) s'.1) ∧ (∀ (x : X), ∃ φ : Stalk F' (π x) → Stalk F.toAbSheaf x, (∀ (V : Opens Y) (hv : π x ∈ V) (s : F'.sec V), ∃ s' : InvSec π hπ F V, HEq s s' ∧ φ (germ F' V hv s) = germ F.toAbSheaf (Opens.comap π V) hv s'.1))) ∧ (∃ (X₀ Y₀ : Type) (_ : TopologicalSpace X₀) (_ : TopologicalSpace Y₀) (_ : MulAction (Multiplicative (ZMod 2)) X₀) (_ : ContinuousConstSMul (Multiplicative (ZMod 2)) X₀) (π₀ : C(X₀, Y₀)) (hπ₀ : ∀ g : Multiplicative (ZMod 2), ∀ x : X₀, π₀ (g • x) = π₀ x) (F₀ : EquivSheaf.{0, 0, 0} (Multiplicative (ZMod 2)) X₀) (F₀' : AbSheaf.{0, 0} Y₀) (x₀ : X₀) (φ₀ : Stalk F₀' (π₀ x₀) → Stalk F₀.toAbSheaf x₀), (∀ (V : Opens Y₀) (hv : π₀ x₀ ∈ V) (s : F₀'.sec V), ∃ s' : InvSec π₀ hπ₀ F₀ V, HEq s s' ∧ φ₀ (germ F₀' V hv s) = germ F₀.toAbSheaf (Opens.comap π₀ V) hv s'.1) ∧ (∀ (V : Opens Y₀), F₀'.sec V = InvSec π₀ hπ₀ F₀ V) ∧ (∀ {U V : Opens Y₀} (h : V ≤ U) (s : F₀'.sec U), ∃ (s' : InvSec π₀ hπ₀ F₀ U) (s'' : InvSec π₀ hπ₀ F₀ V), HEq s s' ∧ HEq (F₀'.res h s) s'' ∧ s''.1 = F₀.res (Opens.comap_mono π₀ h) s'.1) ∧ ¬ Function.Injective φ₀) ∧ (∃ (X₁ Y₁ : Type) (_ : TopologicalSpace X₁) (_ : TopologicalSpace Y₁) (_ : MulAction (Multiplicative (ZMod 2)) X₁) (_ : ContinuousConstSMul (Multiplicative (ZMod 2)) X₁) (π₁ : C(X₁, Y₁)) (hπ₁ : ∀ g : Multiplicative (ZMod 2), ∀ x : X₁, π₁ (g • x) = π₁ x) (F₁ : EquivSheaf.{0, 0, 0} (Multiplicative (ZMod 2)) X₁) (F₁' : AbSheaf.{0, 0} Y₁) (x₁ : X₁) (φ₁ : Stalk F₁' (π₁ x₁) → Stalk F₁.toAbSheaf x₁), (∀ (V : Opens Y₁) (hv : π₁ x₁ ∈ V) (s : F₁'.sec V), ∃ s' : InvSec π₁ hπ₁ F₁ V, HEq s s' ∧ φ₁ (germ F₁' V hv s) = germ F₁.toAbSheaf (Opens.comap π₁ V) hv s'.1) ∧ (∀ (V : Opens Y₁), F₁'.sec V = InvSec π₁ hπ₁ F₁ V) ∧ (∀ {U V : Opens Y₁} (h : V ≤ U) (s : F₁'.sec U), ∃ (s' : InvSec π₁ hπ₁ F₁ U) (s'' : InvSec π₁ hπ₁ F₁ V), HEq s s' ∧ HEq (F₁'.res h s) s'' ∧ s''.1 = F₁.res (Opens.comap_mono π₁ h) s'.1) ∧ ¬ Function.Surjective φ₁) := by sorry

end OMA.S_mo_249538
