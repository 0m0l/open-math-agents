import Mathlib

namespace OMA.S_mo_138602
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter Topology
namespace MO138602

noncomputable abbrev torus (p : ℕ) [Fact p.Prime] :=
  Spec (CommRingCat.of (LaurentPolynomial (PadicInt p)))

noncomputable def family (p : ℕ) [Fact p.Prime] {S : Scheme.{0}}
    (a : S ⟶ Spec (CommRingCat.of (PadicInt p))) : Scheme.{0} :=
  pullback a (Spec.map (CommRingCat.ofHom
    (LaurentPolynomial.C : PadicInt p →+* LaurentPolynomial (PadicInt p))))

variable (X G : Type) [TopologicalSpace X] [Group G]

/-- Zariski right torsor for the locally constant sheaf G in stalk coordinates.
Choose an arbitrary origin in each stalk, without requiring continuity.
Sections are functions locally satisfying sec. Germs exist locally, are
stable under right translation and determined by their value at the point. -/
structure Bundle where
  sec : X → (X → G) → Prop
  exists_sec : ∀ x, ∃ s, sec x s
  local_sec : ∀ x s, sec x s → ∀ᶠ y in 𝓝 x, sec y s
  congr_sec : ∀ x s t, sec x s → s =ᶠ[𝓝 x] t → sec x t
  translate : ∀ x s, sec x s → ∀ g : G, sec x (fun y => s y * g)
  unique : ∀ x s t, sec x s → sec x t → s x = t x → s =ᶠ[𝓝 x] t

/-- One open neighbourhood per point. Values off overlaps are ignored. -/
structure Data where
  U : X → Set X
  opened : ∀ i, IsOpen (U i)
  center : ∀ i, i ∈ U i
  c : X → X → X → G
  lc : ∀ i j x, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x, c i j y = c i j x
  coc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → c i j x * c j k x = c i k x

variable {X G}

-- Equivariant maps are left multiplications. Composition is pointwise multiplication.
def Arrow (P Q : Bundle X G) (a : X → G) : Prop :=
  ∀ x s, P.sec x s ↔ Q.sec x (fun y => a y * s y)

/-- Changes of coordinates on the common refinement, in diagonal coordinates. -/
def Gauge (D E : Data X G) (a : X → G) : Prop :=
  ∀ i j x, x ∈ D.U i → x ∈ E.U j →
    ∀ᶠ y in 𝓝 x, E.c j y y * a y * D.c y i y = E.c j x x * a x * D.c x i x

def Glues (D : Data X G) (P : Bundle X G) : Prop :=
  ∀ x s, P.sec x s ↔ ∀ᶠ y in 𝓝 x, D.c x y y * s y = s x

variable {Y : Type} [TopologicalSpace Y]

def reindex (D : Data X G) (f : C(Y, X)) : Data Y G where
  U i := f ⁻¹' D.U (f i)
  opened _ := (D.opened _).preimage f.continuous
  center _ := D.center _
  c i j x := D.c (f i) (f j) (f x)
  lc _ _ x hi hj := (f.continuous.tendsto x).eventually (D.lc _ _ _ hi hj)
  coc _ _ _ _ hi hj hk := D.coc _ _ _ _ hi hj hk

def InverseImage (P : Bundle X G) (f : C(Y, X)) (Q : Bundle Y G) : Prop :=
  ∀ x t, Q.sec x t ↔ ∃ s, P.sec (f x) s ∧ t =ᶠ[𝓝 x] (s ∘ f)

/-- Surjective on objects, identity on arrow multipliers, compatible with
all continuous pullbacks, including those induced by base scheme maps. -/
def Presentation (X G : Type) [TopologicalSpace X] [Group G] : Prop :=
  (∀ D : Data X G, ∃ P, Glues D P) ∧
  (∀ P : Bundle X G, ∃ D, Glues D P) ∧
  (∀ (D E : Data X G) (P Q), Glues D P → Glues E Q →
    ∀ a, Gauge D E a ↔ Arrow P Q a) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (f : C(Y, X)) (D : Data X G) P Q,
    Glues D P → Glues (reindex D f) Q → InverseImage P f Q) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (f : C(Y, X)) (D E : Data X G) a,
    Gauge D E a → Gauge (reindex D f) (reindex E f) (a ∘ f))

def OneClass (X G : Type) [TopologicalSpace X] [Group G] : Prop :=
  ∃ T : Bundle X G, (∀ x s, T.sec x s ↔ ∀ᶠ y in 𝓝 x, s y = s x) ∧
    (∀ P : Bundle X G, ∃ a, Arrow T P a) ∧
    (∀ a, Arrow T T a ↔ ∃! g : G, a = fun _ => g)

end MO138602
open MO138602

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G],
    (∀ (S : Scheme.{0}) (a : S ⟶ Spec (CommRingCat.of (PadicInt p))),
      Presentation (family p a) G) ∧ OneClass (torus p) G := by sorry
end OMA.S_mo_138602
