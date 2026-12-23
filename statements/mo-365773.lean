import Mathlib

/-!
Source: https://mathoverflow.net/questions/365773

The question compares Fresnel–van der Put, Definition 4.3.1, with
Bosch–Güntzer–Remmert, Definition 9.3.1/4. Its mathematical claim is that
the literal Fresnel–van der Put requirements permit a G-ringed space with
strong affinoid charts which fails (G2). In the proposed construction the
admissible opens stay the same, and a strong cover is retained if it is
trivial or refines the restrictions of a fixed affinoid atlas.

We use the split affinoid of three rational points over ℚ₂. Its opens are
all subsets and its strong admissible covers are all set covers. Indeed
each subset is the single rational domain |1 - e| ≤ |e| for its
characteristic idempotent e. All set covers have finite rational subcovers
because the space is finite. The rational localization on this domain is
the coordinate projection onto the factors indexed by that subset:
the relation 1 - e = eZ forces 1 - e = 0 (multiply by 1 - e), then Z = 0.
Thus the strong structure sheaf has the algebras Sections U and the
usual restrictions. The statement checks the Tate quotient presentations,
the rational domains and their coordinate quotient maps, and the
identification of the points with evaluation maximal ideals.
The singleton charts have their full strong cover systems. Admissibility
of opens is local on this atlas since every subset is open, so (G0) and
(G1) hold as well. The stalks are the field ℚ₂, since the singleton of
each point is its smallest admissible neighborhood.

The theorem checks the three cover rules of Fresnel–van der Put
Definition 2.4.1, the sheaf condition, the admissible strong affinoid
atlas, and failure of (G2). It concerns the definitions as printed.
Whether the omission was accidental is a question about author intent.
-/

namespace OMA.S_mo_365773

open Set

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev K := ℚ_[2]
abbrev Point := Fin 3
abbrev Open := Set Point
abbrev Family := Set Open
abbrev CoverSystem := Open → Family → Prop

abbrev Sections (U : Open) := U → K

noncomputable def Tate (n : ℕ) :
    Subalgebra K (MvPowerSeries (Fin n) K) :=
  { MvPowerSeries.IsRestricted.subring (fun _ : Fin n => (1 : ℝ)) with
    algebraMap_mem' := fun a => MvPowerSeries.isRestricted_C _ a }

def AffinoidAlgebra (U : Open) : Prop :=
  ∃ (n : ℕ) (q : Tate n →ₐ[K] Sections U), Function.Surjective q

def IsCover (U : Open) (C : Family) : Prop := ⋃₀ C = U

def Refines (D C : Family) : Prop := ∀ V ∈ D, ∃ W ∈ C, V ⊆ W

def On (C : Family) (U : Open) : Family := (fun V => V ∩ U) '' C

def SingletonAtlas : Family := Set.range (fun x : Point => ({x} : Open))

def Restricted (U : Open) (C : Family) : Prop :=
  IsCover U C ∧ (C = {U} ∨ Refines C (On SingletonAtlas U))

/-- The FvdP cover rules when all subsets are admissible opens. -/
structure IsGTopology (T : CoverSystem) : Prop where
  covers : ∀ U C, T U C → IsCover U C
  trivial : ∀ U, T U {U}
  pullback : ∀ {U V C}, V ⊆ U → T U C → T V (On C V)
  transitive : ∀ {U : Open} {C : Family} (D : C → Family), T U C →
    (∀ V : C, T V.1 (D V)) → T U (⋃ V : C, D V)

/-- Matching and unique gluing for the presheaf of algebras of functions. -/
def IsSheaf (T : CoverSystem) : Prop :=
  ∀ (U : Open) (C : Family), T U C →
    ∀ f : ∀ V : C, Sections V.1,
      (∀ (V W : C) (x : Point) (hxV : x ∈ V.1) (hxW : x ∈ W.1),
        f V ⟨x, hxV⟩ = f W ⟨x, hxW⟩) →
      ∃! g : Sections U,
        ∀ (V : C) (x : Point) (hxV : x ∈ V.1) (hxU : x ∈ U),
          g ⟨x, hxU⟩ = f V ⟨x, hxV⟩

def HasStrongAffinoidAtlas (T : CoverSystem) : Prop :=
  T univ SingletonAtlas ∧
    ∀ x : Point, AffinoidAlgebra {x} ∧
      ∀ (U : Open), U ⊆ {x} → ∀ C, (T U C ↔ IsCover U C)

def G2 (T : CoverSystem) : Prop :=
  ∀ U C, IsCover U C → (T U C ↔ ∃ D, T U D ∧ Refines D C)

noncomputable def EvalIdeal (U : Open) (x : U) : Ideal (Sections U) :=
  RingHom.ker (Pi.evalRingHom (fun _ : U => K) x)

/-- A rational domain with denominator e and numerator 1 - e. -/
def RationalModel (U : Open) : Prop :=
  ∃ e : Point → K,
    e * e = e ∧ U = {x | ‖(1 - e) x‖ ≤ ‖e x‖} ∧
    ∃ q : (Point → K) →ₐ[K] Sections U,
      (∀ f (x : U), q f x = f x.1) ∧ Function.Surjective q ∧
      RingHom.ker q.toRingHom = Ideal.span {1 - e}

def HasSplitAffinoidModel : Prop :=
  ∀ U : Open, AffinoidAlgebra U ∧ RationalModel U ∧ Function.Injective (EvalIdeal U) ∧
    ∀ I : Ideal (Sections U), I.IsMaximal ↔ ∃ x : U, EvalIdeal U x = I

theorem main :
    HasSplitAffinoidModel ∧
    IsGTopology Restricted ∧ IsSheaf Restricted ∧
    HasStrongAffinoidAtlas Restricted ∧ ¬ G2 Restricted := by
  sorry

end OMA.S_mo_365773
