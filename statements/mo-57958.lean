import Mathlib

/-!
# Microlocal geometry – a theorem of Verdier

Source: https://mathoverflow.net/questions/57958 (AFK, parts 1 and 2)
Credit: @Eloitor

We use the classical topology over ℂ, with sheaves of vector spaces over a field k.
Constructibility is with respect to algebraic Whitney stratifications. We state
both the comparison at 0 and the local comparison on the blow-up in Question 2.
Questions 1 and 3 concern methods of proof.

We give chain models to specify which map is to be invertible. In particular,
mere equality of dimensions of the two sets of stalk cohomology groups would
miss the comparison. The exponential cover is used throughout, with no passage
to monodromy invariants.
-/

namespace OMA.S_mo_57958

noncomputable section

open Filter Set
open scoped Topology

variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]

/-- Étale-space description of a bounded below complex of sheaves. A family of
stalk elements is a section near x if it belongs to localSections at x.
Families are padded arbitrarily outside their domains. The last three section
conditions give openness, existence of representatives and uniqueness of germs. -/
structure SheafComplex (k X : Type) [Field k] [TopologicalSpace X] where
  V : ℤ → X → ModuleCat.{0} k
  d : ∀ i x, V i x →ₗ[k] V (i+1) x
  dd : ∀ i x v, d (i+1) x (d i x v) = 0
  boundedBelow : ∃ b : ℤ, ∀ i, i < b → ∀ x, Subsingleton (V i x)
  localSections : ∀ i, X → Submodule k (∀ x, V i x)
  localAt : ∀ i x (s t : ∀ y, V i y), (∀ᶠ y in 𝓝 x, s y = t y) → s ∈ localSections i x → t ∈ localSections i x
  nearby : ∀ i x s, s ∈ localSections i x → ∀ᶠ y in 𝓝 x, s ∈ localSections i y
  realize : ∀ i x (v : V i x), ∃ s ∈ localSections i x, s x = v
  uniqueGerm : ∀ i x s, s ∈ localSections i x → s x = 0 → ∀ᶠ y in 𝓝 x, s y = 0
  differential : ∀ i x s, s ∈ localSections i x →
    (fun y => d i y (s y)) ∈ localSections (i+1) x

/-- Sections of the inverse image on a subspace A of Y. -/
def On (F : SheafComplex k X) (p : Y → X) (A : Set Y) (i : ℤ)
    (s : ∀ y, F.V i (p y)) : Prop :=
  ∀ y ∈ A, ∃ t ∈ F.localSections i (p y), ∀ᶠ z in 𝓝[A] y, s z = t (p z)

/-- Flabbiness degree by degree, used to compute derived direct images. -/
def FlabbyAlong (F : SheafComplex k X) (p : Y → X) (A : Set Y) : Prop :=
  ∀ i (U : Set Y), IsOpen U → ∀ s, On F p (A ∩ U) i s →
    ∃ t, On F p A i t ∧ ∀ y ∈ A ∩ U, t y = s y

/-- A complex at a filter, for instance the direct limit over shrinking
neighbourhoods of the sections upstairs. Values away from the filter are ignored. -/
structure Germs (k Y : Type) [Field k] where
  V : ℤ → Y → ModuleCat.{0} k
  d : ∀ i y, V i y →ₗ[k] V (i+1) y
  L : Filter Y
  valid : ∀ i, (∀ y, V i y) → Prop

namespace Germs

variable {Z : Type} (A : Germs k Y) (B : Germs k Z)

abbrev Family (i : ℤ) := ∀ y, A.V i y

def D (i : ℤ) (s : A.Family i) : A.Family (i+1) := fun y => A.d i y (s y)

def Cycle (i : ℤ) (s : A.Family i) : Prop :=
  A.valid i s ∧ ∀ᶠ y in A.L, A.D i s y = 0

def Boundary (i : ℤ) (s : A.Family (i+1)) : Prop :=
  ∃ t, A.valid i t ∧ ∀ᶠ y in A.L, A.D i t y = s y

/-- Check well-definedness and the chain identity on representatives. -/
def Chain (T : ∀ i, A.Family i →ₗ[k] B.Family i) : Prop :=
  ∀ i s, A.valid i s →
    B.valid i (T i s) ∧
    ((∀ᶠ y in A.L, s y = 0) → ∀ᶠ z in B.L, T i s z = 0) ∧
    ∀ᶠ z in B.L, B.D i (T i s) z = T (i+1) (A.D i s) z

/-- Injectivity and surjectivity on cohomology, in all degrees. -/
def QuasiIso (T : ∀ i, A.Family i →ₗ[k] B.Family i) : Prop :=
  A.Chain B T ∧ ∀ i : ℤ,
    (∀ s, A.Cycle (i+1) s → B.Boundary i (T (i+1) s) → A.Boundary i s) ∧
    (∀ t, B.Cycle (i+1) t → ∃ s, A.Cycle (i+1) s ∧ B.Boundary i (t - T (i+1) s))

end Germs

/-- Stalk at x of the direct image along b. -/
def Push {Z : Type} [TopologicalSpace Z] (J : SheafComplex k Y) (b : Y → Z)
    (x : Z) : Germs k Y where
  V := J.V
  d := J.d
  L := comap b (𝓝 x)
  valid i s := ∀ᶠ y in comap b (𝓝 x), s ∈ J.localSections i y

/-- Sections near the fibre in the subspace A. -/
def Over (F : SheafComplex k X) (p : Y → X) (A : Set Y) (x : X) : Germs k Y where
  V i y := F.V i (p y)
  d i y := F.d i (p y)
  L := comap p (𝓝 x) ⊓ 𝓟 A
  valid i s := ∃ U ∈ 𝓝 x, IsOpen U ∧ On F p (A ∩ p ⁻¹' U) i s

/-- A point stalk, with a singleton index for uniformity. -/
def Fibre (F : SheafComplex k X) (x : X) : Germs k Unit where
  V i _ := F.V i x
  d i _ := F.d i x
  L := ⊤
  valid _ _ := True

/-- A resolution of the inverse image of F along p. -/
structure Resolution (F : SheafComplex k X) (p : Y → X) (I : SheafComplex k Y) where
  map : ∀ i y, F.V i (p y) →ₗ[k] I.V i y
  sections : ∀ i y s, s ∈ F.localSections i (p y) →
    (fun z => map i z (s (p z))) ∈ I.localSections i y
  quasi : ∀ y, (Fibre F (p y)).QuasiIso (Fibre I y)
    (fun i => LinearMap.pi fun _ => (map i y).comp (LinearMap.proj (R := k) (φ := fun _ : Unit => F.V i (p y)) ()))
  flabby : FlabbyAlong I id univ

/-! For either the vector space or a blow-up chart, r is scaling in the
normal direction. The deformation is X × ℂ with projection (v,t) ↦ r t v.
Over the exponential cover, write a(v,u) = r (exp u) v, b(v,u) = (v,exp u).
Thus specialization is the restriction of Rb_* a^* I to t = 0. -/

def a (r : ℂ → X → X) (p : X × ℂ) : X := r (Complex.exp p.2) p.1

def b (p : X × ℂ) : X × ℂ := (p.1, Complex.exp p.2)

/-- J resolves a^* I. The maps sp realize the resolution of the restriction
of b_* J to t = 0 by K. They are defined on families, with only their values
on germs of sections relevant (linear maps extend over a field). -/
structure Specialization (r : ℂ → X → X) (I : SheafComplex k X)
    (J : SheafComplex k (X × ℂ)) (K : SheafComplex k X) where
  pull : Resolution I (a r) J
  sp : ∀ i x, (∀ p, J.V i p) →ₗ[k] K.V i x
  sections : ∀ i x s, (Push J b (x, 0)).valid i s →
    (fun y => sp i y s) ∈ K.localSections i x
  quasi : ∀ x, (Push J b (x, 0)).QuasiIso (Fibre K x)
    (fun i => LinearMap.pi fun _ => sp i x)
  flabby : FlabbyAlong K id univ

def Cover (f : X → ℂ) : Set (X × ℂ) := {q | f q.1 = Complex.exp q.2}

def Nearby (F : SheafComplex k X) (f : X → ℂ) (x : X) :=
  Over F Prod.fst (Cover f) x

/-- Use the slice z = 0 as a copy of X for ordinary stalks. -/
def Slice (X : Type) : Set (X × ℂ) := {q | q.2 = 0}

variable {r : ℂ → X → X} {I K : SheafComplex k X} {J : SheafComplex k (X × ℂ)}

/-- At q = (v,w) on the cover, lift f near v by
w + log(f(v') / f(v)). Since f(r t v') = t f(v'), adding u gives a lift
at r (exp u) v'. Pull the section there to J and take its germ at (v,0).
On the ordinary slice the logarithm coordinate is just zero. -/
def Transfer (M : Specialization r I J K) (z : X × ℂ → X × ℂ → ℂ) (i : ℤ) :
    (∀ q : X × ℂ, I.V i q.1) →ₗ[k] (∀ q : X × ℂ, K.V i q.1) :=
  LinearMap.pi fun q => (M.sp i q.1).comp (LinearMap.pi fun p =>
    (M.pull.map i p).comp (LinearMap.proj (a r p, z q p)))

def LiftLog (f : X → ℂ) (q p : X × ℂ) : ℂ :=
  q.2 + Complex.log (f p.1 / f q.1) + p.2

/-- The arrow whose cone gives vanishing cycles. -/
def ToNearby (F : SheafComplex k X) (i : ℤ) :
    (∀ q : X × ℂ, F.V i q.1) →ₗ[k] (∀ q : X × ℂ, F.V i q.1) :=
  LinearMap.pi fun q => LinearMap.proj (q.1, 0)

/-- Map of triangles. Vanishing cycles are the cone of ordinary → nearby.
The square commutes on germs (the coordinate z is ignored on ordinary
sections), so the two quasi-isomorphisms express exactly the nearby and
vanishing comparisons together, by two out of three. -/
def Comparison (M : Specialization r I J K) (f : X → ℂ) (x : X) (generic : Prop) : Prop :=
  let A := Over I Prod.fst (Slice X) x
  let B := Over K Prod.fst (Slice X) x
  let C := Nearby I f x
  let D := Nearby K f x
  let T := Transfer M (fun _ _ => 0)
  let S := Transfer M (LiftLog f)
  A.Chain B T ∧ C.Chain D S ∧
  (∀ i s, A.valid i s →
    ∀ᶠ q in D.L, S i (ToNearby I i s) q = ToNearby K i (T i s) q) ∧
  (generic → C.QuasiIso D S ∧ A.QuasiIso B T)

/-- A flabby model for p^*F and one for its specialization. We ask for
flabbiness also on the exponential cover, so ordinary sections there compute
derived sections. One can use degreewise injectives since the projection
of this cover is a local homeomorphism with exact extension by zero. -/
def Compare (F : SheafComplex k X) (p : X → X) (r : ℂ → X → X) (f : X → ℂ)
    (points : Set X) (generic : Prop) : Prop :=
  ∃ (I K : SheafComplex k X) (J : SheafComplex k (X × ℂ))
    (_ : Resolution F p I) (M : Specialization r I J K),
    FlabbyAlong I Prod.fst (Cover f) ∧ FlabbyAlong K Prod.fst (Cover f) ∧
    ∀ x ∈ points, Comparison M f x generic

/-! Constructibility and genericity. -/

abbrev Space (n : ℕ) := Fin n → ℂ

variable {n : ℕ}

/-- The cohomology sheaves of p^*F have finite local frames along S.
Represent the frame near each point by germs of cycles in F. -/
def LocalSystems (F : SheafComplex k X) (p : Y → X) (S : Set Y) : Prop :=
  ∀ (i : ℤ) (x : Y), x ∈ S →
    ∃ (m : ℕ) (s : Fin m → ∀ u, F.V (i+1) u),
    (∀ j, s j ∈ F.localSections (i+1) (p x)) ∧
    ∀ᶠ y in 𝓝[S] x,
      (∀ j, F.d (i+1) (p y) (s j (p y)) = 0) ∧
      ∀ v : F.V (i+1) (p y), F.d (i+1) (p y) v = 0 →
        ∃! c : Fin m → k, ∃ w : F.V i (p y),
          v = (∑ j, c j • s j (p y)) + F.d i (p y) w

def Bounded (F : SheafComplex k X) : Prop :=
  ∃ b : ℤ, ∀ i, b < i → ∀ x v, F.d (i+1) x v = 0 → ∃ w, F.d i x w = v

def Algebraic (S : Set (Space n)) : Prop :=
  ∃ P : Set (MvPolynomial (Fin n) ℂ), S = {x | ∀ p ∈ P, MvPolynomial.eval x p = 0}

/-- Locally closed smooth complex algebraic stratum in affine space,
written locally in holomorphic coordinates as a linear subspace. -/
def Stratum (S : Set (Space n)) : Prop :=
  (∃ A B, Algebraic A ∧ Algebraic B ∧ S = A ∩ Bᶜ) ∧
  IsPreconnected S ∧ S.Nonempty ∧
  ∀ x ∈ S, ∃ (U V : Set (Space n)) (g h : Space n → Space n)
    (L : Submodule ℂ (Space n)),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ DifferentiableOn ℂ g U ∧ DifferentiableOn ℂ h V ∧
    MapsTo g U V ∧ MapsTo h V U ∧ LeftInvOn h g U ∧ LeftInvOn g h V ∧
    ∀ y ∈ U, (y ∈ S ↔ g y ∈ L)

def WhitneyB (S T : Set (Space n)) : Prop :=
  ∀ x ∈ T, ∀ u v : ℕ → Space n,
    (∀ j, u j ∈ S ∧ v j ∈ T) → Tendsto u atTop (𝓝 x) → Tendsto v atTop (𝓝 x) →
    Tendsto (fun j => Metric.infDist (u j - v j) (tangentConeAt ℂ S (u j)) /
      ‖u j - v j‖) atTop (𝓝 0)

/-- An adapted stratification for the inverse image of F. -/
def Adapted (F : SheafComplex k X) (p : Space n → X) (P : Set (Set (Space n))) : Prop :=
  P.Finite ∧ ⋃₀ P = univ ∧ P.Pairwise Disjoint ∧
  (∀ S ∈ P, Stratum S ∧ LocalSystems F p S) ∧
  ∀ S ∈ P, ∀ T ∈ P, S ≠ T → (closure S ∩ T).Nonempty → T ⊆ closure S ∧ WhitneyB S T

/-! In chart j of the blow-up, x j is the fibre coordinate and all other
coordinates are the affine coordinates of the direction. The normal bundle of
the exceptional divisor has these same charts. The linearization of ℓ ∘ blow
in the normal coordinate is ℓ ∘ blow itself. -/

def direction (j : Fin n) (x : Space n) : Space n := Function.update x j 1

def blow (j : Fin n) (x : Space n) : Space n := x j • direction j x

def scaleNormal (j : Fin n) (t : ℂ) (x : Space n) : Space n :=
  Function.update x j (t * x j)

def exceptional (j : Fin n) : Set (Space n) := {x | x j = 0}

def intersection (j : Fin n) (ℓ : Space n →ₗ[ℂ] ℂ) : Set (Space n) :=
  {x | x j = 0 ∧ ℓ (direction j x) = 0}

/-- The strict transform has equation ℓ(direction) = 0. Its derivative
on a tangent vector w is obtained by setting coordinate j of w to zero. -/
def TransverseChart (F : SheafComplex k (Space n)) (ℓ : Space n →ₗ[ℂ] ℂ)
    (j : Fin n) : Prop :=
  ∃ P, Adapted F (blow j) P ∧ ∀ S ∈ P,
    Disjoint S (exceptional j) ∨
    (S ⊆ exceptional j ∧ ∀ x ∈ S ∩ intersection j ℓ,
      ∃ w ∈ tangentConeAt ℂ S x, ℓ (Function.update w j 0) ≠ 0)

/-- Verdier's genericity test is local on the blow-up. The second conjunct
is Question 2 in each chart, at every point of the specified intersection. -/
theorem main :
    ∀ (k : Type) [Field k] (n : ℕ) (F : SheafComplex k (Space n)),
    Bounded F → (∃ P, Adapted F id P) →
    ∀ ℓ : Space n →ₗ[ℂ] ℂ,
      Compare F id (fun t v => t • v) ℓ {0} (∀ j, TransverseChart F ℓ j) ∧
      ∀ j, TransverseChart F ℓ j →
        Compare F (blow j) (scaleNormal j) (fun x => ℓ (blow j x)) (intersection j ℓ) True := by
  sorry

end

end OMA.S_mo_57958
