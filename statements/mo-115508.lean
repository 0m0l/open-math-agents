import Mathlib

/-!
Source: https://mathoverflow.net/questions/115508

The question asks which generators and differentials to add to a source dg category to
turn strictly unital A-infinity functors into dg functors. It explicitly asks for simple
examples. We give the first case with a nontrivial composable pair, the k-linear category
of the chain 0 → 1 → 2, concentrated in degree zero.

Over any commutative ring k, retain the three objects, retain closed generators a : 0 → 1,
b : 1 → 2, c : 0 → 2, and replace the equation b ∘ a = c by a freely adjoined generator
h : 0 → 2 of degree −1 with differential b ∘ a − c. Thus the only enlarged Hom has
degree-zero basis b ∘ a, b ∘ a − c and degree −1 basis h. The projection to the original
category identifies b ∘ a with c. It is the identity on objects and a chain homotopy
equivalence on every Hom, hence a quasi-equivalence.

For every target dg k-category, dg functors from the enlarged category correspond
bijectively to strictly unital A-infinity functors from the chain. In the sign convention
d(F₂(b,a)) = F₁(b) ∘ F₁(a) − F₁(c), the data are three objects, three closed degree-zero
images of the nonidentity arrows, and one degree −1 homotopy with the displayed
differential. Strict unitality and multilinearity eliminate all higher data: three
nonidentity arrows cannot form a composable string. The bijection takes the four
generators to these four images, in order.
-/

namespace OMA.S_mo_115508

open scoped BigOperators

universe w u v u' v'

/-- A dg category written on the total modules of its Hom complexes. -/
structure DgData (k : Type w) [CommRing k] where
  Obj : Type u
  Hom : Obj → Obj → ModuleCat.{v} k
  idn : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  d : (X Y : Obj) → Hom X Y →ₗ[k] Hom X Y
  proj : (X Y : Obj) → ℤ → Hom X Y →ₗ[k] Hom X Y

variable {k : Type w} [CommRing k]

def DgData.InDegree (C : DgData k) {X Y : C.Obj} (n : ℤ) (x : C.Hom X Y) : Prop :=
  C.proj X Y n x = x

/-- Orthogonal projections with finite decompositions describe a direct-sum grading. -/
structure DgData.Valid (C : DgData k) : Prop where
  project : ∀ X Y n m (x : C.Hom X Y),
    C.proj X Y n (C.proj X Y m x) = if n = m then C.proj X Y m x else 0
  decompose : ∀ X Y (x : C.Hom X Y), ∃ S : Finset ℤ, (∑ n ∈ S, C.proj X Y n x) = x
  d_sq : ∀ X Y (x : C.Hom X Y), C.d X Y (C.d X Y x) = 0
  d_degree : ∀ X Y n (x : C.Hom X Y), C.InDegree n x → C.InDegree (n + 1) (C.d X Y x)
  id_degree : ∀ X, C.InDegree 0 (C.idn X)
  id_closed : ∀ X, C.d X X (C.idn X) = 0
  id_comp : ∀ X Y (f : C.Hom X Y), C.comp (C.idn X) f = f
  comp_id : ∀ X Y (f : C.Hom X Y), C.comp f (C.idn Y) = f
  assoc : ∀ W X Y Z (f : C.Hom W X) (g : C.Hom X Y) (h : C.Hom Y Z),
    C.comp (C.comp f g) h = C.comp f (C.comp g h)
  add_comp : ∀ X Y Z (f f' : C.Hom X Y) (g : C.Hom Y Z),
    C.comp (f + f') g = C.comp f g + C.comp f' g
  comp_add : ∀ X Y Z (f : C.Hom X Y) (g g' : C.Hom Y Z),
    C.comp f (g + g') = C.comp f g + C.comp f g'
  smul_comp : ∀ X Y Z (r : k) (f : C.Hom X Y) (g : C.Hom Y Z),
    C.comp (r • f) g = r • C.comp f g
  comp_smul : ∀ X Y Z (r : k) (f : C.Hom X Y) (g : C.Hom Y Z),
    C.comp f (r • g) = r • C.comp f g
  comp_degree : ∀ X Y Z n m (f : C.Hom X Y) (g : C.Hom Y Z),
    C.InDegree n f → C.InDegree m g → C.InDegree (n + m) (C.comp f g)
  leibniz : ∀ X Y Z m (f : C.Hom X Y) (g : C.Hom Y Z), C.InDegree m g →
    C.d X Z (C.comp f g) =
      C.comp f (C.d Y Z g) + (if Even m then (1 : k) else -1) • C.comp (C.d X Y f) g

structure DgMap (A : DgData.{w,u,v} k) (B : DgData.{w,u',v'} k) where
  obj : A.Obj → B.Obj
  hom : (X Y : A.Obj) → A.Hom X Y →ₗ[k] B.Hom (obj X) (obj Y)
  map_id : ∀ X, hom X X (A.idn X) = B.idn (obj X)
  map_comp : ∀ X Y Z (f : A.Hom X Y) (g : A.Hom Y Z),
    hom X Z (A.comp f g) = B.comp (hom X Y f) (hom Y Z g)
  map_d : ∀ X Y (f : A.Hom X Y), hom X Y (A.d X Y f) = B.d (obj X) (obj Y) (hom X Y f)
  map_proj : ∀ X Y n (f : A.Hom X Y),
    hom X Y (A.proj X Y n f) = B.proj (obj X) (obj Y) n (hom X Y f)

inductive Vertex where
  | zero | one | two

abbrev triangleHom (V : ModuleCat.{w} k) : Vertex → Vertex → ModuleCat.{w} k
  | .two, .zero | .two, .one | .one, .zero => ModuleCat.of k PUnit
  | .zero, .two => V
  | _, _ => ModuleCat.of k k

def triangleId (V : ModuleCat.{w} k) : (X : Vertex) → triangleHom V X X
  | .zero | .one | .two => (1 : k)

def triangleComp {V : ModuleCat.{w} k} (p : V) :
    (X Y Z : Vertex) → triangleHom V X Y → triangleHom V Y Z → triangleHom V X Z
  | .zero, .one, .two => fun f g => (((· * ·) : k → k → k) g f) • p
  | .zero, .zero, .two => fun f g => ((· • ·) : k → V → V) f g
  | .zero, .two, .two => fun f g => ((· • ·) : k → V → V) g f
  | .zero, .zero, .zero | .zero, .zero, .one | .zero, .one, .one
  | .one, .one, .one | .one, .one, .two | .one, .two, .two | .two, .two, .two =>
    fun f g => (((· * ·) : k → k → k) g f)
  | _, _, _ => fun _ _ => 0

def degreeZero (V : ModuleCat.{w} k) (n : ℤ) : V →ₗ[k] V :=
  if n = 0 then LinearMap.id else 0

abbrev triangle (V : ModuleCat.{w} k) (p : V) (d : V →ₗ[k] V)
    (proj : ℤ → V →ₗ[k] V) : DgData.{w,0,w} k where
  Obj := Vertex
  Hom := triangleHom V
  idn := triangleId V
  comp := fun {X Y Z} => triangleComp p X Y Z
  d := fun X Y => match X, Y with
    | .zero, .two => d
    | _, _ => 0
  proj := fun X Y => match X, Y with
    | .zero, .two => proj
    | X', Y' => degreeZero (triangleHom V X' Y')

abbrev chain (k : Type w) [CommRing k] : DgData.{w,0,w} k :=
  triangle (ModuleCat.of k k) 1 0 (degreeZero _)

/-- Coordinates are the coefficients of the composite, its difference with c, and h. -/
abbrev ResHom (k : Type w) [CommRing k] : ModuleCat.{w} k := ModuleCat.of k (k × k × k)

def resD : ResHom k →ₗ[k] ResHom k where
  toFun x := (0, x.2.2, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def resProj (n : ℤ) : ResHom k →ₗ[k] ResHom k where
  toFun x := if n = 0 then (x.1, x.2.1, 0) else if n = -1 then (0, 0, x.2.2) else 0
  map_add' _ _ := by split_ifs <;> simp
  map_smul' _ _ := by split_ifs <;> simp

abbrev resolution (k : Type w) [CommRing k] : DgData.{w,0,w} k :=
  triangle (ResHom k) (1, 0, 0) resD resProj

def arrowA : (resolution k).Hom Vertex.zero Vertex.one := (1 : k)
def arrowB : (resolution k).Hom Vertex.one Vertex.two := (1 : k)
def arrowC : (resolution k).Hom Vertex.zero Vertex.two := ((1, -1, 0) : k × k × k)
def arrowH : (resolution k).Hom Vertex.zero Vertex.two := ((0, 0, 1) : k × k × k)

structure CoherentDiagram (B : DgData k) where
  X : Vertex → B.Obj
  a : B.Hom (X .zero) (X .one)
  b : B.Hom (X .one) (X .two)
  c : B.Hom (X .zero) (X .two)
  h : B.Hom (X .zero) (X .two)
  deg_a : B.InDegree 0 a
  deg_b : B.InDegree 0 b
  deg_c : B.InDegree 0 c
  deg_h : B.InDegree (-1) h
  closed_a : B.d _ _ a = 0
  closed_b : B.d _ _ b = 0
  closed_c : B.d _ _ c = 0
  dh : B.d _ _ h = B.comp a b - c

def testGenerators (B : DgData k)
    (e : DgMap (resolution k) B ≃ CoherentDiagram B) : Prop :=
  ∀ F, (e F).X = F.obj ∧
    HEq (e F).a (F.hom _ _ arrowA) ∧ HEq (e F).b (F.hom _ _ arrowB) ∧
    HEq (e F).c (F.hom _ _ arrowC) ∧ HEq (e F).h (F.hom _ _ arrowH)

/-- The augmentation and section are identity on the common object type. -/
def HomRetract (A R : DgData.{w,0,w} k) (q : DgMap R A) (s : DgMap A R) : Prop :=
  ∃ e : ∀ X, s.obj (q.obj X) = X,
    (∀ X Y (x : A.Hom (q.obj X) (q.obj Y)),
      HEq (q.hom _ _ (s.hom _ _ x)) x) ∧
    ∃ h : ∀ X Y, R.Hom X Y →ₗ[k] R.Hom X Y,
      (∀ X Y n (x : R.Hom X Y), R.InDegree n x → R.InDegree (n - 1) (h X Y x)) ∧
      ∀ X Y (x : R.Hom X Y),
        x - (e X ▸ e Y ▸ s.hom _ _ (q.hom X Y x)) =
          R.d X Y (h X Y x) + h X Y (R.d X Y x)

theorem main : ∀ (k : Type w) [CommRing k],
    (chain k).Valid ∧ (resolution k).Valid ∧
    (∃ q : DgMap (resolution k) (chain k), ∃ s : DgMap (chain k) (resolution k),
      (∀ X, q.obj X = X) ∧ (∀ X, s.obj X = X) ∧
      HEq (q.hom _ _ arrowA) (1 : k) ∧ HEq (q.hom _ _ arrowB) (1 : k) ∧
      HEq (q.hom _ _ arrowC) (1 : k) ∧ HEq (q.hom _ _ arrowH) (0 : k) ∧
      HomRetract (chain k) (resolution k) q s) ∧
    ∀ (B : DgData.{w,u,v} k), B.Valid →
      ∃ e : DgMap (resolution k) B ≃ CoherentDiagram B, testGenerators B e := by
  sorry

end OMA.S_mo_115508
