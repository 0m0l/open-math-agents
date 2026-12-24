import Mathlib

/-!
# Picard descent and the degree of the class, MO 262815

Let P be the strictly commutative Picard stack of [A → B] in degrees
-1,0. It is locally presented by objects b of B and arrows x→y labelled
by a in A with x+d(a)=y. Composition and tensor of arrows add labels.

There are two conventions worth distinguishing. For a P-torsor use n=1.
This includes ordinary A-gerbes when P=BA. For a gerbe banded by P
(one delooping higher, a P-banded 2-gerbe) use n=2. For discrete P=B
the latter convention recovers ordinary B-gerbes. The respective class
groups are hypercohomology in degrees 1 and 2 of the displayed complex.
Gerbes on the *underlying site* of P with a separate band would require
that band to be specified.

Here is the calculation with actual descent arrows. On a hypercover
choose local trivializations. In degree one b is the transition object
on double overlaps. On triple overlaps the comparison arrow goes from
b₀₂ to b₀₁+b₁₂. Its two composites on quadruple overlaps must agree.
One degree higher b is the defect object on triple overlaps, the arrow
compares the two tensor products on quadruple overlaps and coherence
is the pentagon on fivefold overlaps. In both descriptions the source is
the tensor product of the odd faces and the target the even faces.
A change of choices u has an arrow comparing b plus the even faces
of u to b' plus its odd faces, with the corresponding commuting diagram.
The structures below record these arrows and diagrams before passing
to cochains. They use different groups in each simplicial degree.

We use the standard effectivity of hyperdescent for stacks and 2-stacks:
the local objects and arrows can be chosen after refinement (the
presentation is the stackification of the indicated groupoid), and
conversely coherent transition data glue copies of the trivial object.
The final equivalence takes the quotient over *all* hypercovers by
changes of trivializations on common refinements. By the hypercover
theorem the cochain side computes derived hypercohomology. In particular
this does not require a single Čech cover to compute sheaf cohomology.
-/

namespace OMA.S_mo_262815

/-- Three adjacent total degrees. The letters U,B,D denote sections of
the degree-zero sheaf in degrees n-1,n,n+1, and V,A,W sections of
the degree-minus-one sheaf in degrees n,n+1,n+2. Each pair of maps
is the sum over even, respectively odd, pullback faces. -/
structure Window where
  U : AddCommGrpCat.{0}
  B : AddCommGrpCat.{0}
  D : AddCommGrpCat.{0}
  V : AddCommGrpCat.{0}
  A : AddCommGrpCat.{0}
  W : AddCommGrpCat.{0}
  u₀ : U →+ B
  u₁ : U →+ B
  b₀ : B →+ D
  b₁ : B →+ D
  v₀ : V →+ A
  v₁ : V →+ A
  a₀ : A →+ W
  a₁ : A →+ W
  d : V →+ B
  e : A →+ D
  squareB : ∀ u, (b₀-b₁) ((u₀-u₁) u) = 0
  squareA : ∀ v, (a₀-a₁) ((v₀-v₁) v) = 0
  naturality : ∀ v, (b₀-b₁) (d v) = e ((v₀-v₁) v)

structure Arrow {A B : AddCommGrpCat.{0}} (d : A →+ B) (x y : B) where
  label : A
  target : x + d label = y

structure Descent (S : Window) where
  obj : S.B
  iso : Arrow S.e (S.b₁ obj) (S.b₀ obj)
  coherence : S.a₀ iso.label = S.a₁ iso.label

abbrev Raw (S : Window) := S.B × S.A

def forgetData {S : Window} (x : Descent S) : Raw S := (x.obj,x.iso.label)

structure Change (S : Window) (x y : Raw S) where
  obj : S.U
  iso : Arrow S.d (x.1 + S.u₀ obj) (y.1 + S.u₁ obj)
  commutes : x.2 + S.v₀ iso.label = y.2 + S.v₁ iso.label

def boundary (S : Window) (t : S.U × S.V) : Raw S :=
  ((S.u₀-S.u₁) t.1 + S.d t.2, (S.v₀-S.v₁) t.2)

def differential (S : Window) (z : Raw S) : S.D × S.W :=
  ((S.b₀-S.b₁) z.1 - S.e z.2, (S.a₀-S.a₁) z.2)

abbrev Cycles (S : Window) := {z : Raw S // differential S z = 0}

variable {I : Type} (S : I → Window)
  (res : ∀ i j, Set (Raw (S i) → Raw (S j)))

def descRel (x y : Σ i, Descent (S i)) : Prop :=
  ∃ (k : I) (f : Raw (S x.1) → Raw (S k)) (g : Raw (S y.1) → Raw (S k)),
    f ∈ res x.1 k ∧ g ∈ res y.1 k ∧
    Nonempty (Change (S k) (f (forgetData x.2)) (g (forgetData y.2)))

def cohomRel (x y : Σ i, Cycles (S i)) : Prop :=
  ∃ (k : I) (f : Raw (S x.1) → Raw (S k)) (g : Raw (S y.1) → Raw (S k)),
    f ∈ res x.1 k ∧ g ∈ res y.1 k ∧
    ∃ t, g y.2.val - f x.2.val = boundary (S k) t

theorem main :
    (∀ T : Window,
      (∀ t, differential T (boundary T t) = 0) ∧
      (∀ z : Raw T, (∃ x : Descent T, forgetData x = z) ↔ differential T z = 0) ∧
      (∀ x y, Nonempty (Change T x y) ↔ ∃ t, y - x = boundary T t)) ∧
    (∀ (J : Type) (T : J → Window) (r : ∀ i j, Set (Raw (T i) → Raw (T j))),
      ∃ F : Quot (descRel T r) ≃ Quot (cohomRel T r),
        ∀ i (x : Descent (T i)), ∃ h : differential (T i) (forgetData x) = 0,
          F (Quot.mk _ ⟨i,x⟩) = Quot.mk _ ⟨i, ⟨forgetData x,h⟩⟩) := by
  sorry

end OMA.S_mo_262815
