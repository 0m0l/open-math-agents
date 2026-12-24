import Mathlib

/-!
# A game with generic filters

Source: https://mathoverflow.net/questions/194526/a-game-with-generic-filters
Credit: @Cameron-Lyons

Player I wins, even with the specific objective in Paul Larson's
comment. Every row has a one in some even column.

Work in the extension. K is a presentation of ω₁. A board codes an
ω-sequence of subsets of K. Countable rectangles of height a < ω₁
are a dense presentation of the Cohen poset. A test D a x reads just
that rectangle, and a filter hits D if one of its rectangles passes.
For play through column n-1 restrict tests to the first n columns.
In the payoff use all columns together, with a *common* height.

The theorem is uniform in the ground family V of tests. We state
the two ambient facts it uses in terms of the countable rectangles.

* Ground tests are closed under definition over ordinals below ω₁
  and bounded boards with old tests as parameters. Countable conjunction
  is allowed. All these objects and all countable sequences of old
  parameters are unchanged because the forcing is countably closed.
* Given any board h, there is a fresh Cohen board meeting every dense
  section at h of a ground-coded open test. Indeed under GCH the
  ω₂-chain condition gives a name for h using at most ω₁ coordinates.
  Use ω fresh coordinates over that intermediate extension. Rectangles
  are unchanged, so density of a section is absolute. This fact, called
  Fresh below, does not require h to be generic at all.

This formulation uses no internal truth predicate or genericity
oracle. A code in V is read on a new board by restriction to the
indicated countable height. The syntactic closure rules make explicit
which derived tests have to be old. The conclusion applies to *all*
finite generic histories, including those outside the chosen strategy.
-/

namespace OMA.S_mo_194526

noncomputable section

abbrev Col (K : Type) := K → Prop
abbrev Board (K : Type) := ℕ → Col K
abbrev Test (K : Type) := K → Board K → Prop

variable {K : Type} [LinearOrder K]

def omegaOne (K : Type) [LinearOrder K] : Prop :=
  (∀ a : K, Countable (Set.Iio a)) ∧ (∀ f : ℕ → K, ∃ a, ∀ n, f n < a)

def agree (a : K) (x y : Board K) := ∀ i j, j < a → (x i j ↔ y i j)
def localTest (d : Test K) := ∀ a x y, agree a x y → (d a x ↔ d a y)
def denseTest (d : Test K) :=
  ∀ a x, ∃ b y, a ≤ b ∧ agree a x y ∧ d b y
def hit (d : Test K) (x : Board K) := ∃ a, d a x
def reads (n : ℕ) (d : Test K) :=
  ∀ a x y, (∀ i < n, ∀ j < a, x i j ↔ y i j) → (d a x ↔ d a y)

def finiteGen (V : Set (Test K)) (n : ℕ) (x : Board K) :=
  ∀ d ∈ V, reads n d → denseTest d → hit d x

def fullGen (V : Set (Test K)) (x : Board K) :=
  ∀ d ∈ V, localTest d → denseTest d → hit d x

def bounded (x : Board K) := ∃ a, ∀ i j, a ≤ j → ¬x i j

/-- Projection from a tuple of variables. -/
inductive Var (T : Type) : {A : Type} → (A → T) → Prop
  | top {A : Type} : Var T (fun u : T × A => u.1)
  | pop {A B : Type} {f : A → T} : Var T f → Var T (fun u : B × A => f u.2)

/-- Definitions over the unchanged small objects. A definable matrix
can be used as an argument to an old local test, since only its bounded
restriction is read. The last rule quantifies over countable strings. -/
inductive Definable (V : Set (Test K)) : {A : Type} → (A → Prop) → Prop
  | truth {A : Type} : Definable V (fun _ : A => True)
  | lt {A : Type} {f g : A → K} : Var K f → Var K g → Definable V (fun u => f u < g u)
  | bound {A : Type} {f : A → K} (a : K) : Var K f → Definable V (fun u => a < f u)
  | entry {A : Type} {m : A → Board K} {f : A → K} (i : ℕ) :
      Var (Board K) m → Var K f → Definable V (fun u => m u i (f u))
  | param {A : Type} {f : A → K} {p : Col K} (a : K) :
      (∀ j, a ≤ j → ¬p j) → Var K f → Definable V (fun u => p (f u))
  | read {A : Type} {d : Test K} {f : A → K} {m : A → Board K} :
      d ∈ V → localTest d → Var K f →
      (∀ i, Definable V (fun u : K × A => m u.2 i u.1)) →
      Definable V (fun u => d (f u) (m u))
  | neg {A : Type} {p : A → Prop} : Definable V p → Definable V (fun u => ¬p u)
  | conj {A : Type} {p q : A → Prop} :
      Definable V p → Definable V q → Definable V (fun u => p u ∧ q u)
  | allN {A : Type} {p : ℕ → A → Prop} :
      (∀ n, Definable V (p n)) → Definable V (fun u => ∀ n, p n u)
  | someK {A : Type} {p : K × A → Prop} :
      Definable V p → Definable V (fun u => ∃ a, p (a,u))
  | someB {A : Type} {p : Board K × A → Prop} :
      Definable V p → Definable V (fun u => ∃ x, bounded x ∧ p (x,u))

def ground (V : Set (Test K)) :=
  ∀ d : Test K, localTest d →
    Definable V (fun u : K × Board K × Unit => d u.1 u.2.1) → d ∈ V

def sectionLocal (d : K → Board K → Board K → Prop) :=
  ∀ a h h' x x', agree a h h' → agree a x x' → (d a h x ↔ d a h' x')

def Fresh (V : Set (Test K)) :=
  ∀ h : Board K, ∃ x : Board K, ∀ d : K → Board K → Board K → Prop,
    sectionLocal d →
    Definable V (fun u : K × Board K × Board K × Unit => d u.1 u.2.1 u.2.2.1) →
    denseTest (fun a y => d a h y) → ∃ a, d a h x

def put (x : Board K) (n : ℕ) (c : Col K) : Board K :=
  fun i => if i = n then c else x i

def winning (V : Set (Test K)) (s : ℕ → Board K → Col K) :=
  (∀ n x y, (∀ i < 2*n, x i = y i) → s n x = s n y) ∧
  (∀ n x, finiteGen V (2*n) x → finiteGen V (2*n+1) (put x (2*n) (s n x))) ∧
  (∀ x, (∀ n, finiteGen V n x) → (∀ n, x (2*n) = s n x) →
    (∀ j, ∃ n, x (2*n) j) ∧ ¬fullGen V x)

theorem main :
    ∀ (I : Type) [LinearOrder I] [WellFoundedLT I] [OrderBot I] [NoMaxOrder I],
    omegaOne I → ∀ V : Set (Test I), ground V → Fresh V →
    (∀ n x, finiteGen V n x → ∃ c, finiteGen V (n+1) (put x n c)) ∧
    ∃ s, winning V s := by
  sorry

end

end OMA.S_mo_194526
