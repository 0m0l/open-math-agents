import Mathlib

/-!
# The Whitehead realization question for graded Lie algebras

https://mathoverflow.net/questions/88645

There is a realization among the examples, but there is no uniform affirmative
answer. The Heisenberg algebra with generators a_i for nonzero i and central
generator a_0 has zero bracket on the nonnegative part. We realize it with
degree zero included. We also give a negative example.
We use the full Witt algebra, with basis L_i = z^(i+1) d/dz. All its
homogeneous spaces are copies of C. We also give a necessary condition
for arbitrary graded targets. Degree zero is essential, as suggested by
Fernando Muro's comment about the positive truncation.

We use integral homotopy groups, with the group operation written additively.
No topology or pre-existing scalar action on these groups is required.
The complex vector space structure can be transported across an isomorphism.
-/

namespace OMA.S_mo_88645

open scoped unitInterval

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X}

abbrev Box (m : ℕ) := Fin (m+1) → I
abbrev Based (x : X) (m : ℕ) := ↥(GenLoop (Fin (m+1)) X x)
abbrev PiAt (x : X) (m : ℕ) := Additive (HomotopyGroup.Pi (m+1) X x)

def cls {m : ℕ} (a : Based x m) : PiAt x m :=
  Additive.ofMul (Quotient.mk (GenLoop.Homotopic.setoid _ x) a)

/-- Change of base point along a loop, in the left action convention.
The entire boundary traces the loop from its initial to its terminal point.
Transport takes the class at the terminal end back to the initial end. -/
def Track {n : ℕ} (p : Based x 0) (b a : Based x n) : Prop :=
  ∃ H : C(I × Box n, X), (∀ y, H (0,y) = b.val y) ∧
    (∀ y, H (1,y) = a.val y) ∧
    ∀ t y, y ∈ Cube.boundary (Fin (n+1)) → H (t,y) = p.val (fun _ => t)

/-- For a loop and a higher sphere the Whitehead product is the
difference of the transported sphere and the original sphere. -/
def Mixed {n : ℕ} (p : Based x 0) (a : Based x n) (c : PiAt x n) : Prop :=
  ∃ b : Based x n, Track p b a ∧ cls b - cls a = c

/-- The boundary of the product of the two representing disks. -/
def Shell (m n : ℕ) := {z : Box m × Box n |
  z.1 ∈ Cube.boundary (Fin (m+1)) ∨ z.2 ∈ Cube.boundary (Fin (n+1))}

/-- The attaching-map definition of the unshifted positive Whitehead product.
At time zero the two faces carry the two maps out of the wedge. At time one
only the outward first face u₀ = 1 carries the output, in boundary orientation.
The all-zero corner stays fixed. -/
def Attaches {m n : ℕ} (a : Based x m) (b : Based x n) (c : Based x (m+n)) : Prop :=
  ∃ H : C(I × Shell m n, X),
    (∀ z : Shell m n, z.val.1 ∈ Cube.boundary (Fin (m+1)) →
      H (0,z) = b.val z.val.2) ∧
    (∀ z : Shell m n, z.val.2 ∈ Cube.boundary (Fin (n+1)) →
      H (0,z) = a.val z.val.1) ∧
    (∀ z : Shell m n, z.val.1 0 = 1 →
      H (1,z) = c.val (fun j => Fin.append (m := m) (n := n+1)
        (fun i : Fin m => z.val.1 i.succ) z.val.2 (Fin.cast (Nat.add_assoc m n 1) j))) ∧
    (∀ z : Shell m n, z.val.1 0 ≠ 1 → H (1,z) = x) ∧
    ∀ t (z : Shell m n), z.val.1 = 0 → z.val.2 = 0 → H (t,z) = x

variable (G : ℕ → Type v) [∀ i, AddCommGroup (G i)]
abbrev BracketData := ∀ m n : ℕ, G m → G n → G (m+n)

def leftZero (B : BracketData G) (n : ℕ) (h : G 0) (a : G n) : G n :=
  (Nat.zero_add n) ▸ B 0 n h a

/-- Preservation of Whitehead products in all bidegrees. For two loops the
product is the commutator, trivial since the first group is abelian here.
For a loop and a higher sphere the product is the change of base point
minus the original class. The shifted bracket has sign (-1)^m on the
ordinary attaching map, hence the reversed mixed bracket has opposite sign. -/
def Realizes (B : BracketData G) (x : X) : Prop :=
  ∃ e : ∀ i, PiAt x i ≃+ G i,
    (∀ a b, B 0 0 a b = 0) ∧
    (∀ n, 0 < n → ∀ (p : Based x 0) (b a : Based x n), Track p b a →
      leftZero G B n (e 0 (cls p)) (e n (cls a)) = e n (cls b) - e n (cls a) ∧
      B n 0 (e n (cls a)) (e 0 (cls p)) = e n (cls a) - e n (cls b)) ∧
    ∀ m n, 0 < m → 0 < n → ∀ (a : Based x m) (b : Based x n) (c : Based x (m+n)),
      Attaches a b c →
      B m n (e m (cls a)) (e n (cls b)) = (-1 : ℤ)^m • e (m+n) (cls c)

/-- Coefficient of L_(i+j) in the bracket of a L_i and b L_j. -/
def witt (i j : ℤ) (a b : ℂ) : ℂ := ((j : ℂ) - i) * a * b

def nonnegative : BracketData (fun _ => ℂ) := fun i j => witt i j

/-- The homogeneous Lie identities and the nondegeneracy conditions.
The open set of functionals is the entire punctured dual line. -/
def Conditions (br : ℤ → ℤ → ℂ → ℂ → ℂ) : Prop :=
  FiniteDimensional ℂ ℂ ∧
  (∀ a b, br 0 0 a b = 0) ∧
  (∀ i j (r a b c : ℂ), br i j (r * a + b) c = r * br i j a c + br i j b c ∧
    br i j c (r * a + b) = r * br i j c a + br i j c b) ∧
  (∀ i j a b, br i j a b = -br j i b a) ∧
  (∀ i j k a b c, br (i+j) k (br i j a b) c +
    br (j+k) i (br j k b c) a + br (k+i) j (br k i c a) b = 0) ∧
  ∀ l : Module.Dual ℂ ℂ, l ≠ 0 → ∀ n : ℤ, 0 < n →
    (∀ a, (∀ b, l (br n (-n) a b) = 0) → a = 0) ∧
    (∀ b, (∀ a, l (br n (-n) a b) = 0) → b = 0)

abbrev WittConditions := Conditions witt

/-- The standard rank-one oscillator algebra. The output for opposite
degrees is a multiple of the central generator in degree zero. -/
def heis (i j : ℤ) (a b : ℂ) : ℂ := if i+j = 0 then i * a * b else 0

def heisPart : BracketData (fun _ => ℂ) := fun i j => heis i j

/-- All three kinds of Whitehead products have precisely the zero class
as their value. In positive degrees we require a witness on the shell,
so the attaching relation cannot hold vacuously. -/
def Vanishing (x : X) : Prop :=
  (∀ a b : PiAt x 0, a + b = b + a) ∧
  (∀ n, 0 < n → ∀ p (a : Based x n) c, Mixed p a c ↔ c = 0) ∧
  ∀ m n, 0 < m → 0 < n → ∀ (a : Based x m) (b : Based x n) (z : PiAt x (m+n)),
    (∃ c, Attaches a b c ∧ cls c = z) ↔ z = 0

theorem main :
    Conditions heis ∧
    (∀ i j : ℕ, ∀ a b, heisPart i j a b = 0) ∧
    (∃ (Y : Type) (_ : TopologicalSpace Y) (y : Y),
      Realizes (fun _ => ℂ) heisPart y ∧ Vanishing y) ∧
    (∀ (G : ℕ → Type v) [∀ i, AddCommGroup (G i)] (B : BracketData G)
      (X : Type u) [TopologicalSpace X] (x : X), Realizes G B x →
      (∃ e : ∀ i, PiAt x i ≃+ G i, ∀ n, 0 < n → ∀ p (a : Based x n) c,
        Mixed p a c ↔ leftZero G B n (e 0 (cls p)) (e n (cls a)) = e n c) ∧
      (∀ n, 0 < n → ∀ h : G 0, Function.Surjective (fun a : G n => a + leftZero G B n h a)) ∧
      (∀ n, 0 < n → ∀ h : G 0,
        (∀ a, leftZero G B n (-h) a = -leftZero G B n h a) →
        (∀ a b, leftZero G B n h (a + b) = leftZero G B n h a + leftZero G B n h b) →
        ∀ a, leftZero G B n h (leftZero G B n h a) = 0)) ∧
    WittConditions ∧
    (∀ n : ℕ, 0 < n → ∃ h : ℂ, ∀ a : ℂ, a + witt 0 n h a = 0) ∧
    ¬ ∃ (X : Type u) (_ : TopologicalSpace X) (x : X),
      Realizes (fun _ => ℂ) nonnegative x := by sorry

end OMA.S_mo_88645
