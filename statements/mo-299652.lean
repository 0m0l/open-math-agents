import Mathlib.Init

/-!
MO 299652 asks in particular if adjoining a bounding pair with image
x₁ ∧ y₁ ∧ y₂ to the Johnson kernel suffices to obtain the mixed
preimage. No: the subgroup generated this way has infinite index
there. Use Johnson's surjectivity theorem for the once-bordered surface
and apply the argument below with τ the Johnson homomorphism.

The coordinate at x₁ ∧ x₂ ∧ y₁ kills the entire generated subgroup
and takes every integral value on the mixed preimage. The final part
separates cosets explicitly. Indices in Lean start at zero.
-/

namespace OMA.S_mo_299652

/-- Symplectic basis indices of `H₁(Σ_{g,1}; ℤ)`: `inl i` is `x_i`, `inr i` is `y_i`. -/
abbrev SympIdx (g : Nat) : Type := Sum (Fin g) (Fin g)

/-- Vectors in `H = ℤ^{2g}` represented by coordinates in the symplectic basis. -/
abbrev VecH (g : Nat) : Type := SympIdx g → Int

/-- Basis vector `x_i ∈ L_x ⊂ H`. -/
def eX {g : Nat} (i : Fin g) : VecH g :=
  fun s => match s with
    | Sum.inl j => if j = i then 1 else 0
    | Sum.inr _ => 0

/-- Basis vector `y_i ∈ L_y ⊂ H`. -/
def eY {g : Nat} (i : Fin g) : VecH g :=
  fun s => match s with
    | Sum.inl _ => 0
    | Sum.inr j => if j = i then 1 else 0

/-- Concrete alternating 3-tensors modeling `⋀³ H`. -/
structure Ext3 (g : Nat) where
  val : SympIdx g → SympIdx g → SympIdx g → Int
  alt12 : ∀ a b c, val b a c = - val a b c
  alt23 : ∀ a b c, val a c b = - val a b c
  diag12 : ∀ a c, val a a c = 0
  diag23 : ∀ a b, val a b b = 0

/-- Zero element of `⋀³ H`. -/
def ext3Zero {g : Nat} : Ext3 g where
  val _ _ _ := 0
  alt12 _ _ _ := rfl
  alt23 _ _ _ := rfl
  diag12 _ _ := rfl
  diag23 _ _ := rfl

/-- Addition in `⋀³ H`. -/
def ext3Add {g : Nat} (s t : Ext3 g) : Ext3 g where
  val a b c := s.val a b c + t.val a b c
  alt12 a b c := by rw [s.alt12, t.alt12, Int.neg_add]
  alt23 a b c := by rw [s.alt23, t.alt23, Int.neg_add]
  diag12 a c := by rw [s.diag12, t.diag12]; rfl
  diag23 a b := by rw [s.diag23, t.diag23]; rfl

/-- Negation in `⋀³ H`. -/
def ext3Neg {g : Nat} (t : Ext3 g) : Ext3 g where
  val a b c := - t.val a b c
  alt12 a b c := by rw [t.alt12]
  alt23 a b c := by rw [t.alt23]
  diag12 a c := by rw [t.diag12]; rfl
  diag23 a b := by rw [t.diag23]; rfl

/-- Integer scalar multiplication in `⋀³ H`. -/
def ext3Scale {g : Nat} (k : Int) (t : Ext3 g) : Ext3 g where
  val a b c := k * t.val a b c
  alt12 a b c := by rw [t.alt12, Int.mul_neg]
  alt23 a b c := by rw [t.alt23, Int.mul_neg]
  diag12 a c := by rw [t.diag12, Int.mul_zero]
  diag23 a b := by rw [t.diag23, Int.mul_zero]

/-- Explicit 6-term exterior wedge product `u ∧ v ∧ w ∈ ⋀³ H`. -/
def wedge3 {g : Nat} (u v w : VecH g) : Ext3 g where
  val a b c :=
    u a * v b * w c - u a * v c * w b
    - u b * v a * w c + u b * v c * w a
    + u c * v a * w b - u c * v b * w a
  alt12 a b c := by omega
  alt23 a b c := by omega
  diag12 a c := by omega
  diag23 a b := by omega

/-- A concrete group structure (for the Torelli group `ℐ_{g,1}` and preimage correspondence). -/
structure Grp (I : Type) where
  one : I
  mul : I → I → I
  inv : I → I
  mul_assoc : ∀ a b c : I, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : I, mul one a = a
  mul_one : ∀ a : I, mul a one = a
  inv_mul_cancel : ∀ a : I, mul (inv a) a = one
  mul_inv_cancel : ∀ a : I, mul a (inv a) = one

/-- A group homomorphism `τ : I → ⋀³ H` (modeling Johnson's homomorphism `τ₂`). -/
structure JohnsonHom {I : Type} (G : Grp I) (g : Nat) where
  toFun : I → Ext3 g
  map_one : toFun G.one = ext3Zero
  map_mul : ∀ a b : I, toFun (G.mul a b) = ext3Add (toFun a) (toFun b)
  map_inv : ∀ a : I, toFun (G.inv a) = ext3Neg (toFun a)


def mixed {g : Nat} (t : Ext3 g) : Prop :=
  ∀ i j k, t.val (.inl i) (.inl j) (.inl k) = 0 ∧
           t.val (.inr i) (.inr j) (.inr k) = 0

def coord {g : Nat} (i j : Fin g) (t : Ext3 g) :=
  t.val (.inl i) (.inl j) (.inr i)

inductive Generated {I : Type} {g : Nat} {G : Grp I} (τ : JohnsonHom G g) (f : I) : I → Prop
  | ker (x) (h : τ.toFun x = ext3Zero) : Generated τ f x
  | bp : Generated τ f f
  | prod (x y) : Generated τ f x → Generated τ f y → Generated τ f (G.mul x y)
  | inv (x) : Generated τ f x → Generated τ f (G.inv x)

theorem main : ∀ (g : Nat) (i j : Fin g), i ≠ j →
    ∀ (I : Type) (G : Grp I) (τ : JohnsonHom G g),
    (∀ t, ∃ x, τ.toFun x = t) →
    ∀ f, τ.toFun f = wedge3 (eX i) (eY i) (eY j) →
    (∀ x, Generated τ f x → mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0) ∧
    (∀ m : Int, ∃ x, mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = m) ∧
    (∀ x y, coord i j (τ.toFun x) ≠ coord i j (τ.toFun y) →
       ¬ Generated τ f (G.mul (G.inv x) y)) := by
  sorry

end OMA.S_mo_299652
