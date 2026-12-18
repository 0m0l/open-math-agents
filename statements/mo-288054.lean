import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-288054: Which dg-algebras have minimal model which is A_fin?

Formalizes A_infinity-algebras (with the full Stasheff identities, multilinearity
vanishing on zero arguments, and degree shift 2 - n), the A_fin finiteness
condition, dg-algebras as A_fin algebras with cutoff 2, automatic A_fin theorems
for degree-bounded A_infinity-algebras concentrated in degrees >= 2 or <= 0, and
an explicit minimal bounded A_infinity-algebra concentrated in degrees [1, 2]
that is not A_fin.
-/

namespace OMA.S_mo_288054

/-- An additive abelian group. -/
structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_comm : ∀ a b : carrier, add a b = add b a
  neg_add_cancel : ∀ a : carrier, add (neg a) a = zero

/-- An abelian group with an integer-graded family of homogeneous subgroups. -/
structure GradedAb where
  A : AbGroup
  inDeg : Int → A.carrier → Prop
  zero_inDeg : ∀ d : Int, inDeg d A.zero
  add_inDeg : ∀ d : Int, ∀ x y : A.carrier, inDeg d x → inDeg d y → inDeg d (A.add x y)
  neg_inDeg : ∀ d : Int, ∀ x : A.carrier, inDeg d x → inDeg d (A.neg x)

/-- Predicate asserting that a graded abelian group is concentrated in degrees [a, b]. -/
def IsBoundedIn (G : GradedAb) (a b : Int) : Prop :=
  ∀ (d : Int) (x : G.A.carrier), (d < a ∨ b < d) → G.inDeg d x → x = G.A.zero

/-- Homogeneous degree assignment for a list of elements. -/
def HasDegrees (G : GradedAb) : List Int → List G.A.carrier → Prop
  | [], [] => True
  | d :: ds, x :: xs => G.inDeg d x ∧ HasDegrees G ds xs
  | _, _ => False

/-- Sum of a list of integer degrees. -/
def listSum : List Int → Int
  | [] => 0
  | d :: ds => d + listSum ds

/-- Sign action (-1)^k on an abelian group. -/
def signMul (A : AbGroup) (k : Nat) (x : A.carrier) : A.carrier :=
  if k % 2 = 0 then x else A.neg x

/-- Inner sum over arity s = 1, ..., maxS at insertion position r in the Stasheff identity. -/
def stasheffInner (A : AbGroup) (m : List A.carrier → A.carrier) (xs : List A.carrier)
    (r : Nat) : Nat → A.carrier
  | 0 => A.zero
  | s + 1 =>
    let inner := m ((xs.drop r).take (s + 1))
    let term := signMul A (r * (s + 1) + (xs.length - r - (s + 1)))
      (m (xs.take r ++ [inner] ++ xs.drop (r + (s + 1))))
    A.add (stasheffInner A m xs r s) term

/-- Outer sum over insertion positions r = 0, ..., maxR - 1 in the Stasheff identity. -/
def stasheffOuter (A : AbGroup) (m : List A.carrier → A.carrier) (xs : List A.carrier) :
    Nat → A.carrier
  | 0 => A.zero
  | r + 1 => A.add (stasheffOuter A m xs r) (stasheffInner A m xs r (xs.length - r))

/-- Total Stasheff sum for a list xs of elements. -/
def stasheffSum (A : AbGroup) (m : List A.carrier → A.carrier) (xs : List A.carrier) :
    A.carrier :=
  stasheffOuter A m xs xs.length

/-- An A_infinity-algebra structure on a graded abelian group G. -/
structure AInfAlg (G : GradedAb) where
  m : List G.A.carrier → G.A.carrier
  m_zero_arg : ∀ xs : List G.A.carrier, G.A.zero ∈ xs → m xs = G.A.zero
  m_deg : ∀ (ds : List Int) (xs : List G.A.carrier),
    HasDegrees G ds xs → G.inDeg (listSum ds + 2 - (xs.length : Int)) (m xs)
  stasheff : ∀ xs : List G.A.carrier, 1 ≤ xs.length → stasheffSum G.A m xs = G.A.zero

/-- An A_infinity-algebra has higher operations vanishing above arity N on homogeneous inputs. -/
def IsAFinCutoff {G : GradedAb} (B : AInfAlg G) (N : Nat) : Prop :=
  ∀ (ds : List Int) (xs : List G.A.carrier),
    HasDegrees G ds xs → N < xs.length → B.m xs = G.A.zero

/-- An A_infinity-algebra is A_fin if it is bounded in degree and has finite arity cutoff. -/
def IsAFin {G : GradedAb} (B : AInfAlg G) : Prop :=
  (∃ a b : Int, IsBoundedIn G a b) ∧ (∃ N : Nat, IsAFinCutoff B N)

/-- A differential graded algebra (in shifted-degree sign convention). -/
structure DgAlg where
  G : GradedAb
  d : G.A.carrier → G.A.carrier
  mul : G.A.carrier → G.A.carrier → G.A.carrier
  d_zero : d G.A.zero = G.A.zero
  mul_zero_left : ∀ y : G.A.carrier, mul G.A.zero y = G.A.zero
  mul_zero_right : ∀ x : G.A.carrier, mul x G.A.zero = G.A.zero
  d_deg : ∀ (k : Int) (x : G.A.carrier), G.inDeg k x → G.inDeg (k + 1) (d x)
  mul_deg : ∀ (k l : Int) (x y : G.A.carrier),
    G.inDeg k x → G.inDeg l y → G.inDeg (k + l) (mul x y)
  d_sq : ∀ x : G.A.carrier, d (d x) = G.A.zero
  leibniz : ∀ x y : G.A.carrier, d (mul x y) = G.A.add (mul (d x) y) (mul x (d y))
  mul_assoc : ∀ x y z : G.A.carrier, mul (mul x y) z = mul x (mul y z)

/-- The multilinear operation family associated to a dg-algebra (m_1 = d, m_2 = mul, m_{>=3} = 0). -/
def dgOp (D : DgAlg) : List D.G.A.carrier → D.G.A.carrier
  | [x] => D.d x
  | [x, y] => D.mul x y
  | _ => D.G.A.zero

/-- Abelian group Z x Z underlying the minimal bounded non-A_fin example. -/
def intPairAb : AbGroup where
  carrier := Int × Int
  zero := (0, 0)
  add p q := (p.1 + q.1, p.2 + q.2)
  neg p := (-p.1, -p.2)
  add_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_zero a := Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  add_comm a b := Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  neg_add_cancel a := Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)

/-- Graded abelian group Z e_1 + Z e_2 concentrated in degrees 1 and 2. -/
def deg12Graded : GradedAb where
  A := intPairAb
  inDeg d p := (d = 1 ∧ p.2 = 0) ∨ (d = 2 ∧ p.1 = 0) ∨ (p.1 = 0 ∧ p.2 = 0)
  zero_inDeg _ := Or.inr (Or.inr ⟨rfl, rfl⟩)
  add_inDeg d p q hp hq := by
    rcases hp with ⟨h1, hp2⟩ | ⟨h2, hp1⟩ | ⟨hp1, hp2⟩
    · rcases hq with ⟨_, hq2⟩ | ⟨h2, _⟩ | ⟨_, hq2⟩
      · left; exact ⟨h1, by change p.2 + q.2 = 0; rw [hp2, hq2]; rfl⟩
      · exact False.elim (by omega)
      · left; exact ⟨h1, by change p.2 + q.2 = 0; rw [hp2, hq2]; rfl⟩
    · rcases hq with ⟨h1, _⟩ | ⟨_, hq1⟩ | ⟨hq1, _⟩
      · exact False.elim (by omega)
      · right; left; exact ⟨h2, by change p.1 + q.1 = 0; rw [hp1, hq1]; rfl⟩
      · right; left; exact ⟨h2, by change p.1 + q.1 = 0; rw [hp1, hq1]; rfl⟩
    · rcases hq with ⟨h1, hq2⟩ | ⟨h2, hq1⟩ | ⟨hq1, hq2⟩
      · left; exact ⟨h1, by change p.2 + q.2 = 0; rw [hp2, hq2]; rfl⟩
      · right; left; exact ⟨h2, by change p.1 + q.1 = 0; rw [hp1, hq1]; rfl⟩
      · right; right; exact ⟨by change p.1 + q.1 = 0; rw [hp1, hq1]; rfl,
          by change p.2 + q.2 = 0; rw [hp2, hq2]; rfl⟩
  neg_inDeg d p hp := by
    rcases hp with ⟨h1, hp2⟩ | ⟨h2, hp1⟩ | ⟨hp1, hp2⟩
    · left; exact ⟨h1, by change -p.2 = 0; rw [hp2]; rfl⟩
    · right; left; exact ⟨h2, by change -p.1 = 0; rw [hp1]; rfl⟩
    · right; right; exact ⟨by change -p.1 = 0; rw [hp1]; rfl, by change -p.2 = 0; rw [hp2]; rfl⟩

/-- Product of first coordinates of a list of elements in Z x Z. -/
def prodFst : List (Int × Int) → Int
  | [] => 1
  | p :: ps => p.1 * prodFst ps

/-- Operations m_1 = 0, m_n(e_1, ..., e_1) = e_2 for all n >= 2 on Z e_1 + Z e_2. -/
def infMasseyOp (xs : List (Int × Int)) : Int × Int :=
  if xs.length < 2 then (0, 0) else (0, prodFst xs)

theorem main :
    (∀ D : DgAlg,
      (∀ (ds : List Int) (xs : List D.G.A.carrier),
        HasDegrees D.G ds xs → D.G.inDeg (listSum ds + 2 - (xs.length : Int)) (dgOp D xs)) ∧
      (∀ xs : List D.G.A.carrier, 1 ≤ xs.length → stasheffSum D.G.A (dgOp D) xs = D.G.A.zero) ∧
      (∀ (a b : Int), IsBoundedIn D.G a b →
        ∃ B : AInfAlg D.G, B.m = dgOp D ∧ IsAFinCutoff B 2 ∧ IsAFin B)) ∧
    (∀ (G : GradedAb) (B : AInfAlg G) (a b : Int), 2 ≤ a → IsBoundedIn G a b →
      (∀ (ds : List Int) (xs : List G.A.carrier),
        HasDegrees G ds xs → b < (xs.length : Int) * (a - 1) + 2 → B.m xs = G.A.zero) ∧
      IsAFin B) ∧
    (∀ (G : GradedAb) (B : AInfAlg G) (a b : Int), b ≤ 0 → IsBoundedIn G a b →
      (∀ (ds : List Int) (xs : List G.A.carrier),
        HasDegrees G ds xs → 2 - (xs.length : Int) * (1 - b) < a → B.m xs = G.A.zero) ∧
      IsAFin B) ∧
    (∃ B : AInfAlg deg12Graded,
      B.m = infMasseyOp ∧
      (∀ x : deg12Graded.A.carrier, B.m [x] = deg12Graded.A.zero) ∧
      IsBoundedIn deg12Graded 1 2 ∧
      ¬ IsAFin B) := by
  sorry

end OMA.S_mo_288054
