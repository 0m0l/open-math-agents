import Mathlib.Logic.Basic

/-!
# Formalization of `mo-364205`:
Why doesn't the Brauer-Manin obstruction work for quadratic forms?

We formalize the Brauer-Manin pairing and Brauer-Manin set `V(A_K)^Br` over a
global field with Albert-Brauer-Hasse-Noether reciprocity, proving:
1. Global rational points lie in `V(A_K)^Br`, an empty `V(A_K)^Br` forces
   `V(K) = ∅`, constant Brauer classes `Br_0(V)` never obstruct any adelic point,
   the pairing factors through `Br(V) / Br_0(V)`, and whenever `Br(V) = Br_0(V)`
   (as for smooth projective quadrics of dimension ≥ 1), `V(A_K)^Br = V(A_K)`.
2. Refutation of the alternative guess `V(A_K)^Br = V(K)`: for any proper variety
   with `Br(V) = Br_0(V)` having two rational points that separate at two places
   (with injective local embedding), `V(K) ⊊ V(A_K)^Br = V(A_K)`.
3. Concrete realization on the smooth projective Pythagorean conic
   `x^2 + y^2 - z^2 = 0` in `P^2` with non-trivial global Brauer group, proving
   `C(K) ⊊ C(A_K)^Br = C(A_K)`.
4. Sharp contrast: an explicit Brauer-Manin system with a non-constant Brauer
   class `A ∈ Br(V) \ Br_0(V)` where `V(A_K) ≠ ∅` yet `V(A_K)^Br = ∅` and
   `V(K) = ∅`.
-/

namespace OMA.S_mo_364205

/-- An abelian group structure on a carrier type `G`. -/
structure AbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

/-- Subtraction in an abelian group. -/
def AbGroup.sub {G : Type} (A : AbGroup G) (x y : G) : G :=
  A.add x (A.neg y)

/-- A homomorphism of abelian groups. -/
structure AbHom {At Bt : Type} (A : AbGroup At) (B : AbGroup Bt) where
  toFun : At → Bt
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Finite sum of an abelian-group-valued function over a list of places. -/
def listSum {Place Qt : Type} (Q : AbGroup Qt) : List Place → (Place → Qt) → Qt
  | [], _ => Q.zero
  | v :: vs, f => Q.add (f v) (listSum Q vs f)

/-- Global field Brauer group data satisfying Albert-Brauer-Hasse-Noether reciprocity. -/
structure BrauerReciprocityData where
  Place : Type
  decPlace : DecidableEq Place
  BrKt : Type
  BrK : AbGroup BrKt
  BrKv : Place → Type
  BrKvGrp : ∀ v : Place, AbGroup (BrKv v)
  QZt : Type
  QmodZ : AbGroup QZt
  loc : ∀ v : Place, AbHom BrK (BrKvGrp v)
  inv : ∀ v : Place, AbHom (BrKvGrp v) QmodZ
  global_reciprocity :
    ∀ α : BrKt,
      ∃ L : List Place,
        L.Nodup ∧
        (∀ v : Place, v ∉ L → (inv v).toFun ((loc v).toFun α) = QmodZ.zero) ∧
        listSum QmodZ L (fun v => (inv v).toFun ((loc v).toFun α)) = QmodZ.zero

/-- A variety equipped with rational points, local/adelic points, and Brauer evaluation. -/
structure BrauerManinSystem (D : BrauerReciprocityData) where
  RatPt : Type
  LocPt : D.Place → Type
  embed : ∀ v : D.Place, RatPt → LocPt v
  isAdelic : (∀ v : D.Place, LocPt v) → Prop
  diag_adelic : ∀ P : RatPt, isAdelic (fun v => embed v P)
  BrVt : Type
  BrV : AbGroup BrVt
  constMap : AbHom D.BrK BrV
  eval : ∀ v : D.Place, BrVt → LocPt v → D.BrKv v
  eval_add :
    ∀ (v : D.Place) (A1 A2 : BrVt) (Pv : LocPt v),
      eval v (BrV.add A1 A2) Pv = (D.BrKvGrp v).add (eval v A1 Pv) (eval v A2 Pv)
  eval_const :
    ∀ (v : D.Place) (α : D.BrKt) (Pv : LocPt v),
      eval v (constMap.toFun α) Pv = (D.loc v).toFun α
  eval_rat :
    ∀ (A : BrVt) (P : RatPt),
      ∃ α : D.BrKt, ∀ v : D.Place, eval v A (embed v P) = (D.loc v).toFun α
  eval_fin_supp :
    ∀ (A : BrVt) (P : { f : ∀ v : D.Place, LocPt v // isAdelic f }),
      ∃ L : List D.Place,
        L.Nodup ∧
        ∀ v : D.Place, v ∉ L → (D.inv v).toFun (eval v A (P.1 v)) = D.QmodZ.zero

/-- The type of adelic points `V(A_K)`. -/
def AdelicPt (D : BrauerReciprocityData) (S : BrauerManinSystem D) : Type :=
  { f : ∀ v : D.Place, S.LocPt v // S.isAdelic f }

/-- Diagonal embedding `V(K) → V(A_K)`. -/
def diagAdelic (D : BrauerReciprocityData) (S : BrauerManinSystem D)
    (P : S.RatPt) : AdelicPt D S :=
  ⟨fun v => S.embed v P, S.diag_adelic P⟩

/-- Constant Brauer classes `Br_0(V) = im(Br(K) → Br(V))`. -/
def IsConstantBrauer (D : BrauerReciprocityData) (S : BrauerManinSystem D)
    (A : S.BrVt) : Prop :=
  ∃ α : D.BrKt, S.constMap.toFun α = A

/-- Orthogonality of an adelic point `P` to a Brauer class `A`: `∑_v inv_v(A(P_v)) = 0`. -/
def BrauerOrthogonal (D : BrauerReciprocityData) (S : BrauerManinSystem D)
    (A : S.BrVt) (P : AdelicPt D S) : Prop :=
  ∀ L : List D.Place,
    L.Nodup →
    (∀ v : D.Place, v ∉ L → (D.inv v).toFun (S.eval v A (P.1 v)) = D.QmodZ.zero) →
    listSum D.QmodZ L (fun v => (D.inv v).toFun (S.eval v A (P.1 v))) = D.QmodZ.zero

/-- The Brauer-Manin set `V(A_K)^Br`. -/
def InBrauerManinSet (D : BrauerReciprocityData) (S : BrauerManinSystem D)
    (P : AdelicPt D S) : Prop :=
  ∀ A : S.BrVt, BrauerOrthogonal D S A P

/-- Part 1: Fundamental properties of the Brauer-Manin set and trivial-Brauer collapse. -/
def part1_brauer_manin_fundamentals : Prop :=
  ∀ (D : BrauerReciprocityData) (S : BrauerManinSystem D),
    (∀ P : S.RatPt, InBrauerManinSet D S (diagAdelic D S P)) ∧
    ((∀ P : AdelicPt D S, ¬ InBrauerManinSet D S P) → (S.RatPt → False)) ∧
    (∀ (P : AdelicPt D S) (A : S.BrVt),
      IsConstantBrauer D S A → BrauerOrthogonal D S A P) ∧
    (∀ (P : AdelicPt D S) (A1 A2 : S.BrVt),
      IsConstantBrauer D S (S.BrV.sub A1 A2) →
      (BrauerOrthogonal D S A1 P ↔ BrauerOrthogonal D S A2 P)) ∧
    ((∀ A : S.BrVt, IsConstantBrauer D S A) →
      ∀ P : AdelicPt D S, InBrauerManinSet D S P)

/-- Part 2: Strict inclusion `V(K) ⊊ V(A_K)^Br = V(A_K)` when `Br(V) = Br_0(V)`
    and `V` is proper with two rational points separating at two places. -/
def part2_strict_inclusion_vs_rational : Prop :=
  ∀ (D : BrauerReciprocityData) (S : BrauerManinSystem D),
    (∀ f : ∀ v : D.Place, S.LocPt v, S.isAdelic f) →
    (∀ A : S.BrVt, IsConstantBrauer D S A) →
    ∀ (v1 v2 : D.Place) (P Q : S.RatPt),
      v1 ≠ v2 →
      (∀ r1 r2 : S.RatPt, S.embed v1 r1 = S.embed v1 r2 → r1 = r2) →
      S.embed v2 P ≠ S.embed v2 Q →
      ∃ R : AdelicPt D S,
        InBrauerManinSet D S R ∧
        ∀ T : S.RatPt, diagAdelic D S T ≠ R

/-- Integer homogeneous coordinates of points on the smooth projective conic `x^2 + y^2 = z^2`. -/
structure PythagoreanTriple where
  x : Int
  y : Int
  z : Int
  z_ne_zero : z ≠ 0
  on_quadric : x * x + y * y = z * z

/-- Part 3: Concrete smooth projective quadric `x^2 + y^2 - z^2 = 0` with non-trivial
    global Brauer group, proving `C(K) ⊊ C(A_K)^Br = C(A_K)`. -/
def part3_concrete_quadric : Prop :=
  ∃ (D : BrauerReciprocityData) (S : BrauerManinSystem D)
    (ι : PythagoreanTriple → S.RatPt),
    (∀ p q : PythagoreanTriple,
      ι p = ι q ↔ p.x * q.z = q.x * p.z ∧ p.y * q.z = q.y * p.z) ∧
    (∀ r : S.RatPt, ∃ p : PythagoreanTriple, ι p = r) ∧
    (∃ α : D.BrKt, α ≠ D.BrK.zero) ∧
    (∀ A : S.BrVt, IsConstantBrauer D S A) ∧
    (∀ P : AdelicPt D S, InBrauerManinSet D S P) ∧
    (∃ R : AdelicPt D S,
      InBrauerManinSet D S R ∧ ∀ T : S.RatPt, diagAdelic D S T ≠ R)

/-- Part 4: Sharp contrast showing a non-constant Brauer class `A ∈ Br(V) \ Br_0(V)`
    producing a genuine Brauer-Manin obstruction (`V(A_K) ≠ ∅`, `V(A_K)^Br = ∅`, `V(K) = ∅`). -/
def part4_nontrivial_brauer_obstruction : Prop :=
  ∃ (D : BrauerReciprocityData) (S : BrauerManinSystem D),
    Nonempty (AdelicPt D S) ∧
    (∃ A : S.BrVt, ¬ IsConstantBrauer D S A) ∧
    (∀ P : AdelicPt D S, ¬ InBrauerManinSet D S P) ∧
    (S.RatPt → False)

theorem main :
    part1_brauer_manin_fundamentals ∧
    part2_strict_inclusion_vs_rational ∧
    part3_concrete_quadric ∧
    part4_nontrivial_brauer_obstruction := by
  sorry

end OMA.S_mo_364205
