import OMAStatements.S_mo_436170
import Mathlib.Tactic.Ring

namespace OMA.S_mo_436170

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

universe u

/- Coordinates in order e₁,e₂,e₃,e₄. The same encoding is used for normals. -/
abbrev V := Bool × Bool × Bool × Bool

def origin : V := (false, false, false, false)

def delta (p q : V) : V :=
  (p.1 ^^ q.1, p.2.1 ^^ q.2.1, p.2.2.1 ^^ q.2.2.1, p.2.2.2 ^^ q.2.2.2)

def dotB (n a : V) : Bool :=
  (n.1 && a.1) ^^ (n.2.1 && a.2.1) ^^ (n.2.2.1 && a.2.2.1) ^^ (n.2.2.2 && a.2.2.2)

def flat (n p q : V) : Prop := dotB n (delta p q) = false

def basisH (a b c : V) : Bool :=
  !(a.2.2.2 || b.2.2.2 || c.2.2.2) &&
    ((a.1 && b.2.1 && c.2.2.1) ^^ (a.1 && b.2.2.1 && c.2.1) ^^
     (a.2.1 && b.1 && c.2.2.1) ^^ (a.2.1 && b.2.2.1 && c.1) ^^
     (a.2.2.1 && b.1 && c.2.1) ^^ (a.2.2.1 && b.2.1 && c.1))

def hit (n p q r s : V) : Bool :=
  n.2.2.2 && basisH (delta p q) (delta q r) (delta r s)

def selectBit {G : Type u} [Zero G] (b : Bool) (x : G) : G :=
  match b with
  | true => x
  | false => 0

/- A compressed version of the polynomial in §2. -/
abbrev Row (A : Type u) := A × A × A × A

def det3 {A : Type u} [CommRing A] (x y z : Row A) : A :=
  x.1 * y.2.1 * z.2.2.1 - x.1 * y.2.2.1 * z.2.1 -
  x.2.1 * y.1 * z.2.2.1 + x.2.1 * y.2.2.1 * z.1 +
  x.2.2.1 * y.1 * z.2.1 - x.2.2.1 * y.2.1 * z.1

def corr {A : Type u} [CommRing A] (t : A) (j x y z : Row A) : A :=
  j.2.2.2 * t ^ 11 * (det3 x y z * (t + x.2.2.2) * (t + y.2.2.2) * (t + z.2.2.2))

def validRow {A : Type u} [CommRing A] (t : A) (j x : Row A) : Prop :=
  x.1 ^ 2 = t * x.1 ∧ x.2.1 ^ 2 = t * x.2.1 ∧
  x.2.2.1 ^ 2 = t * x.2.2.1 ∧ x.2.2.2 ^ 2 = t * x.2.2.2 ∧
  j.1 * x.1 + j.2.1 * x.2.1 + j.2.2.1 * x.2.2.1 + j.2.2.2 * x.2.2.2 = 0

def Pentagonal : Prop :=
  ∀ {A : Type u} [CommRing A], (∀ a : A, a + a = 0) →
  ∀ (t : A) (j x y z w : Row A), validRow t j x → validRow t j y →
    validRow t j z → validRow t j w →
    corr t j y z w + corr t j (x + y) z w + corr t j x (y + z) w +
      corr t j x y (z + w) + corr t j x y z = 0

section Polynomial

variable {A : Type u} [CommRing A]

private theorem subInTwo (h : ∀ a : A, a + a = 0) (x y : A) : x + y = x - y := by
  apply (eq_sub_iff_add_eq).2
  rw [add_assoc, h, add_zero]

private theorem cuts (h : ∀ a : A, a + a = 0) {t a : A} (e : a ^ 2 = t * a) :
    a * (t + a) = 0 := by rw [mul_add, ← pow_two, e, mul_comm a t, h]

private theorem dAdd₁ (x y z w : Row A) :
    det3 (x + y) z w = det3 x z w + det3 y z w := by
  simp only [det3, Prod.fst_add, Prod.snd_add]
  ring

private theorem dAdd₂ (x y z w : Row A) :
    det3 x (y + z) w = det3 x y w + det3 x z w := by
  simp only [det3, Prod.fst_add, Prod.snd_add]
  ring

private theorem dAdd₃ (x y z w : Row A) :
    det3 x y (z + w) = det3 x y z + det3 x y w := by
  simp only [det3, Prod.fst_add, Prod.snd_add]
  ring

/- Group the coefficients of the four three-row minors before using the quadratics. -/
private theorem collectTerms (t a b c d X Y Z W : A) :
    X * (t+b) * (t+c) * (t+d) - (Y+X) * (t+(a+b)) * (t+c) * (t+d) +
    (Z+Y) * (t+a) * (t+(b+c)) * (t+d) - (W+Z) * (t+a) * (t+b) * (t+(c+d)) +
    W * (t+a) * (t+b) * (t+c) =
    -(a * ((t+c)*(t+d)) * X + b * (((t+c)-(t+a))*(t+d)) * Y +
      c * ((t+a)*((t+b)-(t+d))) * Z + d * ((t+a)*(t+b)) * W) := by ring

private def weight (t a b c d : A) : A :=
  (t+c)*(t+d) - (t+a)*(t+d) + (t+a)*(t+b)

private theorem shareWeight (t a b c d X Y Z W : A)
    (ha : a * (t+a) = 0) (hb : b * (t+b) = 0)
    (hc : c * (t+c) = 0) (hd : d * (t+d) = 0) :
    a * ((t+c)*(t+d)) * X + b * (((t+c)-(t+a))*(t+d)) * Y +
    c * ((t+a)*((t+b)-(t+d))) * Z + d * ((t+a)*(t+b)) * W =
    weight t a b c d * (a*X + b*Y + c*Z + d*W) := by
  have a' : a * ((t+c)*(t+d)) = weight t a b c d * a := by
    calc
      _ = weight t a b c d * a + a * (t+a) * (d-b) := by unfold weight; ring
      _ = _ := by rw [ha, zero_mul, add_zero]
  have b' : b * (((t+c)-(t+a))*(t+d)) = weight t a b c d * b := by
    calc
      _ = weight t a b c d * b - b * (t+b) * (t+a) := by unfold weight; ring
      _ = _ := by rw [hb, zero_mul, sub_zero]
  have c' : c * ((t+a)*((t+b)-(t+d))) = weight t a b c d * c := by
    calc
      _ = weight t a b c d * c - c * (t+c) * (t+d) := by unfold weight; ring
      _ = _ := by rw [hc, zero_mul, sub_zero]
  have d' : d * ((t+a)*(t+b)) = weight t a b c d * d := by
    calc
      _ = weight t a b c d * d - d * (t+d) * (c-a) := by unfold weight; ring
      _ = _ := by rw [hd, zero_mul, sub_zero]
  rw [a', b', c', d']
  ring

private def lin (j x : Row A) : A :=
  j.1 * x.1 + j.2.1 * x.2.1 + j.2.2.1 * x.2.2.1 + j.2.2.2 * x.2.2.2

set_option maxHeartbeats 2000000 in
private theorem cofactor (j x y z w : Row A) :
    j.2.2.2 * (x.2.2.2 * det3 y z w - y.2.2.2 * det3 x z w +
      z.2.2.2 * det3 x y w - w.2.2.2 * det3 x y z) =
    lin j x * det3 y z w - lin j y * det3 x z w +
      lin j z * det3 x y w - lin j w * det3 x y z := by
  unfold det3 lin
  ring

private theorem distribute5 (j a b c d e : A) :
    j*a - j*b + j*c - j*d + j*e = j*(a-b+c-d+e) := by ring

end Polynomial

set_option maxHeartbeats 1500000 in
theorem twistPentagon : Pentagonal.{u} := by
  intro A inst h t j x y z w hx hy hz hw
  have van : j.2.2.2 * (x.2.2.2 * det3 y z w + y.2.2.2 * det3 x z w +
      z.2.2.2 * det3 x y w + w.2.2.2 * det3 x y z) = 0 := by
    have ex : lin j x = 0 := hx.2.2.2.2
    have ey : lin j y = 0 := hy.2.2.2.2
    have ez : lin j z = 0 := hz.2.2.2.2
    have ew : lin j w = 0 := hw.2.2.2.2
    rw [subInTwo h (x.2.2.2 * _), subInTwo h _ (w.2.2.2 * _), cofactor, ex, ey, ez, ew]
    simp
  rw [subInTwo h (corr t j y z w), subInTwo h _ (corr t j x y (z + w))]
  unfold corr
  rw [dAdd₁, dAdd₂, dAdd₃]
  simp only [Prod.snd_add]
  rw [distribute5, collectTerms, shareWeight _ _ _ _ _ _ _ _ _
    (cuts h hx.2.2.2.1) (cuts h hy.2.2.2.1) (cuts h hz.2.2.2.1) (cuts h hw.2.2.2.1)]
  have finish (u v a b : A) (e : u * b = 0) : u * v * -(a * b) = 0 := by
    calc
      _ = -(v * a * (u * b)) := by ring
      _ = _ := by rw [e, mul_zero, neg_zero]
  exact finish _ _ _ _ van

def steps {A : Type u} (f : A → A) : ℕ → A → A
  | 0, x => x
  | n + 1, x => f (steps f n x)

abbrev AbVal := ModuleCat.{u} (ULift.{u} ℤ)

/- Element laws needed from exactness and the lax diagrams.
   D p q has degree p+q. E n p q is tested only on edges flat for n. -/
structure Fibres where
  D : V → V → AbVal.{u}
  L : AbVal.{u}
  two : ∀ {p q} (x : D p q), x + x = 0
  twoL : ∀ x : L, x + x = 0
  mul : ∀ {p q r}, D p q → D q r → D p r
  addMul : ∀ {p q r} (x y : D p q) (z : D q r), mul (x + y) z = mul x z + mul y z
  mulAdd : ∀ {p q r} (x : D p q) (y z : D q r), mul x (y + z) = mul x y + mul x z
  assoc : ∀ {p q r s} (x : D p q) (y : D q r) (z : D r s),
    mul (mul x y) z = mul x (mul y z)
  one : ∀ p, D p p
  left : ∀ {p q} (x : D p q), mul (one p) x = x
  right : ∀ {p q} (x : D p q), mul x (one q) = x
  res : ∀ {p q}, D p q →+ L
  onto : ∀ (p q : V) (a : L), ∃ x : D p q, res x = a
  unitL : L
  unitRes : ∀ p, res (one p) = unitL
  act : ∀ {p q r} (x : D p q) (y : D q r), res x = unitL → res (mul x y) = res y
  tau : ∀ {p q}, D p q →+ D p q
  tauMul : ∀ {p q r} (x : D p q) (y : D q r), mul (tau x) y = tau (mul x y)
  mulTau : ∀ {p q r} (x : D p q) (y : D q r), mul x (tau y) = tau (mul x y)
  rad : ∀ {p q} (x : D p q), res x = 0 → ∃ y : D p q, tau y = x
  nil : ∀ {p q} (x : D p q), steps tau 18 x = 0
  survives : steps tau 17 (one origin) ≠ 0
  B : V → V → AbVal.{u}
  bar : ∀ {p q}, B p q → D p q
  liftEdge : ∀ {p q} (a : D p q), ∃ x : B p q, bar x = a
  E : V → V → V → AbVal.{u}
  twoE : ∀ {n p q} (x : E n p q), x + x = 0
  inc : ∀ (n : V) {p q}, D p q →+ E n p q
  inj : ∀ {n p q : V}, flat n p q → Function.Injective (inc n (p := p) (q := q))
  proj : ∀ (n : V) {p q}, B p q → E n p q
  prod : ∀ {n p q r}, E n p q → E n q r → E n p r
  addProd : ∀ {n p q r} (x y : E n p q) (z : E n q r),
    prod (x + y) z = prod x z + prod y z
  prodAdd : ∀ {n p q r} (x : E n p q) (y z : E n q r),
    prod x (y + z) = prod x y + prod x z
  incProd : ∀ {n p q r} (a : D p q) (y : B q r), flat n p q → flat n q r →
    prod (inc n a) (proj n y) = inc n (mul a (bar y))
  prodInc : ∀ {n p q r} (x : B p q) (b : D q r), flat n p q → flat n q r →
    prod (proj n x) (inc n b) = inc n (mul (bar x) b)
  twist : ∀ {n p q r s} (x : B p q) (y : B q r) (z : B r s),
    flat n p q → flat n q r → flat n r s →
    prod (prod (proj n x) (proj n y)) (proj n z) +
      prod (proj n x) (prod (proj n y) (proj n z)) =
      inc n (selectBit (hit n p q r s) (steps tau 17 (mul (mul (bar x) (bar y)) (bar z))))
  defects : ∀ {p q r} (x : B p q) (y : B q r) (z : B p r),
    mul (bar x) (bar y) = bar z → ∃ d : V → D p r,
    (∀ n, flat n p q → flat n q r →
      prod (proj n x) (proj n y) = proj n z + inc n (d n)) ∧
    (∀ n m, flat n p q → flat n q r → flat m p q → flat m q r →
      d n + d m = d (delta n m))

/- a p q = uₚ⁻¹ u_q and norm p q x = (uₚ x) u_q⁻¹. -/
structure Frame (M : Fibres.{u}) where
  a : ∀ p q, M.D p q
  chain : ∀ p q r, M.mul (a p q) (a q r) = a p r
  norm : ∀ p q, M.D p q →+ M.D origin origin
  dropL : ∀ p q {r} (x : M.D q r), norm p r (M.mul (a p q) x) = norm q r x
  dropR : ∀ {p} q r (x : M.D p q), norm p r (M.mul x (a q r)) = norm p q x
  top : ∀ p q, norm p q (steps M.tau 17 (a p q)) = steps M.tau 17 (M.one origin)

section Diagram

variable {C : Type u} [SmallCategory C] [Abelian C]

/- p presents its target as the cokernel of i. -/
def Presents {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) : Prop :=
  i ≫ p = 0 ∧ ∀ (W : C) (b : Y ⟶ W), i ≫ b = 0 → ∃! d : Z ⟶ W, p ≫ d = b

def Generates (k : C) : Prop :=
  ∀ P : C → Prop, P k → (∀ X, IsZero X → P X) →
    (∀ (X Y Z : C) (i : X ⟶ Y) (p : Y ⟶ Z), Presents i p → P X → P Z → P Y) →
    ∀ X, P X

variable [MonoidalCategory C]

/- The data tested by an arbitrary exact lax monoidal functor.
   An invalid normal may use dummy objects and zero maps. -/
structure Tests (C : Type u) [SmallCategory C] [Abelian C] [MonoidalCategory C] where
  two : ∀ X : C, 𝟙 X + 𝟙 X = 0
  k : C
  gen : Generates k
  uk : 𝟙_ C ⟶ k
  mulK : k ⊗ k ⟶ k
  lk : (uk ⊗ₘ 𝟙 k) ≫ mulK = (λ_ k).hom
  D : V → V → C
  m : ∀ p q r, D p q ⊗ D q r ⟶ D p r
  unit : ∀ p, 𝟙_ C ⟶ D p p
  lhs : ∀ p q, (unit p ⊗ₘ 𝟙 (D p q)) ≫ m p p q = (λ_ (D p q)).hom
  rhs : ∀ p q, (𝟙 (D p q) ⊗ₘ unit q) ≫ m p q q = (ρ_ (D p q)).hom
  assoc : ∀ p q r s, (m p q r ⊗ₘ 𝟙 (D r s)) ≫ m p r s =
    (α_ (D p q) (D q r) (D r s)).hom ≫ (𝟙 (D p q) ⊗ₘ m q r s) ≫ m p q s
  red : ∀ p q, D p q ⟶ k
  unitRed : ∀ p, unit p ≫ red p p = uk
  mRed : ∀ p q r, m p q r ≫ red p r = (red p q ⊗ₘ red q r) ≫ mulK
  t : ∀ p q, D p q ⟶ D p q
  exactT : ∀ p q, Presents (t p q) (red p q)
  tL : ∀ p q r, (t p q ⊗ₘ 𝟙 (D q r)) ≫ m p q r = m p q r ≫ t p r
  tR : ∀ p q r, (𝟙 (D p q) ⊗ₘ t q r) ≫ m p q r = m p q r ≫ t p r
  nil : ∀ p q, steps (fun (f : D p q ⟶ D p q) => f ≫ t p q) 18 (𝟙 (D p q)) = 0
  soc : k ⟶ D origin origin
  monoSoc : Mono soc
  top : steps (fun (f : D origin origin ⟶ D origin origin) => f ≫ t origin origin) 17 (𝟙 (D origin origin)) =
    red origin origin ≫ soc
  B : V → V → C
  bar : ∀ p q, B p q ⟶ D p q
  epiBar : ∀ p q, Epi (bar p q)
  E : V → V → V → C
  i : ∀ n p q, D p q ⟶ E n p q
  monoI : ∀ n p q, flat n p q → Mono (i n p q)
  j : ∀ n p q, B p q ⟶ E n p q
  e : ∀ n p q r, E n p q ⊗ E n q r ⟶ E n p r
  iL : ∀ n p q r, flat n p q → flat n q r →
    (i n p q ⊗ₘ j n q r) ≫ e n p q r = (𝟙 (D p q) ⊗ₘ bar q r) ≫ m p q r ≫ i n p r
  iR : ∀ n p q r, flat n p q → flat n q r →
    (j n p q ⊗ₘ i n q r) ≫ e n p q r = (bar p q ⊗ₘ 𝟙 (D q r)) ≫ m p q r ≫ i n p r
  twist : ∀ n p q r s, flat n p q → flat n q r → flat n r s →
    (((j n p q ⊗ₘ j n q r) ≫ e n p q r) ⊗ₘ j n r s) ≫ e n p r s =
    ((α_ (B p q) (B q r) (B r s)).hom ≫
      (j n p q ⊗ₘ ((j n q r ⊗ₘ j n r s) ≫ e n q r s)) ≫ e n p q s) +
    selectBit (hit n p q r s)
      ((((bar p q ⊗ₘ bar q r) ≫ m p q r) ⊗ₘ bar r s) ≫ m p r s ≫
        steps (fun (f : D p s ⟶ D p s) => f ≫ t p s) 17 (𝟙 (D p s)) ≫ i n p s)
  P : V → V → V → C
  K : V → V → V → C
  into : ∀ p q r, K p q r ⟶ P p q r
  outD : ∀ p q r, P p q r ⟶ D p r
  exactP : ∀ p q r, Presents (into p q r) (outD p q r)
  pair : ∀ p q r, B p q ⊗ B q r ⟶ P p q r
  single : ∀ p q r, B p r ⟶ P p q r
  pairRed : ∀ p q r, pair p q r ≫ outD p q r = (bar p q ⊗ₘ bar q r) ≫ m p q r
  singleRed : ∀ p q r, single p q r ≫ outD p q r = bar p r
  eval : ∀ n p q r, P p q r ⟶ E n p r
  d : ∀ (_n : V) p q r, K p q r ⟶ D p r
  evalPair : ∀ n p q r, flat n p q → flat n q r →
    pair p q r ≫ eval n p q r = (j n p q ⊗ₘ j n q r) ≫ e n p q r
  evalSingle : ∀ n p q r, flat n p q → flat n q r →
    single p q r ≫ eval n p q r = j n p r
  evalK : ∀ n p q r, flat n p q → flat n q r →
    into p q r ≫ eval n p q r = d n p q r ≫ i n p r
  linearK : ∀ n l p q r, flat n p q → flat n q r → flat l p q → flat l q r →
    d n p q r + d l p q r = d (delta n l) p q r

def Admissible (C : Type u) [SmallCategory C] [Abelian C] [MonoidalCategory C] : Prop :=
  (∃ X : C, ¬ IsZero X) ∧
  (∀ X : C, PreservesFiniteColimits ((MonoidalCategory.tensoringLeft C).obj X)) ∧
  (∀ X : C, PreservesFiniteColimits ((MonoidalCategory.tensoringRight C).obj X))

section ScalarTwist

variable {S : Type u} [CommRing S]

private def twistFactor (t : S) (j x y z : Row S) := 1 + corr t j x y z

private theorem noCross {t : S} {j : Row S} (hj : j.2.2.2 * j.2.2.2 = 0)
    (x y z x' y' z' : Row S) : corr t j x y z * corr t j x' y' z' = 0 := by
  unfold corr
  have aux (a b c d : S) (h : a * a = 0) : a * b * c * (a * b * d) = 0 := by
    calc
      _ = a * a * (b * b * c * d) := by ring
      _ = 0 := by rw [h, zero_mul]
  exact aux _ _ _ _ hj

private theorem twistInv (two : ∀ a : S, a + a = 0) {t : S} {j : Row S}
    (hj : j.2.2.2 * j.2.2.2 = 0) (x y z : Row S) :
    twistFactor t j x y z * twistFactor t j x y z = 1 := by
  unfold twistFactor
  rw [add_mul, one_mul, mul_add, mul_one, noCross hj, add_zero, add_assoc, two, add_zero]

private theorem scalarPentagon (hp : Pentagonal.{u}) (two : ∀ a : S, a + a = 0)
    (t : S) (j x y z w : Row S) (hj : j.2.2.2 * j.2.2.2 = 0)
    (hx : validRow t j x) (hy : validRow t j y)
    (hz : validRow t j z) (hw : validRow t j w) :
    twistFactor t j (x + y) z w * twistFactor t j x y (z + w) =
      twistFactor t j x y z * twistFactor t j x (y + z) w * twistFactor t j y z w := by
  have aux (a b c d e : S) (h : a + b + c + d + e = 0)
      (bd : b*d = 0) (ec : e*c = 0) (ea : e*a = 0) (ca : c*a = 0) :
      (1 + b) * (1 + d) = (1 + e) * (1 + c) * (1 + a) := by
    calc
      _ = (1 + b) * (1 + d) + (a + b + c + d + e) := by rw [h, add_zero]
      _ = (1 + e) * (1 + c) * (1 + a) + (b+b) + (d+d) + b*d -
          (e*c + e*a + c*a + e*c*a) := by ring
      _ = _ := by rw [two, two, bd, ec, ea, ca]; simp
  exact aux _ _ _ _ _ (hp two t j x y z w hx hy hz hw)
    (noCross hj ..) (noCross hj ..) (noCross hj ..) (noCross hj ..)

private theorem scalarTriangle (t : S) (j x z : Row S) :
    twistFactor t j x 0 z = 1 := by simp [twistFactor, corr, det3]

private def diagRow (t : S) (g : V) : Row S :=
  (selectBit g.1 t, selectBit g.2.1 t, selectBit g.2.2.1 t, selectBit g.2.2.2 t)

private theorem mulBit (b c : Bool) (x y : S) :
    selectBit b x * selectBit c y = selectBit (b && c) (x*y) := by
  cases b <;> cases c <;> simp [selectBit]

private theorem addBit (two : ∀ a : S, a + a = 0) (b c : Bool) (x : S) :
    selectBit b x + selectBit c x = selectBit (b ^^ c) x := by
  cases b <;> cases c <;> simp [selectBit, two]

private theorem oppBit (two : ∀ a : S, a + a = 0) (b : Bool) (x : S) :
    x + selectBit b x = selectBit (!b) x := by
  cases b <;> simp [selectBit, two]

private theorem diagCorrection (two : ∀ a : S, a + a = 0)
    (t : S) (j : Row S) (g h l : V) :
    corr t j (diagRow t g) (diagRow t h) (diagRow t l) =
      selectBit (basisH g h l) (j.2.2.2 * t ^ 17) := by
  unfold corr det3 diagRow
  simp only [← subInTwo two, mulBit, addBit two, oppBit two]
  have aux (a b c d : Bool) (u : S) :
      u * t ^ 11 * selectBit (a && !b && !c && !d) (t * t * t * t * t * t) =
        selectBit (!(b || c || d) && a) (u * t ^ 17) := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [selectBit]; ring
  exact aux _ _ _ _ _

end ScalarTwist

/- Cyclic charts. A point of X is an arrow from the free rank one module G.
   W is a list of relations, given as a predicate. No basis choices for W. -/
section Charts

variable {A : Type u} [SmallCategory A] [Abelian A] [MonoidalCategory A]

private theorem sumSelf (p : V) : delta p p = origin := by
  simp [delta, origin]

private theorem sumEdge (p q r : V) : delta (delta p q) (delta q r) = delta p r := by
  have h (x y z : Bool) : ((x ^^ y) ^^ (y ^^ z)) = (x ^^ z) := by
    cases x <;> cases y <;> cases z <;> rfl
  simp only [delta, h]

private theorem dotPlus (n x y : V) :
    dotB n (delta x y) = (dotB n x ^^ dotB n y) := by
  have dist (a b c : Bool) : (a && (b ^^ c)) = ((a && b) ^^ (a && c)) := by
    cases a <;> rfl
  simp only [dotB, delta, dist, Bool.xor_assoc, Bool.xor_left_comm]

private theorem dotPlus' (n m x : V) :
    dotB (delta n m) x = (dotB n x ^^ dotB m x) := by
  have swap (a b : V) : dotB a b = dotB b a := by
    simp only [dotB, Bool.and_comm]
  rw [swap, dotPlus, swap x n, swap x m]

private theorem along {n p q r : V} (h : flat n p q) (k : flat n q r) :
    flat n p r := by
  unfold flat at *
  exact (congrArg (dotB n) (sumEdge p q r).symm).trans ((dotPlus n _ _).trans (by rw [h,k]; rfl))

private def dir4 : V := (false, false, false, true)

private theorem dotFour (n : V) : dotB n dir4 = n.2.2.2 := by
  simp [dotB, dir4]

private structure Coordinates (A : Type u) [SmallCategory A] [Abelian A]
    [MonoidalCategory A] where
  G : A
  t : G ⟶ G
  j : V → (G ⟶ G)
  split : G ⟶ G ⊗ G
  point : G ⟶ 𝟙_ A
  eig : ∀ {X : A}, V → (G ⟶ X) → Prop
  eigMap : ∀ {X Y : A} {g : V} {x : G ⟶ X} (f : X ⟶ Y), eig g x → eig g (x ≫ f)
  eigT : ∀ {X : A} {g : V} {x : G ⟶ X}, eig g x → eig g (t ≫ x)
  eigJ : ∀ {X : A} {g : V} {x : G ⟶ X} (v : V), eig g x → eig g (j v ≫ x)
  eigZero : ∀ {X : A} {g : V} {x : G ⟶ X}, eig g x → t ≫ x = 0 → ∀ h, eig h x
  two : ∀ X : A, 𝟙 X + 𝟙 X = 0
  tj : ∀ v, t ≫ j v = j v ≫ t
  jj : ∀ u v, j u ≫ j v = 0
  jadd : ∀ u v, j (delta u v) = j u + j v
  nil : steps (fun f : G ⟶ G => f ≫ t) 18 (𝟙 G) = 0

private def purePt (a : Coordinates A) {X Y : A} (x : a.G ⟶ X) (y : a.G ⟶ Y) :
    a.G ⟶ X ⊗ Y := a.split ≫ (x ⊗ₘ y)

private theorem pureMap (a : Coordinates A) {X Y X' Y' : A}
    (x : a.G ⟶ X) (y : a.G ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    purePt a x y ≫ (f ⊗ₘ g) = purePt a (x ≫ f) (y ≫ g) := by
  unfold purePt
  simp

private def allV (_ : V) : Prop := True

private def fits (a : Coordinates A) (g : V) (W : V → Prop) (b : Prop)
    {X : A} (x : a.G ⟶ X) : Prop :=
  a.eig g x ∧ (∀ v, W v → a.j v ≫ x = 0) ∧ (b → a.t ≫ x = 0)

private structure Cyclic (a : Coordinates A) (g : V) (W : V → Prop) (b : Prop)
    {X : A} (x : a.G ⟶ X) : Prop where
  member : W g
  ok : fits a g W b x
  epi : Epi x
  desc : ∀ {Y : A} (y : a.G ⟶ Y), fits a g W b y → ∃ f : X ⟶ Y, x ≫ f = y

private structure Cell (a : Coordinates A) (g : V) (W : V → Prop) (b : Prop) where
  X : A
  x : a.G ⟶ X
  c : Cyclic a g W b x

private def powerT (a : Coordinates A) (n : ℕ) : a.G ⟶ a.G :=
  steps (fun f => f ≫ a.t) n (𝟙 a.G)

private def mark (a : Coordinates A) {X : A} (x : a.G ⟶ X) (v : V) : a.G ⟶ X :=
  a.j v ≫ powerT a 17 ≫ x

/- Properties of the tensor law only on cyclic points. The two separation
   assumptions concern the socle of T and a single dual-number ideal. -/
private structure Atlas (a : Coordinates A) where
  obj : ∀ (g : V) (W : V → Prop) (b : Prop), W g → Cell a g W b
  unit : Cyclic a origin (fun v => v = origin) False a.point
  prod : ∀ {g h W U b c} {X Y : A} {x : a.G ⟶ X} {y : a.G ⟶ Y},
    Cyclic a g W b x → Cyclic a h U c y →
    Cyclic a (delta g h) (fun v => W v ∨ U v ∨ v = delta g h) (b ∨ c) (purePt a x y)
  left : ∀ {X : A} (x : a.G ⟶ X), purePt a a.point x ≫ (λ_ X).hom = x
  right : ∀ {X : A} (x : a.G ⟶ X), purePt a x a.point ≫ (ρ_ X).hom = x
  assoc : ∀ {X Y Z : A} {g h l : V} {x : a.G ⟶ X} {y : a.G ⟶ Y} {z : a.G ⟶ Z},
    a.eig g x → a.eig h y → a.eig l z →
    purePt a (purePt a x y) z ≫ (α_ X Y Z).hom =
      purePt a x (purePt a y z) +
      selectBit (basisH g h l) (mark a (purePt a x (purePt a y z)) dir4)
  tl : ∀ {X Y : A} (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a (a.t ≫ x) y = a.t ≫ purePt a x y
  tr : ∀ {X Y : A} (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a x (a.t ≫ y) = a.t ≫ purePt a x y
  jl : ∀ {X Y : A} (v : V) (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a (a.j v ≫ x) y = a.j v ≫ purePt a x y
  jr : ∀ {X Y : A} (v : V) (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a x (a.j v ≫ y) = a.j v ≫ purePt a x y
  gen : ∀ {X : A} {x : a.G ⟶ X}, Cyclic a origin allV True x → Generates X
  soc : ∀ {K D : A} {k : a.G ⟶ K} {x : a.G ⟶ D} {f : K ⟶ D},
    Cyclic a origin allV True k → Cyclic a origin allV False x →
    k ≫ f = powerT a 17 ≫ x → Mono f
  sep : ∀ {D E : A} {g n v : V} {x : a.G ⟶ D} {y : a.G ⟶ E} {f : D ⟶ E},
    Cyclic a g allV False x → Cyclic a g (fun w => dotB n w = false) False y →
    dotB n g = false → dotB n v = true → x ≫ f = a.j v ≫ y → Mono f
  nz : ¬ IsZero a.G

variable {a : Coordinates A} {g h : V} {W U : V → Prop} {b c : Prop}
  {X Y Z : A} {x : a.G ⟶ X} {y : a.G ⟶ Y}

private theorem cycExt (e : Cyclic a g W b x) {f k : X ⟶ Y} (eq : x ≫ f = x ≫ k) :
    f = k := by
  let := e.epi
  exact (cancel_epi x).mp eq

private theorem cycEpi {f : X ⟶ Y} (e : Cyclic a g W b y) (eq : x ≫ f = y) :
    Epi f := by
  constructor
  intro Z u v he
  apply cycExt e
  rw [← eq, Category.assoc, Category.assoc, he]

private theorem cycDesc (e : Cyclic a g W b x) (d : Cyclic a h U c y)
    (hg : g = h) (hw : ∀ v, W v → U v) (hb : b → c) :
    ∃ f : X ⟶ Y, x ≫ f = y := by
  subst h
  exact e.desc y ⟨d.ok.1, fun v k => d.ok.2.1 v (hw v k), d.ok.2.2 ∘ hb⟩

private theorem cycProd (M : Atlas a) (e : Cyclic a g W b x) (d : Cyclic a h U c y)
    {l : V} {L : V → Prop} {s : Prop} {z : a.G ⟶ Z} (k : Cyclic a l L s z)
    (hg : delta g h = l) (hw : ∀ v, W v → L v) (hu : ∀ v, U v → L v)
    (hb : b → s) (hc : c → s) :
    ∃ f : X ⊗ Y ⟶ Z, purePt a x y ≫ f = z :=
  cycDesc (M.prod e d) k hg (fun v p => p.elim (hw v) (fun e => e.elim (hu v) (fun hv => (hv.trans hg).symm ▸ k.member))) (fun p => p.elim hb hc)

private theorem twicePt (a : Coordinates A) {X : A} (x : a.G ⟶ X) : x + x = 0 := by
  simpa only [Preadditive.add_comp, Category.id_comp, zero_comp] using
    congrArg (fun f : a.G ⟶ a.G => f ≫ x) (a.two a.G)

private theorem powComm (a : Coordinates A) (f : a.G ⟶ a.G) (eq : f ≫ a.t = a.t ≫ f)
    (n : ℕ) : f ≫ powerT a n = powerT a n ≫ f := by
  induction n with
  | zero => change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp
  | succ n ih =>
    change f ≫ powerT a n ≫ a.t = (powerT a n ≫ a.t) ≫ f
    rw [← Category.assoc, ih, Category.assoc, eq, Category.assoc]

private theorem powOn (t : X ⟶ X) (ht : x ≫ t = a.t ≫ x) (n : ℕ) :
    x ≫ steps (fun f => f ≫ t) n (𝟙 X) = powerT a n ≫ x := by
  induction n with
  | zero => change x ≫ 𝟙 _ = 𝟙 _ ≫ x; simp
  | succ n ih =>
    change x ≫ steps _ n (𝟙 X) ≫ t = (powerT a n ≫ a.t) ≫ x
    rw [← Category.assoc, ih, Category.assoc, ht, Category.assoc]

private theorem cycT (e : Cyclic a g W b x) : ∃ f : X ⟶ X, x ≫ f = a.t ≫ x := by
  refine e.desc _ ⟨a.eigT e.ok.1, ?_, ?_⟩
  · intro v hv
    rw [← Category.assoc, ← a.tj, Category.assoc, e.ok.2.1 v hv, comp_zero]
  · intro hb
    rw [e.ok.2.2 hb, comp_zero]

private theorem cycRed (e : Cyclic a g allV False x) (k : Cyclic a origin allV True y) :
    ∃ f : X ⟶ Y, x ≫ f = y :=
  e.desc _ ⟨a.eigZero k.ok.1 (k.ok.2.2 trivial) g, k.ok.2.1, fun v => v.elim⟩

private theorem cycPresent (e : Cyclic a g allV False x) (k : Cyclic a origin allV True y)
    {t : X ⟶ X} {r : X ⟶ Y} (ht : x ≫ t = a.t ≫ x) (hr : x ≫ r = y) :
    Presents t r := by
  constructor
  · apply cycExt e
    rw [← Category.assoc, ht, Category.assoc, hr, k.ok.2.2 trivial, comp_zero]
  · intro Z u hu
    have h : a.t ≫ x ≫ u = 0 := by
      rw [← Category.assoc, ← ht, Category.assoc, hu, comp_zero]
    obtain ⟨v, hv⟩ := k.desc (x ≫ u) ⟨a.eigZero (a.eigMap u e.ok.1) h origin,
      fun w hw => by rw [← Category.assoc, e.ok.2.1 w hw, zero_comp], fun _ => h⟩
    refine ⟨v, cycExt e (by rw [← Category.assoc, hr, hv]), ?_⟩
    intro w hw
    apply cycExt k
    rw [hv, ← hr, Category.assoc, hw]

private theorem cycSoc (e : Cyclic a origin allV False x) (k : Cyclic a origin allV True y)
    {t : X ⟶ X} (ht : x ≫ t = a.t ≫ x) :
    ∃ f : Y ⟶ X, y ≫ f = powerT a 17 ≫ x := by
  refine k.desc _ ⟨?_, ?_, ?_⟩
  · rw [← powOn t ht]
    exact a.eigMap _ e.ok.1
  · intro w hw
    rw [← powOn t ht, ← Category.assoc, e.ok.2.1 w hw, zero_comp]
  · intro _
    rw [← Category.assoc, powComm a a.t rfl]
    change powerT a 18 ≫ x = 0
    rw [show powerT a 18 = 0 from a.nil, zero_comp]

private theorem markZero (e : Cyclic a g allV False x) (v : V) :
    mark a x v = 0 := by
  unfold mark
  rw [← Category.assoc, powComm a _ (a.tj v).symm, Category.assoc,
    e.ok.2.1 v trivial, comp_zero]

private theorem markPost (a : Coordinates A) {X Y : A} (x : a.G ⟶ X) (v : V) (f : X ⟶ Y) :
    mark a x v ≫ f = mark a (x ≫ f) v := by simp [mark]

private theorem bitPost (a : Coordinates A) {X Y : A} (d : Bool) (x : a.G ⟶ X) (f : X ⟶ Y) :
    selectBit d x ≫ f = selectBit d (x ≫ f) := by cases d <;> simp [selectBit]

omit [MonoidalCategory A] in
private theorem bitPre (d : Bool) (u : X ⟶ Y) (f : Y ⟶ Z) :
    u ≫ selectBit d f = selectBit d (u ≫ f) := by cases d <;> simp [selectBit]

omit [MonoidalCategory A] in
private theorem bitZero (d : Bool) : selectBit d (0 : X ⟶ Y) = 0 := by cases d <;> rfl

private theorem bitSum (a : Coordinates A) {X : A} (x : a.G ⟶ X) (d e : Bool) :
    selectBit d x + selectBit e x = selectBit (d ^^ e) x := by
  cases d <;> cases e <;> simp [selectBit, twicePt]

private def kerV (n : V) : V → Prop := fun v => dotB n v = false
private def edgeW (p q : V) : V → Prop := fun v => v = delta p q
private def faceW (p q r : V) : V → Prop :=
  fun v => v = delta p q ∨ v = delta q r ∨ v = delta p r
private def testW (n p q : V) : V → Prop :=
  fun v => flat n p q → dotB n v = false

private def splitN (n : V) : Prop := ∃ v, dotB n v = true

private noncomputable def amp (a : Coordinates A) (n : V) : a.G ⟶ a.G := by
  classical
  exact if h : splitN n then a.j (Classical.choose h) else 𝟙 _

private theorem ampEig (a : Coordinates A) {g : V} {X : A} {x : a.G ⟶ X}
    (n : V) (e : a.eig g x) : a.eig g (amp a n ≫ x) := by
  unfold amp
  split
  · exact a.eigJ _ e
  · rw [Category.id_comp]
    exact e

private theorem ampLeft (M : Atlas a) (n : V) (x : a.G ⟶ X) (y : a.G ⟶ Y) :
    purePt a (amp a n ≫ x) y = amp a n ≫ purePt a x y := by
  unfold amp
  split
  · exact M.jl _ _ _
  · simp only [Category.id_comp]

private theorem ampRight (M : Atlas a) (n : V) (x : a.G ⟶ X) (y : a.G ⟶ Y) :
    purePt a x (amp a n ≫ y) = amp a n ≫ purePt a x y := by
  unfold amp
  split
  · exact M.jr _ _ _
  · simp only [Category.id_comp]

private theorem noSplit (n : V) (h : ¬ splitN n) (v : V) : dotB n v = false := by
  cases e : dotB n v with
  | false => rfl
  | true => exact (h ⟨v, e⟩).elim

private theorem cycInc {n p q : V} (e : Cyclic a (delta p q) allV False x)
    (d : Cyclic a (delta p q) (testW n p q) False y) :
    ∃ f : X ⟶ Y, x ≫ f = amp a n ≫ y := by
  refine e.desc _ ⟨ampEig a n d.ok.1, ?_, fun h => h.elim⟩
  intro v _
  unfold amp
  split
  · rw [← Category.assoc, a.jj, zero_comp]
  · rename_i h
    rw [Category.id_comp, d.ok.2.1 v (fun _ => noSplit n h v)]

private theorem incMono (M : Atlas a) {n p q : V} (e : Cyclic a (delta p q) allV False x)
    (d : Cyclic a (delta p q) (testW n p q) False y) (h : flat n p q)
    {f : X ⟶ Y} (eq : x ≫ f = amp a n ≫ y) : Mono f := by
  unfold amp at eq
  split at eq
  · rename_i hn
    have hw : testW n p q = kerV n := by
      funext v
      exact propext ⟨fun k => k h, fun k _ => k⟩
    rw [hw] at d
    exact M.sep e d h (Classical.choose_spec hn) eq
  · rename_i hn
    rw [Category.id_comp] at eq
    obtain ⟨u, hu⟩ := cycDesc d e rfl (fun _ _ => trivial) id
    have hf : f ≫ u = 𝟙 X := cycExt e (by rw [← Category.assoc, eq, hu, Category.comp_id])
    constructor
    intro Z v w he
    calc
      v = v ≫ f ≫ u := by rw [hf, Category.comp_id]
      _ = w ≫ f ≫ u := by rw [← Category.assoc, he, Category.assoc]
      _ = w := by rw [hf, Category.comp_id]

private theorem evalJ {n p q : V} (d : Cyclic a (delta p q) (testW n p q) False y)
    (_h : flat n p q) (v : V) :
    a.j v ≫ y = selectBit (dotB n v) (amp a n ≫ y) := by
  cases hv : dotB n v with
  | false => exact d.ok.2.1 v (fun _ => hv)
  | true =>
    have hn : splitN n := ⟨v, hv⟩
    unfold amp
    rw [dif_pos hn]
    have hw : testW n p q (delta v (Classical.choose hn)) := by
      intro _
      rw [dotPlus, hv, Classical.choose_spec hn]; rfl
    have e := d.ok.2.1 _ hw
    rw [a.jadd, Preadditive.add_comp] at e
    change a.j v ≫ y = a.j (Classical.choose hn) ≫ y
    have hh : a.j v ≫ y + a.j (Classical.choose hn) ≫ y =
        a.j (Classical.choose hn) ≫ y + a.j (Classical.choose hn) ≫ y := by rw [e, twicePt]
    exact add_right_cancel hh

private theorem markEval {n p q : V} (d : Cyclic a (delta p q) (testW n p q) False y)
    (h : flat n p q) (b : Bool) :
    selectBit b (mark a y dir4) =
      selectBit (n.2.2.2 && b) (powerT a 17 ≫ amp a n ≫ y) := by
  unfold mark
  rw [← Category.assoc, powComm a _ (a.tj dir4).symm, Category.assoc,
    evalJ d h dir4, dotFour, bitPre]
  cases b <;> cases n.2.2.2 <;> rfl

private theorem condMap (P : Prop) (x : a.G ⟶ X) (y : a.G ⟶ Y)
    (h : P → ∃ f : X ⟶ Y, x ≫ f = y) : ∃ f : X ⟶ Y, P → x ≫ f = y := by
  classical
  by_cases e : P
  · obtain ⟨f, hf⟩ := h e
    exact ⟨f, fun _ => hf⟩
  · exact ⟨0, fun k => (e k).elim⟩

private theorem evalExists {n p q r : V} (e : Cyclic a (delta p r) (faceW p q r) False x)
    (d : Cyclic a (delta p r) (testW n p r) False y) :
    ∃ f : X ⟶ Y, flat n p q ∧ flat n q r → x ≫ f = y := by
  apply condMap
  rintro ⟨hp, hq⟩
  refine cycDesc e d rfl ?_ id
  intro v hv _
  rcases hv with rfl | rfl | rfl
  · exact hp
  · exact hq
  · exact along hp hq

private theorem eExists (M : Atlas a) {n p q r : V}
    (e : Cyclic a (delta p q) (testW n p q) False x)
    (d : Cyclic a (delta q r) (testW n q r) False y)
    {z : a.G ⟶ Z} (k : Cyclic a (delta p r) (testW n p r) False z) :
    ∃ f : X ⊗ Y ⟶ Z, flat n p q ∧ flat n q r → purePt a x y ≫ f = z := by
  apply condMap
  rintro ⟨hp, hq⟩
  exact cycProd M e d k (sumEdge p q r) (fun _ i _ => i hp) (fun _ i _ => i hq) id id

/- Use the same cover of the kernel for all normals. -/
private structure Cover (G : A) where
  K : A
  u : V → (G ⟶ K)
  ext : ∀ {X : A} {f g : K ⟶ X}, (∀ v, u v ≫ f = u v ≫ g) → f = g
  desc : ∀ {X : A} (f : V → (G ⟶ X)), ∃ k : K ⟶ X, ∀ v, u v ≫ k = f v

omit [MonoidalCategory A] in
private theorem hasCover (G : A) : Nonempty (Cover G) := by
  let F : V → A := fun _ => G
  refine ⟨⟨∐ F, Sigma.ι F, ?_, ?_⟩⟩
  · intro X f g h
    exact Sigma.hom_ext f g h
  · intro X f
    exact ⟨Sigma.desc (fun v => f v), fun v => Sigma.ι_desc _ _⟩

private theorem coverP (L : Cover a.G) (e : Cyclic a g W False x)
    (d : Cyclic a g allV False y) {i : L.K ⟶ X} {o : X ⟶ Y}
    (hi : ∀ v, L.u v ≫ i = a.j v ≫ x) (ho : x ≫ o = y) : Presents i o := by
  constructor
  · apply L.ext
    intro v
    rw [← Category.assoc, hi, Category.assoc, ho, d.ok.2.1 v trivial, comp_zero]
  · intro Z f hf
    have h (v : V) (_ : allV v) : a.j v ≫ x ≫ f = 0 := by
      rw [← Category.assoc, ← hi, Category.assoc, hf, comp_zero]
    obtain ⟨u, hu⟩ := d.desc (x ≫ f) ⟨a.eigMap f e.ok.1, h, fun k => k.elim⟩
    refine ⟨u, cycExt e (by rw [← Category.assoc, ho, hu]), ?_⟩
    intro w hw
    apply cycExt d
    rw [hu, ← ho, Category.assoc, hw]

private theorem coverEval (L : Cover a.G) {n p q : V}
    {z : a.G ⟶ Z} (e : Cyclic a (delta p q) (testW n p q) False z) (h : flat n p q)
    {i : L.K ⟶ X} {d : L.K ⟶ Y} {f : X ⟶ Z} {l : Y ⟶ Z}
    (hi : ∀ v, L.u v ≫ i = a.j v ≫ x)
    (hd : ∀ v, L.u v ≫ d = selectBit (dotB n v) y)
    (hf : x ≫ f = z) (hl : y ≫ l = amp a n ≫ z) : i ≫ f = d ≫ l := by
  apply L.ext
  intro v
  rw [← Category.assoc, hi, Category.assoc, hf, evalJ e h v, ← Category.assoc,
    hd, bitPost, hl]

private theorem coverLinear (L : Cover a.G) {n l : V} {d e f : L.K ⟶ X}
    (hd : ∀ v, L.u v ≫ d = selectBit (dotB n v) x)
    (he : ∀ v, L.u v ≫ e = selectBit (dotB l v) x)
    (hf : ∀ v, L.u v ≫ f = selectBit (dotB (delta n l) v) x) : d + e = f := by
  apply L.ext
  intro v
  rw [Preadditive.comp_add, hd, he, hf, bitSum, dotPlus']

/- A finite commuting family of nilpotents has a common annihilator on any
   nonzero object. Projectivity of G then makes the cokernel strictly smaller. -/
omit [MonoidalCategory A] in
private theorem nilPoint {G : A} (f : G ⟶ G) (x : G ⟶ X) (hx : x ≠ 0)
    (n : ℕ) (hn : steps (fun u : G ⟶ X => f ≫ u) n x = 0)
    (L : List (G ⟶ G)) (hl : ∀ g ∈ L, g ≫ x = 0)
    (hc : ∀ g ∈ L, g ≫ f = f ≫ g) :
    ∃ y : G ⟶ X, y ≠ 0 ∧ f ≫ y = 0 ∧ ∀ g ∈ L, g ≫ y = 0 := by
  induction n generalizing x with
  | zero => exact (hx hn).elim
  | succ n ih =>
    by_cases e : f ≫ x = 0
    · exact ⟨x, hx, e, hl⟩
    · have shift (m : ℕ) :
          steps (fun u : G ⟶ X => f ≫ u) m (f ≫ x) =
            steps (fun u : G ⟶ X => f ≫ u) (m+1) x := by
        induction m with
        | zero => rfl
        | succ m hh => exact congrArg (fun u => f ≫ u) hh
      refine ih (f ≫ x) e ((shift n).trans hn) ?_
      intro g hg
      rw [← Category.assoc, hc g hg, Category.assoc, hl g hg, comp_zero]

omit [MonoidalCategory A] in
private theorem commonPoint {G : A} (x : G ⟶ X) (hx : x ≠ 0) (L : List (G ⟶ G))
    (hn : ∀ f ∈ L, ∃ n, steps (fun u : G ⟶ G => u ≫ f) n (𝟙 G) = 0)
    (hc : ∀ f ∈ L, ∀ g ∈ L, g ≫ f = f ≫ g) :
    ∃ y : G ⟶ X, y ≠ 0 ∧ ∀ g ∈ L, g ≫ y = 0 := by
  induction L with
  | nil => exact ⟨x, hx, fun _ h => by simp at h⟩
  | cons f L ih =>
    have sub (g) (h : g ∈ L) : g ∈ f :: L := List.mem_cons_of_mem _ h
    obtain ⟨z, hz, hl⟩ := ih (fun g h => hn g (sub g h))
      (fun g h k i => hc g (sub g h) k (sub k i))
    obtain ⟨n, h⟩ := hn f (List.mem_cons_self ..)
    have step (m : ℕ) (w : G ⟶ X) :
        steps (fun u : G ⟶ X => f ≫ u) m w =
          steps (fun u : G ⟶ G => u ≫ f) m (𝟙 G) ≫ w := by
      induction m generalizing w with
      | zero => exact (Category.id_comp w).symm
      | succ m hm =>
        have shift (k : ℕ) :
            steps (fun u : G ⟶ X => f ≫ u) (k+1) w =
              steps (fun u : G ⟶ X => f ≫ u) k (f ≫ w) := by
          induction k with
          | zero => rfl
          | succ k hh => exact congrArg (fun u => f ≫ u) hh
        rw [shift, hm, ← Category.assoc]
        rfl
    obtain ⟨y, hy, fy, yl⟩ := nilPoint f z hz n (by rw [step, h, zero_comp]) L hl
      (fun g e => hc f (List.mem_cons_self ..) g (sub g e))
    refine ⟨y, hy, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | k
    · exact fy
    · exact yl g k

private structure FinitePoints (a : Coordinates A) where
  finite : ∀ X : A, Finite (a.G ⟶ X)
  detects : ∀ X : A, (∀ u : a.G ⟶ X, u = 0) → IsZero X
  lifts : ∀ {X Y : A} (p : X ⟶ Y) [Epi p], Function.Surjective (fun u : a.G ⟶ X => u ≫ p)
  ops : List (a.G ⟶ a.G)
  nil : ∀ f ∈ ops, ∃ n, steps (fun u : a.G ⟶ a.G => u ≫ f) n (𝟙 a.G) = 0
  comm : ∀ f ∈ ops, ∀ g ∈ ops, g ≫ f = f ≫ g
  residue : ∀ {X : A} (x : a.G ⟶ X), (∀ g ∈ ops, g ≫ x = 0) → fits a origin allV True x

omit [MonoidalCategory A] in
private theorem presentsCoker (f : X ⟶ Y) : Presents f (cokernel.π f) := by
  refine ⟨cokernel.condition f, ?_⟩
  intro Z b h
  refine ⟨cokernel.desc f b h, cokernel.π_desc _ _ _, ?_⟩
  intro d hd
  exact (cancel_epi (cokernel.π f)).mp (hd.trans (cokernel.π_desc _ _ _).symm)

private theorem genOfFinite (F : FinitePoints a) {K : A} {k : a.G ⟶ K}
    (e : Cyclic a origin allV True k) : Generates K := by
  classical
  let : ∀ X : A, Finite (a.G ⟶ X) := F.finite
  let : ∀ X : A, Fintype (a.G ⟶ X) := fun X => Fintype.ofFinite _
  intro P pk pz pe X
  suffices h : ∀ n : ℕ, ∀ Y : A, Fintype.card (a.G ⟶ Y) = n → P Y from h _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y hn
    by_cases hz : ∀ u : a.G ⟶ Y, u = 0
    · exact pz Y (F.detects Y hz)
    obtain ⟨u, hu⟩ := not_forall.mp hz
    obtain ⟨y, hy, h⟩ := commonPoint u hu F.ops F.nil F.comm
    obtain ⟨f, hf⟩ := e.desc y (F.residue _ h)
    refine pe K Y (cokernel f) f _ (presentsCoker f) pk (ih _ ?_ _ rfl)
    rw [← hn]
    apply Fintype.card_lt_of_surjective_not_injective _ (F.lifts (cokernel.π f))
    intro inj
    apply hy
    apply inj
    change y ≫ cokernel.π f = 0 ≫ cokernel.π f
    rw [← hf, Category.assoc, cokernel.condition, comp_zero, zero_comp]

/- A finite list of relations can always be imposed by successive cokernels. -/
omit [MonoidalCategory A] in
private theorem impose {G : A} (L : List (G ⟶ G)) :
    ∃ (X : A) (x : G ⟶ X), Epi x ∧ (∀ f ∈ L, f ≫ x = 0) ∧
      ∀ (Y : A) (y : G ⟶ Y), (∀ f ∈ L, f ≫ y = 0) → ∃ k : X ⟶ Y, x ≫ k = y := by
  induction L with
  | nil =>
    refine ⟨G, 𝟙 G, inferInstance, ?_, fun _ y _ => ⟨y, Category.id_comp y⟩⟩
    simp
  | cons f L ih =>
    obtain ⟨X, x, he, hx, desc⟩ := ih
    let : Epi x := he
    refine ⟨cokernel (f ≫ x), x ≫ cokernel.π (f ≫ x), inferInstance, ?_, ?_⟩
    · intro g hg
      rw [← Category.assoc]
      rcases List.mem_cons.mp hg with rfl | h
      · exact cokernel.condition _
      · rw [hx g h, zero_comp]
    · intro Y y hy
      obtain ⟨u, hu⟩ := desc Y y (fun g h => hy g (List.mem_cons_of_mem _ h))
      have e : (f ≫ x) ≫ u = 0 := by rw [Category.assoc, hu, hy _ (List.mem_cons_self ..)]
      exact ⟨cokernel.desc _ u e, by rw [Category.assoc, cokernel.π_desc, hu]⟩

private def Equations (a : Coordinates A) : Prop :=
  ∀ g, ∃ R : (a.G ⟶ a.G) → Prop, ∀ (X : A) (x : a.G ⟶ X),
    a.eig g x ↔ ∀ f, R f → f ≫ x = 0

private theorem cellsExist (F : FinitePoints a) (H : Equations a)
    (g : V) (W : V → Prop) (b : Prop) (hw : W g) : Nonempty (Cell a g W b) := by
  classical
  obtain ⟨R, hR⟩ := H g
  let Q (f : a.G ⟶ a.G) := R f ∨ (∃ v, W v ∧ f = a.j v) ∨ (b ∧ f = a.t)
  let : Finite (a.G ⟶ a.G) := F.finite _
  let : Fintype (a.G ⟶ a.G) := Fintype.ofFinite _
  let L := (Finset.univ.filter Q).toList
  have mem (f) : f ∈ L ↔ Q f := by simp [L]
  have law (X : A) (x : a.G ⟶ X) : fits a g W b x ↔ ∀ f ∈ L, f ≫ x = 0 := by
    constructor
    · rintro ⟨he, hj, ht⟩ f hf
      rcases (mem f).mp hf with e | ⟨v,hv,rfl⟩ | ⟨h,rfl⟩
      · exact (hR X x).mp he f e
      · exact hj v hv
      · exact ht h
    · intro h
      exact ⟨(hR X x).mpr (fun f hf => h f ((mem _).mpr (.inl hf))),
        fun v hv => h _ ((mem _).mpr (.inr (.inl ⟨v,hv,rfl⟩))),
        fun hb => h _ ((mem _).mpr (.inr (.inr ⟨hb,rfl⟩)))⟩
  obtain ⟨X, x, he, hx, d⟩ := impose L
  exact ⟨⟨X, x, ⟨hw, (law X x).mpr hx, he, fun {Y} y h => d Y y ((law Y y).mp h)⟩⟩⟩

/- It suffices to exhibit elements in auxiliary modules on which the top
   correction is nonzero. No identification of a kernel with a quotient. -/
private structure Separation (a : Coordinates A) : Prop where
  digit : ∀ {X : A} {g : V} {b : Prop} {x : a.G ⟶ X},
    fits a g allV b x → ∀ r : a.G ⟶ a.G,
      ∃ (c : Bool) (v : a.G ⟶ X), (b → v = 0) ∧ r ≫ x = selectBit c x + a.t ≫ v
  witness : ∀ (g n v : V), dotB n g = false → dotB n v = true →
    ∃ (X : A) (x : a.G ⟶ X), fits a g (kerV n) False x ∧ mark a x v ≠ 0

private theorem pointMono (F : FinitePoints a) {f : X ⟶ Y}
    (h : ∀ u : a.G ⟶ X, u ≫ f = 0 → u = 0) : Mono f := by
  have e : IsZero (kernel f) := by
    apply F.detects
    intro u
    apply (cancel_mono (kernel.ι f)).mp
    rw [zero_comp]
    apply h
    rw [Category.assoc, kernel.condition, comp_zero]
  constructor
  intro Z u v eq
  have hv : (u - v) ≫ f = 0 := by rw [Preadditive.sub_comp, eq, sub_self]
  apply sub_eq_zero.mp
  rw [← kernel.lift_ι f (u - v) hv, e.eq_of_tgt (kernel.lift f (u - v) hv) 0, zero_comp]

private theorem getDigit (F : FinitePoints a) (S : Separation a)
    (e : Cyclic a g allV b x) (u : a.G ⟶ X) :
    ∃ (c : Bool) (v : a.G ⟶ X), (b → v = 0) ∧ u = selectBit c x + a.t ≫ v := by
  let := e.epi
  obtain ⟨r, rfl⟩ := F.lifts x u
  exact S.digit e.ok r

private theorem powAdd (a : Coordinates A) (m n : ℕ) :
    powerT a m ≫ powerT a n = powerT a (m+n) := by
  induction n with
  | zero => exact Category.comp_id _
  | succ n ih =>
    change powerT a m ≫ powerT a n ≫ a.t = powerT a (m+n) ≫ a.t
    rw [← Category.assoc, ih]

private theorem reachTop (F : FinitePoints a) (S : Separation a)
    (e : Cyclic a g allV False x) (u : a.G ⟶ X) (hu : u ≠ 0) :
    ∃ r : a.G ⟶ a.G, r ≫ u = powerT a 17 ≫ x := by
  suffices aux : ∀ l m : ℕ, m + l = 18 → ∀ w : a.G ⟶ X, powerT a m ≫ w ≠ 0 →
      ∃ r : a.G ⟶ a.G, r ≫ powerT a m ≫ w = powerT a 17 ≫ x by
    have h : powerT a 0 ≫ u = u := Category.id_comp _
    obtain ⟨r,hr⟩ := aux 18 0 rfl u (by rwa [h])
    rw [h] at hr
    exact ⟨r, hr⟩
  intro l
  induction l with
  | zero =>
    intro m hm w hw
    have em : m = 18 := hm
    exact (hw (by rw [em, show powerT a 18 = 0 from a.nil, zero_comp])).elim
  | succ l ih =>
    intro m hm w hw
    obtain ⟨c,v,_,hv⟩ := getDigit F S e w
    cases c with
    | false =>
      change w = 0 + a.t ≫ v at hv
      rw [zero_add] at hv
      have k : powerT a (m+1) ≫ v = powerT a m ≫ w := by
        change (powerT a m ≫ a.t) ≫ v = _
        rw [Category.assoc, ← hv]
      have hl : m+1+l = 18 := by rw [Nat.add_right_comm]; exact hm
      obtain ⟨r,hr⟩ := ih (m+1) hl v (by rwa [k])
      rw [k] at hr
      exact ⟨r, hr⟩
    | true =>
      change w = x + a.t ≫ v at hv
      have hl : l+m = 17 := by rw [Nat.add_comm]; exact Nat.succ.inj hm
      refine ⟨powerT a l, ?_⟩
      rw [← Category.assoc, powAdd, hl, hv, Preadditive.comp_add,
        ← Category.assoc (powerT a 17) a.t, show powerT a 17 ≫ a.t = 0 from a.nil,
        zero_comp, add_zero]

private theorem sepOfPoints (F : FinitePoints a) (S : Separation a)
    {n v : V} {f : X ⟶ Y} (e : Cyclic a g allV False x) (d : Cyclic a g (kerV n) False y)
    (hg : dotB n g = false) (hv : dotB n v = true) (hf : x ≫ f = a.j v ≫ y) :
    Mono f := by
  obtain ⟨Z,z,hz,ne⟩ := S.witness g n v hg hv
  obtain ⟨k,hk⟩ := d.desc z hz
  apply pointMono F
  intro u hu
  by_contra hn
  obtain ⟨r,hr⟩ := reachTop F S e u hn
  apply ne
  unfold mark
  rw [← Category.assoc, powComm a _ (a.tj v).symm, Category.assoc, ← hk,
    ← Category.assoc (a.j v), ← hf, ← Category.assoc, ← Category.assoc,
    ← hr, Category.assoc r u f, hu, comp_zero, zero_comp]

private theorem socOfPoints (F : FinitePoints a) (S : Separation a)
    {f : X ⟶ Y} (e : Cyclic a origin allV True x) (d : Cyclic a origin allV False y)
    (hf : x ≫ f = powerT a 17 ≫ y) : Mono f := by
  obtain ⟨Z,z,hz,ne⟩ := S.witness origin dir4 dir4 rfl rfl
  obtain ⟨k,hk⟩ := d.desc (a.j dir4 ≫ z) ⟨a.eigJ _ hz.1,
    fun v _ => by rw [← Category.assoc, a.jj, zero_comp], fun h => h.elim⟩
  apply pointMono F
  intro u hu
  obtain ⟨c,v,hv,he⟩ := getDigit F S e u
  rw [hv trivial, comp_zero, add_zero] at he
  cases c with
  | false => exact he
  | true =>
    change u = x at he
    exfalso
    apply ne
    unfold mark
    rw [← Category.assoc, powComm a _ (a.tj dir4).symm, Category.assoc, ← hk,
      ← Category.assoc, ← hf, ← he, hu, zero_comp]

/- Reduce the generator assumptions to the presentation by the four Y's,
   the scalar operators and the separating dual-number tests. -/
private structure Presentation (a : Coordinates A) where
  finite : ∀ X : A, Finite (a.G ⟶ X)
  detects : ∀ X : A, (∀ u : a.G ⟶ X, u = 0) → IsZero X
  lifts : ∀ {X Y : A} (p : X ⟶ Y) [Epi p], Function.Surjective (fun u : a.G ⟶ X => u ≫ p)
  ys : List ((a.G ⟶ a.G) × (V → Bool))
  comm : ∀ f g : a.G ⟶ a.G, f ≫ g = g ≫ f
  square : ∀ i ∈ ys, i.1 ≫ i.1 = a.t ≫ i.1
  eig : ∀ {X : A} (g : V) (x : a.G ⟶ X),
    a.eig g x ↔ ∀ i ∈ ys, i.1 ≫ x = selectBit (i.2 g) (a.t ≫ x)
  span : ∀ Q : (a.G ⟶ a.G) → Prop, Q (𝟙 a.G) → Q a.t → (∀ v, Q (a.j v)) →
    (∀ i ∈ ys, Q i.1) → (∀ f g, Q f → Q g → Q (f+g)) →
    (∀ f g, Q f → Q g → Q (f ≫ g)) → ∀ f, Q f
  witness : ∀ (g n v : V), dotB n g = false → dotB n v = true →
    ∃ (X : A) (x : a.G ⟶ X), fits a g (kerV n) False x ∧ mark a x v ≠ 0

private theorem byEquations (P : Presentation a) : Equations a := by
  intro g
  refine ⟨fun r => ∃ i ∈ P.ys, r = i.1 - selectBit (i.2 g) a.t, ?_⟩
  intro X x
  rw [P.eig]
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    rw [Preadditive.sub_comp, bitPost, h i hi, sub_self]
  · intro h i hi
    have k := h _ ⟨i, hi, rfl⟩
    rw [Preadditive.sub_comp, bitPost, sub_eq_zero] at k
    exact k

private theorem yNil (a : Coordinates A) (f : a.G ⟶ a.G) (e : f ≫ f = a.t ≫ f) :
    steps (fun u => u ≫ f) 19 (𝟙 a.G) = 0 := by
  have law (m : ℕ) : steps (fun u => u ≫ f) (m+1) (𝟙 a.G) = powerT a m ≫ f := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change steps (fun u => u ≫ f) (m+1) (𝟙 a.G) ≫ f = (powerT a m ≫ a.t) ≫ f
      rw [ih, Category.assoc, e, Category.assoc]
  exact (law 18).trans (by rw [show powerT a 18 = 0 from a.nil, zero_comp])

private noncomputable def presentedPoints (P : Presentation a) : FinitePoints a := by
  classical
  let L : List (a.G ⟶ a.G) := a.t :: ((Finset.univ.toList.map a.j) ++ (P.ys.map Prod.fst))
  have mem (f) : f ∈ L ↔ f = a.t ∨ (∃ v, a.j v = f) ∨ (∃ i ∈ P.ys, i.1 = f) := by
    simp only [L, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and]
  refine ⟨P.finite, P.detects, P.lifts, L, ?_, fun f _ g _ => P.comm g f, ?_⟩
  · intro f hf
    rcases (mem f).mp hf with rfl | ⟨v,rfl⟩ | ⟨i,hi,rfl⟩
    · exact ⟨18, a.nil⟩
    · refine ⟨2, ?_⟩
      change (𝟙 _ ≫ a.j v) ≫ a.j v = 0
      rw [Category.id_comp, a.jj]
    · exact ⟨19, yNil a _ (P.square i hi)⟩
  · intro X x hx
    have ht := hx _ ((mem _).mpr (Or.inl rfl))
    refine ⟨(P.eig origin x).mpr ?_, fun v _ =>
      hx _ ((mem _).mpr (Or.inr (Or.inl ⟨v,rfl⟩))), fun _ => ht⟩
    intro i hi
    rw [ht, bitZero]
    exact hx _ ((mem _).mpr (Or.inr (Or.inr ⟨i,hi,rfl⟩)))

private theorem presentedSep (P : Presentation a) : Separation a := by
  refine ⟨?_, P.witness⟩
  intro X g b x h
  let Q (r : a.G ⟶ a.G) :=
    ∃ (c : Bool) (v : a.G ⟶ X), (b → v = 0) ∧ r ≫ x = selectBit c x + a.t ≫ v
  have lin (z : a.G ⟶ X) (hz : b → z = 0) (f : a.G ⟶ a.G) (hf : f ≫ x = a.t ≫ z) :
      Q f := ⟨false,z,hz,by simp only [selectBit, zero_add, hf]⟩
  have qt : Q a.t := by
    by_cases hb : b
    · exact lin 0 (fun _ => rfl) _ (by rw [h.2.2 hb, comp_zero])
    · exact lin x (fun e => (hb e).elim) _ rfl
  apply P.span Q
  · exact ⟨true, 0, fun _ => rfl, by simp [selectBit]⟩
  · exact qt
  · exact fun v => lin 0 (fun _ => rfl) _ (by rw [h.2.1 v trivial, comp_zero])
  · intro i hi
    have hy := (P.eig g x).mp h.1 i hi
    cases he : i.2 g with
    | false =>
      rw [he] at hy
      exact lin 0 (fun _ => rfl) _ (by rw [hy, comp_zero]; rfl)
    | true =>
      rw [he] at hy
      obtain ⟨c,v,hv,eq⟩ := qt
      exact ⟨c,v,hv,hy.trans eq⟩
  · rintro f u ⟨c,v,hv,hf⟩ ⟨d,w,hw,hu⟩
    refine ⟨c ^^ d,v+w,fun hb => by rw [hv hb, hw hb, zero_add], ?_⟩
    rw [Preadditive.add_comp, hf, hu, Preadditive.comp_add, ← bitSum a x c d]
    ac_rfl
  · rintro f u ⟨c,v,hv,hf⟩ ⟨d,w,hw,hu⟩
    cases d with
    | false =>
      refine lin (f ≫ w) (fun hb => by rw [hw hb, comp_zero]) _ ?_
      change u ≫ x = 0 + a.t ≫ w at hu
      rw [Category.assoc, hu, zero_add, ← Category.assoc, P.comm f a.t, Category.assoc]
    | true =>
      refine ⟨c,v + f ≫ w,fun hb => by rw [hv hb, hw hb, comp_zero, zero_add], ?_⟩
      change u ≫ x = x + a.t ≫ w at hu
      rw [Category.assoc, hu, Preadditive.comp_add, hf, ← Category.assoc f,
        P.comm f a.t, Category.assoc, Preadditive.comp_add, add_assoc]

private structure TensorPoints (a : Coordinates A) where
  unit : Cyclic a origin (fun v => v = origin) False a.point
  prod : ∀ {g h W U b c} {X Y : A} {x : a.G ⟶ X} {y : a.G ⟶ Y},
    Cyclic a g W b x → Cyclic a h U c y →
    Cyclic a (delta g h) (fun v => W v ∨ U v ∨ v = delta g h) (b ∨ c) (purePt a x y)
  left : ∀ {X : A} (x : a.G ⟶ X), purePt a a.point x ≫ (λ_ X).hom = x
  right : ∀ {X : A} (x : a.G ⟶ X), purePt a x a.point ≫ (ρ_ X).hom = x
  assoc : ∀ {X Y Z : A} {g h l : V} {x : a.G ⟶ X} {y : a.G ⟶ Y} {z : a.G ⟶ Z},
    a.eig g x → a.eig h y → a.eig l z →
    purePt a (purePt a x y) z ≫ (α_ X Y Z).hom =
      purePt a x (purePt a y z) +
      selectBit (basisH g h l) (mark a (purePt a x (purePt a y z)) dir4)
  tl : ∀ {X Y : A} (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a (a.t ≫ x) y = a.t ≫ purePt a x y
  tr : ∀ {X Y : A} (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a x (a.t ≫ y) = a.t ≫ purePt a x y
  jl : ∀ {X Y : A} (v : V) (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a (a.j v ≫ x) y = a.j v ≫ purePt a x y
  jr : ∀ {X Y : A} (v : V) (x : a.G ⟶ X) (y : a.G ⟶ Y),
    purePt a x (a.j v ≫ y) = a.j v ≫ purePt a x y

private theorem makeAtlas (F : FinitePoints a) (H : Equations a) (S : Separation a)
    (T : TensorPoints a) : Nonempty (Atlas a) := by
  obtain ⟨Z,z,_,ne⟩ := S.witness origin dir4 dir4 rfl rfl
  refine ⟨{
    obj := fun g W b h => Classical.choice (cellsExist F H g W b h)
    unit := T.unit
    prod := T.prod
    left := T.left
    right := T.right
    assoc := T.assoc
    tl := T.tl
    tr := T.tr
    jl := T.jl
    jr := T.jr
    gen := fun e => genOfFinite F e
    soc := fun e d h => socOfPoints F S e d h
    sep := fun e d h k eq => sepOfPoints F S e d h k eq
    nz := fun h => ne (h.eq_of_src _ _) }⟩

set_option maxHeartbeats 5000000 in
private theorem testsOfAtlas (M : Atlas a) : Nonempty (Tests A) := by
  classical
  let k := M.obj origin allV True trivial
  let D (p q : V) := M.obj (delta p q) allV False trivial
  let B (p q : V) := M.obj (delta p q) (edgeW p q) False rfl
  let E (n p q : V) := M.obj (delta p q) (testW n p q) False (fun h => h)
  let P (p q r : V) := M.obj (delta p r) (faceW p q r) False (Or.inr (Or.inr rfl))
  obtain ⟨L⟩ := hasCover a.G
  obtain ⟨uk, huk⟩ := cycDesc M.unit k.c rfl (fun _ _ => trivial) (fun _ => trivial)
  obtain ⟨mk, hmk⟩ := cycProd M k.c k.c k.c rfl (fun _ _ => trivial)
    (fun _ _ => trivial) id id
  let pm (p q r : V) := cycProd M (D p q).c (D q r).c (D p r).c
    (sumEdge p q r) (fun _ _ => trivial) (fun _ _ => trivial) id id
  let pu (p : V) := cycDesc M.unit (D p p).c (sumSelf p).symm (fun _ _ => trivial) id
  let pred' (p q : V) := cycRed (D p q).c k.c
  let pt (p q : V) := cycT (D p q).c
  let pb (p q : V) := cycDesc (B p q).c (D p q).c rfl (fun _ _ => trivial) id
  let pi' (n p q : V) := cycInc (D p q).c (E n p q).c
  let pj (n p q : V) := cycDesc (B p q).c (E n p q).c rfl
    (fun v (h : v = delta p q) => by subst v; exact fun w => w) id
  let pe (n p q r : V) := eExists M (E n p q).c (E n q r).c (E n p r).c
  let pin (p q r : V) := L.desc (fun v => a.j v ≫ (P p q r).x)
  let po (p q r : V) := cycDesc (P p q r).c (D p r).c rfl (fun _ _ => trivial) id
  let pp (p q r : V) := cycProd M (B p q).c (B q r).c (P p q r).c
    (sumEdge p q r) (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h)) id id
  let ps (p q r : V) := cycDesc (B p r).c (P p q r).c rfl
    (fun _ h => Or.inr (Or.inr h)) id
  let pv (n p q r : V) := evalExists (n := n) (P p q r).c (E n p r).c
  let pd (n p q r : V) := L.desc (fun v => selectBit (dotB n v) (D p r).x)
  let m (p q r : V) := Classical.choose (pm p q r)
  have hm (p q r : V) := Classical.choose_spec (pm p q r)
  let u (p : V) := Classical.choose (pu p)
  have hu (p : V) := Classical.choose_spec (pu p)
  let red (p q : V) := Classical.choose (pred' p q)
  have hred (p q : V) := Classical.choose_spec (pred' p q)
  let t (p q : V) := Classical.choose (pt p q)
  have ht (p q : V) := Classical.choose_spec (pt p q)
  let bar (p q : V) := Classical.choose (pb p q)
  have hbar (p q : V) := Classical.choose_spec (pb p q)
  let i (n p q : V) := Classical.choose (pi' n p q)
  have hi (n p q : V) := Classical.choose_spec (pi' n p q)
  let j (n p q : V) := Classical.choose (pj n p q)
  have hj (n p q : V) := Classical.choose_spec (pj n p q)
  let e (n p q r : V) := Classical.choose (pe n p q r)
  have he (n p q r : V) := Classical.choose_spec (pe n p q r)
  let into (p q r : V) := Classical.choose (pin p q r)
  have hinto (p q r : V) := Classical.choose_spec (pin p q r)
  let outD (p q r : V) := Classical.choose (po p q r)
  have houtD (p q r : V) := Classical.choose_spec (po p q r)
  let pair (p q r : V) := Classical.choose (pp p q r)
  have hpair (p q r : V) := Classical.choose_spec (pp p q r)
  let single (p q r : V) := Classical.choose (ps p q r)
  have hsingle (p q r : V) := Classical.choose_spec (ps p q r)
  let ev (n p q r : V) := Classical.choose (pv n p q r)
  have hev (n p q r : V) := Classical.choose_spec (pv n p q r)
  let d (n p q r : V) := Classical.choose (pd n p q r)
  have hd (n p q r : V) := Classical.choose_spec (pd n p q r)
  have oo : Cyclic a origin allV False (D origin origin).x := (D origin origin).c
  obtain ⟨soc, hsoc⟩ := cycSoc oo k.c (ht origin origin)
  refine ⟨{
    two := a.two
    k := k.X
    gen := M.gen k.c
    uk := uk
    mulK := mk
    lk := ?_
    D := fun p q => (D p q).X
    m := m
    unit := u
    lhs := ?_
    rhs := ?_
    assoc := ?_
    red := red
    unitRed := ?_
    mRed := ?_
    t := t
    exactT := fun p q => cycPresent (D p q).c k.c (ht p q) (hred p q)
    tL := ?_
    tR := ?_
    nil := ?_
    soc := soc
    monoSoc := M.soc k.c oo hsoc
    top := ?_
    B := fun p q => (B p q).X
    bar := bar
    epiBar := fun p q => cycEpi (D p q).c (hbar p q)
    E := fun n p q => (E n p q).X
    i := i
    monoI := fun n p q h => incMono M (D p q).c (E n p q).c h (hi n p q)
    j := j
    e := e
    iL := ?_
    iR := ?_
    twist := ?_
    P := fun p q r => (P p q r).X
    K := fun _ _ _ => L.K
    into := into
    outD := outD
    exactP := fun p q r => coverP L (P p q r).c (D p r).c (hinto p q r) (houtD p q r)
    pair := pair
    single := single
    pairRed := ?_
    singleRed := ?_
    eval := ev
    d := d
    evalPair := ?_
    evalSingle := ?_
    evalK := ?_
    linearK := ?_ }⟩
  · apply cycExt (M.prod M.unit k.c)
    rw [← Category.assoc, pureMap, huk, Category.comp_id, hmk, M.left]
  · intro p q
    apply cycExt (M.prod M.unit (D p q).c)
    rw [← Category.assoc, pureMap, hu, Category.comp_id, hm, M.left]
  · intro p q
    apply cycExt (M.prod (D p q).c M.unit)
    rw [← Category.assoc, pureMap, hu, Category.comp_id, hm, M.right]
  · intro p q r s
    apply cycExt (M.prod (M.prod (D p q).c (D q r).c) (D r s).c)
    rw [← Category.assoc, pureMap, hm, Category.comp_id, hm, ← Category.assoc,
      M.assoc (D p q).c.ok.1 (D q r).c.ok.1 (D r s).c.ok.1,
      Preadditive.add_comp, bitPost, markPost, ← Category.assoc, pureMap,
      Category.comp_id, hm, hm, markZero (D p s).c, bitZero, add_zero]
  · intro p
    apply cycExt M.unit
    rw [← Category.assoc, hu, hred, huk]
  · intro p q r
    apply cycExt (M.prod (D p q).c (D q r).c)
    rw [← Category.assoc, hm, hred, ← Category.assoc, pureMap, hred, hred, hmk]
  · intro p q r
    apply cycExt (M.prod (D p q).c (D q r).c)
    rw [← Category.assoc, pureMap, ht, Category.comp_id, M.tl, Category.assoc, hm,
      ← Category.assoc (purePt _ _ _), hm, ht]
  · intro p q r
    apply cycExt (M.prod (D p q).c (D q r).c)
    rw [← Category.assoc, pureMap, ht, Category.comp_id, M.tr, Category.assoc, hm,
      ← Category.assoc (purePt _ _ _), hm, ht]
  · intro p q
    apply cycExt (D p q).c
    rw [powOn _ (ht p q), show powerT a 18 = 0 from a.nil, zero_comp, comp_zero]
  · apply cycExt oo
    rw [powOn _ (ht origin origin), ← Category.assoc, hred, hsoc]
  · intro n p q r h l
    apply cycExt (M.prod (D p q).c (B q r).c)
    rw [← Category.assoc, pureMap, hi, hj, ampLeft M, Category.assoc, he n p q r ⟨h,l⟩,
      ← Category.assoc (purePt _ _ _), pureMap, Category.comp_id, hbar,
      ← Category.assoc (purePt _ _ _), hm, hi]
  · intro n p q r h l
    apply cycExt (M.prod (B p q).c (D q r).c)
    rw [← Category.assoc, pureMap, hi, hj, ampRight M, Category.assoc, he n p q r ⟨h,l⟩,
      ← Category.assoc (purePt _ _ _), pureMap, Category.comp_id, hbar,
      ← Category.assoc (purePt _ _ _), hm, hi]
  · intro n p q r s h l w
    apply cycExt (M.prod (M.prod (B p q).c (B q r).c) (B r s).c)
    have hpr := along h l
    have hqs := along l w
    have hps := along hpr w
    rw [← Category.assoc, pureMap, ← Category.assoc, pureMap, hj, hj, hj,
      he n p q r ⟨h,l⟩, he n p r s ⟨hpr,w⟩, Preadditive.comp_add, ← Category.assoc,
      M.assoc (B p q).c.ok.1 (B q r).c.ok.1 (B r s).c.ok.1,
      Preadditive.add_comp, bitPost, markPost, ← Category.assoc, pureMap, hj,
      ← Category.assoc, pureMap, hj, hj, he n q r s ⟨l,w⟩, he n p q s ⟨h,hqs⟩,
      markEval (E n p s).c hps, bitPre, ← Category.assoc (purePt _ _ _),
      pureMap, ← Category.assoc (purePt a (B p q).x (B q r).x), pureMap, hbar, hbar, hbar, hm,
      ← Category.assoc (purePt _ _ _), hm, ← Category.assoc (D p s).x,
      powOn _ (ht p s), Category.assoc (powerT a 17), hi]
    unfold hit
    rw [add_assoc, twicePt, add_zero]
  · intro p q r
    apply cycExt (M.prod (B p q).c (B q r).c)
    rw [← Category.assoc, hpair, houtD, ← Category.assoc, pureMap, hbar, hbar, hm]
  · intro p q r
    apply cycExt (B p r).c
    rw [← Category.assoc, hsingle, houtD, hbar]
  · intro n p q r h l
    apply cycExt (M.prod (B p q).c (B q r).c)
    rw [← Category.assoc, hpair, hev n p q r ⟨h,l⟩, ← Category.assoc, pureMap, hj, hj,
      he n p q r ⟨h,l⟩]
  · intro n p q r h l
    apply cycExt (B p r).c
    rw [← Category.assoc, hsingle, hev n p q r ⟨h,l⟩, hj]
  · intro n p q r h l
    exact coverEval L (E n p r).c (along h l) (hinto p q r) (hd n p q r)
      (hev n p q r ⟨h,l⟩) (hi n p r)
  · intro n l p q r _ _ _ _
    exact coverLinear L (hd n p q r) (hd l p q r) (hd (delta n l) p q r)

private def Models : Prop :=
  ∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : MonoidalCategory A),
    (∀ X : A, PreservesFiniteColimits ((MonoidalCategory.tensoringLeft A).obj X)) ∧
    (∀ X : A, PreservesFiniteColimits ((MonoidalCategory.tensoringRight A).obj X)) ∧
    ∃ a : Coordinates A, Nonempty (Presentation a) ∧
      Nonempty (TensorPoints a)

private theorem chartsSuffice (h : Models.{u}) :
    ∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : MonoidalCategory A),
      Admissible A ∧ Nonempty (Tests A) := by
  obtain ⟨A, cat, ab, mon, l, r, a, ⟨P⟩, ⟨T⟩⟩ := h
  obtain ⟨M⟩ := makeAtlas (presentedPoints P) (byEquations P) (presentedSep P) T
  exact ⟨A, cat, ab, mon, ⟨⟨a.G, M.nz⟩, l, r⟩, testsOfAtlas M⟩

end Charts

/- Finiteness of a coefficient algebra from the same nilpotent-generator
   condition as in the point presentation. This works even for a subalgebra
   inside a large product ring with no ambient finiteness assumption. -/
section FiniteAlgebra

variable {S : Type u} [Ring S]

private def truncSpan (H : Set S) (g : S) : ℕ → Set S
  | 0 => {0}
  | n+1 => {x | ∃ b ∈ H, ∃ y ∈ truncSpan H g n, x = b + g*y}

private theorem truncFinite {H : Set S} (g : S) (hf : H.Finite) (n : ℕ) :
    (truncSpan H g n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    let : Fintype H := hf.fintype
    let : Fintype (truncSpan H g n) := ih.fintype
    apply (Set.finite_range (fun p : H × truncSpan H g n => p.1.val + g*p.2.val)).subset
    rintro x ⟨b, hb, y, hy, rfl⟩
    exact ⟨(⟨b,hb⟩,⟨y,hy⟩), rfl⟩

private theorem truncZero {H : Set S} (h : 0 ∈ H) (g : S) (n : ℕ) :
    0 ∈ truncSpan H g n := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨0,h,0,ih,by rw [mul_zero, add_zero]⟩

private theorem truncAdd {H : Set S} (h : ∀ x ∈ H, ∀ y ∈ H, x+y ∈ H) (g : S) (n : ℕ) :
    ∀ x ∈ truncSpan H g n, ∀ y ∈ truncSpan H g n, x+y ∈ truncSpan H g n := by
  induction n with
  | zero =>
    intro x hx y hy
    change x = 0 at hx
    change y = 0 at hy
    change x + y = 0
    rw [hx, hy, add_zero]
  | succ n ih =>
    rintro _ ⟨a,ha,b,hb,rfl⟩ _ ⟨c,hc,d,hd,rfl⟩
    refine ⟨a+c,h _ ha _ hc,b+d,ih _ hb _ hd,?_⟩
    rw [mul_add]
    ac_rfl

private theorem truncStable {H : Set S} {f g : S} (h : ∀ x ∈ H, f*x ∈ H)
    (e : f*g = g*f) (n : ℕ) : ∀ x ∈ truncSpan H g n, f*x ∈ truncSpan H g n := by
  induction n with
  | zero =>
    intro x hx
    change x = 0 at hx
    change f*x = 0
    rw [hx, mul_zero]
  | succ n ih =>
    rintro _ ⟨b,hb,y,hy,rfl⟩
    exact ⟨_, h b hb, _, ih y hy, by rw [mul_add, ← mul_assoc, e, mul_assoc]⟩

private theorem truncDrop (H : Set S) (g : S) (n : ℕ) :
    ∀ a : S, a*g^n = 0 → ∀ x ∈ truncSpan H g (n+1),
      ∃ y ∈ truncSpan H g n, a*x = a*y := by
  induction n with
  | zero =>
    intro a ha x _
    rw [pow_zero, mul_one] at ha
    exact ⟨0, rfl, by rw [ha, zero_mul, zero_mul]⟩
  | succ n ih =>
    rintro a ha _ ⟨b,hb,x,hx,rfl⟩
    rw [pow_succ', ← mul_assoc] at ha
    obtain ⟨y,hy,e⟩ := ih (a*g) ha _ hx
    exact ⟨b + g*y, ⟨b,hb,y,hy,rfl⟩, by rw [mul_add, mul_add, ← mul_assoc, e, mul_assoc]⟩

private theorem nilHull (two : ∀ a : S, a+a = 0) (L : List S)
    (hn : ∀ g ∈ L, ∃ n : ℕ, g^n = 0) (hc : ∀ f ∈ L, ∀ g ∈ L, f*g = g*f) :
    ∃ H : Set S, H.Finite ∧ 0 ∈ H ∧ 1 ∈ H ∧ (∀ x ∈ H, ∀ y ∈ H, x+y ∈ H) ∧
      ∀ g ∈ L, ∀ x ∈ H, g*x ∈ H := by
  induction L with
  | nil =>
    refine ⟨{0,1}, by simp, by simp, by simp, ?_, by simp⟩
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [two]
  | cons g L ih =>
    have sub (f) (hf : f ∈ L) : f ∈ g :: L := List.mem_cons_of_mem _ hf
    obtain ⟨H,hf,hz,ho,ha,hm⟩ := ih (fun f h => hn f (sub f h))
      (fun f h k i => hc f (sub f h) k (sub k i))
    obtain ⟨n,hg⟩ := hn _ (List.mem_cons_self ..)
    refine ⟨truncSpan H g (n+1), truncFinite g hf _, truncZero hz g _,
      ⟨1,ho,0,truncZero hz g n,by rw [mul_zero, add_zero]⟩, truncAdd ha g _, ?_⟩
    intro f h
    rcases List.mem_cons.mp h with rfl | h
    · intro x hx
      obtain ⟨y,hy,e⟩ := truncDrop H _ n 1 (by rw [one_mul, hg]) x hx
      rw [one_mul, one_mul] at e
      exact ⟨0,hz,y,hy,by rw [zero_add, e]⟩
    · exact truncStable (hm f h) (hc f (sub f h) _ (List.mem_cons_self ..)) _

private theorem finiteNilRing (two : ∀ a : S, a+a = 0) (L : List S)
    (hn : ∀ g ∈ L, ∃ n : ℕ, g^n = 0) (hc : ∀ f ∈ L, ∀ g ∈ L, f*g = g*f)
    (gen : ∀ Q : S → Prop, Q 1 → (∀ g ∈ L, Q g) → (∀ x y, Q x → Q y → Q (x+y)) →
      (∀ x y, Q x → Q y → Q (x*y)) → ∀ x, Q x) : Finite S := by
  obtain ⟨H,hf,_,ho,ha,hm⟩ := nilHull two L hn hc
  have all : ∀ a : S, ∀ x ∈ H, a*x ∈ H := by
    apply gen (fun a => ∀ x ∈ H, a*x ∈ H)
    · intro x h; rwa [one_mul]
    · exact hm
    · intro a b h k x e
      rw [add_mul]
      exact ha _ (h x e) _ (k x e)
    · intro a b h k x e
      rw [mul_assoc]
      exact h _ (k _ e)
  apply Set.finite_univ_iff.mp
  apply hf.subset
  intro x _
  simpa only [mul_one] using all x 1 ho

end FiniteAlgebra

/- Start with an ordinary monoidal category. The operator rings may depend on
   the chosen object, so they can retain all the operators of its tensor
   factors. Their actions need not be faithful. -/
section Operators

variable {A : Type u} [SmallCategory A] [Abelian A] [MonoidalCategory A]

private def onRow {S T : Type u} (f : S → T) (x : Row S) : Row T :=
  (f x.1, f x.2.1, f x.2.2.1, f x.2.2.2)

private def rowRel {S T : Type u} (P : S → T → Prop) (x : Row S) (y : Row T) :=
  P x.1 y.1 ∧ P x.2.1 y.2.1 ∧ P x.2.2.1 y.2.2.1 ∧ P x.2.2.2 y.2.2.2

private structure Actions (A : Type u) [SmallCategory A] [Abelian A]
    [MonoidalCategory A] where
  R : A → Type u
  [ring : ∀ X, CommRing (R X)]
  two : ∀ {X} (a : R X), a + a = 0
  act : ∀ {X}, R X →+ (X ⟶ X)
  one : ∀ X, act (1 : R X) = 𝟙 X
  mul : ∀ {X} (r s : R X), act (r*s) = act r ≫ act s
  L : ∀ {X} (Y : A), R X →+* R (X ⊗ Y)
  D : ∀ (X : A) {Y}, R Y →+* R (X ⊗ Y)
  actL : ∀ {X} (Y : A) (r : R X), act (L Y r) = (act r ⊗ₘ 𝟙 Y)
  actD : ∀ (X : A) {Y} (r : R Y), act (D X r) = (𝟙 X ⊗ₘ act r)
  t : ∀ X, R X
  j : ∀ X, Row (R X)
  y : ∀ X, Row (R X)
  sq : ∀ X, (j X).2.2.2 * (j X).2.2.2 = 0
  valid : ∀ X, validRow (t X) (j X) (y X)
  lt : ∀ X Y, L Y (t X) = t (X ⊗ Y)
  dt : ∀ X Y, D X (t Y) = t (X ⊗ Y)
  lj : ∀ X Y, onRow (L Y) (j X) = j (X ⊗ Y)
  dj : ∀ X Y, onRow (D X) (j Y) = j (X ⊗ Y)
  primitive : ∀ X Y, y (X ⊗ Y) = onRow (L Y) (y X) + onRow (D X) (y Y)
  counit : y (𝟙_ A) = 0
  nt : ∀ {X Y} (f : X ⟶ Y), act (t X) ≫ f = f ≫ act (t Y)
  nj : ∀ {X Y} (f : X ⟶ Y), act (j X).2.2.2 ≫ f = f ≫ act (j Y).2.2.2
  ny : ∀ {X Y} (f : X ⟶ Y), rowRel (fun r s => act r ≫ f = f ≫ act s) (y X) (y Y)

private local instance operatorRing (a : Actions A) (X : A) : CommRing (a.R X) := a.ring X

namespace Actions

variable (a : Actions A) {W X Y Z W' X' Y' Z' : A}

private def pass (f : X ⟶ Y) (r : a.R X) (s : a.R Y) : Prop :=
  a.act r ≫ f = f ≫ a.act s

private theorem passOne (f : X ⟶ Y) : a.pass f 1 1 := by simp [pass, a.one]

private theorem passAdd {f : X ⟶ Y} {r t : a.R X} {s u : a.R Y}
    (hr : a.pass f r s) (ht : a.pass f t u) : a.pass f (r+t) (s+u) := by
  unfold pass at *
  rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, hr, ht]

private theorem passSub {f : X ⟶ Y} {r t : a.R X} {s u : a.R Y}
    (hr : a.pass f r s) (ht : a.pass f t u) : a.pass f (r-t) (s-u) := by
  rw [← subInTwo a.two, ← subInTwo a.two s]
  exact a.passAdd hr ht

private theorem passMul {f : X ⟶ Y} {r t : a.R X} {s u : a.R Y}
    (hr : a.pass f r s) (ht : a.pass f t u) : a.pass f (r*t) (s*u) := by
  unfold pass at *
  rw [a.mul, a.mul, Category.assoc, ht, ← Category.assoc, hr, Category.assoc]

private theorem passPow {f : X ⟶ Y} {r : a.R X} {s : a.R Y}
    (hr : a.pass f r s) (n : ℕ) : a.pass f (r^n) (s^n) := by
  induction n with
  | zero => simpa only [pow_zero] using a.passOne f
  | succ n ih => rw [pow_succ, pow_succ]; exact a.passMul ih hr

private def through (f : X ⟶ Y) (x : Row (a.R X)) (y : Row (a.R Y)) :=
  rowRel (a.pass f) x y

private theorem throughPlus {f : X ⟶ Y} {x z : Row (a.R X)} {y w : Row (a.R Y)}
    (p : a.through f x y) (q : a.through f z w) : a.through f (x+z) (y+w) :=
  ⟨a.passAdd p.1 q.1, a.passAdd p.2.1 q.2.1, a.passAdd p.2.2.1 q.2.2.1,
    a.passAdd p.2.2.2 q.2.2.2⟩

private theorem throughMap {f : X ⟶ Y} {g : W ⟶ Z}
    (l : a.R X → a.R W) (d : a.R Y → a.R Z)
    (h : ∀ r s, a.pass f r s → a.pass g (l r) (d s))
    {x : Row (a.R X)} {y : Row (a.R Y)} (p : a.through f x y) :
    a.through g (onRow l x) (onRow d y) :=
  ⟨h _ _ p.1, h _ _ p.2.1, h _ _ p.2.2.1, h _ _ p.2.2.2⟩

private theorem throughAll {f : X ⟶ Y} {S : Type u}
    (l : S → a.R X) (d : S → a.R Y) (h : ∀ r, a.pass f (l r) (d r))
    (x : Row S) : a.through f (onRow l x) (onRow d x) :=
  ⟨h _, h _, h _, h _⟩

private def factor (x y z : Row (a.R X)) : a.R X :=
  twistFactor (a.t X) (a.j X) x y z

private theorem move {f : X ⟶ Y} {x y z : Row (a.R X)} {x' y' z' : Row (a.R Y)}
    (hx : a.through f x x') (hy : a.through f y y') (hz : a.through f z z') :
    a.act (a.factor x y z) ≫ f = f ≫ a.act (a.factor x' y' z') := by
  have ht : a.pass f (a.t X) (a.t Y) := a.nt f
  have hj : a.pass f (a.j X).2.2.2 (a.j Y).2.2.2 := a.nj f
  have hd : a.pass f (det3 x y z) (det3 x' y' z') := by
    exact a.passSub (a.passAdd (a.passAdd (a.passSub (a.passSub
      (a.passMul (a.passMul hx.1 hy.2.1) hz.2.2.1)
      (a.passMul (a.passMul hx.1 hy.2.2.1) hz.2.1))
      (a.passMul (a.passMul hx.2.1 hy.1) hz.2.2.1))
      (a.passMul (a.passMul hx.2.1 hy.2.2.1) hz.1))
      (a.passMul (a.passMul hx.2.2.1 hy.1) hz.2.1))
      (a.passMul (a.passMul hx.2.2.1 hy.2.1) hz.1)
  exact a.passAdd (a.passOne f) (a.passMul (a.passMul hj (a.passPow ht 11))
    (a.passMul (a.passMul (a.passMul hd (a.passAdd ht hx.2.2.2))
      (a.passAdd ht hy.2.2.2)) (a.passAdd ht hz.2.2.2)))

private theorem mapFactor (l : a.R X →+* a.R Y)
    (h : l (a.t X) = a.t Y) (k : onRow l (a.j X) = a.j Y)
    (x y z : Row (a.R X)) :
    l (a.factor x y z) = a.factor (onRow l x) (onRow l y) (onRow l z) := by
  unfold factor twistFactor corr det3
  rw [← k, ← h]
  simp only [onRow, map_add, map_one, map_mul, map_sub, map_pow]

private theorem rowAdd (l : a.R X →+* a.R Y) (x y : Row (a.R X)) :
    onRow l (x+y) = onRow l x + onRow l y := by
  simp only [onRow, Prod.fst_add, Prod.snd_add, map_add]; rfl

private theorem throughId (x : Row (a.R X)) : a.through (𝟙 X) x x := by
  have h (r : a.R X) : a.pass (𝟙 X) r r := by simp [pass]
  exact ⟨h _, h _, h _, h _⟩

private theorem throughComp {f : X ⟶ Y} {g : Y ⟶ Z}
    {x : Row (a.R X)} {y : Row (a.R Y)} {z : Row (a.R Z)}
    (p : a.through f x y) (q : a.through g y z) : a.through (f ≫ g) x z := by
  have h {r s t} (e : a.pass f r s) (d : a.pass g s t) : a.pass (f ≫ g) r t := by
    unfold pass at *
    rw [← Category.assoc, e, Category.assoc, d, Category.assoc]
  exact ⟨h p.1 q.1, h p.2.1 q.2.1, h p.2.2.1 q.2.2.1, h p.2.2.2 q.2.2.2⟩

private theorem throughL {f : X ⟶ X'} (g : Y ⟶ Y')
    {x : Row (a.R X)} {x' : Row (a.R X')} (p : a.through f x x') :
    a.through (f ⊗ₘ g) (onRow (a.L Y) x) (onRow (a.L Y') x') := by
  refine a.throughMap _ _ ?_ p
  intro r s h
  unfold pass at *
  rw [a.actL, a.actL]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, h]

private theorem throughD (f : X ⟶ X') {g : Y ⟶ Y'}
    {y : Row (a.R Y)} {y' : Row (a.R Y')} (p : a.through g y y') :
    a.through (f ⊗ₘ g) (onRow (a.D X) y) (onRow (a.D X') y') := by
  refine a.throughMap _ _ ?_ p
  intro r s h
  unfold pass at *
  rw [a.actD, a.actD]
  rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id, h]

private theorem across1 (Y Z : A) (x : Row (a.R X)) :
    a.through (α_ X Y Z).hom (onRow (a.L Z) (onRow (a.L Y) x))
      (onRow (a.L (Y ⊗ Z)) x) := by
  refine a.throughAll (fun r => a.L Z (a.L Y r)) (a.L (Y ⊗ Z)) ?_ x
  intro r
  unfold pass
  rw [a.actL, a.actL, a.actL]
  simp

private theorem across2 (X Z : A) (y : Row (a.R Y)) :
    a.through (α_ X Y Z).hom (onRow (a.L Z) (onRow (a.D X) y))
      (onRow (a.D X) (onRow (a.L Z) y)) := by
  refine a.throughAll (fun r => a.L Z (a.D X r)) (fun r => a.D X (a.L Z r)) ?_ y
  intro r
  unfold pass
  rw [a.actL, a.actD, a.actD, a.actL]
  exact MonoidalCategory.associator_naturality (𝟙 X) (a.act r) (𝟙 Z)

private theorem across3 (X Y : A) (z : Row (a.R Z)) :
    a.through (α_ X Y Z).hom (onRow (a.D (X ⊗ Y)) z)
      (onRow (a.D X) (onRow (a.D Y) z)) := by
  refine a.throughAll (a.D (X ⊗ Y)) (fun r => a.D X (a.D Y r)) ?_ z
  intro r
  unfold pass
  rw [a.actD, a.actD, a.actD]
  simp

private def theta (X Y Z : A) :=
  a.factor (onRow (a.L (Y ⊗ Z)) (a.y X))
    (onRow (a.D X) (onRow (a.L Z) (a.y Y)))
    (onRow (a.D X) (onRow (a.D Y) (a.y Z)))

private def changeIso (X Y Z : A) : X ⊗ (Y ⊗ Z) ≅ X ⊗ (Y ⊗ Z) :=
  let m := a.act (a.theta X Y Z)
  have h : m ≫ m = 𝟙 _ := by
    unfold m
    rw [← a.mul]
    unfold theta factor
    rw [twistInv a.two (a.sq _), a.one]
  ⟨m, m, h, h⟩

private def newIso (X Y Z : A) : (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z) :=
  (α_ X Y Z) ≪≫ a.changeIso X Y Z

private theorem newHom (X Y Z : A) :
    (a.newIso X Y Z).hom = (α_ X Y Z).hom ≫ a.act (a.theta X Y Z) := rfl

private theorem newNat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (a.newIso X' Y' Z').hom =
    (a.newIso X Y Z).hom ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  have p : a.through f (a.y X) (a.y X') := a.ny f
  have q : a.through g (a.y Y) (a.y Y') := a.ny g
  have r : a.through h (a.y Z) (a.y Z') := a.ny h
  rw [a.newHom, a.newHom, ← Category.assoc, MonoidalCategory.associator_naturality,
    Category.assoc, Category.assoc]
  exact congrArg (fun m => (α_ X Y Z).hom ≫ m)
    (a.move (a.throughL (g ⊗ₘ h) p) (a.throughD f (a.throughL h q))
      (a.throughD f (a.throughD g r))).symm

private theorem newUnit (X Z : A) : (a.newIso X (𝟙_ A) Z).hom = (α_ X (𝟙_ A) Z).hom := by
  rw [a.newHom]
  have hz : onRow (a.D X) (onRow (a.L Z) (a.y (𝟙_ A))) = 0 := by
    rw [a.counit]
    simp [onRow]
  unfold theta factor
  rw [hz, scalarTriangle, a.one, Category.comp_id]

private theorem mapValid {S T : Type u} [CommRing S] [CommRing T]
    {t : S} {j x : Row S} (l : S →+* T) (h : validRow t j x) :
    validRow (l t) (onRow l j) (onRow l x) := by
  have p (r : S) (e : r^2 = t*r) : (l r)^2 = l t * l r := by
    rw [← map_pow, ← map_mul, e]
  refine ⟨p _ h.1, p _ h.2.1, p _ h.2.2.1, p _ h.2.2.2.1, ?_⟩
  simpa only [onRow, map_add, map_mul, map_zero] using congrArg l h.2.2.2.2

private theorem liftL (Y : A) {x : Row (a.R X)} (h : validRow (a.t X) (a.j X) x) :
    validRow (a.t (X ⊗ Y)) (a.j (X ⊗ Y)) (onRow (a.L Y) x) := by
  simpa only [a.lt, a.lj] using mapValid (a.L Y) h

private theorem liftD (X : A) {y : Row (a.R Y)} (h : validRow (a.t Y) (a.j Y) y) :
    validRow (a.t (X ⊗ Y)) (a.j (X ⊗ Y)) (onRow (a.D X) y) := by
  simpa only [a.dt, a.dj] using mapValid (a.D X) h

/- In a composite with interleaved corrections, move all corrections to
   the terminal object. Only the original associators now occur up front. -/
private theorem slide2 {B C D : A} (u : B ⟶ C) (v : C ⟶ D)
    (c : a.R C) (d e : a.R D) (h : a.act c ≫ v = v ≫ a.act d) :
    (u ≫ a.act c) ≫ (v ≫ a.act e) = (u ≫ v) ≫ a.act (d*e) := by
  rw [a.mul, Category.assoc, ← Category.assoc (a.act c), h, Category.assoc,
    Category.assoc]

private theorem slide3 {B C D E : A} (u : B ⟶ C) (v : C ⟶ D) (w : D ⟶ E)
    (c : a.R C) (d : a.R D) (e f g : a.R E)
    (h : a.act c ≫ v ≫ w = (v ≫ w) ≫ a.act e) (k : a.act d ≫ w = w ≫ a.act f) :
    (u ≫ a.act c) ≫ (v ≫ a.act d) ≫ (w ≫ a.act g) =
      (u ≫ v ≫ w) ≫ a.act (e*f*g) := by
  rw [a.slide2 v w d f g k, a.slide2 u (v ≫ w) c e (f*g) h, mul_assoc]

private def slot1 (W X Y Z : A) := onRow (a.L (X ⊗ (Y ⊗ Z))) (a.y W)
private def slot2 (W X Y Z : A) := onRow (a.D W) (onRow (a.L (Y ⊗ Z)) (a.y X))
private def slot3 (W X Y Z : A) :=
  onRow (a.D W) (onRow (a.D X) (onRow (a.L Z) (a.y Y)))
private def slot4 (W X Y Z : A) :=
  onRow (a.D W) (onRow (a.D X) (onRow (a.D Y) (a.y Z)))

private theorem firstMove (W X Y Z : A) :
    a.act (a.L Z (a.theta W X Y)) ≫ (α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      ((α_ W (X ⊗ Y) Z).hom ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom)) ≫
        a.act (a.factor (a.slot1 W X Y Z) (a.slot2 W X Y Z) (a.slot3 W X Y Z)) := by
  unfold theta
  rw [a.mapFactor (a.L Z) (a.lt _ _) (a.lj _ _)]
  exact a.move
    (a.throughComp (a.across1 (X ⊗ Y) Z (a.y W))
      (a.throughL (α_ X Y Z).hom (a.throughId (a.y W))))
    (a.throughComp (a.across2 W Z (onRow (a.L Y) (a.y X)))
      (a.throughD (𝟙 W) (a.across1 Y Z (a.y X))))
    (a.throughComp (a.across2 W Z (onRow (a.D X) (a.y Y)))
      (a.throughD (𝟙 W) (a.across2 X Z (a.y Y))))

private theorem secondMove (W X Y Z : A) :
    a.act (a.theta W (X ⊗ Y) Z) ≫ (𝟙 W ⊗ₘ (α_ X Y Z).hom) =
      (𝟙 W ⊗ₘ (α_ X Y Z).hom) ≫
        a.act (a.factor (a.slot1 W X Y Z) (a.slot2 W X Y Z + a.slot3 W X Y Z)
          (a.slot4 W X Y Z)) := by
  unfold theta
  rw [a.primitive X Y, a.rowAdd, a.rowAdd]
  exact a.move (a.throughL (α_ X Y Z).hom (a.throughId (a.y W)))
    (a.throughPlus (a.throughD (𝟙 W) (a.across1 Y Z (a.y X)))
      (a.throughD (𝟙 W) (a.across2 X Z (a.y Y))))
    (a.throughD (𝟙 W) (a.across3 X Y (a.y Z)))

private theorem shortMove (W X Y Z : A) :
    a.act (a.theta (W ⊗ X) Y Z) ≫ (α_ W X (Y ⊗ Z)).hom =
      (α_ W X (Y ⊗ Z)).hom ≫
        a.act (a.factor (a.slot1 W X Y Z + a.slot2 W X Y Z) (a.slot3 W X Y Z)
          (a.slot4 W X Y Z)) := by
  unfold theta
  rw [a.primitive W X, a.rowAdd]
  exact a.move (a.throughPlus (a.across1 X (Y ⊗ Z) (a.y W))
      (a.across2 W (Y ⊗ Z) (a.y X)))
    (a.across3 W X (onRow (a.L Z) (a.y Y)))
    (a.across3 W X (onRow (a.D Y) (a.y Z)))

private theorem endLong (W X Y Z : A) :
    a.D W (a.theta X Y Z) =
      a.factor (a.slot2 W X Y Z) (a.slot3 W X Y Z) (a.slot4 W X Y Z) :=
  a.mapFactor (a.D W) (a.dt _ _) (a.dj _ _) _ _ _

private theorem endShort (W X Y Z : A) :
    a.theta W X (Y ⊗ Z) =
      a.factor (a.slot1 W X Y Z) (a.slot2 W X Y Z) (a.slot3 W X Y Z + a.slot4 W X Y Z) := by
  unfold theta
  rw [a.primitive Y Z, a.rowAdd, a.rowAdd]
  all_goals rfl

private theorem balance (hp : Pentagonal.{u}) (W X Y Z : A) :
    a.factor (a.slot1 W X Y Z) (a.slot2 W X Y Z) (a.slot3 W X Y Z) *
    a.factor (a.slot1 W X Y Z) (a.slot2 W X Y Z + a.slot3 W X Y Z) (a.slot4 W X Y Z) *
    a.D W (a.theta X Y Z) =
    a.factor (a.slot1 W X Y Z + a.slot2 W X Y Z) (a.slot3 W X Y Z) (a.slot4 W X Y Z) *
    a.theta W X (Y ⊗ Z) := by
  rw [a.endLong, a.endShort]
  exact (scalarPentagon hp a.two _ _ _ _ _ _ (a.sq _)
    (a.liftL (X ⊗ (Y ⊗ Z)) (a.valid W))
    (a.liftD W (a.liftL (Y ⊗ Z) (a.valid X)))
    (a.liftD W (a.liftD X (a.liftL Z (a.valid Y))))
    (a.liftD W (a.liftD X (a.liftD Y (a.valid Z))))).symm

private theorem newPent (hp : Pentagonal.{u}) (W X Y Z : A) :
    ((a.newIso W X Y).hom ⊗ₘ 𝟙 Z) ≫ (a.newIso W (X ⊗ Y) Z).hom ≫
      (𝟙 W ⊗ₘ (a.newIso X Y Z).hom) =
      (a.newIso (W ⊗ X) Y Z).hom ≫ (a.newIso W X (Y ⊗ Z)).hom := by
  have hl : ((a.newIso W X Y).hom ⊗ₘ 𝟙 Z) =
      ((α_ W X Y).hom ⊗ₘ 𝟙 Z) ≫ a.act (a.L Z (a.theta W X Y)) := by
    rw [a.newHom, a.actL]
    simp
  have hr : (𝟙 W ⊗ₘ (a.newIso X Y Z).hom) =
      (𝟙 W ⊗ₘ (α_ X Y Z).hom) ≫ a.act (a.D W (a.theta X Y Z)) := by
    rw [a.newHom, a.actD]
    simp
  rw [hl, hr, a.newHom, a.newHom, a.newHom,
    a.slide3 _ _ _ _ _ _ _ _ (a.firstMove W X Y Z) (a.secondMove W X Y Z),
    a.slide2 _ _ _ _ _ (a.shortMove W X Y Z), a.balance hp]
  congr 1
  simp

end Actions
end Operators

/- Construct the finite universal coefficient ring directly from the
   relations. No multivariate polynomial imports or quotient API needed. -/
section Coefficients

universe v

private def dir1 : V := (true, false, false, false)
private def dir2 : V := (false, true, false, false)
private def dir3 : V := (false, false, true, false)

private structure Parameters (S : Type u) where
  t : S
  j : V → S
  y : Row S

private def Parameters.js {S : Type u} (p : Parameters S) :=
  (p.j dir1, p.j dir2, p.j dir3, p.j dir4)

private structure Laws {S : Type u} [CommRing S] (p : Parameters S) : Prop where
  two : ∀ x : S, x + x = 0
  nil : p.t ^ 18 = 0
  add : ∀ v w, p.j (delta v w) = p.j v + p.j w
  sq : ∀ v w, p.j v * p.j w = 0
  row : validRow p.t p.js p.y

private def Realizes {S : Type u} {T : Type v} [CommRing S] [CommRing T]
    (f : S →+* T) (p : Parameters S) (q : Parameters T) : Prop :=
  f p.t = q.t ∧ (∀ v, f (p.j v) = q.j v) ∧ f p.y.1 = q.y.1 ∧ f p.y.2.1 = q.y.2.1 ∧
    f p.y.2.2.1 = q.y.2.2.1 ∧ f p.y.2.2.2 = q.y.2.2.2

private def Letters {S : Type u} (p : Parameters S) : Set S :=
  {r | r = p.t ∨ r = p.y.1 ∨ r = p.y.2.1 ∨ r = p.y.2.2.1 ∨
    r = p.y.2.2.2 ∨ ∃ v, p.j v = r}

private def Spans {S : Type u} [CommRing S] (p : Parameters S) : Prop :=
  ∀ Q : S → Prop, Q 1 → (∀ r ∈ Letters p, Q r) →
    (∀ x y, Q x → Q y → Q (x+y)) → (∀ x y, Q x → Q y → Q (x*y)) → ∀ x, Q x

private theorem paramsFinite {S : Type u} [CommRing S] (p : Parameters S)
    (h : Laws p) (g : Spans p) : Finite S := by
  classical
  let L := p.t :: p.y.1 :: p.y.2.1 :: p.y.2.2.1 :: p.y.2.2.2 :: (Finset.univ.toList.map p.j)
  have hl (x : S) : x ∈ L ↔ x ∈ Letters p := by
    simp only [L, List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and, Letters, Set.mem_ofPred_eq]
  have yy (x : S) (e : x^2 = p.t*x) : ∃ n : ℕ, x^n = 0 := by
    have step (n : ℕ) : x^(n+1) = p.t^n * x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ x, ih, mul_assoc, ← pow_two, e, ← mul_assoc, ← pow_succ]
    exact ⟨19, (step 18).trans (by rw [h.nil, zero_mul])⟩
  refine finiteNilRing h.two L ?_ (fun x _ y _ => mul_comm x y) ?_
  · intro x hx
    rcases (hl _).mp hx with rfl | rfl | rfl | rfl | rfl | ⟨v,rfl⟩
    · exact ⟨18,h.nil⟩
    · exact yy _ h.row.1
    · exact yy _ h.row.2.1
    · exact yy _ h.row.2.2.1
    · exact yy _ h.row.2.2.2.1
    · exact ⟨2, by rw [pow_two, h.sq]⟩
  · intro Q q l
    exact g Q q (fun r e => l r ((hl r).mpr e))

private theorem reflectLaws {S : Type u} {T : Type v} [CommRing S] [CommRing T]
    {p : Parameters S} {q : Parameters T} {f : S →+* T}
    (hf : Function.Injective f) (r : Realizes f p q) (k : Laws q) : Laws p := by
  obtain ⟨ht,hj,ha,hb,hc,hd⟩ := r
  refine ⟨fun x => hf ?_, hf ?_, fun v w => hf ?_, fun v w => hf ?_, ?_⟩
  · rw [map_add, k.two, map_zero]
  · rw [map_pow, ht, k.nil, map_zero]
  · rw [map_add, hj, hj, hj, k.add]
  · rw [map_mul, hj, hj, k.sq, map_zero]
  · refine ⟨hf ?_,hf ?_,hf ?_,hf ?_,hf ?_⟩
    · rw [map_pow, map_mul, ht, ha, k.row.1]
    · rw [map_pow, map_mul, ht, hb, k.row.2.1]
    · rw [map_pow, map_mul, ht, hc, k.row.2.2.1]
    · rw [map_pow, map_mul, ht, hd, k.row.2.2.2.1]
    · simpa only [Parameters.js, map_zero, map_add, map_mul, hj, ha, hb, hc, hd]
        using k.row.2.2.2.2

private structure Sample where
  R : Type u
  [ring : CommRing R]
  p : Parameters R
  laws : Laws p

private local instance coefficientRing (i : Sample.{u}) : CommRing i.R := i.ring

private abbrev Ambient := ∀ i : Sample.{u}, i.R

private def family : Parameters Ambient.{u} where
  t i := i.p.t
  j v i := i.p.j v
  y := (fun i => i.p.y.1, fun i => i.p.y.2.1, fun i => i.p.y.2.2.1, fun i => i.p.y.2.2.2)

private theorem familyLaws : Laws family.{u} := by
  refine ⟨fun x => funext fun i => i.laws.two (x i), ?_, ?_, ?_, ?_⟩
  · funext i
    exact i.laws.nil
  · exact fun v w => funext fun i => i.laws.add v w
  · exact fun v w => funext fun i => i.laws.sq v w
  · exact ⟨funext fun i => i.laws.row.1, funext fun i => i.laws.row.2.1,
      funext fun i => i.laws.row.2.2.1, funext fun i => i.laws.row.2.2.2.1,
      funext fun i => i.laws.row.2.2.2.2⟩

private theorem carryRing {K : Type u} {S : Type v} [CommRing S] (e : K ≃ S) :
    ∃ (_ : CommRing K), Nonempty (K ≃+* S) := by
  let : AddCommGroup K := e.addCommGroup
  let : One K := ⟨e.symm 1⟩
  let : Mul K := ⟨fun x y => e.symm (e x * e y)⟩
  have ho : e 1 = 1 := e.apply_symm_apply _
  have hm (x y : K) : e (x*y) = e x * e y := e.apply_symm_apply _
  have ha (x y : K) : e (x+y) = e x + e y := e.addEquiv.map_add _ _
  have hz : e 0 = 0 := e.addEquiv.map_zero
  let : CommRing K := {
    __ := (inferInstance : AddCommGroup K)
    __ := (inferInstance : One K)
    __ := (inferInstance : Mul K)
    mul_assoc := fun x y z => e.injective (by rw [hm, hm, hm, hm, mul_assoc])
    mul_comm := fun x y => e.injective (by rw [hm, hm, mul_comm])
    one_mul := fun x => e.injective (by rw [hm, ho, one_mul])
    mul_one := fun x => e.injective (by rw [hm, ho, mul_one])
    zero_mul := fun x => e.injective (by rw [hm, hz, zero_mul])
    mul_zero := fun x => e.injective (by rw [hm, hz, mul_zero])
    left_distrib := fun x y z => e.injective (by rw [hm, ha, ha, hm, hm, mul_add])
    right_distrib := fun x y z => e.injective (by rw [hm, ha, ha, hm, hm, add_mul]) }
  exact ⟨inferInstance, ⟨{ toEquiv := e, map_add' := ha, map_mul' := hm }⟩⟩

private theorem smallCoefficients {S : Type v} [CommRing S] (p : Parameters S)
    (h : Laws p) (g : Spans p)
    (eval : ∀ i : Sample.{u}, ∃ f : S →+* i.R, Realizes f p i.p) :
    ∃ (K : Type u) (_ : CommRing K) (q : Parameters K),
      Finite K ∧ Laws q ∧ Spans q ∧ ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f q i.p := by
  classical
  let : Finite S := paramsFinite p h g
  let : Fintype S := Fintype.ofFinite _
  let K := ULift.{u} (Fin (Fintype.card S))
  let e : K ≃ S := Equiv.ulift.trans (Fintype.equivFin S).symm
  suffices aux : ∀ (U : Type u) [CommRing U] (_ : U ≃+* S),
      ∃ (K : Type u) (_ : CommRing K) (q : Parameters K),
        Finite K ∧ Laws q ∧ Spans q ∧ ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f q i.p by
    obtain ⟨inst, ⟨b⟩⟩ := carryRing e
    exact @aux K inst b
  intro U ring a
  let q : Parameters U := ⟨a.symm p.t, fun v => a.symm (p.j v), a.symm p.y.1, a.symm p.y.2.1, a.symm p.y.2.2.1, a.symm p.y.2.2.2⟩
  have r : Realizes a.toRingHom q p := by
    simp [Realizes, q]
  refine ⟨U, inferInstance, q, Finite.of_injective a a.injective,
    reflectLaws (f := a.toRingHom) a.injective r h, ?_, ?_⟩
  · intro Q ho hl ha hm k
    have all : ∀ s : S, Q (a.symm s) := by
      apply g (fun s => Q (a.symm s))
      · rwa [map_one]
      · intro s hs
        apply hl
        rcases hs with rfl | rfl | rfl | rfl | rfl | ⟨v,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v,rfl⟩))))
      · intro x y hx hy; rw [map_add]; exact ha _ _ hx hy
      · intro x y hx hy; rw [map_mul]; exact hm _ _ hx hy
    simpa using all (a k)
  · intro i
    obtain ⟨f,hf⟩ := eval i
    exact ⟨f.comp a.toRingHom, by simpa [Realizes, q] using hf⟩

private theorem coefficients :
    ∃ (K : Type u) (_ : CommRing K) (q : Parameters K),
      Finite K ∧ Laws q ∧ Spans q ∧ ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f q i.p := by
  let S := Subring.closure (Letters family.{u})
  have mem (r : Ambient.{u}) (h : r ∈ Letters family) : r ∈ S := Subring.subset_closure h
  let p : Parameters S :=
    ⟨⟨_,mem _ (Or.inl rfl)⟩, fun v => ⟨_,mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v,rfl⟩)))))⟩,
     ⟨_,mem _ (Or.inr (Or.inl rfl))⟩, ⟨_,mem _ (Or.inr (Or.inr (Or.inl rfl)))⟩,
     ⟨_,mem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩,
     ⟨_,mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩⟩
  have rr : Realizes S.subtype p family := ⟨rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩
  have h := reflectLaws (f := S.subtype) (fun _ _ e => Subtype.ext e) rr familyLaws
  refine smallCoefficients p h ?_ ?_
  · intro Q ho hl ha hm s
    have hz : Q 0 := by simpa only [h.two] using ha _ _ ho ho
    refine Subring.closure_induction (p := fun x hx => Q ⟨x,hx⟩) ?_ hz ho
      (fun x y _ _ => ha _ _) ?_ (fun x y _ _ => hm _ _) s.property
    · intro x hx
      apply hl
      rcases hx with rfl | rfl | rfl | rfl | rfl | ⟨v,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨v,rfl⟩))))
    · intro x hx e
      have eq : -(⟨x,hx⟩ : S) = ⟨x,hx⟩ := by
        exact add_right_cancel ((neg_add_cancel (⟨x,hx⟩ : S)).trans (h.two _).symm)
      change Q (-(⟨x,hx⟩ : S))
      rwa [eq]
  · intro i
    let f : S →+* i.R := {
      toFun := fun x => x.val i
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
    exact ⟨f,rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩

end Coefficients

/- A concrete model detecting the top layer. The 18-step shift and
   the square-zero map between two copies commute. -/
section Detector

private structure Digit where
  bit : Bool

private local instance detectorRing (i : Sample.{u}) : CommRing i.R := i.ring

private instance : Zero Digit := ⟨⟨false⟩⟩
private instance : Add Digit := ⟨fun x y => ⟨x.bit ^^ y.bit⟩⟩
private instance : Neg Digit := ⟨fun x => x⟩

private instance : AddCommGroup Digit where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by rintro ⟨_|_⟩ ⟨_|_⟩ ⟨_|_⟩ <;> rfl
  add_comm := by rintro ⟨_|_⟩ ⟨_|_⟩ <;> rfl
  add_zero := by rintro ⟨_|_⟩ <;> rfl
  zero_add := by rintro ⟨_|_⟩ <;> rfl
  neg_add_cancel := by rintro ⟨_|_⟩ <;> rfl

private abbrev Tape := ℕ → Digit
private abbrev PairTape := Tape × Tape
private abbrev TapeEnd := AddMonoid.End PairTape

private def shift (x : Tape) (i : ℕ) : Digit := if i < 17 then x (i+1) else 0

private theorem shiftAdd (x y : Tape) : shift (x+y) = shift x + shift y := by
  funext i
  simp only [shift, Pi.add_apply]
  split <;> simp

private def stepT : TapeEnd := AddMonoidHom.mk'
  (fun x : PairTape => (shift x.1, shift x.2)) (by
    intro x y
    exact Prod.ext (shiftAdd x.1 y.1) (shiftAdd x.2 y.2))

private def stepE : TapeEnd := AddMonoidHom.mk'
  (fun x : PairTape => ((0 : Tape), x.1)) (by
    intro x y
    exact Prod.ext (zero_add (0 : Tape)).symm rfl)

private theorem stepComm : Commute stepT stepE := by
  show stepT * stepE = stepE * stepT
  apply AddMonoidHom.ext
  intro x
  apply Prod.ext
  · change shift 0 = 0
    funext i
    simp [shift]
  · rfl

private theorem tapeTwo (x : TapeEnd) : x+x = 0 := by
  have h (z : Digit) : z + z = 0 := by rcases z with ⟨_|_⟩ <;> rfl
  apply AddMonoidHom.ext
  intro b
  exact Prod.ext (funext fun i => h ((x b).1 i)) (funext fun i => h ((x b).2 i))

private theorem tapeNil : stepT ^ 18 = 0 := by
  have rule (x : PairTape) (n : ℕ) : ∀ i : ℕ, 17 ≤ i+n →
      ((stepT ^ (n+1)) x).1 i = 0 ∧ ((stepT ^ (n+1)) x).2 i = 0 := by
    induction n with
    | zero =>
      intro i hi
      change shift x.1 i = 0 ∧ shift x.2 i = 0
      simp [shift, show ¬ i < 17 by omega]
    | succ n ih =>
      intro i hi
      rw [pow_succ' stepT (n+1)]
      change shift ((stepT ^ (n+1)) x).1 i = 0 ∧ shift ((stepT ^ (n+1)) x).2 i = 0
      by_cases e : i < 17
      · simp only [shift, if_pos e]
        exact ih (i+1) (by omega)
      · simp [shift, e]
  apply AddMonoidHom.ext
  intro x
  exact Prod.ext (funext fun i => (rule x 17 i (by omega)).1)
    (funext fun i => (rule x 17 i (by omega)).2)

private theorem tapeTop : stepE * stepT ^ 17 ≠ 0 := by
  let b : PairTape := (fun _ => ⟨true⟩, 0)
  intro h
  have e := congrArg (fun r : TapeEnd => ((r b).2 0).bit) h
  change true = false at e
  cases e

private theorem commClosure {R : Type u} [Ring R] {s : Set R} {x : R}
    (p : ∀ y ∈ s, Commute x y) {z : R} (hz : z ∈ Subring.closure s) :
    Commute x z := by
  refine Subring.closure_induction (p := fun y _ => Commute x y) p ?_ ?_
    (fun _ _ _ _ a b => a.add_right b) (fun _ _ a => a.neg_right)
    (fun _ _ _ _ a b => a.mul_right b) hz
  · show x * 0 = 0 * x
    rw [zero_mul, mul_zero]
  · show x * 1 = 1 * x
    rw [one_mul, mul_one]

private theorem tapeRing :
    ∃ (R : Type) (_ : CommRing R) (t e : R), (∀ x : R, x+x = 0) ∧ t^18 = 0 ∧
      e*e = 0 ∧ e*t^17 ≠ 0 := by
  let s : Set TapeEnd := {stepT,stepE}
  let S := Subring.closure s
  have pair : ∀ x ∈ s, ∀ y ∈ s, Commute x y := by
    intro x hx y hy
    simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact stepComm
    · exact stepComm.symm
    · rfl
  have all (x y : S) : x*y = y*x := by
    apply Subtype.ext
    exact (commClosure (s := s) (x := x.val) (fun k hk =>
      (commClosure (pair _ hk) x.property).symm) y.property).eq
  let : CommRing S := { (inferInstance : Ring S) with mul_comm := all }
  let t : S := ⟨stepT,Subring.subset_closure (by simp [s])⟩
  let e : S := ⟨stepE,Subring.subset_closure (by simp [s])⟩
  refine ⟨S, inferInstance, t, e, fun x => Subtype.ext (tapeTwo x.val), ?_, ?_, ?_⟩
  · apply Subtype.ext
    change S.subtype (t^18) = S.subtype 0
    rw [map_pow, map_zero]
    exact tapeNil
  · apply Subtype.ext
    change stepE * stepE = 0
    apply AddMonoidHom.ext
    intro x
    rfl
  · intro h
    have z := congrArg S.subtype h
    rw [map_mul, map_pow, map_zero] at z
    exact tapeTop z

private theorem raisedTape :
    ∃ (R : Type u) (_ : CommRing R) (t e : R), (∀ x : R, x+x = 0) ∧ t^18 = 0 ∧
      e*e = 0 ∧ e*t^17 ≠ 0 := by
  obtain ⟨R,i,t,e,h,k,l,m⟩ := tapeRing
  let q : R →+* ULift.{u} R := {
    toFun := ULift.up
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  refine ⟨ULift.{u} R,inferInstance,q t,q e,?_,?_,?_,?_⟩
  · rintro ⟨x⟩
    change q x + q x = 0
    rw [← map_add, h, map_zero]
  · rw [← map_pow, k, map_zero]
  · rw [← map_mul, l, map_zero]
  · rw [← map_pow, ← map_mul]
    intro h
    exact m (congrArg ULift.down h)

private theorem separatingSample (g n v : V) (hg : dotB n g = false) (hv : dotB n v = true) :
    ∃ i : Sample.{u}, i.p.y = diagRow i.p.t g ∧
      (∀ w, dotB n w = false → i.p.j w = 0) ∧ i.p.j v * i.p.t ^ 17 ≠ 0 := by
  obtain ⟨R,ring,t,e,two,nil,sq,top⟩ := raisedTape.{u}
  let p : Parameters R := ⟨t,fun w => selectBit (dotB n w) e,diagRow t g⟩
  have bit (b : Bool) : selectBit b t ^ 2 = t * selectBit b t := by
    cases b <;> simp [selectBit, pow_two]
  have valid : validRow p.t p.js p.y := by
    refine ⟨bit _,bit _,bit _,bit _,?_⟩
    simp only [p, Parameters.js, diagRow, mulBit, addBit two]
    have c1 : dotB n dir1 = n.1 := by simp [dir1,dotB]
    have c2 : dotB n dir2 = n.2.1 := by simp [dir2,dotB]
    have c3 : dotB n dir3 = n.2.2.1 := by simp [dir3,dotB]
    rw [c1, c2, c3, dotFour]
    change selectBit (dotB n g) (e*t) = 0
    rw [hg]; rfl
  have law : Laws p := by
    refine ⟨two,nil,?_,?_,valid⟩
    · intro w u
      exact (congrArg (fun b => selectBit b e) (dotPlus n w u)).trans (addBit two _ _ _).symm
    · intro w u
      change selectBit (dotB n w) e * selectBit (dotB n u) e = 0
      rw [mulBit, sq]
      cases (dotB n w && dotB n u) <;> rfl
  refine ⟨@Sample.mk R ring p law,rfl,?_,?_⟩
  · intro w hw
    change selectBit (dotB n w) e = 0
    rw [hw]; rfl
  · change selectBit (dotB n v) e * t ^ 17 ≠ 0
    rw [hv]
    exact top

private theorem separates {K : Type u} [CommRing K] (p : Parameters K)
    (h : ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f p i.p)
    (g n v : V) (hg : dotB n g = false) (hv : dotB n v = true) :
    ∃ (R : Type u) (_ : CommRing R) (f : K →+* R),
      onRow f p.y = diagRow (f p.t) g ∧ (∀ w, dotB n w = false → f (p.j w) = 0) ∧
      f (p.j v * p.t ^ 17) ≠ 0 := by
  obtain ⟨i,hy,hj,ne⟩ := separatingSample.{u} g n v hg hv
  obtain ⟨f,ht,hf,a,b,c,d⟩ := h i
  refine ⟨i.R,inferInstance,f,?_,fun w hw => (hf w).trans (hj w hw),?_⟩
  · unfold onRow
    rw [a,b,c,d,ht,← hy]
  · rw [map_mul, map_pow, ht, hf]
    exact ne

private def Visible {K : Type u} [CommRing K] (p : Parameters K) : Prop :=
  ∀ g n v, dotB n g = false → dotB n v = true →
    ∃ (R : Type u) (_ : CommRing R) (f : K →+* R),
      Finite R ∧ onRow f p.y = diagRow (f p.t) g ∧
      (∀ w, dotB n w = false → f (p.j w) = 0) ∧ f (p.j v * p.t ^ 17) ≠ 0

private theorem finiteWitness {K : Type u} [CommRing K] [Finite K] (p : Parameters K)
    (h : ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f p i.p) : Visible p := by
  intro g n v hg hv
  obtain ⟨R,i,f,hy,hj,ne⟩ := separates p h g n v hg hv
  let S : Subring R := f.range
  let r : K →+* S := {
    toFun := fun x => ⟨f x, x, rfl⟩
    map_one' := Subtype.ext (map_one f)
    map_zero' := Subtype.ext (map_zero f)
    map_mul' := fun x y => Subtype.ext (map_mul f x y)
    map_add' := fun x y => Subtype.ext (map_add f x y) }
  have sur : Function.Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,Subtype.ext hx⟩
  refine ⟨S,inferInstance,r,Finite.of_surjective r sur,?_,fun w hw => Subtype.ext (hj w hw),?_⟩
  · have bit (b : Bool) : S.subtype (selectBit b (r p.t)) = selectBit b (f p.t) := by
      cases b
      · exact map_zero _
      · rfl
    have eq : onRow S.subtype (onRow r p.y) = onRow S.subtype (diagRow (r p.t) g) := by
      change onRow f p.y = _
      rw [hy]
      simp only [onRow, diagRow, bit]
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq))
      (Prod.ext (Subtype.ext (congrArg (fun z => z.2.1) eq))
        (Prod.ext (Subtype.ext (congrArg (fun z => z.2.2.1) eq))
          (Subtype.ext (congrArg (fun z => z.2.2.2) eq))))
  · intro e
    exact ne (congrArg S.subtype e)

private theorem visibleCoefficients :
    ∃ (K : Type u) (_ : CommRing K) (p : Parameters K),
      Finite K ∧ Laws p ∧ Spans p ∧ Visible p ∧
      ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f p i.p := by
  obtain ⟨K,r,p,fin,k,g,h⟩ := coefficients.{u}
  exact ⟨K,r,p,fin,k,g,finiteWitness p h,h⟩

end Detector

/- The scalar subring is a retract. Addition of the rows in the
   receiving commutative ring also yields another sample. -/
section ScalarBase

private local instance scalarBaseRing (i : Sample.{u}) : CommRing i.R := i.ring

variable {K : Type u} [CommRing K] {p : Parameters K}

private theorem onlyRealization (s : Spans p) {R : Type u} [CommRing R] {q : Parameters R}
    {f g : K →+* R} (hf : Realizes f p q) (hg : Realizes g p q) : f = g := by
  apply RingHom.ext
  apply s (fun x => f x = g x)
  · rw [map_one, map_one]
  · intro r hr
    obtain ⟨t,j,a,b,c,d⟩ := hf
    obtain ⟨t',j',a',b',c',d'⟩ := hg
    rcases hr with rfl | rfl | rfl | rfl | rfl | ⟨v,rfl⟩
    · exact t.trans t'.symm
    · exact a.trans a'.symm
    · exact b.trans b'.symm
    · exact c.trans c'.symm
    · exact d.trans d'.symm
    · exact (j v).trans (j' v).symm
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro x y hx hy
    rw [map_mul, map_mul, hx, hy]

private def Scalars (p : Parameters K) : Subring K :=
  Subring.closure {r | r = p.t ∨ ∃ v, p.j v = r}

private theorem augmentation (hp : Laws p)
    (h : ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f p i.p) :
    ∃ f : K →+* Scalars p, onRow f p.y = 0 ∧ ∀ x : Scalars p, f x.val = x := by
  let t : Scalars p := ⟨p.t,Subring.subset_closure (Or.inl rfl)⟩
  let j (v) : Scalars p := ⟨p.j v,Subring.subset_closure (Or.inr ⟨v,rfl⟩)⟩
  let z : Parameters K := ⟨p.t,p.j,0⟩
  let q : Parameters (Scalars p) := ⟨t,j,0⟩
  have k : Laws z := ⟨hp.two,hp.nil,hp.add,hp.sq,by simp [validRow,z]⟩
  have r : Realizes (Scalars p).subtype q z := ⟨rfl,fun _ => rfl,rfl,rfl,rfl,rfl⟩
  have eq := reflectLaws (f := (Scalars p).subtype) (fun _ _ e => Subtype.ext e) r k
  obtain ⟨f,ht,hj,a,b,c,d⟩ := h (@Sample.mk (Scalars p) _ q eq)
  change f p.t = t at ht
  change ∀ v, f (p.j v) = j v at hj
  refine ⟨f,?_,?_⟩
  · unfold onRow
    rw [a,b,c,d]
  · intro x
    refine Subring.closure_induction
      (p := fun y hy => f y = (⟨y,hy⟩ : Scalars p)) ?_ (map_zero f) (map_one f) ?_ ?_ ?_ x.property
    · rintro y (rfl | ⟨v,rfl⟩)
      · exact ht
      · exact hj _
    · intro y w hy hw e d'
      rw [map_add, e, d']
      all_goals rfl
    · intro y hy e
      rw [map_neg, e]
      all_goals rfl
    · intro y w hy hw e d'
      rw [map_mul, e, d']
      all_goals rfl

private theorem sumSample (hp : Laws p) {w : Row K} (hw : validRow p.t p.js w) :
    Laws (⟨p.t,p.j,p.y+w⟩ : Parameters K) := by
  have quad (a b : K) (e : a^2 = p.t*a) (d : b^2 = p.t*b) :
      (a+b)^2 = p.t*(a+b) := by
    calc
      _ = a^2 + b^2 + (a*b+a*b) := by ring
      _ = _ := by rw [hp.two, add_zero, d, e, mul_add]
  have summ (j x y : Row K) : lin j (x+y) = lin j x + lin j y := by
    simp only [lin, Prod.fst_add, Prod.snd_add, mul_add]
    ac_rfl
  have hx : lin p.js p.y = 0 := hp.row.2.2.2.2
  have hy : lin p.js w = 0 := hw.2.2.2.2
  exact ⟨hp.two,hp.nil,hp.add,hp.sq,quad _ _ hp.row.1 hw.1,
    quad _ _ hp.row.2.1 hw.2.1, quad _ _ hp.row.2.2.1 hw.2.2.1,
    quad _ _ hp.row.2.2.2.1 hw.2.2.2.1,
    (summ p.js p.y w).trans (by rw [hx, hy, zero_add])⟩

end ScalarBase

section SlotActions

private local instance slotRing (i : Sample.{u}) : CommRing i.R := i.ring

variable {K R : Type u} [CommRing K] [CommRing R] {p : Parameters K}

private theorem realizeSum (hp : Laws p) (sp : Spans p)
    (h : ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f p i.p)
    (f g : K →+* R) (ht : g p.t = f p.t) (hj : ∀ v, g (p.j v) = f (p.j v)) :
    ∃! d : K →+* R, d p.t = f p.t ∧ (∀ v, d (p.j v) = f (p.j v)) ∧
      onRow d p.y = onRow f p.y + onRow g p.y := by
  let q : Parameters R := ⟨f p.t,fun v => f (p.j v),onRow f p.y⟩
  have two (r : R) : r+r = 0 := by
    have e : (1 : R) + 1 = 0 := by rw [← map_one f, ← map_add, hp.two, map_zero]
    simpa only [add_mul, one_mul, zero_mul] using congrArg (fun b => b*r) e
  have k : Laws q := by
    refine ⟨two,?_,?_,?_,Actions.mapValid f hp.row⟩
    · change f p.t ^ 18 = 0
      rw [← map_pow, hp.nil, map_zero]
    · intro v w
      exact (congrArg f (hp.add v w)).trans (map_add _ _ _)
    · intro v w
      exact (map_mul f _ _).symm.trans ((congrArg f (hp.sq v w)).trans (map_zero f))
  have e : onRow g p.js = q.js := by
    simp only [Parameters.js, onRow, q, hj]
  have l : validRow q.t q.js (onRow g p.y) := by
    have m := Actions.mapValid g hp.row
    rw [ht, e] at m
    exact m
  let z : Parameters R := ⟨q.t,q.j,q.y + onRow g p.y⟩
  have a : Laws z := sumSample k l
  obtain ⟨d,r⟩ := h (@Sample.mk R _ z a)
  change Realizes d p z at r
  refine ⟨d,⟨r.1,r.2.1,?_⟩,?_⟩
  · unfold onRow
    rw [r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2]
    all_goals rfl
  · rintro b ⟨t,j,y⟩
    apply onlyRealization sp _ r
    exact ⟨t,j,congrArg Prod.fst y,congrArg (fun w => w.2.1) y,
      congrArg (fun w => w.2.2.1) y,congrArg (fun w => w.2.2.2) y⟩

private theorem scalarOnPoint (sp : Spans p) {X : Type u} [AddCommGroup X] [Module K X]
    (x : X) (g : V)
    (h : onRow (fun a : K => a • x) p.y =
      onRow (fun a : K => a • x) (diagRow p.t g)) :
    ∀ a : K, ∃ r : Scalars p, a • x = r.val • x := by
  have t : p.t ∈ Scalars p := Subring.subset_closure (Or.inl rfl)
  have bit (c : Bool) : selectBit c p.t ∈ Scalars p := by
    cases c
    · exact (Scalars p).zero_mem
    · exact t
  apply sp (fun a => ∃ r : Scalars p, a • x = r.val • x)
  · exact ⟨1,rfl⟩
  · intro a ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | ⟨v,rfl⟩
    · exact ⟨⟨_,t⟩,rfl⟩
    · exact ⟨⟨_,bit g.1⟩,congrArg Prod.fst h⟩
    · exact ⟨⟨_,bit g.2.1⟩,congrArg (fun z => z.2.1) h⟩
    · exact ⟨⟨_,bit g.2.2.1⟩,congrArg (fun z => z.2.2.1) h⟩
    · exact ⟨⟨_,bit g.2.2.2⟩,congrArg (fun z => z.2.2.2) h⟩
    · exact ⟨⟨_,Subring.subset_closure (Or.inr ⟨v,rfl⟩)⟩,rfl⟩
  · rintro a b ⟨r,e⟩ ⟨s,d⟩
    refine ⟨r+s,?_⟩
    change (a+b) • x = (r.val+s.val) • x
    rw [add_smul, add_smul, e, d]
  · rintro a b ⟨r,e⟩ ⟨s,d⟩
    refine ⟨r*s,?_⟩
    change (a*b) • x = (r.val*s.val) • x
    rw [mul_smul, d, ← mul_smul, mul_comm a, mul_smul, e, ← mul_smul, mul_comm s.val]

private theorem linearFromLetters (sp : Spans p) {X Y : Type u}
    [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (f : X →+ Y) (h : ∀ r ∈ Letters p, ∀ x : X, f (r • x) = r • f x) :
    ∀ r : K, ∀ x : X, f (r • x) = r • f x := by
  refine sp (fun r => ∀ x : X, f (r • x) = r • f x) ?_ h ?_ ?_
  · intro x
    rw [one_smul, one_smul]
  · intro r s hr hs x
    rw [add_smul, map_add, hr, hs, add_smul]
  · intro r s hr hs x
    rw [mul_smul, hr, hs, mul_smul]

end SlotActions

section Specialize

variable {A : Type u} [SmallCategory A] [Abelian A] [MonoidalCategory A]

private local instance specializeRing (a : Actions A) (X : A) : CommRing (a.R X) := a.ring X

namespace Actions

variable (a : Actions A) {X Y Z : A}

private theorem passDiag (f : X ⟶ Y) (g : V) :
    a.through f (diagRow (a.t X) g) (diagRow (a.t Y) g) := by
  have h (b : Bool) : a.pass f (selectBit b (a.t X)) (selectBit b (a.t Y)) := by
    cases b
    · simp [pass, selectBit]
    · exact a.nt f
  exact ⟨h _, h _, h _, h _⟩

private theorem mapDiag (l : a.R X →+* a.R Y) (ht : l (a.t X) = a.t Y) (g : V) :
    onRow l (diagRow (a.t X) g) = diagRow (a.t Y) g := by
  have h (b : Bool) : l (selectBit b (a.t X)) = selectBit b (a.t Y) := by
    cases b
    · exact map_zero _
    · exact ht
  simp only [onRow, diagRow, h]

private theorem throughPtL (b : Coordinates A) {g : V} {x : b.G ⟶ X}
    {r : Row (a.R X)} (p : a.through x (diagRow (a.t b.G) g) r) (y : b.G ⟶ Y) :
    a.through (purePt b x y) (diagRow (a.t b.G) g) (onRow (a.L Y) r) := by
  have e := a.throughL y p
  rw [a.mapDiag _ (a.lt _ _)] at e
  exact a.throughComp (a.passDiag b.split g) e

private theorem throughPtD (b : Coordinates A) (x : b.G ⟶ X) {g : V} {y : b.G ⟶ Y}
    {r : Row (a.R Y)} (p : a.through y (diagRow (a.t b.G) g) r) :
    a.through (purePt b x y) (diagRow (a.t b.G) g) (onRow (a.D X) r) := by
  have e := a.throughD x p
  rw [a.mapDiag _ (a.dt _ _)] at e
  exact a.throughComp (a.passDiag b.split g) e

private theorem actPow (b : Coordinates A) (ht : a.act (a.t b.G) = b.t) (n : ℕ) :
    a.act (a.t b.G ^ n) = powerT b n := by
  induction n with
  | zero => rw [pow_zero, a.one]; rfl
  | succ n ih => rw [pow_succ, a.mul, ih, ht]; rfl

private theorem actBit {X : A} (c : Bool) (s : a.R X) :
    a.act (selectBit c s) = selectBit c (a.act s) := by
  cases c
  · exact map_zero _
  · rfl

private theorem onPoints (b : Coordinates A) (ht : a.act (a.t b.G) = b.t)
    (hj : a.act (a.j b.G).2.2.2 = b.j dir4)
    {g h l : V} {x : b.G ⟶ X} {y : b.G ⟶ Y} {z : b.G ⟶ Z}
    (hx : a.through x (diagRow (a.t b.G) g) (a.y X))
    (hy : a.through y (diagRow (a.t b.G) h) (a.y Y))
    (hz : a.through z (diagRow (a.t b.G) l) (a.y Z))
    (he : purePt b (purePt b x y) z ≫ (α_ X Y Z).hom = purePt b x (purePt b y z)) :
    purePt b (purePt b x y) z ≫ (a.newIso X Y Z).hom =
      purePt b x (purePt b y z) +
      selectBit (basisH g h l) (mark b (purePt b x (purePt b y z)) dir4) := by
  have m := a.move (a.throughPtL b hx (purePt b y z))
    (a.throughPtD b x (a.throughPtL b hy z)) (a.throughPtD b x (a.throughPtD b y hz))
  rw [a.newHom, ← Category.assoc, he]
  unfold theta
  rw [← m]
  unfold factor twistFactor
  rw [diagCorrection a.two, map_add, a.one, a.actBit, a.mul, hj, a.actPow b ht,
    Preadditive.add_comp, Category.id_comp, bitPost, Category.assoc]
  all_goals rfl

end Actions
end Specialize

section Untwisted

variable {A : Type u} [SmallCategory A] [Abelian A] [m : MonoidalCategory A]

private local instance untwistedRing (a : Actions A) (X : A) : CommRing (a.R X) := a.ring X

private abbrev Actions.twisted (a : Actions A) (hp : Pentagonal.{u}) : MonoidalCategory A where
  __ := m
  associator := a.newIso
  associator_naturality := by
    intros
    apply a.newNat
  pentagon := by
    intro W X Y Z
    simpa using a.newPent hp W X Y Z
  triangle := by
    intro X Y
    rw [a.newUnit]
    exact MonoidalCategory.triangle X Y

/- The remaining data refer only to the ordinary tensor. -/
private structure Plain (a : Actions A) (b : Coordinates A) where
  scalarT : a.act (a.t b.G) = b.t
  scalarJ : a.act (a.j b.G).2.2.2 = b.j dir4
  eigen : ∀ {X : A} {g : V} {x : b.G ⟶ X}, b.eig g x →
    a.through x (diagRow (a.t b.G) g) (a.y X)
  assoc : ∀ {X Y Z : A} (x : b.G ⟶ X) (y : b.G ⟶ Y) (z : b.G ⟶ Z),
    purePt b (purePt b x y) z ≫ (α_ X Y Z).hom = purePt b x (purePt b y z)
  unit : Cyclic b origin (fun v => v = origin) False b.point
  prod : ∀ {g h W U d c} {X Y : A} {x : b.G ⟶ X} {y : b.G ⟶ Y},
    Cyclic b g W d x → Cyclic b h U c y →
    Cyclic b (delta g h) (fun v => W v ∨ U v ∨ v = delta g h) (d ∨ c) (purePt b x y)
  left : ∀ {X : A} (x : b.G ⟶ X), purePt b b.point x ≫ (λ_ X).hom = x
  right : ∀ {X : A} (x : b.G ⟶ X), purePt b x b.point ≫ (ρ_ X).hom = x
  tl : ∀ {X Y : A} (x : b.G ⟶ X) (y : b.G ⟶ Y),
    purePt b (b.t ≫ x) y = b.t ≫ purePt b x y
  tr : ∀ {X Y : A} (x : b.G ⟶ X) (y : b.G ⟶ Y),
    purePt b x (b.t ≫ y) = b.t ≫ purePt b x y
  jl : ∀ {X Y : A} (v : V) (x : b.G ⟶ X) (y : b.G ⟶ Y),
    purePt b (b.j v ≫ x) y = b.j v ≫ purePt b x y
  jr : ∀ {X Y : A} (v : V) (x : b.G ⟶ X) (y : b.G ⟶ Y),
    purePt b x (b.j v ≫ y) = b.j v ≫ purePt b x y

private def Ordinary : Prop :=
  ∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : MonoidalCategory A),
    (∀ X : A, PreservesFiniteColimits ((MonoidalCategory.tensoringLeft A).obj X)) ∧
    (∀ X : A, PreservesFiniteColimits ((MonoidalCategory.tensoringRight A).obj X)) ∧
    ∃ (a : Actions A) (b : Coordinates A), Nonempty (Presentation b) ∧ Nonempty (Plain a b)

private theorem ordinaryGivesModels (hp : Pentagonal.{u}) (h : Ordinary.{u}) : Models.{u} := by
  obtain ⟨B, s, ab, mon, L, R, a, b, ⟨P⟩, ⟨T⟩⟩ := h
  let c : @Coordinates B s ab (a.twisted hp) :=
    @Coordinates.mk B s ab (a.twisted hp) b.G b.t b.j b.split b.point
      (@Coordinates.eig B s ab mon b) (@Coordinates.eigMap B s ab mon b)
      (@Coordinates.eigT B s ab mon b) (@Coordinates.eigJ B s ab mon b)
      (@Coordinates.eigZero B s ab mon b) b.two b.tj b.jj b.jadd b.nil
  have back {g : V} {W : V → Prop} {d : Prop} {X : B} {x : b.G ⟶ X}
      (k : @Cyclic B s ab (a.twisted hp) c g W d X x) : @Cyclic B s ab mon b g W d X x :=
    by
      obtain ⟨e,h,i,j⟩ := k
      exact ⟨e,h,i,j⟩
  have forth {g : V} {W : V → Prop} {d : Prop} {X : B} {x : b.G ⟶ X}
      (k : @Cyclic B s ab mon b g W d X x) : @Cyclic B s ab (a.twisted hp) c g W d X x :=
    by
      obtain ⟨e,h,i,j⟩ := k
      exact @Cyclic.mk B s ab (a.twisted hp) c g W d X x e h i j
  refine ⟨B, s, ab, a.twisted hp, L, R, c, ⟨?_⟩, ⟨?_⟩⟩
  · exact @Presentation.mk B s ab (a.twisted hp) c P.finite P.detects
      (@Presentation.lifts B s ab mon b P) P.ys P.comm P.square (@Presentation.eig B s ab mon b P)
      P.span P.witness
  · refine @TensorPoints.mk B s ab (a.twisted hp) c (forth T.unit)
      (fun e d => forth (T.prod (back e) (back d))) (@Plain.left B s ab mon a b T)
      (@Plain.right B s ab mon a b T) ?_ (@Plain.tl B s ab mon a b T)
      (@Plain.tr B s ab mon a b T) (@Plain.jl B s ab mon a b T) (@Plain.jr B s ab mon a b T)
    intro X Y Z g i l x y z hx hy hz
    exact a.onPoints b T.scalarT T.scalarJ (T.eigen hx) (T.eigen hy) (T.eigen hz)
      (T.assoc x y z)

end Untwisted

private theorem ordinarySuffices (hp : Pentagonal.{u}) (h : Ordinary.{u}) :
    ∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : MonoidalCategory A),
      Admissible A ∧ Nonempty (Tests A) :=
  chartsSuffice (ordinaryGivesModels hp h)

/- Concrete ordinary model. K is the coefficient ring and S d is its scalar
   subring. The tensor is balanced over S d. Its K-action and the slot
   operations used in the twist will be constructed together. -/
namespace RealModel
open scoped TensorProduct
private local instance sampleRing (i : Sample.{u}) : CommRing i.R := i.ring

variable {K : Type u} [CommRing K]

private structure Base (K : Type u) [CommRing K] where
  p : Parameters K
  fin : Finite K
  law : Laws p
  span : Spans p
  vis : Visible p
  univ : ∀ i : Sample.{u}, ∃ f : K →+* i.R, Realizes f p i.p
  aug : K →+* Scalars p
  counit : onRow aug p.y = 0
  retract : ∀ x : Scalars p, aug x.val = x

private abbrev S (d : Base K) := ↥(Scalars d.p)

private def st (d : Base K) : S d := ⟨d.p.t, Subring.subset_closure (Or.inl rfl)⟩
private def sj (d : Base K) (v : V) : S d :=
  ⟨d.p.j v, Subring.subset_closure (Or.inr ⟨v,rfl⟩)⟩

private theorem fprod (X Y : Type u) [Finite X] [Finite Y] : Finite (X × Y) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  infer_instance

private theorem fmaps (X Y : Type u) [Finite X] [Finite Y] : Finite (X → Y) := by
  classical
  let := Fintype.ofFinite X
  have aux (L : List X) : ∃ (T : Type u) (_ : Finite T) (e : (X → Y) → T),
      ∀ f g, e f = e g → ∀ x ∈ L, f x = g x := by
    induction L with
    | nil => exact ⟨ULift.{u} Unit, inferInstance, fun _ => ⟨()⟩, by simp⟩
    | cons x xs ih =>
      obtain ⟨T,t,e,h⟩ := ih
      refine ⟨Y × T, fprod _ _, fun f => (f x,e f), ?_⟩
      intro f g a z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact congrArg Prod.fst a
      · exact h _ _ (congrArg Prod.snd a) _ hz
  obtain ⟨T,t,e,h⟩ := aux Finset.univ.toList
  exact Finite.of_injective e (fun f g a => funext fun x => h f g a x (by simp))

/- Finite tensors. For each list of first factors it suffices to allow
   one arbitrary second factor for every entry in the list. -/
private theorem ftensor {R X Y : Type u} [CommRing R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] [Finite X] [Finite Y] : Finite (X ⊗[R] Y) := by
  classical
  let := Fintype.ofFinite X
  have aux (L : List X) : ∃ H : Set (X ⊗[R] Y), H.Finite ∧ 0 ∈ H ∧
      (∀ x ∈ L, ∀ y : Y, x ⊗ₜ[R] y ∈ H) ∧ (∀ a ∈ H, ∀ b ∈ H, a+b ∈ H) := by
    induction L with
    | nil =>
      refine ⟨{0}, by simp, rfl, by simp, ?_⟩
      rintro a (rfl : a = 0) b (rfl : b = 0)
      simp
    | cons x xs ih =>
      obtain ⟨H,h,z,m,a⟩ := ih
      let := h.fintype
      let := Fintype.ofFinite Y
      let e (p : Y × H) := x ⊗ₜ[R] p.1 + p.2.val
      refine ⟨Set.range e, Set.finite_range e, ⟨(0,⟨0,z⟩), by simp [e]⟩, ?_, ?_⟩
      · intro t ht y
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨(y,⟨0,z⟩),by simp [e]⟩
        · exact ⟨(0,⟨_,m _ ht y⟩),by simp [e]⟩
      · rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
        refine ⟨(p.1+q.1,⟨_,a _ p.2.property _ q.2.property⟩),?_⟩
        simp only [e,TensorProduct.tmul_add]
        ac_rfl
  obtain ⟨H,h,z,m,a⟩ := aux Finset.univ.toList
  apply Set.finite_univ_iff.mp
  apply h.subset
  intro t _
  exact TensorProduct.induction_on t z (fun x y => m x (by simp) y) (fun x y hx hy => a x hx y hy)

/- A representation stores a commuting algebra of slot operations. Arrows
   need only preserve the action of K. -/
private structure Rep (d : Base K) where
  M : Type u
  [add : AddCommGroup M]
  [mod : Module (S d) M]
  [fin : Finite M]
  B : Type u
  [ring : CommRing B]
  act : B →+* Module.End (S d) M
  i : K →+* B
  base : ∀ (r : S d) (x : M), act (i r.val) x = r • x

private local instance repAdd {d : Base K} (X : Rep d) : AddCommGroup X.M := X.add
private local instance repMod {d : Base K} (X : Rep d) : Module (S d) X.M := X.mod
private local instance repFin {d : Base K} (X : Rep d) : Finite X.M := X.fin
private local instance repRing {d : Base K} (X : Rep d) : CommRing X.B := X.ring

variable {d : Base K}

private noncomputable local instance kmod (X : Rep d) : Module K X.M :=
  Module.compHom X.M (X.act.comp X.i)

private theorem baseAct (X : Rep d) (r : S d) (x : X.M) :
    r.val • x = r • x := X.base r x

private noncomputable def plainRep (d : Base K) (M : Type u)
    [AddCommGroup M] [Module K M] [Finite M] : Rep d := by
  letI : Module (S d) M := Module.compHom M (Scalars d.p).subtype
  let a (k : K) : Module.End (S d) M := {
    toFun := fun x => k • x
    map_add' := smul_add k
    map_smul' := fun r x => show k • r.val • x = r.val • k • x from smul_comm _ _ _ }
  exact {
    M := M
    B := K
    act := {
      toFun := a
      map_one' := LinearMap.ext fun x => one_smul K x
      map_zero' := LinearMap.ext fun x => zero_smul K x
      map_mul' := fun r s => LinearMap.ext fun x => mul_smul r s x
      map_add' := fun r s => LinearMap.ext fun x => add_smul r s x }
    i := RingHom.id K
    base := fun _ _ => rfl }

private noncomputable def unitRep (d : Base K) : Rep d := by
  letI : Finite K := d.fin
  letI : Finite (S d) := Finite.of_injective (Scalars d.p).subtype (fun _ _ => Subtype.ext)
  exact {
    M := S d
    B := S d
    act := Module.toModuleEnd (S d) (S d)
    i := d.aug
    base := fun r x => by
      change d.aug r.val * x = r * x
      rw [d.retract] }

/- Simultaneously combine two actions, for use on both the tensor and
   the internal Hom. -/
private structure Joint (X Y : Rep d) (M : Type u) [AddCommGroup M] [Module (S d) M]
    (f : X.B →+* Module.End (S d) M) (g : Y.B →+* Module.End (S d) M) where
  B : Type u
  [ring : CommRing B]
  a : B →+* Module.End (S d) M
  l : X.B →+* B
  r : Y.B →+* B
  al : ∀ b, a (l b) = f b
  ar : ∀ b, a (r b) = g b
  i : K →+* B
  il : ∀ s : S d, i s.val = l (X.i s.val)
  ir : ∀ s : S d, i s.val = r (Y.i s.val)
  iy : onRow i d.p.y = onRow (l.comp X.i) d.p.y + onRow (r.comp Y.i) d.p.y

private local instance jointRing {X Y : Rep d} {M : Type u} [AddCommGroup M] [Module (S d) M]
    {f : X.B →+* Module.End (S d) M} {g : Y.B →+* Module.End (S d) M}
    (J : Joint X Y M f g) : CommRing J.B := J.ring

private theorem makeJoint (X Y : Rep d) {M : Type u} [AddCommGroup M] [Module (S d) M]
    (f : X.B →+* Module.End (S d) M) (g : Y.B →+* Module.End (S d) M)
    (comm : ∀ x y, f x * g y = g y * f x)
    (same : ∀ s : S d, f (X.i s.val) = g (Y.i s.val)) :
    Nonempty (Joint X Y M f g) := by
  let T := Set.range f ∪ Set.range g
  let B := Subring.closure T
  have c : ∀ x ∈ T, ∀ y ∈ T, x*y = y*x := by
    rintro x (⟨a,rfl⟩ | ⟨a,rfl⟩) y (⟨b,rfl⟩ | ⟨b,rfl⟩)
    · rw [← map_mul, mul_comm, map_mul]
    · exact comm _ _
    · exact (comm _ _).symm
    · rw [← map_mul, mul_comm, map_mul]
  have all (x y : B) : x*y = y*x := by
    apply Subtype.ext
    exact (commClosure (s := T) (x := x.val) (fun k hk =>
      (commClosure (s := T) (x := k) (fun l hl => c k hk l hl) x.property).symm) y.property).eq
  let : CommRing B := { (inferInstance : Ring B) with mul_comm := all }
  let l := f.codRestrict B (fun b => Subring.subset_closure (Or.inl ⟨b,rfl⟩))
  let r := g.codRestrict B (fun b => Subring.subset_closure (Or.inr ⟨b,rfl⟩))
  have eq (s : S d) : r (Y.i s.val) = l (X.i s.val) := Subtype.ext (same s).symm
  obtain ⟨i,⟨ht,hj,hy⟩,_⟩ := realizeSum d.law d.span d.univ (l.comp X.i) (r.comp Y.i)
    (eq (st d)) (fun v => eq (sj d v))
  have il (s : S d) : i s.val = l (X.i s.val) := by
    change i s.val = (l.comp X.i) s.val
    refine Subring.closure_induction (p := fun a _ => i a = (l.comp X.i) a)
      ?_ (by simp) (by simp) ?_ ?_ ?_ s.property
    · rintro a (rfl | ⟨v,rfl⟩)
      · exact ht
      · exact hj v
    · intro a b _ _ ha hb; rw [map_add, ha, hb, map_add]
    · intro a _ ha; rw [map_neg, ha, map_neg]
    · intro a b _ _ ha hb; rw [map_mul, ha, hb, map_mul]
  exact ⟨{ B := B, a := B.subtype, l := l, r := r, al := fun _ => rfl, ar := fun _ => rfl,
           i := i, il := il, ir := fun s => (il s).trans (eq s).symm, iy := hy }⟩

private noncomputable def leftOp (X Y : Rep d) :
    X.B →+* Module.End (S d) (X.M ⊗[S d] Y.M) where
  toFun b := TensorProduct.map (X.act b) LinearMap.id
  map_one' := by
    apply TensorProduct.ext'
    intro x y
    simp
  map_zero' := by
    apply TensorProduct.ext'
    intro x y
    simp
  map_mul' b c := by
    apply TensorProduct.ext'
    intro x y
    simp [Module.End.mul_apply]
  map_add' b c := by
    apply TensorProduct.ext'
    intro x y
    simp [TensorProduct.add_tmul]

private noncomputable def rightOp (X Y : Rep d) :
    Y.B →+* Module.End (S d) (X.M ⊗[S d] Y.M) where
  toFun b := TensorProduct.map LinearMap.id (Y.act b)
  map_one' := by
    apply TensorProduct.ext'
    intro x y
    simp
  map_zero' := by
    apply TensorProduct.ext'
    intro x y
    simp
  map_mul' b c := by
    apply TensorProduct.ext'
    intro x y
    simp [Module.End.mul_apply]
  map_add' b c := by
    apply TensorProduct.ext'
    intro x y
    simp [TensorProduct.tmul_add]

private noncomputable def joined (X Y : Rep d) :
    Joint X Y (X.M ⊗[S d] Y.M) (leftOp X Y) (rightOp X Y) := by
  apply Classical.choice
  apply makeJoint
  · intro b c
    apply TensorProduct.ext'
    intro x y
    simp [Module.End.mul_apply,leftOp,rightOp]
  · intro r
    apply TensorProduct.ext'
    intro x y
    simp only [leftOp,rightOp,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
      TensorProduct.map_tmul,LinearMap.id_apply,Rep.base]
    exact TensorProduct.smul_tmul _ _ _

private noncomputable def tensorRep (X Y : Rep d) : Rep d where
  M := X.M ⊗[S d] Y.M
  fin := ftensor
  B := (joined X Y).B
  act := (joined X Y).a
  i := (joined X Y).i
  base := by
    intro s z
    rw [(joined X Y).il, (joined X Y).al]
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | tmul x y =>
      change TensorProduct.map (X.act (X.i s.val)) LinearMap.id (x ⊗ₜ[S d] y) = _
      rw [TensorProduct.map_tmul, X.base, LinearMap.id_apply, TensorProduct.smul_tmul']

/- Objects are small expressions. The interpretation of a tensor is
   definitionally the balanced tensor, with no change of carrier. -/
private inductive Obj (d : Base K) : Type u where
  | reg
  | unit
  | leaf (n : ℕ) (a : AddCommGroup (ULift.{u} (Fin n)))
      (m : @Module K (ULift.{u} (Fin n)) _ a.toAddCommMonoid)
  | ten (X Y : Obj d)

private noncomputable def rep : Obj d → Rep d
  | .reg => letI := d.fin; plainRep d K
  | .unit => unitRep d
  | .leaf n a m => @plainRep _ _ d (ULift.{u} (Fin n)) a m inferInstance
  | .ten X Y => tensorRep (rep X) (rep Y)

private abbrev El (X : Obj d) := (rep X).M

private noncomputable instance small : SmallCategory (Obj d) where
  Hom X Y := El X →ₗ[K] El Y
  id _ := LinearMap.id
  comp f g := LinearMap.comp g f
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

variable {W X Y Z : Obj d}

private abbrev run (f : X ⟶ Y) : El X →ₗ[K] El Y := f
private abbrev hom (f : El X →ₗ[K] El Y) : X ⟶ Y := f
private theorem ext {f g : X ⟶ Y} (h : ∀ x, run f x = run g x) : f = g :=
  LinearMap.ext h
private theorem atEq {f g : X ⟶ Y} (h : f = g) (x : El X) : run f x = run g x :=
  congrArg (fun u => run u x) h

private noncomputable instance pre : Preadditive (Obj d) where
  homGroup X Y := inferInstanceAs (AddCommGroup (El X →ₗ[K] El Y))
  add_comp := by
    intro X Y Z f g h
    apply ext
    intro x
    exact map_add (run h) (run f x) (run g x)
  comp_add := by intros; rfl

/- Each finite module has a representative among the leaves. The extra
   constructors let us keep the regular module, the unit and the tensor
   carriers without repeatedly transporting their elements. -/
private theorem repExists (d : Base K) (M : Type u) [AddCommGroup M] [Module K M] [Finite M] :
    ∃ X : Obj d, Nonempty (El X ≃ₗ[K] M) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin M
  let a : ULift.{u} (Fin n) ≃ M := Equiv.ulift.trans e.symm
  exact ⟨.leaf n a.addCommGroup (a.module K), ⟨a.linearEquiv K⟩⟩

private abbrev G (d : Base K) : Obj d := .reg

private noncomputable def pt (x : El X) : G d ⟶ X :=
  hom (X := G d) { toFun := fun a : K => a • x
                   map_add' := fun (a b : K) => add_smul a b x
                   map_smul' := fun (a b : K) => mul_smul a b x }

private noncomputable def val (f : G d ⟶ X) : El X := run f (1 : K)

private theorem valPt (x : El X) : val (pt x) = x := one_smul K x
private theorem ptVal (f : G d ⟶ X) : pt (val f) = f := by
  apply ext
  intro k
  change K at k
  change (k : K) • run f (1 : K) = run f k
  exact (map_smul (run f) k (show El (G d) from (1 : K))).symm.trans
    (congrArg (fun a : K => run f a) (mul_one k))

private theorem vext {f g : G d ⟶ X} (h : val f = val g) : f = g :=
  (ptVal f).symm.trans ((congrArg pt h).trans (ptVal g))

section Linear

variable {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module K A] [Module K B] [Module K C]

private theorem pull (f : A →ₗ[K] B) (hf : Function.Injective f) (g : C →ₗ[K] B)
    (h : ∀ c, ∃ a, f a = g c) : ∃ l : C →ₗ[K] A, ∀ c, f (l c) = g c := by
  let l := fun c => (h c).choose
  have e (c) : f (l c) = g c := (h c).choose_spec
  exact ⟨{ toFun := l
           map_add' := fun x y => hf (by rw [map_add, e, e, e, map_add])
           map_smul' := fun a x => hf (by simp only [RingHom.id_apply, map_smul, e]) }, e⟩

private theorem push (f : A →ₗ[K] B) (hf : Function.Surjective f) (g : A →ₗ[K] C)
    (h : ∀ a, f a = 0 → g a = 0) : ∃ l : B →ₗ[K] C, ∀ a, l (f a) = g a := by
  let l := fun b => g (hf b).choose
  have e (a) : l (f a) = g a := by
    apply sub_eq_zero.mp
    unfold l
    rw [← map_sub]
    apply h
    rw [map_sub, (hf _).choose_spec, sub_self]
  refine ⟨{ toFun := l, map_add' := ?_, map_smul' := ?_ },e⟩
  · intro b c
    obtain ⟨x,rfl⟩ := hf b
    obtain ⟨y,rfl⟩ := hf c
    rw [← map_add, e, e, e, map_add]
  · intro a b
    obtain ⟨x,rfl⟩ := hf b
    rw [RingHom.id_apply, ← map_smul, e, e, map_smul]

/- Use the additive congruence of the submodule, then descend the action.
   Only surjectivity and the description of the zero class are needed. -/
private theorem quotientOf (P : Submodule K A) [Finite A] :
    ∃ (B : Type u) (_ : AddCommGroup B) (_ : Module K B) (_ : Finite B)
      (q : A →ₗ[K] B), Function.Surjective q ∧ ∀ a, q a = 0 ↔ a ∈ P := by
  let c : AddCon A := {
    r := fun x y => x-y ∈ P
    iseqv := {
      refl := fun x => by simp
      symm := fun {x y} h => by simpa only [neg_sub] using P.neg_mem h
      trans := fun {x y z} h k => by simpa only [sub_add_sub_cancel] using P.add_mem h k }
    add' := fun {a b x y} h k => by
      rw [add_sub_add_comm]
      exact P.add_mem h k }
  let : SMul K c.Quotient := ⟨fun k => Quotient.lift (s := c.toSetoid)
    (fun a => c.mk' (k • a)) (fun x y h => c.eq.mpr (by
      change k • x - k • y ∈ P
      rw [← smul_sub]
      exact P.smul_mem k h))⟩
  have sur : Function.Surjective c.mk' := AddCon.mk'_surjective
  let : Module K c.Quotient := Function.Surjective.module K c.mk' sur (fun _ _ => rfl)
  let q : A →ₗ[K] c.Quotient := { c.mk' with map_smul' := fun _ _ => rfl }
  refine ⟨c.Quotient, inferInstance, inferInstance, Finite.of_surjective _ sur, q, sur, ?_⟩
  intro a
  change c.mk' a = 0 ↔ _
  rw [← map_zero c.mk']
  exact c.eq.trans (by change a - 0 ∈ P ↔ _; rw [sub_zero])

end Linear

private theorem monoInj (f : X ⟶ Y) [Mono f] : Function.Injective (run f) := by
  intro x y e
  have h : pt x ≫ f = pt y ≫ f := by
    apply vext
    change run f (val (pt x)) = run f (val (pt y))
    rw [valPt, valPt, e]
  have a := congrArg val ((cancel_mono f).mp h)
  rwa [valPt, valPt] at a

private theorem injMono (f : X ⟶ Y) (h : Function.Injective (run f)) : Mono f :=
  ⟨fun {_} _ _ e => ext fun x => h (atEq e x)⟩

private theorem surEpi (f : X ⟶ Y) (h : Function.Surjective (run f)) : Epi f := by
  constructor
  intro Z g k e
  apply ext
  intro y
  obtain ⟨x,rfl⟩ := h y
  exact atEq e x

private theorem imageQuot (f : X ⟶ Y) :
    ∃ (Z : Obj d) (g : Y ⟶ Z), Function.Surjective (run g) ∧
      ∀ y, run g y = 0 ↔ ∃ x, run f x = y := by
  obtain ⟨A,a,m,t,q,h,e⟩ := quotientOf (run f).range
  obtain ⟨Z,⟨i⟩⟩ := repExists d A
  refine ⟨Z,hom (i.symm.toLinearMap.comp q),i.symm.surjective.comp h,?_⟩
  intro y
  change i.symm (q y) = 0 ↔ _
  rw [← map_zero i.symm, i.symm.injective.eq_iff, e]
  exact LinearMap.mem_range

private theorem epiSur (f : X ⟶ Y) [Epi f] : Function.Surjective (run f) := by
  obtain ⟨Z,g,_,e⟩ := imageQuot f
  have z : f ≫ g = f ≫ (0 : Y ⟶ Z) := ext fun x => (e _).mpr ⟨x,rfl⟩
  intro y
  apply (e y).mp
  rw [(cancel_epi f).mp z]
  rfl

private theorem kernelObj (f : X ⟶ Y) :
    ∃ (Z : Obj d) (i : Z ⟶ X), Function.Injective (run i) ∧
      ∀ x, run f x = 0 ↔ ∃ z, run i z = x := by
  let P := (run f).ker
  let : Finite P := Finite.of_injective (fun x : P => x.val) Subtype.val_injective
  obtain ⟨Z,⟨e⟩⟩ := repExists d P
  refine ⟨Z,hom (P.subtype.comp e.toLinearMap),
    fun a b h => e.injective (Subtype.ext h),?_⟩
  intro x
  constructor
  · intro h
    obtain ⟨a,k⟩ := e.surjective ⟨x,h⟩
    exact ⟨a,congrArg Subtype.val k⟩
  · rintro ⟨z,rfl⟩
    exact (e z).property

private theorem kerProof (i : X ⟶ Y) (f : Y ⟶ Z) (a : Function.Injective (run i))
    (b : ∀ y, run f y = 0 ↔ ∃ x, run i x = y) :
    ∃ w : i ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι i w)) := by
  let := injMono i a
  have w : i ≫ f = 0 := ext fun x => (b _).mpr ⟨x,rfl⟩
  refine ⟨w,⟨KernelFork.IsLimit.ofι' i w ?_⟩⟩
  intro T k h
  apply Classical.choice
  obtain ⟨l,e⟩ := pull (run i) a (run k) (fun c => (b _).mp (atEq h c))
  exact ⟨⟨hom l, ext e⟩⟩

private theorem cokerProof (i : X ⟶ Y) (f : Y ⟶ Z) (a : Function.Surjective (run f))
    (b : ∀ y, run f y = 0 ↔ ∃ x, run i x = y) :
    ∃ w : i ≫ f = 0, Nonempty (IsColimit (CokernelCofork.ofπ f w)) := by
  let := surEpi f a
  have w : i ≫ f = 0 := ext fun x => (b _).mpr ⟨x,rfl⟩
  refine ⟨w,⟨CokernelCofork.IsColimit.ofπ' f w ?_⟩⟩
  intro T k h
  apply Classical.choice
  obtain ⟨l,e⟩ := push (run f) a (run k) (by
    intro y hy
    obtain ⟨x,rfl⟩ := (b y).mp hy
    exact atEq h x)
  exact ⟨⟨hom l, ext e⟩⟩

private theorem products (d : Base K) : HasFiniteProducts (Obj d) := by
  let := d.fin
  have zero : HasZeroObject (Obj d) := by
    let : Finite (↥(⊥ : Submodule K K)) := Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨Z,⟨e⟩⟩ := repExists d (↥(⊥ : Submodule K K))
    refine ⟨⟨Z,(IsZero.iff_id_eq_zero _).mpr ?_⟩⟩
    exact ext fun x => e.injective (Subsingleton.elim _ _)
  have bins : HasBinaryProducts (Obj d) := by
    refine @hasBinaryProducts_of_hasLimit_pair (Obj d) _ ?_
    intro X Y
    let := fprod (El X) (El Y)
    obtain ⟨Z,⟨e⟩⟩ := repExists d (El X × El Y)
    let p : Z ⟶ X := hom { toFun := fun z => (e z).1
                           map_add' := fun x y => by rw [map_add]; rfl
                           map_smul' := fun k x => by rw [map_smul]; rfl }
    let q : Z ⟶ Y := hom { toFun := fun z => (e z).2
                           map_add' := fun x y => by rw [map_add]; rfl
                           map_smul' := fun k x => by rw [map_smul]; rfl }
    let l (s : BinaryFan X Y) : s.pt ⟶ Z := hom (e.symm.toLinearMap.comp
      ({toFun := fun x => (run s.fst x, run s.snd x)
        map_add' := fun x y => by rw [map_add,map_add]; rfl
        map_smul' := fun k x => by rw [map_smul,map_smul]; rfl } : El s.pt →ₗ[K] El X × El Y))
    have eq (s : BinaryFan X Y) (x : El s.pt) :
        e (run (l s) x) = (run s.fst x,run s.snd x) := e.apply_symm_apply _
    refine ⟨⟨⟨BinaryFan.mk p q, BinaryFan.isLimitMk l ?_ ?_ ?_⟩⟩⟩
    · exact fun s => ext fun x => congrArg Prod.fst (eq s x)
    · exact fun s => ext fun x => congrArg Prod.snd (eq s x)
    · intro s m a b
      apply ext
      intro x
      apply e.injective
      rw [eq]
      exact Prod.ext (atEq a x) (atEq b x)
  exact hasFiniteProducts_of_has_binary_and_terminal

private noncomputable instance ab : Abelian (Obj d) where
  has_finite_products := products d
  normalMonoOfMono := by
    intro X Y f h
    obtain ⟨Z,g,_,b⟩ := imageQuot f
    obtain ⟨w,⟨l⟩⟩ := kerProof f g (monoInj f) b
    exact ⟨⟨Z,g,w,l⟩⟩
  normalEpiOfEpi := by
    intro X Y f h
    obtain ⟨Z,i,_,b⟩ := kernelObj f
    obtain ⟨w,⟨l⟩⟩ := cokerProof i f (epiSur f) b
    exact ⟨⟨Z,i,w,l⟩⟩
  has_kernels := by
    constructor
    intro X Y f
    obtain ⟨Z,i,a,b⟩ := kernelObj f
    obtain ⟨w,⟨l⟩⟩ := kerProof i f a b
    exact ⟨⟨⟨_,l⟩⟩⟩
  has_cokernels := by
    constructor
    intro X Y f
    obtain ⟨Z,g,a,b⟩ := imageQuot f
    obtain ⟨w,⟨l⟩⟩ := cokerProof f g a b
    exact ⟨⟨⟨_,l⟩⟩⟩

private def IsY (d : Base K) (k : K) : Prop :=
  k = d.p.y.1 ∨ k = d.p.y.2.1 ∨ k = d.p.y.2.2.1 ∨ k = d.p.y.2.2.2

private theorem onY {T : Type u} [Add T] {f g h : K → T}
    (e : onRow f d.p.y = onRow g d.p.y + onRow h d.p.y)
    {k : K} (a : IsY d k) : f k = g k + h k := by
  rcases a with rfl | rfl | rfl | rfl
  · exact congrArg Prod.fst e
  · exact congrArg (fun r => r.2.1) e
  · exact congrArg (fun r => r.2.2.1) e
  · exact congrArg (fun r => r.2.2.2) e

private theorem yZero {k : K} (a : IsY d k) : d.aug k = 0 := by
  rcases a with rfl | rfl | rfl | rfl
  · exact congrArg Prod.fst d.counit
  · exact congrArg (fun r => r.2.1) d.counit
  · exact congrArg (fun r => r.2.2.1) d.counit
  · exact congrArg (fun r => r.2.2.2) d.counit

private theorem ract (r : S d) (x : El X) : r.val • x = r • x :=
  baseAct (rep X) r x

private noncomputable def res (f : X ⟶ Y) : El X →ₗ[S d] El Y where
  toFun := run f
  map_add' := map_add (run f)
  map_smul' := by
    intro r x
    rw [RingHom.id_apply, ← ract, ← ract, map_smul]

private theorem overK (f : El X →ₗ[S d] El Y)
    (h : ∀ k, IsY d k → ∀ x, f (k • x) = k • f x) :
    ∀ k : K, ∀ x, f (k • x) = k • f x := by
  apply linearFromLetters d.span f.toAddMonoidHom
  have b (r : S d) (x : El X) : f (r.val • x) = r.val • f x := by
    rw [ract, ract, map_smul]
  intro k a
  rcases a with rfl | rfl | rfl | rfl | rfl | ⟨v,rfl⟩
  · exact b (st d)
  · exact h _ (.inl rfl)
  · exact h _ (.inr (.inl rfl))
  · exact h _ (.inr (.inr (.inl rfl)))
  · exact h _ (.inr (.inr (.inr rfl)))
  · exact b (sj d v)

private noncomputable def liftMap (f : El X →ₗ[S d] El Y)
    (h : ∀ k, IsY d k → ∀ x, f (k • x) = k • f x) : X ⟶ Y :=
  hom { toFun := f, map_add' := map_add f, map_smul' := overK f h }

private noncomputable def liftIso (e : El X ≃ₗ[S d] El Y)
    (h : ∀ k, IsY d k → ∀ x, e (k • x) = k • e x) : X ≅ Y where
  hom := liftMap e.toLinearMap h
  inv := liftMap e.symm.toLinearMap (by
    intro k hk y
    apply e.injective
    change e (e.symm _) = e (k • e.symm y)
    rw [e.apply_symm_apply, h _ hk, e.apply_symm_apply])
  hom_inv_id := ext fun x => e.symm_apply_apply x
  inv_hom_id := ext fun y => e.apply_symm_apply y

private noncomputable def pair (x : El X) (y : El Y) : El (.ten X Y) :=
  x ⊗ₜ[S d] y

private theorem pairAdd (x x' : El X) (y : El Y) :
    pair (x+x') y = pair x y + pair x' y := TensorProduct.add_tmul _ _ _
private theorem addPair (x : El X) (y y' : El Y) :
    pair x (y+y') = pair x y + pair x y' := TensorProduct.tmul_add _ _ _
private theorem pairZero (y : El Y) :
    pair (0 : El X) y = 0 := TensorProduct.zero_tmul _ _
private theorem zeroPair (x : El X) :
    pair x (0 : El Y) = 0 := TensorProduct.tmul_zero _ _
private theorem pairL (s : S d) (x : El X) (y : El Y) :
    pair (s • x) y = s • pair x y := (TensorProduct.smul_tmul' s x y).symm
private theorem pairR (s : S d) (x : El X) (y : El Y) :
    pair x (s • y) = s • pair x y := TensorProduct.tmul_smul s x y

private theorem pairInd {P : El (.ten X Y) → Prop} (z : El (.ten X Y)) (zero : P 0)
    (pure : ∀ x y, P (pair x y)) (add : ∀ x y, P x → P y → P (x+y)) : P z :=
  TensorProduct.induction_on (R := S d) (M := El X) (N := El Y) (motive := P) z zero pure add

private theorem tenExt {f g : Obj.ten X Y ⟶ Z}
    (h : ∀ x y, run f (pair x y) = run g (pair x y)) : f = g := by
  apply ext
  intro z
  induction z using pairInd with
  | zero => rw [map_zero, map_zero]
  | pure x y => exact h x y
  | add u v hu hv => rw [map_add, map_add, hu, hv]

private theorem primitive {k : K} (hk : IsY d k) (x : El X) (y : El Y) :
    k • pair x y = pair (k • x) y + pair x (k • y) := by
  let j := joined (rep X) (rep Y)
  change j.a (j.i k) (x ⊗ₜ[S d] y) = _
  rw [onY j.iy hk, map_add, LinearMap.add_apply, RingHom.comp_apply,
    RingHom.comp_apply, j.al, j.ar]
  change TensorProduct.map ((rep X).act ((rep X).i k)) LinearMap.id (x ⊗ₜ[S d] y) +
    TensorProduct.map LinearMap.id ((rep Y).act ((rep Y).i k)) (x ⊗ₜ[S d] y) = _
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

private abbrev I (d : Base K) : Obj d := .unit
private def unS (s : El (I d)) : S d := s

private noncomputable def tmRaw (f : X ⟶ Y) (g : W ⟶ Z) :
    El (.ten X W) →ₗ[S d] El (.ten Y Z) := TensorProduct.map (res f) (res g)

private noncomputable def luRaw (X : Obj d) :
    El (.ten (I d) X) ≃ₗ[S d] El X := TensorProduct.lid (S d) (El X)

private noncomputable def ruRaw (X : Obj d) :
    El (.ten X (I d)) ≃ₗ[S d] El X := TensorProduct.rid (S d) (El X)

private noncomputable def asRaw (X Y Z : Obj d) :
    El (.ten (.ten X Y) Z) ≃ₗ[S d] El (.ten X (.ten Y Z)) := TensorProduct.assoc (S d) (El X) (El Y) (El Z)

private noncomputable def swRaw (X Y : Obj d) :
    El (.ten X Y) ≃ₗ[S d] El (.ten Y X) := TensorProduct.comm (S d) (El X) (El Y)

private noncomputable def tensorMap (f : X ⟶ Y) (g : W ⟶ Z) :
    Obj.ten X W ⟶ Obj.ten Y Z :=
  liftMap (tmRaw f g) (by
    intro k hk u
    induction u using pairInd with
    | zero => simp
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | pure x y =>
      have h (a : El X) (b : El W) :
          tmRaw f g (pair a b) = pair (run f a) (run g b) :=
        TensorProduct.map_tmul _ _ _ _
      rw [primitive hk, map_add, h, h, h, map_smul, map_smul, primitive hk])

private theorem tmapPair (f : X ⟶ Y) (g : W ⟶ Z) (x : El X) (w : El W) :
    run (tensorMap f g) (pair x w) = pair (run f x) (run g w) :=
  TensorProduct.map_tmul (res f) (res g) _ _

private theorem unitY {k : K} (hk : IsY d k) (s : El (I d)) : k • s = 0 := by
  change d.aug k * (unS s) = 0
  rw [yZero hk, zero_mul]

private theorem scalarComm (k : K) (r : S d) (x : El X) :
    r • k • x = k • r • x := by rw [← ract, ← ract, smul_comm]

private noncomputable def unL (X : Obj d) : Obj.ten (I d) X ≅ X :=
  liftIso (luRaw X) (by
    intro k hk u
    induction u using pairInd with
    | zero => simp
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | pure s x =>
      have h (a : El (I d)) (b : El X) :
          luRaw X (pair a b) = (unS a) • b :=
        TensorProduct.lid_tmul b (unS a)
      rw [primitive hk, unitY hk, pairZero, zero_add, h, h, scalarComm])

private noncomputable def unR (X : Obj d) : Obj.ten X (I d) ≅ X :=
  liftIso (ruRaw X) (by
    intro k hk u
    induction u using pairInd with
    | zero => simp
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | pure x s =>
      have h (b : El X) (a : El (I d)) :
          ruRaw X (pair b a) = (unS a) • b :=
        TensorProduct.rid_tmul b (unS a)
      rw [primitive hk, unitY hk, zeroPair, add_zero, h, h, scalarComm])

private noncomputable def reassoc (X Y Z : Obj d) :
    Obj.ten (.ten X Y) Z ≅ Obj.ten X (.ten Y Z) :=
  liftIso (asRaw X Y Z) (by
    intro k hk u
    induction u using pairInd with
    | zero => simp
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | pure t z =>
      induction t using pairInd with
      | zero => rw [pairZero, smul_zero, map_zero, smul_zero]
      | add u v hu hv => rw [pairAdd, smul_add, map_add, hu, hv, map_add, smul_add]
      | pure x y =>
        have h (a : El X) (b : El Y) (c : El Z) :
            asRaw X Y Z (pair (pair a b) c) =
              pair a (pair b c) := TensorProduct.assoc_tmul _ _ _
        rw [primitive hk, primitive hk x y, pairAdd, map_add, map_add,
          h,h,h,h,primitive hk,primitive hk y z,addPair,add_assoc])

private noncomputable def swap (X Y : Obj d) : Obj.ten X Y ≅ Obj.ten Y X :=
  liftIso (swRaw X Y) (by
    intro k hk u
    induction u using pairInd with
    | zero => simp
    | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
    | pure x y =>
      have h (a : El X) (b : El Y) :
          swRaw X Y (pair a b) = pair b a :=
        TensorProduct.comm_tmul (S d) (El X) (El Y) _ _
      rw [primitive hk, map_add, h,h,h,primitive hk,add_comm])

private theorem compApp (f : X ⟶ Y) (g : Y ⟶ Z) (x : El X) :
    run (f ≫ g) x = run g (run f x) := rfl
private theorem idApp (x : El X) : run (𝟙 X) x = x := rfl

private theorem unLpair (s : El (I d)) (x : El X) :
    run (unL X).hom (pair s x) = (unS s) • x :=
  TensorProduct.lid_tmul x (unS s)
private theorem unRpair (x : El X) (s : El (I d)) :
    run (unR X).hom (pair x s) = (unS s) • x :=
  TensorProduct.rid_tmul x (unS s)
private theorem assocPair (x : El X) (y : El Y) (z : El Z) :
    run (reassoc X Y Z).hom (pair (pair x y) z) = pair x (pair y z) :=
  TensorProduct.assoc_tmul _ _ _
private theorem swapPair (x : El X) (y : El Y) :
    run (swap X Y).hom (pair x y) = pair y x := TensorProduct.comm_tmul (S d) (El X) (El Y) _ _

private theorem assocNat {X' Y' Z' : Obj d} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorMap (tensorMap f g) h ≫ (reassoc X' Y' Z').hom =
      (reassoc X Y Z).hom ≫ tensorMap f (tensorMap g h) := by
  apply tenExt
  intro t z
  induction t using pairInd with
  | zero => rw [pairZero, map_zero, map_zero]
  | add u v hu hv => rw [pairAdd,map_add,map_add,hu,hv]
  | pure x y => simp only [compApp,tmapPair,assocPair]

private theorem pent (W X Y Z : Obj d) :
    tensorMap (reassoc W X Y).hom (𝟙 Z) ≫ (reassoc W (.ten X Y) Z).hom ≫
      tensorMap (𝟙 W) (reassoc X Y Z).hom =
    (reassoc (.ten W X) Y Z).hom ≫ (reassoc W X (.ten Y Z)).hom := by
  apply tenExt
  intro u z
  induction u using pairInd with
  | zero => rw [pairZero,map_zero,map_zero]
  | add u v hu hv => rw [pairAdd,map_add,map_add,hu,hv]
  | pure t y =>
    induction t using pairInd with
    | zero => rw [pairZero,pairZero,map_zero,map_zero]
    | add u v hu hv => rw [pairAdd,pairAdd,map_add,map_add,hu,hv]
    | pure w x => simp only [compApp,tmapPair,assocPair,idApp]

private theorem tri (X Y : Obj d) :
    (reassoc X (I d) Y).hom ≫ tensorMap (𝟙 X) (unL Y).hom =
      tensorMap (unR X).hom (𝟙 Y) := by
  apply tenExt
  intro t y
  induction t using pairInd with
  | zero => rw [pairZero,map_zero,map_zero]
  | add u v hu hv => rw [pairAdd,map_add,map_add,hu,hv]
  | pure x s =>
    simp only [compApp,tmapPair,assocPair,idApp,unLpair,unRpair,pairL,pairR]

private noncomputable instance mon : MonoidalCategory (Obj d) where
  tensorObj := Obj.ten
  whiskerLeft := fun X {_ _} f => tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom := tensorMap
  tensorUnit := I d
  associator := reassoc
  leftUnitor := unL
  rightUnitor := unR
  tensorHom_def := by
    intro X Y W Z f g
    apply tenExt
    intro x w
    simp only [compApp,tmapPair,idApp]
  id_tensorHom_id := by
    intro X Y
    apply tenExt
    intro x y
    simp only [idApp,tmapPair]
  tensorHom_comp_tensorHom := by
    intros
    apply tenExt
    intros
    simp only [compApp,tmapPair]
  whiskerLeft_id := by
    intro X Y
    apply tenExt
    intro x y
    simp only [idApp,tmapPair]
  id_whiskerRight := by
    intro X Y
    apply tenExt
    intro x y
    simp only [idApp,tmapPair]
  associator_naturality := by intros; apply assocNat
  leftUnitor_naturality := by
    intro X Y f
    apply tenExt
    intro s x
    simp only [compApp,tmapPair,idApp,unLpair]
    exact (map_smul (res f) (unS s) x).symm
  rightUnitor_naturality := by
    intro X Y f
    apply tenExt
    intro x s
    simp only [compApp,tmapPair,idApp,unRpair]
    exact (map_smul (res f) (unS s) x).symm
  pentagon := pent
  triangle := tri

private theorem twoM (x : El X) : x+x = 0 := by
  calc
    _ = ((1:K)+1) • x := by rw [add_smul,one_smul]
    _ = _ := by rw [d.law.two, zero_smul]

private noncomputable def op (X : Obj d) : (rep X).B →+ (X ⟶ X) where
  toFun b := hom {
    toFun := (rep X).act b
    map_add' := map_add _
    map_smul' := by
      intro k x
      change (rep X).act b ((rep X).act ((rep X).i k) x) =
        (rep X).act ((rep X).i k) ((rep X).act b x)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm] }
  map_zero' := by
    apply ext
    intro x
    change (rep X).act 0 x = 0
    rw [map_zero]
    rfl
  map_add' := by
    intro a b
    apply ext
    intro x
    change (rep X).act (a+b) x = (rep X).act a x + (rep X).act b x
    rw [map_add]
    rfl

private theorem natural (f : X ⟶ Y) (k : K) :
    op X ((rep X).i k) ≫ f = f ≫ op Y ((rep Y).i k) :=
  ext fun x => map_smul (run f) k x

private noncomputable def actions (d : Base K) : Actions (Obj d) where
  R X := (rep X).B
  ring X := (rep X).ring
  two := by
    intro X a
    have e : (1 : (rep X).B) + 1 = 0 := by
      rw [← map_one (rep X).i, ← map_add, d.law.two, map_zero]
    simpa only [add_mul,one_mul,zero_mul] using congrArg (fun b => b*a) e
  act := fun {X} => op X
  one := by
    intro X
    apply ext
    intro x
    change (rep X).act 1 x = x
    rw [map_one]
    rfl
  mul := by
    intro X a b
    apply ext
    intro x
    change (rep X).act (a*b) x = (rep X).act b ((rep X).act a x)
    rw [mul_comm, map_mul]
    rfl
  L := fun {X} Y => (joined (rep X) (rep Y)).l
  D := fun X {Y} => (joined (rep X) (rep Y)).r
  actL := by
    intro X Y b
    let j := joined (rep X) (rep Y)
    apply tenExt
    intro x y
    change j.a (j.l b) (x ⊗ₜ[S d] y) = run (tensorMap (op X b) (𝟙 Y)) (pair x y)
    rw [j.al,tmapPair]
    exact TensorProduct.map_tmul ((rep X).act b) LinearMap.id x y
  actD := by
    intro X Y b
    let j := joined (rep X) (rep Y)
    apply tenExt
    intro x y
    change j.a (j.r b) (x ⊗ₜ[S d] y) = run (tensorMap (𝟙 X) (op Y b)) (pair x y)
    rw [j.ar,tmapPair]
    exact TensorProduct.map_tmul LinearMap.id ((rep Y).act b) x y
  t X := (rep X).i d.p.t
  j X := onRow (rep X).i d.p.js
  y X := onRow (rep X).i d.p.y
  sq := by
    intro X
    change (rep X).i (d.p.j dir4) * (rep X).i (d.p.j dir4) = 0
    rw [← map_mul,d.law.sq,map_zero]
  valid X := Actions.mapValid (rep X).i d.law.row
  lt X Y := ((joined (rep X) (rep Y)).il (st d)).symm
  dt X Y := ((joined (rep X) (rep Y)).ir (st d)).symm
  lj := by
    intro X Y
    have h (v) := ((joined (rep X) (rep Y)).il (sj d v)).symm
    exact Prod.ext (h dir1) (Prod.ext (h dir2) (Prod.ext (h dir3) (h dir4)))
  dj := by
    intro X Y
    have h (v) := ((joined (rep X) (rep Y)).ir (sj d v)).symm
    exact Prod.ext (h dir1) (Prod.ext (h dir2) (Prod.ext (h dir3) (h dir4)))
  primitive X Y := (joined (rep X) (rep Y)).iy
  counit := d.counit
  nt := fun f => natural f _
  nj := fun f => natural f _
  ny := fun f => ⟨natural f _,natural f _,natural f _,natural f _⟩

private theorem valComp (f : G d ⟶ X) (g : X ⟶ Y) : val (f ≫ g) = run g (val f) := rfl
private theorem valZero : val (0 : G d ⟶ X) = 0 := rfl
private theorem valAdd (f g : G d ⟶ X) : val (f+g) = val f + val g := rfl

private noncomputable def mult (d : Base K) (k : K) : G d ⟶ G d := pt (X := G d) k

private theorem valMult (k : K) : val (mult d k) = k := valPt (X := G d) k

private theorem valPre (k : K) (x : G d ⟶ X) : val (mult d k ≫ x) = k • val x := by
  rw [valComp, valMult]
  exact (atEq (ptVal x) k).symm

private theorem mulMult (a b : K) : mult d a ≫ mult d b = mult d (a*b) :=
  vext (by rw [valPre,valMult,valMult]; rfl)

private theorem addMult (a b : K) : mult d (a+b) = mult d a + mult d b :=
  vext (by rw [valMult,valAdd,valMult,valMult]; rfl)

private theorem multOne : mult d 1 = 𝟙 (G d) := vext (valMult _)
private theorem multZero : mult d 0 = 0 := vext (valMult _)

private theorem powMult (k : K) (n : ℕ) :
    steps (fun f => f ≫ mult d k) n (𝟙 (G d)) = mult d (k^n) := by
  induction n with
  | zero => rw [pow_zero,multOne]; rfl
  | succ n ih => rw [steps, ih, mulMult, pow_succ]

private def gens (d : Base K) : List (K × (V → Bool)) :=
  [(d.p.y.1, fun g => g.1), (d.p.y.2.1, fun g => g.2.1),
   (d.p.y.2.2.1, fun g => g.2.2.1), (d.p.y.2.2.2, fun g => g.2.2.2)]

private theorem genY {i : K × (V → Bool)} (h : i ∈ gens d) : IsY d i.1 := by
  simp only [gens,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [IsY]

private def eig (g : V) (x : El X) : Prop :=
  ∀ i ∈ gens d, i.1 • x = selectBit (i.2 g) (d.p.t • x)

private theorem bitSmul (k : K) (b : Bool) (x : El X) :
    selectBit b k • x = selectBit b (k • x) := by
  cases b
  · exact zero_smul _ _
  · rfl

private theorem eigMul (g : V) {x : El X} (h : eig g x) (k : K) :
    eig g (k • x) := by
  intro i hi
  rw [smul_comm, h i hi,smul_comm d.p.t]
  cases i.2 g <;> simp [selectBit]

private theorem eigRow (g : V) (x : El X) : eig g x ↔
    onRow (fun k : K => k • x) d.p.y =
    onRow (fun k : K => k • x) (diagRow d.p.t g) := by
  simp only [eig,gens,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,
    and_true,onRow,diagRow,Prod.mk.injEq,bitSmul]

private noncomputable abbrev coords (d : Base K) : Coordinates (Obj d) where
  G := G d
  t := mult d d.p.t
  j v := mult d (d.p.j v)
  split := pt (X := .ten (G d) (G d))
    (pair (X := G d) (Y := G d) (1 : K) (1 : K))
  point := pt (X := I d) (1 : S d)
  eig := fun g x => eig g (val x)
  eigMap := by
    intro X Y g x f h i hi
    rw [valComp, ← map_smul, h i hi]
    cases i.2 g <;> simp [selectBit]
  eigT := by
    intro X g x h
    rw [valPre]
    exact eigMul _ h _
  eigJ := by
    intro X g x v h
    rw [valPre]
    exact eigMul _ h _
  eigZero := by
    intro X g x h e l i hi
    have a := congrArg val e
    rw [valPre,valZero] at a
    rw [h i hi,a]
    cases i.2 g <;> cases i.2 l <;> rfl
  two X := ext fun x => twoM x
  tj := by
    intro v
    rw [mulMult,mulMult,mul_comm]
  jj := by
    intro v w
    rw [mulMult,d.law.sq,multZero]
  jadd := by
    intro v w
    rw [d.law.add, addMult]
  nil := by rw [powMult, d.law.nil, multZero]

private theorem pureVal (x : G d ⟶ X) (y : G d ⟶ Y) :
    val (purePt (coords d) x y) = pair (val x) (val y) := by
  change val (pt (pair (X := G d) (Y := G d) (1:K) (1:K)) ≫ tensorMap x y) = _
  rw [valComp,valPt]
  exact tmapPair x y (1:K) (1:K)

private theorem valBit (b : Bool) (x : G d ⟶ X) :
    val (selectBit b x) = selectBit b (val x) := by cases b <;> rfl

private theorem fitsAt (g : V) (W : V → Prop) (b : Prop) (x : G d ⟶ X) :
    fits (coords d) g W b x ↔ eig g (val x) ∧
    (∀ v, W v → d.p.j v • val x = 0) ∧ (b → d.p.t • val x = 0) := by
  have a (k : K) : mult d k ≫ x = 0 ↔ k • val x = 0 := by
    rw [← valPre, ← valZero (X := X)]
    exact ⟨congrArg val, vext⟩
  change (eig g (val x) ∧ (∀ v, W v → mult d (d.p.j v) ≫ x = 0) ∧
    (b → mult d d.p.t ≫ x = 0)) ↔ _
  simp only [a]

private theorem witness (d : Base K) (g n v : V)
    (hg : dotB n g = false) (hv : dotB n v = true) :
    ∃ (X : Obj d) (x : G d ⟶ X),
      fits (coords d) g (kerV n) False x ∧ mark (coords d) x v ≠ 0 := by
  obtain ⟨R,r,f,t,hy,hj,ne⟩ := d.vis g n v hg hv
  let : Module K R := Module.compHom R f
  obtain ⟨X,⟨e⟩⟩ := repExists d R
  let x := pt (X := X) (e.symm 1)
  have h (k : K) : e (k • val x) = f k := by
    rw [map_smul,show val x = e.symm 1 from valPt _, e.apply_symm_apply]
    exact mul_one _
  refine ⟨X,x,(fitsAt _ _ _ _).mpr ⟨(eigRow _ _).mpr ?_,?_,fun h => h.elim⟩,?_⟩
  · have bit (b) : f (selectBit b d.p.t) = selectBit b (f d.p.t) := by
      cases b
      · exact map_zero _
      · rfl
    have eq : onRow e (onRow (fun k : K => k • val x) d.p.y) =
        onRow e (onRow (fun k : K => k • val x) (diagRow d.p.t g)) := by
      simp only [onRow,diagRow,h,bit]
      exact hy
    exact Prod.ext (e.injective (congrArg Prod.fst eq))
      (Prod.ext (e.injective (congrArg (fun z => z.2.1) eq))
        (Prod.ext (e.injective (congrArg (fun z => z.2.2.1) eq))
          (e.injective (congrArg (fun z => z.2.2.2) eq))))
  · intro w hw
    apply e.injective
    rw [h,hj w hw,map_zero]
  · intro z
    change mult d (d.p.j v) ≫ steps (fun a => a ≫ mult d d.p.t) 17 (𝟙 (G d)) ≫ x = 0 at z
    rw [powMult, ← Category.assoc, mulMult] at z
    have a := congrArg val z
    rw [valZero,valPre] at a
    exact ne (by rw [← h, a, map_zero])

private noncomputable def present (d : Base K) : Presentation (coords d) where
  finite X := Finite.of_injective (fun x : G d ⟶ X => val x) (fun _ _ => vext)
  detects := by
    intro X h
    change (∀ x : G d ⟶ X, x = 0) at h
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ext
    intro x
    exact (valPt x).symm.trans (congrArg val (h (pt x)))
  lifts := by
    intro X Y p hp y
    obtain ⟨x,e⟩ := epiSur p (val y)
    exact ⟨pt x,vext ((congrArg (run p) (valPt x)).trans e)⟩
  ys := (gens d).map (fun i => (mult d i.1, i.2))
  comm := by
    intro f g
    obtain ⟨a,rfl⟩ : ∃ k, mult d k = f := ⟨val f,ptVal f⟩
    obtain ⟨b,rfl⟩ : ∃ k, mult d k = g := ⟨val g,ptVal g⟩
    rw [mulMult, mulMult, mul_comm]
  square := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    change mult d j.1 ≫ mult d j.1 = mult d d.p.t ≫ mult d j.1
    rw [mulMult,mulMult,← pow_two]
    apply congrArg (mult d)
    have h := d.law.row
    rcases genY hj with a|a|a|a <;> rw [a]
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  eig := by
    intro X g x
    constructor
    · intro h i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      change mult d j.1 ≫ x = selectBit (j.2 g) (mult d d.p.t ≫ x)
      apply vext
      rw [valPre,valBit,valPre]
      exact h j hj
    · intro h i hi
      have a := h _ (List.mem_map_of_mem (f := fun i : K × (V → Bool) => (mult d i.1, i.2)) hi)
      change mult d i.1 ≫ x = selectBit (i.2 g) (mult d d.p.t ≫ x) at a
      have z := congrArg val a
      rwa [valPre,valBit,valPre] at z
  span := by
    intro Q o t j y a m f
    have all : ∀ k, Q (mult d k) := by
      apply d.span (fun k => Q (mult d k))
      · rwa [multOne]
      · have u (i) (hi : i ∈ gens d) : Q (mult d i.1) := y _ (List.mem_map_of_mem (f := fun i : K × (V → Bool) => (mult d i.1, i.2)) hi)
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | ⟨v,rfl⟩
        · exact t
        · exact u (d.p.y.1,fun g => g.1) (by simp [gens])
        · exact u (d.p.y.2.1,fun g => g.2.1) (by simp [gens])
        · exact u (d.p.y.2.2.1,fun g => g.2.2.1) (by simp [gens])
        · exact u (d.p.y.2.2.2,fun g => g.2.2.2) (by simp [gens])
        · exact j _
      · intro k l h g; rw [addMult]; exact a _ _ h g
      · intro k l h g; rw [← mulMult]; exact m _ _ h g
    exact (show mult d (val f) = f from ptVal f) ▸ all (val f)
  witness := witness d

private theorem jDiag (d : Base K) (g : V) :
    selectBit g.1 (d.p.j dir1) + selectBit g.2.1 (d.p.j dir2) +
      selectBit g.2.2.1 (d.p.j dir3) + selectBit g.2.2.2 (d.p.j dir4) = d.p.j g := by
  have z : d.p.j origin = 0 := by
    have a := d.law.add origin origin
    rwa [sumSelf,d.law.two] at a
  let b (c : Bool) (v : V) := if c then v else origin
  have bit (c v) : selectBit c (d.p.j v) = d.p.j (b c v) := by
    cases c
    · exact z.symm
    · rfl
  rw [bit,bit,bit,bit,← d.law.add,← d.law.add,← d.law.add]
  apply congrArg d.p.j
  rcases g with ⟨a,b,c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> rfl

/- In a ring killing j(g), the diagonal row of degree g satisfies the
   relations. This gives a new K-action with the same scalar action. -/
private theorem scalarRep (d : Base K) {R : Type u} [CommRing R] (f : K →+* R)
    (g : V) (hg : f (d.p.j g) = 0) :
    ∃ r : K →+* R, (∀ s : S d, r s.val = f s.val) ∧
      onRow r d.p.y = diagRow (f d.p.t) g := by
  let z : Parameters R := ⟨f d.p.t, fun v => f (d.p.j v), diagRow (f d.p.t) g⟩
  have two (x : R) : x+x = 0 := by
    have e : (1 : R) + 1 = 0 := by rw [← map_one f,← map_add,d.law.two,map_zero]
    simpa only [add_mul,one_mul,zero_mul] using congrArg (fun b => b*x) e
  have quad (b : Bool) : selectBit b z.t ^ 2 = z.t * selectBit b z.t := by
    cases b <;> simp [selectBit,pow_two]
  have mulBit' (b : Bool) (k : K) :
      f k * selectBit b (f d.p.t) = f (selectBit b k) * f d.p.t := by
    cases b <;> simp [selectBit]
  have hz : Laws z := by
    refine ⟨two,?_,?_,?_,quad _,quad _,quad _,quad _,?_⟩
    · change f d.p.t ^ 18 = 0
      rw [← map_pow, d.law.nil,map_zero]
    · intro v w; exact (congrArg f (d.law.add v w)).trans (map_add f _ _)
    · intro v w
      change f _ * f _ = _
      rw [← map_mul,d.law.sq,map_zero]
    · simp only [z,Parameters.js,diagRow,mulBit',← add_mul,← map_add,jDiag,hg,zero_mul]
  obtain ⟨r,h⟩ := d.univ (@Sample.mk R _ z hz)
  change Realizes r d.p z at h
  refine ⟨r,?_,?_⟩
  · intro s
    refine Subring.closure_induction (p := fun a _ => r a = f a)
      ?_ (by simp) (by simp) ?_ ?_ ?_ s.property
    · rintro a (rfl | ⟨v,rfl⟩)
      · exact h.1
      · exact h.2.1 v
    · intro a b _ _ ha hb; rw [map_add, ha, hb, map_add]
    · intro a _ ha; rw [map_neg, ha, map_neg]
    · intro a b _ _ ha hb; rw [map_mul, ha, hb, map_mul]
  · exact Prod.ext h.2.2.1 (Prod.ext h.2.2.2.1
      (Prod.ext h.2.2.2.2.1 h.2.2.2.2.2))

/- Detect annihilation of a vector by a finite ring map. -/
private theorem annRing (z : El Z) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Finite R) (f : K →+* R),
      ∀ k, f k = 0 ↔ k • z = 0 := by
  let P := (run (pt z)).range
  let e : K →+* Module.End K P := Module.toModuleEnd K P
  let B := e.range
  have comm (a b : B) : a*b = b*a := by
    apply Subtype.ext
    change a.val * b.val = b.val * a.val
    obtain ⟨k,hk⟩ := a.property
    obtain ⟨l,hl⟩ := b.property
    rw [← hk,← hl,← map_mul,← map_mul,mul_comm]
  let : CommRing B := { (inferInstance : Ring B) with mul_comm := comm }
  let f := e.codRestrict B (fun k => ⟨k,rfl⟩)
  let := d.fin
  have sur : Function.Surjective f := by
    intro a
    obtain ⟨k,hk⟩ := a.property
    exact ⟨k,Subtype.ext hk⟩
  refine ⟨B,inferInstance,Finite.of_surjective _ sur,f,?_⟩
  intro k
  constructor
  · intro h
    let p : P := ⟨z, (1:K),one_smul K z⟩
    have t : e k = 0 := congrArg Subtype.val h
    exact congrArg (fun r : Module.End K P => (r p).val) t
  · intro h
    apply Subtype.ext
    change e k = 0
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    change k • p.val = 0
    obtain ⟨a,ha⟩ := p.property
    change K at a
    change a • z = p.val at ha
    rw [← ha,smul_comm,h,smul_zero]

/- Replace the row acting on the cyclic span of z by the row for g.
   The resulting scalar operator ring is itself a finite test module.
   Apply cyclic descent to its unit and then read off annihilation of z. -/
private theorem transfer {g : V} {W : V → Prop} {b : Prop} {x : G d ⟶ X}
    (c : Cyclic (coords d) g W b x) (z : El Z)
    (jz : ∀ v, W v → d.p.j v • z = 0) (tz : b → d.p.t • z = 0) :
    ∀ s : S d, s • val x = 0 → s • z = 0 := by
  obtain ⟨R,r,t,f,hf⟩ := annRing z
  obtain ⟨a,ha,hy⟩ := scalarRep d f g ((hf _).mpr (jz g c.member))
  let : Module K R := Module.compHom R a
  obtain ⟨T,⟨e⟩⟩ := repExists d R
  let w := pt (X := T) (e.symm 1)
  have h (k : K) : e (k • val w) = a k := by
    rw [map_smul,show val w = e.symm 1 from valPt _,e.apply_symm_apply]
    exact mul_one _
  have eq (s : S d) : s.val • val w = 0 ↔ s.val • z = 0 := by
    rw [← e.injective.eq_iff, h, ha, map_zero, hf]
  have hw : fits (coords d) g W b w := by
    apply (fitsAt _ _ _ _).mpr
    refine ⟨(eigRow _ _).mpr ?_,fun v hv => (eq (sj d v)).mpr (jz v hv),
      fun hb => (eq (st d)).mpr (tz hb)⟩
    have bit (b) : a (selectBit b d.p.t) = selectBit b (f d.p.t) := by
      cases b
      · exact map_zero _
      · exact ha (st d)
    have u : onRow e (onRow (fun k : K => k • val w) d.p.y) =
        onRow e (onRow (fun k : K => k • val w) (diagRow d.p.t g)) := by
      simp only [onRow,diagRow,h,bit]
      exact hy
    exact Prod.ext (e.injective (congrArg Prod.fst u))
      (Prod.ext (e.injective (congrArg (fun r => r.2.1) u))
        (Prod.ext (e.injective (congrArg (fun r => r.2.2.1) u))
          (e.injective (congrArg (fun r => r.2.2.2) u))))
  obtain ⟨l,hl⟩ := c.desc w hw
  intro s hs
  rw [← ract,← eq,← hl,valComp,← map_smul,ract,hs,map_zero]

private theorem cyclicSur {g : V} {W : V → Prop} {b : Prop} {x : G d ⟶ X}
    (c : Cyclic (coords d) g W b x) : ∀ u : El X, ∃ s : S d, s • val x = u := by
  let : Epi x := c.epi
  intro u
  obtain ⟨a,rfl⟩ := epiSur x u
  change K at a
  obtain ⟨s,e⟩ := scalarOnPoint d.span (val x) g ((eigRow _ _).mp c.ok.1) a
  exact ⟨s, (ract s _).symm.trans (e.symm.trans (atEq (ptVal x) a))⟩

private noncomputable def orbit (x : El X) : S d →ₗ[S d] El X where
  toFun s := s • x
  map_add' a b := add_smul a b x
  map_smul' a b := mul_smul a b x

private theorem linearOnPair {x : El X} {y : El Y}
    (sx : ∀ u : El X, ∃ s : S d, s • x = u) (sy : ∀ v : El Y, ∃ s : S d, s • y = v) :
    ∀ u : El (.ten X Y), ∃ s : S d, s • pair x y = u := by
  intro u
  induction u using pairInd with
  | zero => exact ⟨0,(ract (0:S d) _).symm.trans (zero_smul K _)⟩
  | add u v h k =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := k
    exact ⟨a+b,add_smul a b _⟩
  | pure u v =>
    obtain ⟨a,rfl⟩ := sx u
    obtain ⟨b,rfl⟩ := sy v
    exact ⟨a*b,by rw [mul_smul,pairL,pairR]⟩

private theorem byGen {x : El X} {y : El Y} {g : V} (hx : eig g x) (hy : eig g y)
    (sx : ∀ u : El X, ∃ r : S d, r • x = u)
    (f : El X →ₗ[S d] El Y) (e : f x = y) :
    ∃ l : X ⟶ Y, run l x = y := by
  have aux (i : K × (V → Bool)) (hi : i ∈ gens d) (u : El X) :
      f (i.1 • u) = i.1 • f u := by
    obtain ⟨s,rfl⟩ := sx u
    rw [← scalarComm, map_smul f s, map_smul f s x, e, ← scalarComm, hx i hi,hy i hi]
    cases i.2 g
    · simp [selectBit]
    · change s • f (d.p.t • x) = s • d.p.t • y
      rw [show d.p.t = (st d).val from rfl, ract, ract, map_smul, e]
  refine ⟨liftMap f ?_,e⟩
  intro k hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact aux (d.p.y.1,fun g => g.1) (by simp [gens])
  · exact aux (d.p.y.2.1,fun g => g.2.1) (by simp [gens])
  · exact aux (d.p.y.2.2.1,fun g => g.2.2.1) (by simp [gens])
  · exact aux (d.p.y.2.2.2,fun g => g.2.2.2) (by simp [gens])

/- Descent in two variables. First send the second generator to z.
   Each scalar killing the first generator kills this entire map, so
   it is the image of the first generator under a map into a Hom module. -/
private theorem pairLift {x : El X} {y : El Y} {z : El Z}
    (sx : ∀ u : El X, ∃ r : S d, r • x = u)
    (sy : ∀ u : El Y, ∃ r : S d, r • y = u)
    (hx : ∀ r : S d, r • x = 0 → r • z = 0)
    (hy : ∀ r : S d, r • y = 0 → r • z = 0) :
    ∃ f : El (.ten X Y) →ₗ[S d] El Z, f (pair x y) = z := by
  obtain ⟨b,hb⟩ := push (orbit y) sy (orbit z) hy
  have byz : b y = z := by
    have h : b ((1 : S d) • y) = (1 : S d) • z := hb 1
    rwa [one_smul,one_smul] at h
  let m : S d →ₗ[S d] (El Y →ₗ[S d] El Z) :=
    { toFun := fun r => r • b
      map_add' := fun r s => add_smul r s b
      map_smul' := fun r s => mul_smul r s b }
  have h (s : S d) (hs : orbit x s = 0) : m s = 0 := by
    apply LinearMap.ext
    intro w
    obtain ⟨r,rfl⟩ := sy w
    change s • b (r • y) = 0
    rw [map_smul,byz,smul_comm,hx _ hs,smul_zero]
  obtain ⟨a,ha⟩ := push (orbit x) sx m h
  have ax : a x = b := by
    have e : a ((1 : S d) • x) = (1 : S d) • b := ha 1
    rwa [one_smul,one_smul] at e
  refine ⟨TensorProduct.lift a,?_⟩
  change TensorProduct.lift a (x ⊗ₜ[S d] y) = z
  rw [TensorProduct.lift.tmul,ax,byz]

private theorem fromGen (x : G d ⟶ X)
    (sx : ∀ u : El X, ∃ r : S d, r • val x = u) : Epi x := by
  apply surEpi
  intro u
  obtain ⟨s,rfl⟩ := sx u
  exact ⟨s.val,(atEq (ptVal x) s.val).symm.trans (ract s _)⟩

private theorem unitCyclic (d : Base K) :
    Cyclic (coords d) origin (fun v => v = origin) False (coords d).point := by
  let q : G d ⟶ I d := pt (X := I d) (1 : S d)
  have z : d.p.j origin = 0 := by
    have h := d.law.add origin origin
    rwa [sumSelf,d.law.two] at h
  have e : eig origin (val q) := by
    intro i hi
    have b : i.2 origin = false := by
      simp only [gens,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> rfl
    rw [b]
    exact unitY (genY hi) _
  have sq : ∀ u : El (I d), ∃ s : S d, s • val q = u := by
    intro u
    refine ⟨unS u,?_⟩
    exact (congrArg (fun t : El (I d) => unS u • t) (valPt (X := I d) (1 : S d))).trans
      (mul_one (unS u))
  change Cyclic (coords d) origin (fun v => v = origin) False q
  refine ⟨rfl, (fitsAt _ _ _ _).mpr ⟨e,?_,fun h => h.elim⟩, fromGen q sq, ?_⟩
  · rintro v rfl
    rw [z, zero_smul]
  · intro Y y h
    have eq : orbit (val y) (unS (val q)) = val y := by
      change unS (val q) • val y = _
      rw [show unS (val q) = 1 from congrArg unS (valPt (X := I d) (1:S d)),one_smul]
    obtain ⟨l,hl⟩ := byGen e ((fitsAt _ _ _ _).mp h).1 sq (orbit (val y)) eq
    exact ⟨l,vext hl⟩

private theorem pairEig {x : El X} {y : El Y} {g h : V}
    (a : eig g x) (b : eig h y) : eig (delta g h) (pair x y) := by
  intro i hi
  have eq : i.2 (delta g h) = (i.2 g ^^ i.2 h) := by
    simp only [gens,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  rw [primitive (genY hi),a i hi,b i hi,eq]
  have l : pair (d.p.t • x) y = d.p.t • pair x y :=
    (congrArg (fun a => pair a y) (ract (st d) x)).trans
      ((pairL _ x y).trans (ract (st d) _).symm)
  have r : pair x (d.p.t • y) = d.p.t • pair x y :=
    (congrArg (pair x) (ract (st d) y)).trans
      ((pairR _ x y).trans (ract (st d) _).symm)
  cases i.2 g <;> cases i.2 h <;> simp [selectBit,pairZero,zeroPair,l,r,twoM]

private theorem prodCyclic {g h : V} {W U : V → Prop} {b c : Prop}
    {x : G d ⟶ X} {y : G d ⟶ Y}
    (a : Cyclic (coords d) g W b x) (e : Cyclic (coords d) h U c y) :
    Cyclic (coords d) (delta g h) (fun v => W v ∨ U v ∨ v = delta g h)
      (b ∨ c) (purePt (coords d) x y) := by
  let w : G d ⟶ Obj.ten X Y := purePt (coords d) x y
  have ew : val w = pair (val x) (val y) := pureVal x y
  have sx := cyclicSur a
  have sy := cyclicSur e
  have sw : ∀ u : El (.ten X Y), ∃ s : S d, s • val w = u := by
    rw [ew]
    exact linearOnPair sx sy
  have l (r : S d) (hr : r.val • val x = 0) : r.val • val w = 0 := by
    rw [ract] at hr
    rw [ew,ract,← pairL,hr,pairZero]
  have r (s : S d) (hs : s.val • val y = 0) : s.val • val w = 0 := by
    rw [ract] at hs
    rw [ew,ract,← pairR,hs,zeroPair]
  obtain ⟨ex,jx,tx⟩ := (fitsAt _ _ _ _).mp a.ok
  obtain ⟨ey,jy,ty⟩ := (fitsAt _ _ _ _).mp e.ok
  have eg : eig (delta g h) (val w) := ew.symm ▸ pairEig ex ey
  refine ⟨Or.inr (Or.inr rfl),(fitsAt _ _ _ w).mpr ⟨eg,?_,?_⟩,fromGen w sw,?_⟩
  · rintro v (i|i|rfl)
    · exact l (sj d v) (jx v i)
    · exact r (sj d v) (jy v i)
    · rw [d.law.add,add_smul]
      exact (congrArg₂ (· + ·) (l (sj d g) (jx g a.member))
        (r (sj d h) (jy h e.member))).trans (zero_add _)
  · rintro (i|i)
    · exact l (st d) (tx i)
    · exact r (st d) (ty i)
  · intro Z z hz
    obtain ⟨ez,jz,tz⟩ := (fitsAt _ _ _ _).mp hz
    obtain ⟨f,hf⟩ := pairLift sx sy
      (transfer a (val z) (fun v hv => jz v (.inl hv)) (fun i => tz (.inl i)))
      (transfer e (val z) (fun v hv => jz v (.inr (.inl hv))) (fun i => tz (.inr i)))
    obtain ⟨m,hm⟩ := byGen eg ez sw f (by rw [ew,hf])
    exact ⟨m,vext hm⟩

private theorem scalarPre (s : S d) (x : G d ⟶ X) :
    val (mult d s.val ≫ x) = s • val x := (valPre _ _).trans (ract _ _)

private theorem slotL (s : S d) (x : G d ⟶ X) (y : G d ⟶ Y) :
    purePt (coords d) (mult d s.val ≫ x) y =
      mult d s.val ≫ purePt (coords d) x y := by
  apply vext
  rw [pureVal,scalarPre,scalarPre,pureVal,pairL]

private theorem slotR (s : S d) (x : G d ⟶ X) (y : G d ⟶ Y) :
    purePt (coords d) x (mult d s.val ≫ y) =
      mult d s.val ≫ purePt (coords d) x y := by
  apply vext
  rw [pureVal,scalarPre,scalarPre,pureVal,pairR]

private theorem onGen (k : K) : op (G d) ((rep (G d)).i k) = mult d k := by
  apply vext
  change k * (1:K) = val (mult d k)
  exact (mul_one k).trans (valMult k).symm

private local instance modelActionRing {A : Type u} [SmallCategory A] [Abelian A]
    [MonoidalCategory A] (a : Actions A) (X : A) : CommRing (a.R X) := a.ring X

private theorem throughGen {x : G d ⟶ X} {g : V} (h : eig g (val x)) :
    (actions d).through x (diagRow ((actions d).t (G d)) g) ((actions d).y X) := by
  have a (i : K × (V → Bool)) (hi : i ∈ gens d) :
      op (G d) (selectBit (i.2 g) ((rep (G d)).i d.p.t)) ≫ x =
        x ≫ op X ((rep X).i i.1) := by
    have b : selectBit (i.2 g) ((rep (G d)).i d.p.t) =
        (rep (G d)).i (selectBit (i.2 g) d.p.t) := by
      cases i.2 g
      · exact (map_zero _).symm
      · rfl
    rw [b,onGen]
    apply vext
    rw [valPre,bitSmul]
    exact (h i hi).symm
  exact ⟨a (d.p.y.1,fun g => g.1) (by simp [gens]),
    a (d.p.y.2.1,fun g => g.2.1) (by simp [gens]),
    a (d.p.y.2.2.1,fun g => g.2.2.1) (by simp [gens]),
    a (d.p.y.2.2.2,fun g => g.2.2.2) (by simp [gens])⟩

private theorem plainAssoc (x : G d ⟶ X) (y : G d ⟶ Y) (z : G d ⟶ Z) :
    purePt (coords d) (purePt (coords d) x y) z ≫ (reassoc X Y Z).hom =
      purePt (coords d) x (purePt (coords d) y z) := by
  apply vext
  rw [valComp,pureVal,pureVal,pureVal,pureVal]
  exact assocPair _ _ _

private theorem plainL (x : G d ⟶ X) :
    purePt (coords d) (coords d).point x ≫ (unL X).hom = x := by
  apply vext
  rw [valComp,pureVal]
  refine (unLpair _ _).trans ?_
  have a : unS (val (coords d).point) = 1 := congrArg unS (valPt (X := I d) (1 : S d))
  rw [a,one_smul]

private theorem plainR (x : G d ⟶ X) :
    purePt (coords d) x (coords d).point ≫ (unR X).hom = x := by
  apply vext
  rw [valComp,pureVal]
  refine (unRpair _ _).trans ?_
  have a : unS (val (coords d).point) = 1 := congrArg unS (valPt (X := I d) (1 : S d))
  rw [a,one_smul]

private theorem plain (d : Base K) : Plain (actions d) (coords d) where
  scalarT := onGen _
  scalarJ := onGen _
  eigen := fun h => throughGen h
  assoc := plainAssoc
  unit := unitCyclic d
  prod := fun a e => prodCyclic a e
  left := plainL
  right := plainR
  tl := slotL (st d)
  tr := slotR (st d)
  jl := fun v => slotL (sj d v)
  jr := fun v => slotR (sj d v)

/- Internal Hom. Addition of the rows works on pre- and postcomposition
   because the negatives agree with the original operators. -/
private abbrev Lin (Y Z : Obj d) := El Y →ₗ[S d] El Z

private noncomputable def preOp (Y Z : Obj d) :
    (rep Y).B →+* Module.End (S d) (Lin Y Z) where
  toFun b := LinearMap.lcomp (S d) (El Z) ((rep Y).act b)
  map_zero' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change f ((rep Y).act 0 y) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  map_one' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change f ((rep Y).act 1 y) = f y
    rw [map_one]
    rfl
  map_add' b c := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change f ((rep Y).act (b+c) y) = f ((rep Y).act b y) + f ((rep Y).act c y)
    rw [map_add,LinearMap.add_apply,map_add]
  map_mul' b c := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change f ((rep Y).act (b*c) y) = f ((rep Y).act c ((rep Y).act b y))
    rw [mul_comm, map_mul]
    rfl

private noncomputable def postOp (Y Z : Obj d) :
    (rep Z).B →+* Module.End (S d) (Lin Y Z) where
  toFun b := LinearMap.compRight (S d) ((rep Z).act b)
  map_zero' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change (rep Z).act 0 (f y) = 0
    rw [map_zero]
    rfl
  map_one' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change (rep Z).act 1 (f y) = f y
    rw [map_one]
    rfl
  map_add' b c := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change (rep Z).act (b+c) (f y) = (rep Z).act b (f y) + (rep Z).act c (f y)
    rw [map_add]
    rfl
  map_mul' b c := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change (rep Z).act (b*c) (f y) = (rep Z).act b ((rep Z).act c (f y))
    rw [map_mul]
    rfl

private theorem inner (Y Z : Obj d) :
    ∃ (H : Obj d) (e : El H ≃ₗ[S d] Lin Y Z),
      ∀ k, IsY d k → ∀ h y, e (k • h) y = e h (k • y) + k • e h y := by
  have comm (b c) : preOp Y Z b * postOp Y Z c = postOp Y Z c * preOp Y Z b := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    rfl
  have same (s : S d) : preOp Y Z ((rep Y).i s.val) =
      postOp Y Z ((rep Z).i s.val) := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change f (s.val • y) = s.val • f y
    rw [ract,ract,map_smul]
  obtain ⟨j⟩ := makeJoint (rep Y) (rep Z) (preOp Y Z) (postOp Y Z) comm same
  let := fmaps (El Y) (El Z)
  let : Finite (Lin Y Z) :=
    Finite.of_injective (fun f : Lin Y Z => fun y => f y) (fun _ _ h => LinearMap.ext (congrFun h))
  let : Module K (Lin Y Z) := Module.compHom (Lin Y Z) (j.a.comp j.i)
  obtain ⟨H,⟨q⟩⟩ := repExists d (Lin Y Z)
  have act (k : K) (h : El H) : q (k • h) = j.a (j.i k) (q h) := map_smul q k h
  let e : El H ≃ₗ[S d] Lin Y Z :=
    { q.toEquiv with
      map_add' := map_add q
      map_smul' := by
        intro s h
        change q (s • h) = s • q h
        rw [← ract,act,j.ir,j.ar]
        apply LinearMap.ext
        intro y
        exact ract s (q h y) }
  refine ⟨H,e,?_⟩
  intro k hk h y
  change q (k • h) y = q h (k • y) + k • q h y
  rw [act,onY j.iy hk, map_add,LinearMap.add_apply, RingHom.comp_apply,
    RingHom.comp_apply,j.al,j.ar]
  rfl

private theorem cancelTwo (a b c : El Z) (h : a+b = c) : a = b+c := by
  rw [← h,add_left_comm,twoM,add_zero]

private def Compatible (e : El W ≃ₗ[S d] Lin Y Z) : Prop :=
  ∀ k, IsY d k → ∀ h y, e (k • h) y = e h (k • y) + k • e h y

private theorem curryMap (e : El W ≃ₗ[S d] Lin Y Z) (h : Compatible e)
    (f : Obj.ten X Y ⟶ Z) :
    ∃ l : X ⟶ W, ∀ x y, e (run l x) y = run f (pair x y) := by
  let a : El X →ₗ[S d] Lin Y Z :=
    LinearMap.mk₂ (S d) (fun x y => run f (pair x y))
      (by intro x x' y; rw [pairAdd,map_add])
      (by intro s x y; rw [pairL]; exact map_smul (res f) s _)
      (by intro x y y'; rw [addPair,map_add])
      (by intro s x y; rw [pairR]; exact map_smul (res f) s _)
  let l := e.symm.toLinearMap.comp a
  have eq (x y) : e (l x) y = run f (pair x y) :=
    congrArg (fun u : Lin Y Z => u y) (e.apply_symm_apply (a x))
  refine ⟨liftMap l ?_,eq⟩
  intro k hk x
  apply e.injective
  apply LinearMap.ext
  intro y
  rw [h k hk,eq,eq,eq]
  apply cancelTwo
  rw [← map_add,← primitive hk,map_smul]

private theorem uncurryMap (e : El W ≃ₗ[S d] Lin Y Z) (h : Compatible e)
    (l : X ⟶ W) :
    ∃ f : Obj.ten X Y ⟶ Z, ∀ x y, e (run l x) y = run f (pair x y) := by
  let a := e.toLinearMap.comp (res l)
  let f : El (.ten X Y) →ₗ[S d] El Z := TensorProduct.lift a
  have eq (x y) : f (pair x y) = e (run l x) y := TensorProduct.lift.tmul x y
  refine ⟨liftMap f ?_,fun x y => (eq x y).symm⟩
  intro k hk u
  induction u using pairInd with
  | zero => simp
  | add u v hu hv => rw [smul_add,map_add,hu,hv,map_add,smul_add]
  | pure x y =>
    rw [primitive hk,map_add,eq,eq,eq,map_smul,h _ hk,add_comm,← add_assoc,twoM,zero_add]

/- For a cocone on the tensored diagram, curry each leg into the same
   internal Hom. Descend by the original colimit and uncurry. Uniqueness
   follows by evaluating on pure tensors. -/
private theorem preservesR (Y : Obj d) :
    PreservesFiniteColimits ((MonoidalCategory.tensoringRight (Obj d)).obj Y) := by
  constructor
  intro J j fj
  constructor
  intro F
  constructor
  intro c hc
  refine ⟨IsColimit.ofExistsUnique ?_⟩
  intro s
  obtain ⟨W,e,h⟩ := inner Y s.pt
  let b (i : J) : Obj.ten (F.obj i) Y ⟶ s.pt := s.ι.app i
  let u (i : J) := curryMap e h (b i)
  let m (i : J) := (u i).choose
  have eq (i : J) x y : e (run (m i) x) y = run (b i) (pair x y) := (u i).choose_spec x y
  have nat {i j : J} (g : i ⟶ j) : F.map g ≫ m j = m i := by
    have a : tensorMap (F.map g) (𝟙 Y) ≫ b j = b i := s.w g
    apply ext
    intro x
    apply e.injective
    apply LinearMap.ext
    intro y
    rw [compApp,eq,eq,← a,compApp,tmapPair,idApp]
  let t : Cocone F := {
    pt := W
    ι := { app := m
           naturality := by intro i j g; rw [nat]; exact (Category.comp_id _).symm } }
  obtain ⟨f,hf⟩ := uncurryMap e h (hc.desc t)
  have fac (i : J) : tensorMap (c.ι.app i) (𝟙 Y) ≫ f = b i := by
    apply tenExt
    intro x y
    have a : c.ι.app i ≫ hc.desc t = m i := hc.fac t i
    rw [compApp,tmapPair,idApp,← hf,← compApp,a,eq]
  refine ⟨f,fac,?_⟩
  intro f' p
  change Obj.ten c.pt Y ⟶ s.pt at f'
  obtain ⟨l,hl⟩ := curryMap e h f'
  have a : l = hc.desc t := by
    apply hc.hom_ext
    intro i
    have q : tensorMap (c.ι.app i) (𝟙 Y) ≫ f' = b i := p i
    rw [hc.fac]
    change c.ι.app i ≫ l = m i
    apply ext
    intro x
    apply e.injective
    apply LinearMap.ext
    intro y
    rw [compApp,hl,eq,← q,compApp,tmapPair,idApp]
  change f' = f
  apply tenExt
  intro x y
  rw [← hl,a,hf]

private theorem preservesL (Y : Obj d) :
    PreservesFiniteColimits ((MonoidalCategory.tensoringLeft (Obj d)).obj Y) := by
  let := preservesR Y
  refine preservesFiniteColimits_of_natIso
    (F := (MonoidalCategory.tensoringRight (Obj d)).obj Y)
    (NatIso.ofComponents (fun X => swap X Y) ?_)
  intro X Z f
  change tensorMap f (𝟙 Y) ≫ (swap Z Y).hom = (swap X Y).hom ≫ tensorMap (𝟙 Y) f
  apply tenExt
  intro x y
  simp only [compApp,tmapPair,swapPair,idApp]

private theorem ordinary (d : Base K) : Ordinary.{u} :=
  ⟨Obj d,small,ab,mon,preservesL,preservesR,actions d,coords d,⟨present d⟩,⟨plain d⟩⟩

end RealModel

theorem makeTests (hp : Pentagonal.{u}) :
    ∃ (A : Type u) (_ : SmallCategory A) (_ : Abelian A) (_ : MonoidalCategory A),
      Admissible A ∧ Nonempty (Tests A) := by
  apply ordinarySuffices hp
  obtain ⟨K,alg,p,fin,law,span,vis,univ⟩ := visibleCoefficients.{u}
  obtain ⟨aug,zeroRow,retract⟩ := augmentation law univ
  exact RealModel.ordinary (K := K) ⟨p,fin,law,span,vis,univ,aug,zeroRow,retract⟩

theorem getFibres (T : Tests C) (F : C ⥤ AbVal.{u}) [Functor.LaxMonoidal F]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hn : ∃ X : C, ¬ IsZero (F.obj X)) : Nonempty Fibres.{u} := by
  let push {X Y : C} (f : X ⟶ Y) : F.obj X →+ F.obj Y :=
    (F.map f).hom.toAddMonoidHom
  have pushComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
      push (f ≫ g) x = push g (push f x) := by
    unfold push
    rw [F.map_comp] <;> rfl
  have pushId {X : C} (x : F.obj X) : push (𝟙 X) x = x := by
    unfold push
    rw [F.map_id] <;> rfl
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have pushZero {X Y : C} (x : F.obj X) : push (0 : X ⟶ Y) x = 0 := by
    unfold push
    rw [F.map_zero] <;> rfl
  have pushAdd {X Y : C} (f g : X ⟶ Y) (x : F.obj X) :
      push (f + g) x = push f x + push g x := by
    unfold push
    rw [F.map_add] <;> rfl
  have two {X : C} (x : F.obj X) : x + x = 0 := by
    simpa only [T.two, pushZero, pushId] using (pushAdd (𝟙 X) (𝟙 X) x).symm
  have pushBit {X Y : C} (b : Bool) (f : X ⟶ Y) (x : F.obj X) :
      push (selectBit b f) x = selectBit b (push f x) := by
    cases b
    · exact pushZero x
    · rfl
  have presEpi {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} (h : Presents i p) : Epi p := by
    constructor
    intro W f g e
    have hz : i ≫ (p ≫ f) = 0 := by rw [← Category.assoc, h.1, zero_comp]
    exact (h.2 W (p ≫ f) hz).unique rfl e.symm
  have liftKer {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} (h : Presents i p)
      (y : F.obj Y) (hy : push p y = 0) : ∃ x : F.obj X, push i x = y := by
    let c := CokernelCofork.ofπ p h.1
    have hc : IsColimit c :=
      CokernelCofork.IsColimit.ofπ p h.1
        (fun b hb => (h.2 _ b hb).choose)
        (fun b hb => (h.2 _ b hb).choose_spec.1)
        (fun b hb m hm => (h.2 _ b hb).choose_spec.2 m hm)
    have hc' := CokernelCofork.mapIsColimit c hc F
    have aux (Q : AbVal.{u}) (q : F.obj Y ⟶ Q) (hq : F.map i ≫ q = 0) : q.hom y = 0 := by
      let s := CokernelCofork.ofπ q hq
      let d : F.obj Z ⟶ Q := hc'.desc s
      have hd : F.map p ≫ d = q := hc'.fac s WalkingParallelPair.one
      rw [← hd]
      change d.hom (push p y) = 0
      rw [hy, map_zero]
    -- Quotient the additive group by the range, and use its lifted integer action.
    let s : AddCon (F.obj Y) :=
      { r := fun a b => ∃ v, push i v = a - b
        iseqv := by
          constructor
          · intro a
            exact ⟨0, by rw [map_zero, sub_self]⟩
          · rintro a b ⟨v, hv⟩
            exact ⟨-v, by rw [map_neg, hv, neg_sub]⟩
          · rintro a b c ⟨v, hv⟩ ⟨w, hw⟩
            exact ⟨v + w, by rw [map_add, hv, hw, sub_add_sub_cancel]⟩
        add' := by
          rintro a b c d ⟨v, hv⟩ ⟨w, hw⟩
          exact ⟨v + w, by rw [map_add, hv, hw, sub_add_sub_comm]⟩ }
    let quo : F.obj Y →+ s.Quotient :=
      { toFun := fun a => Quotient.mk s.toSetoid a
        map_zero' := rfl
        map_add' := by intros; rfl }
    let Q : AbVal.{u} := ModuleCat.of (ULift.{u} ℤ) s.Quotient
    -- Generalize the scalar ring so that • uses the module actions on both sides.
    have linear {S : Type u} [CommRing S] {U W : Type u} [AddCommGroup U] [AddCommGroup W]
        [Module S U] [Module S W] (g : U →+ W) (a : S) (n : ℤ)
        (ha : a = (n : S)) (z : U) : g (a • z) = a • g z := by
      rw [ha, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
    let l : F.obj Y →ₗ[ULift.{u} ℤ] s.Quotient :=
      { toFun := quo
        map_add' := map_add quo
        map_smul' := by
          intro a z
          have e : a = (a.down : ULift.{u} ℤ) := by
            apply (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).injective
            rw [map_intCast, Int.cast_id] <;> rfl
          exact linear quo a a.down e z }
    let q : F.obj Y ⟶ Q := ModuleCat.ofHom l
    have hq : F.map i ≫ q = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change quo (push i x) = 0
      rw [← map_zero quo]
      exact Quotient.sound (s := s.toSetoid) (show s (push i x) 0 from ⟨x, (sub_zero _).symm⟩)
    have hy' : quo y = 0 := aux Q q hq
    rw [← map_zero quo] at hy'
    have hy'' : s y 0 := Quotient.exact (s := s.toSetoid) hy'
    change ∃ v, push i v = y - 0 at hy''
    rwa [sub_zero] at hy''
  obtain ⟨O, hO⟩ : ∃ O : C, IsZero O := ⟨_, isZero_zero C⟩
  have onto {X Y : C} (f : X ⟶ Y) (hf : Epi f) : Function.Surjective (push f) := by
    have hp : Presents f (0 : Y ⟶ O) := by
      refine ⟨by simp, ?_⟩
      intro W b hb
      refine ⟨0, ?_, fun d _ => hO.eq_of_src d 0⟩
      change (0 : Y ⟶ O) ≫ (0 : O ⟶ W) = b
      rw [zero_comp]
      exact (cancel_epi f).mp (by rw [comp_zero, hb])
    intro y
    exact liftKer hp y (pushZero y)
  have inj {X Y : C} (f : X ⟶ Y) (hf : Mono f) : Function.Injective (push f) := by
    let c := KernelFork.ofι (f := f) (0 : O ⟶ X) (by simp)
    have hc : IsLimit c := by
      refine KernelFork.IsLimit.ofι (f := f) (0 : O ⟶ X) (by simp) (fun b hb => 0) ?_ ?_
      · intro W b hb
        rw [comp_zero]
        exact (cancel_mono f).mp (by rw [zero_comp, hb])
      · intro W b hb d _
        exact hO.eq_of_tgt d 0
    have hc' := KernelFork.mapIsLimit c hc F
    have van (W : AbVal.{u}) (b : W ⟶ F.obj X) (hb : b ≫ F.map f = 0) : b = 0 := by
      let s := KernelFork.ofι b hb
      let d : W ⟶ F.obj O := hc'.lift s
      have hd : d ≫ F.map (0 : O ⟶ X) = b := hc'.fac s WalkingParallelPair.zero
      rw [F.map_zero, comp_zero] at hd
      exact hd.symm
    have test {R : Type u} [CommRing R] {A B : ModuleCat.{u} R} (g : A ⟶ B)
        (hg : ∀ (W : ModuleCat.{u} R) (b : W ⟶ A), b ≫ g = 0 → b = 0) :
        Function.Injective g.hom := by
      intro x y h
      let b : ModuleCat.of R R ⟶ A :=
        ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight (x - y))
      have hb : b ≫ g = 0 := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change g.hom (r • (x - y)) = 0
        rw [map_smul, map_sub, h, sub_self, smul_zero]
      have eq := ConcreteCategory.congr_hom (hg _ b hb) (1 : R)
      change (1 : R) • (x - y) = 0 at eq
      rw [one_smul] at eq
      exact sub_eq_zero.mp eq
    exact test (F.map f) van
  -- Evaluate the lax structure on pure tensors. Only forward structure maps are used.
  let join {X Y : C} (x : F.obj X) (y : F.obj Y) : F.obj (X ⊗ Y) :=
    (Functor.LaxMonoidal.μ F X Y).hom (TensorProduct.tmul (ULift.{u} ℤ) x y)
  let eta : F.obj (𝟙_ C) := Functor.LaxMonoidal.ε F (1 : ULift.{u} ℤ)
  have joinAddL {X Y : C} (x x' : F.obj X) (y : F.obj Y) :
      join (x + x') y = join x y + join x' y := by
    unfold join
    rw [TensorProduct.add_tmul, map_add]
  have joinAddR {X Y : C} (x : F.obj X) (y y' : F.obj Y) :
      join x (y + y') = join x y + join x y' := by
    unfold join
    rw [TensorProduct.tmul_add, map_add]
  have natural {X Y A B : C} (f : X ⟶ A) (g : Y ⟶ B) (x : F.obj X) (y : F.obj Y) :
      join (push f x) (push g y) = push (f ⊗ₘ g) (join x y) := by
    have h := ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F f g)
      (TensorProduct.tmul (ULift.{u} ℤ) x y)
    simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at h
    exact h
  -- Check coherence over a generic coefficient ring to keep the tensor actions explicit.
  have coherence {R : Type u} [CommRing R] (H : C ⥤ ModuleCat.{u} R)
      [Functor.LaxMonoidal H] :
      let j {X Y : C} (x : H.obj X) (y : H.obj Y) :=
        Functor.LaxMonoidal.μ H X Y (TensorProduct.tmul R x y)
      let e := Functor.LaxMonoidal.ε H (1 : R)
      (∀ {X Y Z : C} (x : H.obj X) (y : H.obj Y) (z : H.obj Z),
        j x (j y z) = H.map (α_ X Y Z).hom (j (j x y) z)) ∧
      (∀ {X : C} (x : H.obj X), H.map (λ_ X).hom (j e x) = x) ∧
      (∀ {X : C} (x : H.obj X), H.map (ρ_ X).hom (j x e) = x) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X Y Z x y z
      have h := ConcreteCategory.congr_hom (Functor.LaxMonoidal.associativity H X Y Z)
        (TensorProduct.tmul R (TensorProduct.tmul R x y) z)
      simp only [ModuleCat.comp_apply] at h
      exact h.symm
    · intro X x
      have h := ConcreteCategory.congr_hom (Functor.LaxMonoidal.left_unitality H X)
        (TensorProduct.tmul R (1 : R) x)
      simp only [ModuleCat.comp_apply] at h
      exact h.symm.trans (one_smul R x)
    · intro X x
      have h := ConcreteCategory.congr_hom (Functor.LaxMonoidal.right_unitality H X)
        (TensorProduct.tmul R x (1 : R))
      simp only [ModuleCat.comp_apply] at h
      exact h.symm.trans (one_smul R x)
  have joinAssoc {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
      join x (join y z) = push (α_ X Y Z).hom (join (join x y) z) :=
    (coherence F).1 x y z
  have joinL {X : C} (x : F.obj X) : push (λ_ X).hom (join eta x) = x :=
    (coherence F).2.1 x
  have joinR {X : C} (x : F.obj X) : push (ρ_ X).hom (join x eta) = x :=
    (coherence F).2.2 x
  have joinMapL {A B X : C} (f : A ⟶ B) (a : F.obj A) (x : F.obj X) :
      join (push f a) x = push (f ⊗ₘ 𝟙 X) (join a x) := by
    simpa only [pushId] using natural f (𝟙 X) a x
  have joinMapR {A B X : C} (f : A ⟶ B) (x : F.obj X) (a : F.obj A) :
      join x (push f a) = push (𝟙 X ⊗ₘ f) (join x a) := by
    simpa only [pushId] using natural (𝟙 X) f x a
  have unitK (y : F.obj T.k) : push T.mulK (join (push T.uk eta) y) = y := by
    rw [joinMapL, ← pushComp, T.lk, joinL]
  have stepEq {X : C} (t : X ⟶ X) (n : ℕ) (x : F.obj X) :
      push (steps (fun (f : X ⟶ X) => f ≫ t) n (𝟙 X)) x = steps (push t) n x := by
    induction n with
    | zero => exact pushId x
    | succ n ih => rw [steps, pushComp, ih, steps]
  -- If the residue unit vanished, the generator argument would kill every value.
  have unitNe : push T.uk eta ≠ 0 := by
    intro hu
    obtain ⟨A, hnA⟩ := hn
    apply hnA
    have van : ∀ X : C, ∀ x : F.obj X, x = 0 := by
      apply T.gen (fun X => ∀ x : F.obj X, x = 0)
      · intro y
        have h := unitK y
        rw [hu] at h
        have hz : join (0 : F.obj T.k) y = 0 := by
          simpa only [zero_add, two] using joinAddL (0 : F.obj T.k) 0 y
        rw [hz, map_zero] at h
        exact h.symm
      · intro X h x
        have e := (IsZero.iff_id_eq_zero X).mp h
        exact (pushId x).symm.trans (by rw [e, pushZero])
      · intro X Y Z i p hp hx hz y
        obtain ⟨x, ex⟩ := liftKer hp y (hz _)
        exact ex.symm.trans (by rw [hx x, map_zero])
    apply (IsZero.iff_id_eq_zero _).mpr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact van A x
  refine ⟨{
    D := fun p q => F.obj (T.D p q)
    L := F.obj T.k
    two := fun x => two x
    twoL := fun x => two x
    mul := fun {p q r} x y => push (T.m p q r) (join x y)
    addMul := ?_
    mulAdd := ?_
    assoc := ?_
    one := fun p => push (T.unit p) eta
    left := ?_
    right := ?_
    res := fun {p q} => push (T.red p q)
    onto := ?_
    unitL := push T.uk eta
    unitRes := ?_
    act := ?_
    tau := fun {p q} => push (T.t p q)
    tauMul := ?_
    mulTau := ?_
    rad := ?_
    nil := ?_
    survives := ?_
    B := fun p q => F.obj (T.B p q)
    bar := fun {p q} => push (T.bar p q)
    liftEdge := ?_
    E := fun n p q => F.obj (T.E n p q)
    twoE := fun x => two x
    inc := fun n {p q} => push (T.i n p q)
    inj := ?_
    proj := fun n {p q} => push (T.j n p q)
    prod := fun {n p q r} x y => push (T.e n p q r) (join x y)
    addProd := ?_
    prodAdd := ?_
    incProd := ?_
    prodInc := ?_
    twist := ?_
    defects := ?_ }⟩
  · intro p q r x y z
    rw [joinAddL, map_add]
  · intro p q r x y z
    rw [joinAddR, map_add]
  · intro p q r s x y z
    rw [joinMapL, ← pushComp, T.assoc, pushComp, ← joinAssoc, pushComp, ← joinMapR]
  · intro p q x
    rw [joinMapL, ← pushComp, T.lhs, joinL]
  · intro p q x
    rw [joinMapR, ← pushComp, T.rhs, joinR]
  · intro p q
    exact onto _ (presEpi (T.exactT p q))
  · intro p
    rw [← pushComp, T.unitRed]
  · intro p q r x y hx
    rw [← pushComp, T.mRed, pushComp, ← natural, hx, unitK]
  · intro p q r x y
    rw [joinMapL, ← pushComp, T.tL, pushComp]
  · intro p q r x y
    rw [joinMapR, ← pushComp, T.tR, pushComp]
  · intro p q x hx
    exact liftKer (T.exactT p q) x hx
  · intro p q x
    rw [← stepEq, T.nil, pushZero]
  · rw [← stepEq, T.top, pushComp, ← pushComp (T.unit origin), T.unitRed]
    intro h
    apply unitNe
    exact inj _ T.monoSoc (h.trans (map_zero (push T.soc)).symm)
  · intro p q
    exact onto _ (T.epiBar p q)
  · intro n p q hp
    exact inj _ (T.monoI n p q hp)
  · intro n p q r x y z
    rw [joinAddL, map_add]
  · intro n p q r x y z
    rw [joinAddR, map_add]
  · intro n p q r x y a b
    rw [natural, ← pushComp, T.iL n p q r a b, pushComp, pushComp, ← joinMapR]
  · intro n p q r x y a b
    rw [natural, ← pushComp, T.iR n p q r a b, pushComp, pushComp, ← joinMapL]
  · intro n p q r s x y z a b c
    have h := congrArg (fun g => push g (join (join x y) z)) (T.twist n p q r s a b c)
    simp only [pushAdd, pushBit, pushComp, ← natural, ← joinAssoc, stepEq] at h
    rw [h, add_comm, ← add_assoc, two, zero_add]
    cases hit n p q r s
    · exact (map_zero (push (T.i n p s))).symm
    · rfl
  · intro p q r x y z he
    let u := push (T.pair p q r) (join x y)
    let v := push (T.single p q r) z
    have hv : push (T.outD p q r) (u + v) = 0 := by
      unfold u v
      rw [map_add, ← pushComp, ← pushComp, T.pairRed, T.singleRed, pushComp,
        ← natural, he, two]
    -- One lift supplies the defects for all normals.
    obtain ⟨w, hw⟩ := liftKer (T.exactP p q r) (u + v) hv
    refine ⟨fun n => push (T.d n p q r) w, ?_, ?_⟩
    · intro n a b
      have h := congrArg (push (T.eval n p q r)) hw
      unfold u v at h
      rw [← pushComp, T.evalK n p q r a b, pushComp, map_add, ← pushComp _ (T.eval n p q r),
        ← pushComp _ (T.eval n p q r), T.evalPair n p q r a b, T.evalSingle n p q r a b,
        pushComp, ← natural] at h
      rw [h, add_left_comm, two, add_zero]
    · intro n l a b c d
      rw [← pushAdd, T.linearK n l p q r a b c d]

end Diagram

private theorem ontoMul (M : Fibres.{u}) {p q : V} (u : M.D p q)
    (hu : M.res u = M.unitL) (r : V) (x : M.D p r) : ∃ y : M.D q r, M.mul u y = x := by
  have approx (n : ℕ) (b : M.D p r) :
      ∃ (y : M.D q r) (z : M.D p r), M.mul u y = b + steps M.tau n z := by
    induction n generalizing b with
    | zero =>
      refine ⟨0, M.mul u (0 : M.D q r) + b, ?_⟩
      rw [steps, add_comm (M.mul u _), ← add_assoc, M.two, zero_add]
    | succ n ih =>
      obtain ⟨y, hy⟩ := M.onto q r (M.res b)
      have h : M.res (M.mul u y + b) = 0 := by
        rw [map_add, M.act u y hu, hy, M.twoL]
      obtain ⟨z, hz⟩ := M.rad _ h
      obtain ⟨w, c, hw⟩ := ih z
      refine ⟨y + M.tau w, c, ?_⟩
      rw [M.mulAdd, M.mulTau, hw, map_add, hz, ← add_assoc, ← add_assoc, M.two,
        zero_add]
      rfl
  obtain ⟨y, z, hy⟩ := approx 18 x
  exact ⟨y, by rw [hy, M.nil, add_zero]⟩

private theorem edgeUnit (M : Fibres.{u}) (p : V) :
    ∃ (u : M.D origin p) (v : M.D p origin),
      M.mul u v = M.one origin ∧ M.mul v u = M.one p := by
  obtain ⟨u, hu⟩ := M.onto origin p M.unitL
  obtain ⟨v, hv⟩ := ontoMul M u hu origin (M.one origin)
  have hv' : M.res v = M.unitL := by rw [← M.act u v hu, hv, M.unitRes]
  obtain ⟨w, hw⟩ := ontoMul M v hv' p (M.one p)
  have h : w = u := by
    calc
      w = M.mul (M.mul u v) w := by rw [hv, M.left]
      _ = u := by rw [M.assoc, hw, M.right]
  exact ⟨u, v, hv, h ▸ hw⟩

theorem makeFrame (M : Fibres.{u}) : Nonempty (Frame M) := by
  let u (p : V) := Classical.choose (edgeUnit M p)
  let v (p : V) := Classical.choose (Classical.choose_spec (edgeUnit M p))
  have pair (p : V) : M.mul (u p) (v p) = M.one origin :=
    (Classical.choose_spec (Classical.choose_spec (edgeUnit M p))).1
  let N (p q : V) : M.D p q →+ M.D origin origin :=
    { toFun := fun x => M.mul (M.mul (u p) x) (v q)
      map_zero' := by
        have h : M.mul (u p) (0 : M.D p q) = 0 := by
          simpa only [zero_add, M.two] using M.mulAdd (u p) (0 : M.D p q) 0
        rw [h]
        simpa only [zero_add, M.two] using M.addMul (0 : M.D origin q) 0 (v q)
      map_add' := by
        intro x y
        rw [M.mulAdd, M.addMul] }
  refine ⟨⟨fun p q => M.mul (v p) (u q), ?_, N, ?_, ?_, ?_⟩⟩
  · intro p q r
    rw [M.assoc, ← M.assoc (u q), pair, M.left]
  · intro p q r x
    change M.mul (M.mul (u p) (M.mul (M.mul (v p) (u q)) x)) (v r) = _
    rw [← M.assoc, ← M.assoc, pair, M.left]
    rfl
  · intro p q r x
    change M.mul (M.mul (u p) (M.mul x (M.mul (v q) (u r)))) (v r) = _
    rw [← M.assoc (u p), M.assoc, M.assoc (v q), pair, M.right]
    rfl
  · intro p q
    have push (n : ℕ) (x : M.D p q) :
        N p q (steps M.tau n x) = steps M.tau n (N p q x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change N p q (M.tau (steps M.tau n x)) = M.tau (steps M.tau n (N p q x))
        rw [← ih]
        change M.mul (M.mul (u p) (M.tau _)) (v q) = _
        rw [M.mulTau, M.tauMul]
        rfl
    rw [push]
    have e : N p q (M.mul (v p) (u q)) = M.one origin := by
      change M.mul (M.mul (u p) (M.mul (v p) (u q))) (v q) = _
      rw [← M.assoc, pair, M.left, pair]
    rw [e]

/- Test (3) against every compatible normal. The coefficient group can be D₀₀. -/
structure Faces (G : Type u) [AddCommGroup G] where
  two : ∀ x : G, x + x = 0
  e : G
  ne : e ≠ 0
  c : V → V → V → V → G
  linear : ∀ n m p q r : V, flat n p q → flat n q r → flat m p q → flat m q r →
    c n p q r + c m p q r = c (delta n m) p q r
  face : ∀ n p q r s : V, flat n p q → flat n q r → flat n r s →
    c n p q r + c n p q s + c n p r s + c n q r s = selectBit (hit n p q r s) e

private theorem flatTrans {n p q r : V} (hp : flat n p q) (hq : flat n q r) :
    flat n p r := by
  have aux (a b : V) : dotB n (delta a b) = (dotB n a ^^ dotB n b) := by
    have dist (x y z : Bool) : (x && (y ^^ z)) = ((x && y) ^^ (x && z)) := by
      cases x <;> rfl
    simp only [dotB, delta, dist, Bool.xor_assoc, Bool.xor_left_comm]
  have eq (a b : Bool) (h : (a ^^ b) = false) : a = b := by
    cases a <;> cases b <;> first | rfl | contradiction
  unfold flat at *
  rw [aux] at hp hq ⊢
  rw [eq _ _ hp, eq _ _ hq]
  cases dotB n r <;> rfl

private theorem fourCancel {G : Type u} [AddCommGroup G] (two : ∀ x : G, x + x = 0)
    (a b c d x : G) : ((x + c) + a) + ((x + b) + d) = a + b + c + d := by
  calc
    _ = (x + x) + (a + b + c + d) := by ac_rfl
    _ = _ := by rw [two, zero_add]

theorem makeFaces (M : Fibres.{u}) (F : Frame M) :
    Nonempty (Faces (M.D origin origin)) := by
  let x (p q : V) := Classical.choose (M.liftEdge (F.a p q))
  have bx (p q : V) : M.bar (x p q) = F.a p q := Classical.choose_spec (M.liftEdge _)
  have valid (p q r : V) : M.mul (M.bar (x p q)) (M.bar (x q r)) = M.bar (x p r) := by
    rw [bx, bx, bx, F.chain]
  let d (p q r : V) := Classical.choose (M.defects _ _ _ (valid p q r))
  have de (n p q r : V) (a : flat n p q) (b : flat n q r) :
      M.prod (M.proj n (x p q)) (M.proj n (x q r)) =
        M.proj n (x p r) + M.inc n (d p q r n) :=
    (Classical.choose_spec (M.defects _ _ _ (valid p q r))).1 n a b
  refine ⟨⟨M.two, steps M.tau 17 (M.one origin), M.survives,
    fun n p q r => F.norm p r (d p q r n), ?_, ?_⟩⟩
  · intro n m p q r a b c e
    rw [← map_add]
    exact congrArg (F.norm p r) ((Classical.choose_spec
      (M.defects _ _ _ (valid p q r))).2 n m a b c e)
  · intro n p q r s a b c
    have pr := flatTrans a b
    have qs := flatTrans b c
    have ps := flatTrans pr c
    have h := M.twist (x p q) (x q r) (x r s) a b c
    rw [de n p q r a b, de n q r s b c, M.addProd, M.prodAdd,
      de n p r s pr c, de n p q s a qs, M.incProd _ _ pr c, M.prodInc _ _ a qs,
      fourCancel M.twoE, ← map_add, ← map_add, ← map_add] at h
    have j := M.inj ps h
    rw [bx, bx, bx, F.chain, F.chain] at j
    have k := congrArg (F.norm p s) j
    rw [map_add, map_add, map_add, F.dropR, F.dropL] at k
    refine k.trans ?_
    cases hit n p q r s with
    | false => exact map_zero _
    | true => exact F.top p s

section Incidence

private def v0 : V := (false, false, false, false)
private def v1 : V := (true, false, false, false)
private def v2 : V := (false, true, false, false)
private def v3 : V := (true, true, false, false)
private def v4 : V := (false, false, true, false)
private def v5 : V := (true, false, true, false)
private def v6 : V := (false, true, true, false)
private def v7 : V := (true, true, true, false)
private def v8 : V := (false, false, false, true)
private def v9 : V := (true, false, false, true)
private def v10 : V := (false, true, false, true)
private def v11 : V := (true, true, false, true)
private def v12 : V := (false, false, true, true)
private def v13 : V := (true, false, true, true)
private def v14 : V := (false, true, true, true)
private def v15 : V := (true, true, true, true)

private theorem plusEq {G : Type u} [AddCommGroup G] {x y a b : G}
    (l : x = a) (r : y = b) : x + y = a + b := congrArg₂ (· + ·) l r

set_option maxHeartbeats 8000000 in
theorem sevenPoint {G : Type u} [AddCommGroup G] (h : Faces G) : False := by
  have trio (x y z : G) (l : x + y = z) : x + y + z = 0 := by rw [l, h.two]
  have q0 : h.c v8 v0 v2 v3 + h.c v8 v0 v2 v4 +
      h.c v8 v0 v3 v4 + h.c v8 v2 v3 v4 = h.e :=
    h.face v8 v0 v2 v3 v4 rfl rfl rfl
  have q1 : h.c v2 v0 v1 v8 + h.c v2 v0 v1 v12 +
      h.c v2 v0 v8 v12 + h.c v2 v1 v8 v12 = 0 :=
    h.face v2 v0 v1 v8 v12 rfl rfl rfl
  have q2 : h.c v10 v2 v3 v8 + h.c v10 v2 v3 v12 +
      h.c v10 v2 v8 v12 + h.c v10 v3 v8 v12 = 0 :=
    h.face v10 v2 v3 v8 v12 rfl rfl rfl
  have q3 : h.c v4 v0 v2 v3 + h.c v4 v0 v2 v8 +
      h.c v4 v0 v3 v8 + h.c v4 v2 v3 v8 = 0 :=
    h.face v4 v0 v2 v3 v8 rfl rfl rfl
  have q4 : h.c v2 v0 v1 v4 + h.c v2 v0 v1 v12 +
      h.c v2 v0 v4 v12 + h.c v2 v1 v4 v12 = 0 :=
    h.face v2 v0 v1 v4 v12 rfl rfl rfl
  have q5 : h.c v6 v2 v3 v4 + h.c v6 v2 v3 v12 +
      h.c v6 v2 v4 v12 + h.c v6 v3 v4 v12 = 0 :=
    h.face v6 v2 v3 v4 v12 rfl rfl rfl
  have q6 : h.c v12 v0 v2 v3 + h.c v12 v0 v2 v12 +
      h.c v12 v0 v3 v12 + h.c v12 v2 v3 v12 = 0 :=
    h.face v12 v0 v2 v3 v12 rfl rfl rfl
  have q7 : h.c v2 v0 v1 v4 + h.c v2 v0 v1 v8 +
      h.c v2 v0 v4 v8 + h.c v2 v1 v4 v8 = 0 :=
    h.face v2 v0 v1 v4 v8 rfl rfl rfl
  have q8 : h.c v14 v2 v3 v4 + h.c v14 v2 v3 v8 +
      h.c v14 v2 v4 v8 + h.c v14 v3 v4 v8 = 0 :=
    h.face v14 v2 v3 v4 v8 rfl rfl rfl
  have q9 : h.c v8 v0 v1 v3 + h.c v8 v0 v1 v4 +
      h.c v8 v0 v3 v4 + h.c v8 v1 v3 v4 = h.e :=
    h.face v8 v0 v1 v3 v4 rfl rfl rfl
  have q10 : h.c v1 v0 v2 v8 + h.c v1 v0 v2 v12 +
      h.c v1 v0 v8 v12 + h.c v1 v2 v8 v12 = 0 :=
    h.face v1 v0 v2 v8 v12 rfl rfl rfl
  have q11 : h.c v9 v1 v3 v8 + h.c v9 v1 v3 v12 +
      h.c v9 v1 v8 v12 + h.c v9 v3 v8 v12 = 0 :=
    h.face v9 v1 v3 v8 v12 rfl rfl rfl
  have q12 : h.c v4 v0 v1 v3 + h.c v4 v0 v1 v8 +
      h.c v4 v0 v3 v8 + h.c v4 v1 v3 v8 = 0 :=
    h.face v4 v0 v1 v3 v8 rfl rfl rfl
  have q13 : h.c v1 v0 v2 v4 + h.c v1 v0 v2 v12 +
      h.c v1 v0 v4 v12 + h.c v1 v2 v4 v12 = 0 :=
    h.face v1 v0 v2 v4 v12 rfl rfl rfl
  have q14 : h.c v5 v1 v3 v4 + h.c v5 v1 v3 v12 +
      h.c v5 v1 v4 v12 + h.c v5 v3 v4 v12 = 0 :=
    h.face v5 v1 v3 v4 v12 rfl rfl rfl
  have q15 : h.c v12 v0 v1 v3 + h.c v12 v0 v1 v12 +
      h.c v12 v0 v3 v12 + h.c v12 v1 v3 v12 = 0 :=
    h.face v12 v0 v1 v3 v12 rfl rfl rfl
  have q16 : h.c v1 v0 v2 v4 + h.c v1 v0 v2 v8 +
      h.c v1 v0 v4 v8 + h.c v1 v2 v4 v8 = 0 :=
    h.face v1 v0 v2 v4 v8 rfl rfl rfl
  have q17 : h.c v13 v1 v3 v4 + h.c v13 v1 v3 v8 +
      h.c v13 v1 v4 v8 + h.c v13 v3 v4 v8 = 0 :=
    h.face v13 v1 v3 v4 v8 rfl rfl rfl
  have q18 : h.c v8 v0 v1 v2 + h.c v8 v0 v1 v4 +
      h.c v8 v0 v2 v4 + h.c v8 v1 v2 v4 = h.e :=
    h.face v8 v0 v1 v2 v4 rfl rfl rfl
  have q19 : h.c v3 v0 v3 v8 + h.c v3 v0 v3 v12 +
      h.c v3 v0 v8 v12 + h.c v3 v3 v8 v12 = 0 :=
    h.face v3 v0 v3 v8 v12 rfl rfl rfl
  have q20 : h.c v11 v1 v2 v8 + h.c v11 v1 v2 v12 +
      h.c v11 v1 v8 v12 + h.c v11 v2 v8 v12 = 0 :=
    h.face v11 v1 v2 v8 v12 rfl rfl rfl
  have q21 : h.c v4 v0 v1 v2 + h.c v4 v0 v1 v8 +
      h.c v4 v0 v2 v8 + h.c v4 v1 v2 v8 = 0 :=
    h.face v4 v0 v1 v2 v8 rfl rfl rfl
  have q22 : h.c v3 v0 v3 v4 + h.c v3 v0 v3 v12 +
      h.c v3 v0 v4 v12 + h.c v3 v3 v4 v12 = 0 :=
    h.face v3 v0 v3 v4 v12 rfl rfl rfl
  have q23 : h.c v7 v1 v2 v4 + h.c v7 v1 v2 v12 +
      h.c v7 v1 v4 v12 + h.c v7 v2 v4 v12 = 0 :=
    h.face v7 v1 v2 v4 v12 rfl rfl rfl
  have q24 : h.c v12 v0 v1 v2 + h.c v12 v0 v1 v12 +
      h.c v12 v0 v2 v12 + h.c v12 v1 v2 v12 = 0 :=
    h.face v12 v0 v1 v2 v12 rfl rfl rfl
  have q25 : h.c v3 v0 v3 v4 + h.c v3 v0 v3 v8 +
      h.c v3 v0 v4 v8 + h.c v3 v3 v4 v8 = 0 :=
    h.face v3 v0 v3 v4 v8 rfl rfl rfl
  have q26 : h.c v15 v1 v2 v4 + h.c v15 v1 v2 v8 +
      h.c v15 v1 v4 v8 + h.c v15 v2 v4 v8 = 0 :=
    h.face v15 v1 v2 v4 v8 rfl rfl rfl
  have t0 : h.c v8 v0 v2 v3 + h.c v4 v0 v2 v3 + h.c v12 v0 v2 v3 = 0 :=
    trio _ _ _ (h.linear v8 v4 v0 v2 v3 rfl rfl rfl rfl)
  have t5 : h.c v8 v2 v3 v4 + h.c v6 v2 v3 v4 + h.c v14 v2 v3 v4 = 0 :=
    trio _ _ _ (h.linear v8 v6 v2 v3 v4 rfl rfl rfl rfl)
  have t10 : h.c v2 v0 v8 v12 + h.c v1 v0 v8 v12 + h.c v3 v0 v8 v12 = 0 :=
    trio _ _ _ (h.linear v2 v1 v0 v8 v12 rfl rfl rfl rfl)
  have t11 : h.c v2 v1 v8 v12 + h.c v9 v1 v8 v12 + h.c v11 v1 v8 v12 = 0 :=
    trio _ _ _ (h.linear v2 v9 v1 v8 v12 rfl rfl rfl rfl)
  have t12 : h.c v10 v2 v3 v8 + h.c v4 v2 v3 v8 + h.c v14 v2 v3 v8 = 0 :=
    trio _ _ _ (h.linear v10 v4 v2 v3 v8 rfl rfl rfl rfl)
  have t13 : h.c v10 v2 v3 v12 + h.c v6 v2 v3 v12 + h.c v12 v2 v3 v12 = 0 :=
    trio _ _ _ (h.linear v10 v6 v2 v3 v12 rfl rfl rfl rfl)
  have t14 : h.c v10 v2 v8 v12 + h.c v1 v2 v8 v12 + h.c v11 v2 v8 v12 = 0 :=
    trio _ _ _ (h.linear v10 v1 v2 v8 v12 rfl rfl rfl rfl)
  have t15 : h.c v10 v3 v8 v12 + h.c v9 v3 v8 v12 + h.c v3 v3 v8 v12 = 0 :=
    trio _ _ _ (h.linear v10 v9 v3 v8 v12 rfl rfl rfl rfl)
  have t22 : h.c v2 v0 v4 v12 + h.c v1 v0 v4 v12 + h.c v3 v0 v4 v12 = 0 :=
    trio _ _ _ (h.linear v2 v1 v0 v4 v12 rfl rfl rfl rfl)
  have t23 : h.c v2 v1 v4 v12 + h.c v5 v1 v4 v12 + h.c v7 v1 v4 v12 = 0 :=
    trio _ _ _ (h.linear v2 v5 v1 v4 v12 rfl rfl rfl rfl)
  have t24 : h.c v6 v2 v4 v12 + h.c v1 v2 v4 v12 + h.c v7 v2 v4 v12 = 0 :=
    trio _ _ _ (h.linear v6 v1 v2 v4 v12 rfl rfl rfl rfl)
  have t25 : h.c v6 v3 v4 v12 + h.c v5 v3 v4 v12 + h.c v3 v3 v4 v12 = 0 :=
    trio _ _ _ (h.linear v6 v5 v3 v4 v12 rfl rfl rfl rfl)
  have t30 : h.c v2 v0 v4 v8 + h.c v1 v0 v4 v8 + h.c v3 v0 v4 v8 = 0 :=
    trio _ _ _ (h.linear v2 v1 v0 v4 v8 rfl rfl rfl rfl)
  have t31 : h.c v2 v1 v4 v8 + h.c v13 v1 v4 v8 + h.c v15 v1 v4 v8 = 0 :=
    trio _ _ _ (h.linear v2 v13 v1 v4 v8 rfl rfl rfl rfl)
  have t32 : h.c v14 v2 v4 v8 + h.c v1 v2 v4 v8 + h.c v15 v2 v4 v8 = 0 :=
    trio _ _ _ (h.linear v14 v1 v2 v4 v8 rfl rfl rfl rfl)
  have t33 : h.c v14 v3 v4 v8 + h.c v13 v3 v4 v8 + h.c v3 v3 v4 v8 = 0 :=
    trio _ _ _ (h.linear v14 v13 v3 v4 v8 rfl rfl rfl rfl)
  have t34 : h.c v8 v0 v1 v3 + h.c v4 v0 v1 v3 + h.c v12 v0 v1 v3 = 0 :=
    trio _ _ _ (h.linear v8 v4 v0 v1 v3 rfl rfl rfl rfl)
  have t35 : h.c v8 v1 v3 v4 + h.c v5 v1 v3 v4 + h.c v13 v1 v3 v4 = 0 :=
    trio _ _ _ (h.linear v8 v5 v1 v3 v4 rfl rfl rfl rfl)
  have t36 : h.c v9 v1 v3 v8 + h.c v4 v1 v3 v8 + h.c v13 v1 v3 v8 = 0 :=
    trio _ _ _ (h.linear v9 v4 v1 v3 v8 rfl rfl rfl rfl)
  have t37 : h.c v9 v1 v3 v12 + h.c v5 v1 v3 v12 + h.c v12 v1 v3 v12 = 0 :=
    trio _ _ _ (h.linear v9 v5 v1 v3 v12 rfl rfl rfl rfl)
  have t38 : h.c v8 v0 v1 v2 + h.c v4 v0 v1 v2 + h.c v12 v0 v1 v2 = 0 :=
    trio _ _ _ (h.linear v8 v4 v0 v1 v2 rfl rfl rfl rfl)
  have t39 : h.c v8 v1 v2 v4 + h.c v7 v1 v2 v4 + h.c v15 v1 v2 v4 = 0 :=
    trio _ _ _ (h.linear v8 v7 v1 v2 v4 rfl rfl rfl rfl)
  have t40 : h.c v11 v1 v2 v8 + h.c v4 v1 v2 v8 + h.c v15 v1 v2 v8 = 0 :=
    trio _ _ _ (h.linear v11 v4 v1 v2 v8 rfl rfl rfl rfl)
  have t41 : h.c v11 v1 v2 v12 + h.c v7 v1 v2 v12 + h.c v12 v1 v2 v12 = 0 :=
    trio _ _ _ (h.linear v11 v7 v1 v2 v12 rfl rfl rfl rfl)
  have rows :=
    (plusEq (plusEq (plusEq (plusEq q0 (plusEq q1 q2))
          (plusEq q3 (plusEq q4 q5)))
        (plusEq (plusEq q6 (plusEq q7 q8))
          (plusEq (plusEq q9 q10) (plusEq q11 q12))))
      (plusEq (plusEq (plusEq q13 (plusEq q14 q15))
          (plusEq (plusEq q16 q17) (plusEq q18 q19)))
        (plusEq (plusEq q20 (plusEq q21 q22))
          (plusEq (plusEq q23 q24) (plusEq q25 q26)))))
  have cols :=
    (plusEq (plusEq (plusEq (plusEq (plusEq t0 (h.two (h.c v8 v0 v2 v4))) (plusEq (h.two (h.c v1 v0 v2 v4)) (plusEq (h.two (h.c v8 v0 v3 v4)) (h.two (h.c v3 v0 v3 v4)))))
          (plusEq (plusEq t5 (h.two (h.c v2 v0 v1 v8))) (plusEq (h.two (h.c v4 v0 v1 v8)) (plusEq (h.two (h.c v2 v0 v1 v12)) (h.two (h.c v12 v0 v1 v12))))))
        (plusEq (plusEq (plusEq t10 t11) (plusEq t12 (plusEq t13 t14)))
          (plusEq (plusEq t15 (plusEq (h.two (h.c v4 v0 v2 v8)) (h.two (h.c v1 v0 v2 v8)))) (plusEq (h.two (h.c v4 v0 v3 v8)) (plusEq (h.two (h.c v3 v0 v3 v8)) (h.two (h.c v2 v0 v1 v4)))))))
      (plusEq (plusEq (plusEq (plusEq (h.two (h.c v8 v0 v1 v4)) t22) (plusEq t23 (plusEq t24 t25)))
          (plusEq (plusEq (h.two (h.c v12 v0 v2 v12)) (h.two (h.c v1 v0 v2 v12))) (plusEq (h.two (h.c v12 v0 v3 v12)) (plusEq (h.two (h.c v3 v0 v3 v12)) t30))))
        (plusEq (plusEq (plusEq t31 t32) (plusEq t33 (plusEq t34 t35)))
          (plusEq (plusEq t36 (plusEq t37 t38)) (plusEq t39 (plusEq t40 t41))))))
  conv_rhs at rows => simp only [add_zero, zero_add, h.two]
  conv_rhs at cols => simp only [add_zero]
  apply h.ne
  refine rows.symm.trans (Eq.trans ?_ cols)
  ac_rfl

end Incidence

theorem not_main : ¬ (type_of% @main.{u}) := by
  intro h
  obtain ⟨A, cat, ab, mon, ⟨nz, l, r⟩, ⟨T⟩⟩ := makeTests.{u} twistPentagon.{u}
  obtain ⟨F, ⟨lax⟩, lim, colim, hn⟩ := h A nz l r
  obtain ⟨M⟩ := getFibres T F hn
  obtain ⟨U⟩ := makeFrame M
  obtain ⟨S⟩ := makeFaces M U
  exact sevenPoint S

end OMA.S_mo_436170
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436170.main) := OMA.S_mo_436170.not_main
