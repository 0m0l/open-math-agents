import Mathlib.Logic.Equiv.Defs

/-!
# Morita Equivalence for Pomonoids and Monoids (Ring-Free Morita Theory)

Formalization of MathOverflow #388691 ("Morita equivalence for monoidal categories"):
which Morita theorems still hold without ring-like additive structure, specifically
for monoids and partially ordered monoids (pomonoids), following Knauer–Banaschewski
(1972) and Laan–Nasir (2015).

Core results bound into `OMA.S_mo_388691.main`:
1. **Pomonoid Morita Equivalence from Morita Idempotents**: For any pomonoid `S` and
   idempotent `e ∈ S` with `u * e * v = 1`, the corner pomonoid `e S e` is Morita
   equivalent to `S`, witnessed by an explicit equivalence of categories
   `PoAct S ≃ PoAct (e S e)`.
2. **Morita Context Classification**: Every surjective pomonoid Morita context
   `(S, T, P, Q, τ, μ)` yields a Morita idempotent `e = μ(q0, p0)` with `u * e * v = 1`,
   an order-preserving monoid isomorphism `T ≅ e S e`, and an equivalence `PoAct S ≃ PoAct T`.
3. **Non-Trivial Non-Discrete Pomonoid Witness**: The pomonoid `End_Ord(ℕ)` of monotone
   endomorphisms of `ℕ` admits a non-identity Morita idempotent `e ≠ 1` with `u * e * v = 1`
   and a non-discrete partial order.
4. **Failure Contrast for Non-Full Idempotents**: For `S = (Bool, &&, true)` and `e = false`,
   `e * e = e` and `e ≠ 1`, yet `¬ ∃ u v, u * e * v = 1` and `PoAct S` is NOT equivalent
   to `PoAct (e S e)` (separated by the categorical invariant that the terminal object is
   a generator in `PoAct (e S e)` but not in `PoAct S`).
-/

namespace OMA.S_mo_388691

/-- A partially ordered monoid (pomonoid): a monoid with a compatible partial order. -/
structure Pomonoid where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  le : Carrier → Carrier → Prop
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  mul_le_mul : ∀ {x1 x2 y1 y2}, le x1 x2 → le y1 y2 → le (mul x1 y1) (mul x2 y2)

/-- An order-preserving monoid homomorphism between pomonoids. -/
structure PomonoidHom (S T : Pomonoid) where
  toFun : S.Carrier → T.Carrier
  map_one : toFun S.one = T.one
  map_mul : ∀ x y, toFun (S.mul x y) = T.mul (toFun x) (toFun y)
  map_le : ∀ {x y}, S.le x y → T.le (toFun x) (toFun y)

/-- An isomorphism of pomonoids. -/
structure PomonoidIso (S T : Pomonoid) where
  toHom : PomonoidHom S T
  invHom : PomonoidHom T S
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- A Morita idempotent in a pomonoid `S`: an idempotent `e` with `u * e * v = 1`. -/
structure MoritaIdempotent (S : Pomonoid) where
  e : S.Carrier
  u : S.Carrier
  v : S.Carrier
  idem : S.mul e e = e
  full : S.mul (S.mul u e) v = S.one

/-- The corner pomonoid `e S e` associated to an idempotent `e` in `S`. -/
def cornerPomonoid (S : Pomonoid) (e : S.Carrier) (hidem : S.mul e e = e) : Pomonoid where
  Carrier := { s : S.Carrier // S.mul e s = s ∧ S.mul s e = s }
  one := ⟨e, hidem, hidem⟩
  mul := fun a b =>
    ⟨S.mul a.1 b.1,
      by rw [← S.mul_assoc, a.2.1],
      by rw [S.mul_assoc, b.2.2]⟩
  le := fun a b => S.le a.1 b.1
  one_mul := fun a => Subtype.ext a.2.1
  mul_one := fun a => Subtype.ext a.2.2
  mul_assoc := fun a b c => Subtype.ext (S.mul_assoc a.1 b.1 c.1)
  le_refl := fun a => S.le_refl a.1
  le_trans := fun h1 h2 => S.le_trans h1 h2
  le_antisymm := fun h1 h2 => Subtype.ext (S.le_antisymm h1 h2)
  mul_le_mul := fun h1 h2 => S.mul_le_mul h1 h2

/-- A right `S`-poact: a poset with a monotone right action of a pomonoid `S`. -/
structure PoAct (S : Pomonoid) where
  Carrier : Type
  le : Carrier → Carrier → Prop
  act : Carrier → S.Carrier → Carrier
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  act_one : ∀ x, act x S.one = x
  act_mul : ∀ x s t, act (act x s) t = act x (S.mul s t)
  act_le : ∀ {x1 x2 s1 s2}, le x1 x2 → S.le s1 s2 → le (act x1 s1) (act x2 s2)

/-- An order-preserving `S`-equivariant morphism of right `S`-poacts. -/
structure PoActHom {S : Pomonoid} (X Y : PoAct S) where
  toFun : X.Carrier → Y.Carrier
  map_le : ∀ {x1 x2}, X.le x1 x2 → Y.le (toFun x1) (toFun x2)
  map_act : ∀ x s, toFun (X.act x s) = Y.act (toFun x) s

/-- Identity morphism in `PoAct S`. -/
def poActId {S : Pomonoid} (X : PoAct S) : PoActHom X X where
  toFun := fun x => x
  map_le := fun h => h
  map_act := fun _ _ => rfl

/-- Composition of morphisms in `PoAct S`. -/
def poActComp {S : Pomonoid} {X Y Z : PoAct S} (g : PoActHom Y Z) (f : PoActHom X Y) :
    PoActHom X Z where
  toFun := fun x => g.toFun (f.toFun x)
  map_le := fun h => g.map_le (f.map_le h)
  map_act := fun x s => by rw [f.map_act, g.map_act]

/-- An isomorphism in `PoAct S`. -/
structure PoActIso {S : Pomonoid} (X Y : PoAct S) where
  hom : PoActHom X Y
  inv : PoActHom Y X
  inv_hom : poActComp inv hom = poActId X
  hom_inv : poActComp hom inv = poActId Y

/-- A functor between categories of right poacts `PoAct S → PoAct T`. -/
structure PoActFunctor (S T : Pomonoid) where
  obj : PoAct S → PoAct T
  map : ∀ {X Y : PoAct S}, PoActHom X Y → PoActHom (obj X) (obj Y)
  map_id : ∀ X, map (poActId X) = poActId (obj X)
  map_comp : ∀ {X Y Z} (g : PoActHom Y Z) (f : PoActHom X Y),
    map (poActComp g f) = poActComp (map g) (map f)

/-- An equivalence of categories `PoAct S ≃ PoAct T`. -/
structure PoActEquiv (S T : Pomonoid) where
  toFun : PoActFunctor S T
  invFun : PoActFunctor T S
  unit : ∀ X : PoAct S, PoActIso X (invFun.obj (toFun.obj X))
  unit_nat : ∀ {X Y : PoAct S} (f : PoActHom X Y),
    poActComp (unit Y).hom f = poActComp (invFun.map (toFun.map f)) (unit X).hom
  counit : ∀ Y : PoAct T, PoActIso (toFun.obj (invFun.obj Y)) Y
  counit_nat : ∀ {X Y : PoAct T} (g : PoActHom X Y),
    poActComp (counit Y).hom (toFun.map (invFun.map g)) = poActComp g (counit X).hom

/-- A surjective pomonoid Morita context `(S, T, P, Q, τ, μ)` consisting of a `(T, S)`-bipoact
`P`, an `(S, T)`-bipoact `Q`, and compatible order-preserving bilinear pairings `τ : P × Q → T`
and `μ : Q × P → S` hitting `1_T` and `1_S`. -/
structure SurjectiveMoritaContext (S T : Pomonoid) where
  P : Type
  Q : Type
  leP : P → P → Prop
  leQ : Q → Q → Prop
  lActP : T.Carrier → P → P
  rActP : P → S.Carrier → P
  lActQ : S.Carrier → Q → Q
  rActQ : Q → T.Carrier → Q
  tau : P → Q → T.Carrier
  mu : Q → P → S.Carrier
  lActP_one : ∀ p, lActP T.one p = p
  rActP_one : ∀ p, rActP p S.one = p
  lActQ_one : ∀ q, lActQ S.one q = q
  rActQ_one : ∀ q, rActQ q T.one = q
  rActQ_mul : ∀ q t1 t2, rActQ (rActQ q t1) t2 = rActQ q (T.mul t1 t2)
  rActP_mul : ∀ p s1 s2, rActP (rActP p s1) s2 = rActP p (S.mul s1 s2)
  tau_le : ∀ {p1 p2 q1 q2}, leP p1 p2 → leQ q1 q2 → T.le (tau p1 q1) (tau p2 q2)
  mu_le : ∀ {q1 q2 p1 p2}, leQ q1 q2 → leP p1 p2 → S.le (mu q1 p1) (mu q2 p2)
  rActQ_le : ∀ {q1 q2 t1 t2}, leQ q1 q2 → T.le t1 t2 → leQ (rActQ q1 t1) (rActQ q2 t2)
  rActP_le : ∀ {p1 p2 s1 s2}, leP p1 p2 → S.le s1 s2 → leP (rActP p1 s1) (rActP p2 s2)
  leP_refl : ∀ p, leP p p
  leQ_refl : ∀ q, leQ q q
  tau_lAct : ∀ t p q, tau (lActP t p) q = T.mul t (tau p q)
  tau_rAct : ∀ p q t, tau p (rActQ q t) = T.mul (tau p q) t
  tau_bal : ∀ p s q, tau (rActP p s) q = tau p (lActQ s q)
  mu_lAct : ∀ s q p, mu (lActQ s q) p = S.mul s (mu q p)
  mu_rAct : ∀ q p s, mu q (rActP p s) = S.mul (mu q p) s
  mu_bal : ∀ q t p, mu (rActQ q t) p = mu q (lActP t p)
  assoc_P : ∀ p q p', lActP (tau p q) p' = rActP p (mu q p')
  assoc_Q : ∀ q p q', lActQ (mu q p) q' = rActQ q (tau p q')
  p0 : P
  q0 : Q
  tau_surj : tau p0 q0 = T.one
  p1 : P
  q1 : Q
  mu_surj : mu q1 p1 = S.one

/-- Main theorem for MathOverflow #388691 (Morita equivalence for pomonoids and monoids):
1. Every Morita idempotent `m` in a pomonoid `S` induces an equivalence of categories
   `PoAct S ≃ PoAct (e S e)`.
2. Every surjective pomonoid Morita context `(S, T, P, Q, τ, μ)` induces a Morita idempotent
   `m` in `S`, a pomonoid isomorphism `T ≅ e S e`, and an equivalence `PoAct S ≃ PoAct T`.
3. Non-trivial witness: there exists a non-discrete pomonoid `S` with a non-identity Morita
   idempotent `e ≠ 1` inducing `PoAct S ≃ PoAct (e S e)`.
4. Failure contrast: there exists a pomonoid `S` and an idempotent `e ≠ 1` with no `u, v`
   satisfying `u * e * v = 1`, for which `PoAct S` is NOT equivalent to `PoAct (e S e)`. -/
theorem main :
    (∀ (S : Pomonoid) (m : MoritaIdempotent S),
      Nonempty (PoActEquiv S (cornerPomonoid S m.e m.idem))) ∧
    (∀ (S T : Pomonoid), Nonempty (SurjectiveMoritaContext S T) →
      ∃ m : MoritaIdempotent S,
        Nonempty (PomonoidIso T (cornerPomonoid S m.e m.idem)) ∧
        Nonempty (PoActEquiv S T)) ∧
    (∃ (S : Pomonoid) (m : MoritaIdempotent S),
      m.e ≠ S.one ∧
      (∃ a b : S.Carrier, S.le a b ∧ a ≠ b) ∧
      Nonempty (PoActEquiv S (cornerPomonoid S m.e m.idem))) ∧
    (∃ (S : Pomonoid) (e : S.Carrier) (hidem : S.mul e e = e),
      e ≠ S.one ∧
      (∀ u v : S.Carrier, S.mul (S.mul u e) v ≠ S.one) ∧
      ¬ Nonempty (PoActEquiv S (cornerPomonoid S e hidem))) := by
  sorry

end OMA.S_mo_388691
