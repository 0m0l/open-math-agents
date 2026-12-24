import Mathlib.Logic.Basic

namespace OMA.S_mo_227339

/-- Abstract group structure modeling the absolute Galois group Gal(Kbar / K) of a global field. -/
structure GaloisGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_one : ∀ g, mul g one = g
  one_mul : ∀ g, mul one g = g
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)

/-- A quadratic character chi : G -> {+1, -1}, encoded as a homomorphism G -> Bool
where false represents +1 and true represents -1. -/
structure QuadChar (G : GaloisGroup) where
  val : G.Carrier → Bool
  map_one : val G.one = false
  map_mul : ∀ g h, val (G.mul g h) = xor (val g) (val h)

/-- The trivial quadratic character (identically +1). -/
def QuadChar.triv (G : GaloisGroup) : QuadChar G where
  val := fun _ => false
  map_one := rfl
  map_mul := fun _ _ => rfl

/-- Pointwise product of two quadratic characters. -/
def QuadChar.mul {G : GaloisGroup} (χ₁ χ₂ : QuadChar G) : QuadChar G where
  val := fun g => xor (χ₁.val g) (χ₂.val g)
  map_one := by rw [χ₁.map_one, χ₂.map_one]; rfl
  map_mul := fun g h => by
    rw [χ₁.map_mul, χ₂.map_mul]
    cases χ₁.val g <;> cases χ₁.val h <;> cases χ₂.val g <;> cases χ₂.val h <;> rfl

/-- An abelian group with a compatible Galois action (modeling lattices X or semi-abelian
varieties G(Kbar) in a Deligne 1-motive). -/
structure GaloisAbModule (G : GaloisGroup) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  neg_zero : neg zero = zero
  neg_neg : ∀ x, neg (neg x) = x
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_zero : ∀ g, act g zero = zero
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)
  act_neg : ∀ g x, act g (neg x) = neg (act g x)

/-- A G-equivariant group homomorphism between Galois abelian modules. -/
structure GaloisAbHom {G : GaloisGroup} (M N : GaloisAbModule G) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (M.neg x) = N.neg (toFun x)
  map_act : ∀ g x, toFun (M.act g x) = N.act g (toFun x)

/-- Identity homomorphism of Galois abelian modules. -/
def GaloisAbHom.id {G : GaloisGroup} (M : GaloisAbModule G) : GaloisAbHom M M where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

/-- Composition of homomorphisms of Galois abelian modules. -/
def GaloisAbHom.comp {G : GaloisGroup} {M N P : GaloisAbModule G}
    (f : GaloisAbHom N P) (g : GaloisAbHom M N) : GaloisAbHom M P where
  toFun := fun x => f.toFun (g.toFun x)
  map_zero := by rw [g.map_zero, f.map_zero]
  map_add := fun x y => by rw [g.map_add, f.map_add]
  map_neg := fun x => by rw [g.map_neg, f.map_neg]
  map_act := fun σ x => by rw [g.map_act, f.map_act]

/-- A Deligne 1-motive M = [u : X -> A] over K, consisting of a Galois lattice X,
a semi-abelian Galois module A, and a Galois-equivariant homomorphism u : X -> A. -/
structure OneMotive (G : GaloisGroup) where
  X : GaloisAbModule G
  A : GaloisAbModule G
  u : GaloisAbHom X A

/-- A morphism of Deligne 1-motives [u : X -> A] -> [v : Y -> B]. -/
structure OneMotiveHom {G : GaloisGroup} (M N : OneMotive G) where
  onX : GaloisAbHom M.X N.X
  onA : GaloisAbHom M.A N.A
  comm : ∀ x, onA.toFun (M.u.toFun x) = N.u.toFun (onX.toFun x)

/-- Identity morphism of a Deligne 1-motive. -/
def OneMotiveHom.id {G : GaloisGroup} (M : OneMotive G) : OneMotiveHom M M where
  onX := GaloisAbHom.id M.X
  onA := GaloisAbHom.id M.A
  comm := fun _ => rfl

/-- Composition of morphisms of Deligne 1-motives. -/
def OneMotiveHom.comp {G : GaloisGroup} {M N P : OneMotive G}
    (ψ : OneMotiveHom N P) (φ : OneMotiveHom M N) : OneMotiveHom M P where
  onX := GaloisAbHom.comp ψ.onX φ.onX
  onA := GaloisAbHom.comp ψ.onA φ.onA
  comm := fun x => by
    change ψ.onA.toFun (φ.onA.toFun (M.u.toFun x)) = P.u.toFun (ψ.onX.toFun (φ.onX.toFun x))
    rw [φ.comm, ψ.comm]

/-- Quadratic twist A^chi of a Galois abelian module by a quadratic character chi:
same underlying abelian group, with Galois action g *_chi x = chi(g) * (g * x). -/
def twistAbModule {G : GaloisGroup} (χ : QuadChar G) (M : GaloisAbModule G) : GaloisAbModule G where
  Carrier := M.Carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_neg := M.add_neg
  neg_zero := M.neg_zero
  neg_neg := M.neg_neg
  neg_add := M.neg_add
  act := fun g x => match χ.val g with | true => M.neg (M.act g x) | false => M.act g x
  act_one := fun x => by rw [χ.map_one]; exact M.act_one x
  act_mul := fun g h x => by
    rw [χ.map_mul]
    cases χ.val g <;> cases χ.val h <;>
      dsimp only [xor] <;> simp only [M.act_mul, M.act_neg, M.neg_neg] <;> rfl
  act_zero := fun g => by
    cases χ.val g <;> simp only [M.act_zero, M.neg_zero]
  act_add := fun g x y => by
    cases χ.val g <;> simp only [M.act_add, M.neg_add]
  act_neg := fun g x => by
    cases χ.val g <;> simp only [M.act_neg]

/-- Quadratic twist of a Galois abelian module homomorphism (same underlying map). -/
def twistAbHom {G : GaloisGroup} (χ : QuadChar G) {M N : GaloisAbModule G}
    (f : GaloisAbHom M N) : GaloisAbHom (twistAbModule χ M) (twistAbModule χ N) where
  toFun := f.toFun
  map_zero := f.map_zero
  map_add := f.map_add
  map_neg := f.map_neg
  map_act := fun g x => by
    change f.toFun (match χ.val g with | true => M.neg (M.act g x) | false => M.act g x) =
      match χ.val g with | true => N.neg (N.act g (f.toFun x)) | false => N.act g (f.toFun x)
    cases χ.val g
    · exact f.map_act g x
    · exact (f.map_neg (M.act g x)).trans (congrArg N.neg (f.map_act g x))

/-- Quadratic twist M^chi = [u : X^chi -> A^chi] of a Deligne 1-motive M = [u : X -> A]. -/
def twistOneMotive {G : GaloisGroup} (χ : QuadChar G) (M : OneMotive G) : OneMotive G where
  X := twistAbModule χ M.X
  A := twistAbModule χ M.A
  u := twistAbHom χ M.u

/-- Quadratic twist of a morphism of Deligne 1-motives. -/
def twistOneMotiveHom {G : GaloisGroup} (χ : QuadChar G) {M N : OneMotive G}
    (φ : OneMotiveHom M N) : OneMotiveHom (twistOneMotive χ M) (twistOneMotive χ N) where
  onX := twistAbHom χ φ.onX
  onA := twistAbHom χ φ.onA
  comm := φ.comm

/-- Properties of quadratic twists of Deligne 1-motives over a global field:
1. Functoriality: twisting by chi preserves identity and composition of 1-motive morphisms;
2. Character-product and involution laws: M^1 = M, (M^{chi1})^{chi2} = M^{chi1 * chi2},
   and (M^chi)^chi = M;
3. Trivialization over ker(chi) (the quadratic extension L/K): for g in ker(chi), the twisted
   Galois actions on X^chi and A^chi coincide with those on X and A;
4. 2-torsion Galois invariance: on 2-torsion elements of A or X, the twisted Galois action
   coincides with the original Galois action (generalizing E[2] ~= E^chi[2]). -/
theorem main :
    (∀ (G : GaloisGroup) (χ : QuadChar G) (M : OneMotive G),
      twistOneMotiveHom χ (OneMotiveHom.id M) = OneMotiveHom.id (twistOneMotive χ M)) ∧
    (∀ (G : GaloisGroup) (χ : QuadChar G) {M N P : OneMotive G}
      (ψ : OneMotiveHom N P) (φ : OneMotiveHom M N),
      twistOneMotiveHom χ (OneMotiveHom.comp ψ φ) =
        OneMotiveHom.comp (twistOneMotiveHom χ ψ) (twistOneMotiveHom χ φ)) ∧
    (∀ (G : GaloisGroup) (M : OneMotive G),
      twistOneMotive (QuadChar.triv G) M = M) ∧
    (∀ (G : GaloisGroup) (χ₁ χ₂ : QuadChar G) (M : OneMotive G),
      twistOneMotive χ₂ (twistOneMotive χ₁ M) = twistOneMotive (QuadChar.mul χ₁ χ₂) M) ∧
    (∀ (G : GaloisGroup) (χ : QuadChar G) (M : OneMotive G),
      twistOneMotive χ (twistOneMotive χ M) = M) ∧
    (∀ (G : GaloisGroup) (χ : QuadChar G) (M : OneMotive G) (g : G.Carrier),
      χ.val g = false →
        (∀ x, (twistOneMotive χ M).X.act g x = M.X.act g x) ∧
        (∀ a, (twistOneMotive χ M).A.act g a = M.A.act g a)) ∧
    (∀ (G : GaloisGroup) (χ : QuadChar G) (M : OneMotive G) (g : G.Carrier),
      (∀ a, M.A.add a a = M.A.zero → (twistOneMotive χ M).A.act g a = M.A.act g a) ∧
      (∀ x, M.X.add x x = M.X.zero → (twistOneMotive χ M).X.act g x = M.X.act g x)) := by
  sorry

end OMA.S_mo_227339
