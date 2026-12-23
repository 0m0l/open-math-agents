import Mathlib.Logic.Basic

namespace OMA.S_mo_254433

/-- Abstract group structure modeling the absolute Galois group Gal(Kbar / K) of a p-adic field. -/
structure GaloisGroup where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_one : ∀ g, mul g one = g
  one_mul : ∀ g, mul one g = g
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)

/-- An abelian group equipped with a compatible action of the Galois group G. -/
structure GaloisAbModule (G : GaloisGroup) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)
  act_zero : ∀ g, act g zero = zero
  act_add : ∀ g x y, act g (add x y) = add (act g x) (act g y)

/-- Natural-number scalar multiplication n * x in a Galois abelian module. -/
def nsmul {G : GaloisGroup} (M : GaloisAbModule G) : Nat → M.Carrier → M.Carrier
  | 0, _ => M.zero
  | n + 1, x => M.add (nsmul M n x) x

/-- A G-equivariant group homomorphism between Galois abelian modules. -/
structure GaloisAbHom {G : GaloisGroup} (M N : GaloisAbModule G) where
  toFun : M.Carrier → N.Carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_act : ∀ g x, toFun (M.act g x) = N.act g (toFun x)

/-- Identity homomorphism of Galois abelian modules. -/
def GaloisAbHom.id {G : GaloisGroup} (M : GaloisAbModule G) : GaloisAbHom M M where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_act := fun _ _ => rfl

/-- Composition of homomorphisms of Galois abelian modules. -/
def GaloisAbHom.comp {G : GaloisGroup} {M N P : GaloisAbModule G}
    (f : GaloisAbHom N P) (g : GaloisAbHom M N) : GaloisAbHom M P where
  toFun := fun x => f.toFun (g.toFun x)
  map_zero := by rw [g.map_zero, f.map_zero]
  map_add := fun x y => by rw [g.map_add, f.map_add]
  map_act := fun σ x => by rw [g.map_act, f.map_act]

/-- An isomorphism of Galois abelian modules. -/
structure GaloisAbIso {G : GaloisGroup} (M N : GaloisAbModule G) where
  toHom : GaloisAbHom M N
  invHom : GaloisAbHom N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- An etale p-divisible group over a characteristic-0 field (such as Q_p),
encoded by its Galois modules of Kbar-points A_n = G_n(Kbar) with transition maps
incl_n : A_n -> A_{n+1} and proj_n : A_{n+1} -> A_n satisfying incl_n(proj_n(x)) = p * x. -/
structure EtalePDivGroup (G : GaloisGroup) (p : Nat) where
  level : Nat → GaloisAbModule G
  incl : ∀ n, GaloisAbHom (level n) (level (n + 1))
  proj : ∀ n, GaloisAbHom (level (n + 1)) (level n)
  incl_inj : ∀ n x y, (incl n).toFun x = (incl n).toFun y → x = y
  incl_proj : ∀ n x, (incl n).toFun ((proj n).toFun x) = nsmul (level (n + 1)) p x
  killed_by_pow : ∀ n x, nsmul (level n) (p ^ n) x = (level n).zero

/-- A morphism of etale p-divisible groups over K. -/
structure PDivHom {G : GaloisGroup} {p : Nat} (A B : EtalePDivGroup G p) where
  atLevel : ∀ n, GaloisAbHom (A.level n) (B.level n)
  comm_proj : ∀ n x,
    (atLevel n).toFun ((A.proj n).toFun x) = (B.proj n).toFun ((atLevel (n + 1)).toFun x)

/-- Identity morphism of an etale p-divisible group. -/
def PDivHom.id {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) : PDivHom A A where
  atLevel := fun n => GaloisAbHom.id (A.level n)
  comm_proj := fun _ _ => rfl

/-- Composition of morphisms of etale p-divisible groups. -/
def PDivHom.comp {G : GaloisGroup} {p : Nat} {A B C : EtalePDivGroup G p}
    (ψ : PDivHom B C) (φ : PDivHom A B) : PDivHom A C where
  atLevel := fun n => GaloisAbHom.comp (ψ.atLevel n) (φ.atLevel n)
  comm_proj := fun n x => by
    change (ψ.atLevel n).toFun ((φ.atLevel n).toFun ((A.proj n).toFun x)) = _
    rw [φ.comm_proj, ψ.comm_proj]
    rfl

/-- An isomorphism of etale p-divisible groups. -/
structure PDivIso {G : GaloisGroup} {p : Nat} (A B : EtalePDivGroup G p) where
  toHom : PDivHom A B
  invHom : PDivHom B A
  left_inv : ∀ n x, (invHom.atLevel n).toFun ((toHom.atLevel n).toFun x) = x
  right_inv : ∀ n y, (toHom.atLevel n).toFun ((invHom.atLevel n).toFun y) = y

/-- The Tate module T_p(A) = lim_{<-} A_n as a Galois abelian module. -/
def tateModule {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) : GaloisAbModule G where
  Carrier := { s : ∀ n, (A.level n).Carrier // ∀ n, (A.proj n).toFun (s (n + 1)) = s n }
  zero := ⟨fun n => (A.level n).zero, fun n => (A.proj n).map_zero⟩
  add := fun x y =>
    ⟨fun n => (A.level n).add (x.1 n) (y.1 n),
     fun n => by rw [(A.proj n).map_add, x.2 n, y.2 n]⟩
  neg := fun x =>
    ⟨fun n => (A.level n).neg (x.1 n),
     fun n => by
       have h0 : (A.level n).add ((A.proj n).toFun (x.1 (n + 1)))
           ((A.proj n).toFun ((A.level (n + 1)).neg (x.1 (n + 1)))) = (A.level n).zero := by
         rw [← (A.proj n).map_add, (A.level (n + 1)).add_neg, (A.proj n).map_zero]
       rw [x.2 n] at h0
       have h1 := congrArg ((A.level n).add ((A.level n).neg (x.1 n))) h0
       rw [← (A.level n).add_assoc, (A.level n).add_comm ((A.level n).neg (x.1 n)) (x.1 n),
           (A.level n).add_neg, (A.level n).zero_add,
           (A.level n).add_comm ((A.level n).neg (x.1 n)) (A.level n).zero,
           (A.level n).zero_add] at h1
       exact h1⟩
  add_assoc := fun x y z => Subtype.ext (funext fun n => (A.level n).add_assoc _ _ _)
  add_comm := fun x y => Subtype.ext (funext fun n => (A.level n).add_comm _ _)
  zero_add := fun x => Subtype.ext (funext fun n => (A.level n).zero_add _)
  add_neg := fun x => Subtype.ext (funext fun n => (A.level n).add_neg _)
  act := fun g x =>
    ⟨fun n => (A.level n).act g (x.1 n),
     fun n => by rw [(A.proj n).map_act, x.2 n]⟩
  act_one := fun x => Subtype.ext (funext fun n => (A.level n).act_one _)
  act_mul := fun g h x => Subtype.ext (funext fun n => (A.level n).act_mul g h _)
  act_zero := fun g => Subtype.ext (funext fun n => (A.level n).act_zero g)
  act_add := fun g x y => Subtype.ext (funext fun n => (A.level n).act_add g _ _)

/-- The Galois homomorphism T_p(phi) : T_p(A) -> T_p(B) induced by phi : A -> B. -/
def tateMap {G : GaloisGroup} {p : Nat} {A B : EtalePDivGroup G p}
    (φ : PDivHom A B) : GaloisAbHom (tateModule A) (tateModule B) where
  toFun := fun x =>
    ⟨fun n => (φ.atLevel n).toFun (x.1 n),
     fun n => by rw [← φ.comm_proj, x.2 n]⟩
  map_zero := Subtype.ext (funext fun n => (φ.atLevel n).map_zero)
  map_add := fun x y => Subtype.ext (funext fun n => (φ.atLevel n).map_add _ _)
  map_act := fun g x => Subtype.ext (funext fun n => (φ.atLevel n).map_act g _)

/-- The level-n evaluation homomorphism ev_n : T_p(A) -> A_n. -/
def tateEval {G : GaloisGroup} {p : Nat} (A : EtalePDivGroup G p) (n : Nat) :
    GaloisAbHom (tateModule A) (A.level n) where
  toFun := fun x => x.1 n
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_act := fun _ _ => rfl

/-- Classification properties of etale p-divisible groups over a characteristic-0 field (e.g. Q_p)
via their Galois-representation Tate module T_p(A):
1. T_p is a covariant functor from etale p-divisible groups to Galois modules;
2. Every isomorphism of etale p-divisible groups induces a Galois-module isomorphism on T_p;
3. T_p(A) is p^m-torsion-free for all m : Nat;
4. The level-n evaluation map ev_n : T_p(A) -> A_n annihilates p^n * T_p(A) and is natural in A. -/
theorem main :
    (∀ (G : GaloisGroup) (p : Nat) (A : EtalePDivGroup G p),
      tateMap (PDivHom.id A) = GaloisAbHom.id (tateModule A)) ∧
    (∀ (G : GaloisGroup) (p : Nat) {A B C : EtalePDivGroup G p}
      (ψ : PDivHom B C) (φ : PDivHom A B),
      tateMap (PDivHom.comp ψ φ) = GaloisAbHom.comp (tateMap ψ) (tateMap φ)) ∧
    (∀ (G : GaloisGroup) (p : Nat) {A B : EtalePDivGroup G p} (e : PDivIso A B),
      ∃ iso : GaloisAbIso (tateModule A) (tateModule B),
        iso.toHom = tateMap e.toHom ∧ iso.invHom = tateMap e.invHom) ∧
    (∀ (G : GaloisGroup) (p : Nat) (A : EtalePDivGroup G p) (m : Nat)
      (x : (tateModule A).Carrier),
      nsmul (tateModule A) (p ^ m) x = (tateModule A).zero → x = (tateModule A).zero) ∧
    (∀ (G : GaloisGroup) (p : Nat) {A B : EtalePDivGroup G p} (φ : PDivHom A B)
      (n : Nat) (x : (tateModule A).Carrier),
      (tateEval A n).toFun (nsmul (tateModule A) (p ^ n) x) = (A.level n).zero ∧
      (φ.atLevel n).toFun ((tateEval A n).toFun x) =
        (tateEval B n).toFun ((tateMap φ).toFun x)) := by
  sorry

end OMA.S_mo_254433
