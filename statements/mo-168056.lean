import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_168056

/-!
# Hochschild Cohomology and Bar Resolutions (MO 168056)

We formalize the resolution-independence of Hochschild cohomology HH^n(A, M) = Ext^n_{A^e}(A, M):
1. Constructive Comparison Theorem: any two projective resolutions P_bullet, Q_bullet
   of the same left S-module N (in particular S = A^e, N = A, covering both the standard
   two-sided bar resolution B_bullet(A, A, A) and the A^e-bar resolution B_bullet(A^e, A^e, A))
   are chain homotopy equivalent.
2. Resolution-independence of Ext^n_S(N, M): the comparison chain maps induce canonical
   equivalences H^n(Hom_S(Q_bullet, M)) ~ H^n(Hom_S(P_bullet, M)) in every degree n >= 0,
   explicitly bound to precomposition with the comparison chain map.
3. Explicit low-degree Hochschild cohomology: for any R-algebra A and A-bimodule M,
   the explicit Hochschild cochain complex satisfies d^1 . d^0 = 0, HH^0(A, M) ~ M^A
   (bimodule invariants), and HH^1(A, M) ~ OutDer_R(A, M) (derivations modulo inner derivations).
4. Non-degenerate positive and negative witnesses over Z[eps]/(eps^2):
   - Positive witness: the derivation D(a + b*eps) = b*eps represents a nonzero class in HH^1(A, A).
   - Negative witness (explaining the non-projective resolution pitfall): A = Z[eps]/(eps^2)
     is NOT projective over A^e (the multiplication surjection mu : A^e -> A admits no
     A-bimodule section), so the trivial left-A-projective resolution 0 -> A -> A -> 0
     cannot be used to compute Ext^*_{A^e}(A, A).
-/

/-! ### Algebraic Infrastructure: Rings, Modules, Algebras, and Bimodules -/

/-- A unital associative ring (not necessarily commutative, modeling S = A^e). -/
structure Ring where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A left S-module over an associative ring S. -/
structure SMod (S : Ring) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  act : S.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  act_add : ∀ s x y, act s (add x y) = add (act s x) (act s y)
  add_act : ∀ s t x, act (S.add s t) x = add (act s x) (act t x)
  mul_act : ∀ s t x, act (S.mul s t) x = act s (act t x)
  one_act : ∀ x, act S.one x = x

/-- Subtraction in an S-module. -/
def SMod.sub {S : Ring} (M : SMod S) (x y : M.Carrier) : M.Carrier :=
  M.add x (M.neg y)

/-- A left S-module homomorphism. -/
structure SModHom {S : Ring} (M N : SMod S) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_act : ∀ s x, toFun (M.act s x) = N.act s (toFun x)

/-- Composition of S-module homomorphisms (g . f). -/
def SModHom.comp {S : Ring} {L M N : SMod S} (g : SModHom M N) (f : SModHom L M) :
    SModHom L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_act := fun s x => by rw [f.map_act, g.map_act]

/-- Identity S-module homomorphism. -/
def SModHom.id {S : Ring} (M : SMod S) : SModHom M M where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_act := fun _ _ => rfl

/-! ### Projective Resolutions, Chain Maps, Chain Homotopies, and Ext -/

/-- A constructive projective resolution P_bullet -> N -> 0 of a left S-module N. -/
structure ProjResolution {S : Ring} (N : SMod S) where
  obj : Nat → SMod S
  aug : SModHom (obj 0) N
  d : (n : Nat) → SModHom (obj (n + 1)) (obj n)
  aug_d0 : ∀ x : (obj 1).Carrier, aug.toFun ((d 0).toFun x) = N.zero
  d_comp : ∀ (n : Nat) (x : (obj (n + 2)).Carrier),
    (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero
  aug_sec : N.Carrier → (obj 0).Carrier
  aug_sec_eq : ∀ y : N.Carrier, aug.toFun (aug_sec y) = y
  d0_sec : ∀ x : (obj 0).Carrier, aug.toFun x = N.zero →
    { y : (obj 1).Carrier // (d 0).toFun y = x }
  d_sec : ∀ (n : Nat) (x : (obj (n + 1)).Carrier), (d n).toFun x = (obj n).zero →
    { y : (obj (n + 2)).Carrier // (d (n + 1)).toFun y = x }
  proj : ∀ (n : Nat) (A B : SMod S) (p : SModHom A B) (sec : B.Carrier → A.Carrier),
    (∀ b : B.Carrier, p.toFun (sec b) = b) →
    ∀ (f : SModHom (obj n) B),
      { g : SModHom (obj n) A // ∀ x : (obj n).Carrier, p.toFun (g.toFun x) = f.toFun x }

/-- A chain map f : P_bullet -> Q_bullet lifting id_N. -/
structure ChainMap {S : Ring} {N : SMod S} (P Q : ProjResolution N) where
  f : (n : Nat) → SModHom (P.obj n) (Q.obj n)
  comm_aug : ∀ x : (P.obj 0).Carrier, Q.aug.toFun ((f 0).toFun x) = P.aug.toFun x
  comm_d : ∀ (n : Nat) (x : (P.obj (n + 1)).Carrier),
    (Q.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((P.d n).toFun x)

/-- Composition of chain maps lifting id_N. -/
def ChainMap.comp {S : Ring} {N : SMod S} {P Q R : ProjResolution N}
    (g : ChainMap Q R) (f : ChainMap P Q) : ChainMap P R where
  f := fun n => SModHom.comp (g.f n) (f.f n)
  comm_aug := fun x => by
    change R.aug.toFun ((g.f 0).toFun ((f.f 0).toFun x)) = P.aug.toFun x
    rw [g.comm_aug, f.comm_aug]
  comm_d := fun n x => by
    change (R.d n).toFun ((g.f (n + 1)).toFun ((f.f (n + 1)).toFun x)) =
      (g.f n).toFun ((f.f n).toFun ((P.d n).toFun x))
    rw [g.comm_d, f.comm_d]

/-- Identity chain map. -/
def ChainMap.id {S : Ring} {N : SMod S} (P : ProjResolution N) : ChainMap P P where
  f := fun n => SModHom.id (P.obj n)
  comm_aug := fun _ => rfl
  comm_d := fun _ _ => rfl

/-- A chain homotopy s : f ~ g between chain maps P_bullet -> Q_bullet. -/
structure ChainHomotopy {S : Ring} {N : SMod S} {P Q : ProjResolution N}
    (f g : ChainMap P Q) where
  s : (n : Nat) → SModHom (P.obj n) (Q.obj (n + 1))
  htpy_zero : ∀ x : (P.obj 0).Carrier,
    (Q.obj 0).sub ((f.f 0).toFun x) ((g.f 0).toFun x) = (Q.d 0).toFun ((s 0).toFun x)
  htpy_succ : ∀ (n : Nat) (x : (P.obj (n + 1)).Carrier),
    (Q.obj (n + 1)).sub ((f.f (n + 1)).toFun x) ((g.f (n + 1)).toFun x) =
      (Q.obj (n + 1)).add ((Q.d (n + 1)).toFun ((s (n + 1)).toFun x))
        ((s n).toFun ((P.d n).toFun x))

/-- Degree-n cocycles in Hom_S(P_n, M). -/
def ResCocycle {S : Ring} {N : SMod S} (P : ProjResolution N) (M : SMod S) (n : Nat) : Type :=
  { phi : SModHom (P.obj n) M // ∀ x : (P.obj (n + 1)).Carrier, phi.toFun ((P.d n).toFun x) = M.zero }

/-- Cohomologous relation on degree-n cocycles (equality in degree 0, modulo coboundaries in degree n+1). -/
def ResCohomRel {S : Ring} {N : SMod S} (P : ProjResolution N) (M : SMod S) :
    (n : Nat) → ResCocycle P M n → ResCocycle P M n → Prop
  | 0, phi, psi => ∀ x : (P.obj 0).Carrier, phi.1.toFun x = psi.1.toFun x
  | k + 1, phi, psi =>
      ∃ h : SModHom (P.obj k) M, ∀ x : (P.obj (k + 1)).Carrier,
        M.sub (phi.1.toFun x) (psi.1.toFun x) = h.toFun ((P.d k).toFun x)

/-- Ext^n_S(N, M) computed from a projective resolution P of N. -/
def ResExt {S : Ring} {N : SMod S} (P : ProjResolution N) (M : SMod S) (n : Nat) : Type :=
  Quot (ResCohomRel P M n)

/-- Precomposition of a cocycle on Q with a chain map f : P -> Q. -/
def pullCocycle {S : Ring} {N : SMod S} {P Q : ProjResolution N}
    (f : ChainMap P Q) (M : SMod S) (n : Nat) (phi : ResCocycle Q M n) : ResCocycle P M n :=
  ⟨SModHom.comp phi.1 (f.f n), fun x => by
    change phi.1.toFun ((f.f n).toFun ((P.d n).toFun x)) = M.zero
    rw [← f.comm_d n x]
    exact phi.2 ((f.f (n + 1)).toFun x)⟩

/-- Canonical induced map on Ext^n: f* : ResExt Q M n -> ResExt P M n. -/
def inducedExtMap {S : Ring} {N : SMod S} {P Q : ProjResolution N}
    (f : ChainMap P Q) (M : SMod S) (n : Nat) : ResExt Q M n → ResExt P M n :=
  Quot.lift (fun phi => Quot.mk _ (pullCocycle f M n phi)) (fun phi psi hrel => by
    apply Quot.sound
    cases n with
    | zero =>
      intro x
      exact hrel ((f.f 0).toFun x)
    | succ k =>
      rcases hrel with ⟨h, hh⟩
      refine ⟨SModHom.comp h (f.f k), fun x => ?_⟩
      change M.sub (phi.1.toFun ((f.f (k + 1)).toFun x)) (psi.1.toFun ((f.f (k + 1)).toFun x)) =
        h.toFun ((f.f k).toFun ((P.d k).toFun x))
      rw [← f.comm_d k x]
      exact hh ((f.f (k + 1)).toFun x))

/-! ### Explicit Low-Degree Hochschild Cohomology for Algebras and Bimodules -/

/-- A bimodule M over a ring A (equivalently, a left A^e-module). -/
structure Bimod (A : Ring) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  lact : A.Carrier → Carrier → Carrier
  ract : Carrier → A.Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x
  lact_add : ∀ a x y, lact a (add x y) = add (lact a x) (lact a y)
  add_lact : ∀ a b x, lact (A.add a b) x = add (lact a x) (lact b x)
  mul_lact : ∀ a b x, lact (A.mul a b) x = lact a (lact b x)
  one_lact : ∀ x, lact A.one x = x
  ract_add : ∀ x y a, ract (add x y) a = add (ract x a) (ract y a)
  add_ract : ∀ x a b, ract x (A.add a b) = add (ract x a) (ract x b)
  mul_ract : ∀ x a b, ract x (A.mul a b) = ract (ract x a) b
  one_ract : ∀ x, ract x A.one = x
  bimod_assoc : ∀ a x b, ract (lact a x) b = lact a (ract x b)

/-- Subtraction in a bimodule. -/
def Bimod.sub {A : Ring} (M : Bimod A) (x y : M.Carrier) : M.Carrier :=
  M.add x (M.neg y)

/-- Additive map A -> M (Hochschild 1-cochain). -/
structure HochCochain1 {A : Ring} (M : Bimod A) where
  toFun : A.Carrier → M.Carrier
  map_add : ∀ a b, toFun (A.add a b) = M.add (toFun a) (toFun b)

/-- Hochschild 0-coboundary d^0(m)(a) = a . m - m . a. -/
def hochD0 {A : Ring} (M : Bimod A) (m : M.Carrier) : HochCochain1 M where
  toFun := fun a => M.sub (M.lact a m) (M.ract m a)
  map_add := fun a b => by
    unfold Bimod.sub
    have hneg : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
      intro u v
      have h0 : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
        rw [M.add_assoc (M.neg u), ← M.add_assoc (M.neg v), M.add_comm (M.neg v) u,
          M.add_assoc u, M.add_left_neg, M.add_zero, M.add_left_neg]
      have h1 := congrArg (fun z => M.add z (M.neg (M.add u v))) h0
      rw [M.zero_add, M.add_assoc, M.add_comm (M.add u v), M.add_left_neg, M.add_zero] at h1
      exact h1.symm
    rw [M.add_lact, M.add_ract, hneg, M.add_assoc (M.lact a m), ← M.add_assoc (M.lact b m),
      M.add_comm (M.lact b m), M.add_assoc (M.neg (M.ract m a)), ← M.add_assoc (M.lact a m)]

/-- Hochschild 1-coboundary d^1(f)(a, b) = a . f(b) - f(a*b) + f(a) . b. -/
def hochD1 {A : Ring} (M : Bimod A) (f : HochCochain1 M) (a b : A.Carrier) : M.Carrier :=
  M.add (M.sub (M.lact a (f.toFun b)) (f.toFun (A.mul a b))) (M.ract (f.toFun a) b)

/-- Hochschild 0-cocycles (ker d^0). -/
def HochCocycle0 {A : Ring} (M : Bimod A) : Type :=
  { m : M.Carrier // ∀ a : A.Carrier, (hochD0 M m).toFun a = M.zero }

/-- Bimodule invariants M^A = { m in M | a . m = m . a }. -/
def BimodInvariants {A : Ring} (M : Bimod A) : Type :=
  { m : M.Carrier // ∀ a : A.Carrier, M.lact a m = M.ract m a }

/-- Derivation A -> M: additive map satisfying f(a*b) = a . f(b) + f(a) . b. -/
structure Derivation {A : Ring} (M : Bimod A) extends HochCochain1 M where
  leibniz : ∀ a b, toFun (A.mul a b) = M.add (M.lact a (toFun b)) (M.ract (toFun a) b)

/-- Hochschild 1-cocycles (ker d^1). -/
def HochCocycle1 {A : Ring} (M : Bimod A) : Type :=
  { f : HochCochain1 M // ∀ a b : A.Carrier, hochD1 M f a b = M.zero }

/-- Cohomologous relation on Hochschild 1-cocycles (modulo Im d^0). -/
def HochCohom1 {A : Ring} (M : Bimod A) (f g : HochCocycle1 M) : Prop :=
  ∃ m : M.Carrier, ∀ a : A.Carrier, M.sub (f.1.toFun a) (g.1.toFun a) = (hochD0 M m).toFun a

/-- Outer derivations equivalence relation on Derivation M. -/
def DerRel {A : Ring} (M : Bimod A) (d1 d2 : Derivation M) : Prop :=
  ∃ m : M.Carrier, ∀ a : A.Carrier, M.sub (d1.toFun a) (d2.toFun a) = (hochD0 M m).toFun a

/-- First Hochschild cohomology HH^1(A, M) = ker(d^1) / Im(d^0). -/
def HH1 {A : Ring} (M : Bimod A) : Type := Quot (HochCohom1 M)

/-- Outer derivations OutDer(A, M) = Der(A, M) / InnDer(A, M). -/
def OutDer {A : Ring} (M : Bimod A) : Type := Quot (DerRel M)

/-- Canonical forgetful map HH^0(A, M) -> M^A. -/
def hh0ToInv {A : Ring} (M : Bimod A) (m : HochCocycle0 M) : BimodInvariants M :=
  ⟨m.1, fun a => by
    have h := m.2 a
    change M.add (M.lact a m.1) (M.neg (M.ract m.1 a)) = M.zero at h
    have h1 := congrArg (fun z => M.add z (M.ract m.1 a)) h
    rw [M.zero_add, M.add_assoc, M.add_left_neg, M.add_zero] at h1
    exact h1⟩

/-- Canonical map Der(A, M) -> HochCocycle1 M. -/
def derToCocycle1 {A : Ring} (M : Bimod A) (d : Derivation M) : HochCocycle1 M :=
  ⟨d.toHochCochain1, fun a b => by
    unfold hochD1 Bimod.sub
    rw [d.leibniz a b]
    have hneg : ∀ u v : M.Carrier, M.neg (M.add u v) = M.add (M.neg u) (M.neg v) := by
      intro u v
      have h0 : M.add (M.add (M.neg u) (M.neg v)) (M.add u v) = M.zero := by
        rw [M.add_assoc (M.neg u), ← M.add_assoc (M.neg v), M.add_comm (M.neg v) u,
          M.add_assoc u, M.add_left_neg, M.add_zero, M.add_left_neg]
      have h1 := congrArg (fun z => M.add z (M.neg (M.add u v))) h0
      rw [M.zero_add, M.add_assoc, M.add_comm (M.add u v), M.add_left_neg, M.add_zero] at h1
      exact h1.symm
    rw [hneg, ← M.add_assoc, M.add_comm (M.lact a (d.toFun b)), M.add_left_neg, M.zero_add,
      M.add_left_neg]⟩

/-- Canonical map OutDer(A, M) -> HH^1(A, M). -/
def outDerToHH1 {A : Ring} (M : Bimod A) : OutDer M → HH1 M :=
  Quot.lift (fun d => Quot.mk _ (derToCocycle1 M d)) (fun _ _ h => Quot.sound h)

/-! ### Concrete Witness: Dual Numbers A = Z[eps]/(eps^2) and its Enveloping Bimodule A^e -/

/-- Dual numbers ring A = Z[eps]/(eps^2). -/
abbrev dualNumRing : Ring where
  Carrier := Int × Int
  zero := (0, 0)
  one := (1, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  mul := fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add := fun a => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_zero := fun a => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_left_neg := fun a => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm := fun a b => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  mul_assoc := fun a b c => Prod.ext (Int.mul_assoc _ _ _) (by
    dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.add_assoc])
  one_mul := fun a => Prod.ext (Int.one_mul _) (by dsimp only; simp)
  mul_one := fun a => Prod.ext (Int.mul_one _) (by dsimp only; simp)
  left_distrib := fun a b c => Prod.ext (Int.mul_add _ _ _) (by dsimp only; simp only [Int.mul_add]; omega)
  right_distrib := fun a b c => Prod.ext (Int.add_mul _ _ _) (by dsimp only; simp only [Int.add_mul]; omega)

/-- A = Z[eps]/(eps^2) viewed as an A-bimodule over itself. -/
abbrev dualNumBimod : Bimod dualNumRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := dualNumRing.add
  neg := dualNumRing.neg
  lact := dualNumRing.mul
  ract := dualNumRing.mul
  add_assoc := dualNumRing.add_assoc
  zero_add := dualNumRing.zero_add
  add_zero := dualNumRing.add_zero
  add_left_neg := dualNumRing.add_left_neg
  add_comm := dualNumRing.add_comm
  lact_add := dualNumRing.left_distrib
  add_lact := dualNumRing.right_distrib
  mul_lact := dualNumRing.mul_assoc
  one_lact := dualNumRing.one_mul
  ract_add := fun x y a => dualNumRing.right_distrib x y a
  add_ract := fun x a b => dualNumRing.left_distrib x a b
  mul_ract := fun x a b => (dualNumRing.mul_assoc x a b).symm
  one_ract := dualNumRing.mul_one
  bimod_assoc := dualNumRing.mul_assoc

/-- Enveloping algebra A^e = A tensor_Z A^op for A = Z[eps]/(eps^2), viewed as an A-bimodule.
Basis: ((c00, c01), (c10, c11)) = c00(1 x 1) + c01(1 x eps) + c10(eps x 1) + c11(eps x eps). -/
abbrev dualNumEnvBimod : Bimod dualNumRing where
  Carrier := (Int × Int) × (Int × Int)
  zero := ((0, 0), (0, 0))
  add := fun p q => ((p.1.1 + q.1.1, p.1.2 + q.1.2), (p.2.1 + q.2.1, p.2.2 + q.2.2))
  neg := fun p => ((-p.1.1, -p.1.2), (-p.2.1, -p.2.2))
  lact := fun a x =>
    ((a.1 * x.1.1, a.1 * x.1.2),
     (a.1 * x.2.1 + a.2 * x.1.1, a.1 * x.2.2 + a.2 * x.1.2))
  ract := fun x b =>
    ((x.1.1 * b.1, x.1.1 * b.2 + x.1.2 * b.1),
     (x.2.1 * b.1, x.2.1 * b.2 + x.2.2 * b.1))
  add_assoc := fun a b c => Prod.ext
    (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
    (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))
  zero_add := fun a => Prod.ext
    (Prod.ext (Int.zero_add _) (Int.zero_add _))
    (Prod.ext (Int.zero_add _) (Int.zero_add _))
  add_zero := fun a => Prod.ext
    (Prod.ext (Int.add_zero _) (Int.add_zero _))
    (Prod.ext (Int.add_zero _) (Int.add_zero _))
  add_left_neg := fun a => Prod.ext
    (Prod.ext (Int.add_left_neg _) (Int.add_left_neg _))
    (Prod.ext (Int.add_left_neg _) (Int.add_left_neg _))
  add_comm := fun a b => Prod.ext
    (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
    (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))
  lact_add := fun a x y => Prod.ext
    (Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _))
    (Prod.ext (by simp only [Int.mul_add]; omega) (by simp only [Int.mul_add]; omega))
  add_lact := fun a b x => Prod.ext
    (Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _))
    (Prod.ext (by simp only [Int.add_mul]; omega) (by simp only [Int.add_mul]; omega))
  mul_lact := fun a b x => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _))
    (Prod.ext (by dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega)
      (by dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega))
  one_lact := fun x => Prod.ext
    (Prod.ext (Int.one_mul _) (Int.one_mul _))
    (Prod.ext (by dsimp only; simp) (by dsimp only; simp))
  ract_add := fun x y b => Prod.ext
    (Prod.ext (Int.add_mul _ _ _) (by simp only [Int.add_mul]; omega))
    (Prod.ext (Int.add_mul _ _ _) (by simp only [Int.add_mul]; omega))
  add_ract := fun x a b => Prod.ext
    (Prod.ext (Int.mul_add _ _ _) (by simp only [Int.mul_add]; omega))
    (Prod.ext (Int.mul_add _ _ _) (by simp only [Int.mul_add]; omega))
  mul_ract := fun x a b => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _).symm
      (by dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega))
    (Prod.ext (Int.mul_assoc _ _ _).symm
      (by dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega))
  one_ract := fun x => Prod.ext
    (Prod.ext (Int.mul_one _) (by dsimp only; simp))
    (Prod.ext (Int.mul_one _) (by dsimp only; simp))
  bimod_assoc := fun a x b => Prod.ext
    (Prod.ext (Int.mul_assoc _ _ _)
      (by dsimp only; simp only [Int.mul_add, Int.mul_assoc]))
    (Prod.ext (by dsimp only; simp only [Int.add_mul, Int.mul_assoc])
      (by dsimp only; simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega))

/-- Multiplication map mu : A^e -> A, x tensor y |-> x * y. -/
def dualNumMult (x : dualNumEnvBimod.Carrier) : dualNumBimod.Carrier :=
  (x.1.1, x.1.2 + x.2.1)

/-- The non-inner derivation D(a + b*eps) = b*eps on A = Z[eps]/(eps^2). -/
def epsDer : Derivation dualNumBimod where
  toFun := fun a => (0, a.2)
  map_add := fun _ _ => Prod.ext rfl rfl
  leibniz := fun a b => Prod.ext (by dsimp only; simp) (by dsimp only; simp)

/-- The zero derivation on A = Z[eps]/(eps^2). -/
def zeroEpsDer : Derivation dualNumBimod where
  toFun := fun _ => (0, 0)
  map_add := fun _ _ => rfl
  leibniz := fun _ _ => Prod.ext (by dsimp only; simp) (by dsimp only; simp)

/-- Main Theorem (MO 168056 — Hochschild Cohomology and Bar Resolutions):
1. Constructive Comparison Theorem: any two projective resolutions P, Q of the same
   S-module N (covering both the standard two-sided bar resolution and the A^e-bar
   resolution of A over S = A^e) admit chain maps f : P -> Q and g : Q -> P lifting
   id_N together with chain homotopies g . f ~ id_P and f . g ~ id_Q.
2. Resolution-independence of Ext^n_S(N, M) (hence HH^n(A, M)): for any two projective
   resolutions P, Q of N, any left S-module M, and any degree n : Nat, there exist
   comparison chain maps f : P -> Q and an equivalence e : ResExt Q M n ~ ResExt P M n
   explicitly bound to inducedExtMap f M n.
3. Explicit low-degree Hochschild cohomology: for any ring A and A-bimodule M,
   d^1(d^0(m)) = 0, hh0ToInv induces an equivalence HochCocycle0 M ~ BimodInvariants M,
   and outDerToHH1 induces an equivalence OutDer M ~ HH1 M.
4. Non-degenerate positive and negative witnesses for A = Z[eps]/(eps^2):
   (a) Positive witness: [epsDer] != [zeroEpsDer] in HH^1(A, A).
   (b) Negative witness: the multiplication surjection mu : A^e -> A admits NO
       A-bimodule section s : A -> A^e with mu(s(a)) = a, showing A is not projective
       over A^e and cannot be resolved by the trivial left-A-projective resolution. -/
theorem main :
    -- Part 1: Constructive Comparison Theorem for any two projective resolutions
    (∀ (S : Ring) (N : SMod S) (P Q : ProjResolution N),
      ∃ (f : ChainMap P Q) (g : ChainMap Q P),
        Nonempty (ChainHomotopy (ChainMap.comp g f) (ChainMap.id P)) ∧
        Nonempty (ChainHomotopy (ChainMap.comp f g) (ChainMap.id Q))) ∧
    -- Part 2: Resolution-independence of Ext^n_S(N, M) bound to inducedExtMap
    (∀ (S : Ring) (N : SMod S) (P Q : ProjResolution N) (M : SMod S),
      ∃ f : ChainMap P Q, ∀ n : Nat,
        ∃ e : ResExt Q M n ≃ ResExt P M n,
          ∀ q, e q = inducedExtMap f M n q) ∧
    -- Part 3: Explicit low-degree Hochschild cohomology (d^1 . d^0 = 0, HH^0 ~ M^A, HH^1 ~ OutDer)
    (∀ (A : Ring) (M : Bimod A),
      (∀ (m : M.Carrier) (a b : A.Carrier), hochD1 M (hochD0 M m) a b = M.zero) ∧
      (∃ e0 : HochCocycle0 M ≃ BimodInvariants M, ∀ m, e0 m = hh0ToInv M m) ∧
      (∃ e1 : OutDer M ≃ HH1 M, ∀ q, e1 q = outDerToHH1 M q)) ∧
    -- Part 4: Positive & negative witnesses for A = Z[eps]/(eps^2)
    (outDerToHH1 dualNumBimod (Quot.mk _ epsDer) ≠ outDerToHH1 dualNumBimod (Quot.mk _ zeroEpsDer) ∧
      ¬ ∃ s : dualNumBimod.Carrier → dualNumEnvBimod.Carrier,
          (∀ a x, s (dualNumBimod.lact a x) = dualNumEnvBimod.lact a (s x)) ∧
          (∀ x b, s (dualNumBimod.ract x b) = dualNumEnvBimod.ract (s x) b) ∧
          (∀ x, dualNumMult (s x) = x)) := by
  sorry

end OMA.S_mo_168056
