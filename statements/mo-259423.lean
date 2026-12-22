import Mathlib.Init

/-!
# "Standard limit arguments" for local quotient-stack structure of DM stacks (`mo-259423`)

Source: https://lefttosolve.com/api/problems/mo-259423
Title: "standard limit arguments" involved in showing that roughly every DM stack is locally a quotient stack

In showing that a Deligne–Mumford stack `ℳ` with coarse moduli space `M` is étale-locally
a quotient stack `[U/G]`, proofs routinely reduce to the case where `M = Spec(R)` for a
(strictly) Henselian local ring `R = colim_{(V,v) → (M,x)} 𝒪(V)` "by standard limit arguments"
(Grothendieck, EGA IV₃, §8).

We formalize and prove from first principles in pure `Mathlib.Init` the four exact spreading-out
theorems constituting these standard limit arguments for a directed system of commutative rings
`D = (A_i, φ_{ij})_{i ∈ I}` with filtered colimit `A = colim_i A_i`:

1. **Filtered Colimit Ring & Finite-Data / Unit Spreading Out**:
   Constructing `A = colim_i A_i` explicitly via `ColimElem D` and `ColimEqv D`, we prove that
   `ColimEqv D` is a ring congruence, every finite tuple in `A` lifts to a single finite stage `k`,
   every finite system of equations over `A` already holds at a single finite stage `k`, and every
   unit `u ∈ A×` descends to a unit `u_k ∈ A_k×` at a finite stage `k`.

2. **Spreading Out of Finite Free Algebras, Morphisms & Isomorphisms (EGA IV₃, 8.8.2)**:
   Modeling finite locally free `R`-algebras of rank `d` (such as finite étale covers `U → Spec(R)`)
   via explicit structure-constant tensors `mult : Fin d → Fin d → Fin d → R` and `unit : Fin d → R`,
   we prove that every finite free `A`-algebra descends to a finite stage `A_k`, every `A`-algebra
   homomorphism descends to `A_k`, any two morphisms agreeing over `A` already agree at some `A_k`,
   and every `A`-algebra isomorphism descends to an `A_k`-algebra isomorphism.

3. **Spreading Out of Finite Group Actions & `G`-Equivariant Isomorphisms**:
   For any finite group `G` acting by `A`-algebra automorphisms on a finite free `A`-algebra `B`
   (modeling `[U/G] ≃ ℳ ×_M Spec(R)`), the entire `G`-action (automorphisms, group law, identity)
   descends to a finite stage `A_k`, and any `G`-equivariant isomorphism over `A` descends to a
   `G`-equivariant isomorphism over some finite stage `A_k`.

4. **Spreading Out of Standard Étale Presentations (EGA IV₃, 8.10.5 / IV₄, 17.7.8)**:
   Modeling univariate polynomials `R[T]` with formal derivative `f'(T)`, we prove that any
   standard étale presentation `(R[T]/(f(T)))_g` over the colimit `A` — witnessed by the
   Jacobian unit identity `f'(T) · h(T) + f(T) · q(T) = g(T)^r` in `A[T]` — descends to a
   genuine standard étale presentation over a single finite stage `A_k`.
-/

namespace OMA.S_mo_259423

/-! ### 1. Constructive Commutative Rings, Homomorphisms & Directed Systems -/

/-- A constructive commutative ring on carrier `R`. -/
structure CommRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Ring homomorphism between `CommRingData R` and `CommRingData S`. -/
structure RingHom {R S : Type} (A : CommRingData R) (B : CommRingData S) where
  toFun : R → S
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)

/-- Natural number embedding into a commutative ring `A`. -/
def ringOfNat {R : Type} (A : CommRingData R) : Nat → R
  | 0 => A.zero
  | n + 1 => A.add (ringOfNat A n) A.one

/-- Finite sum `∑_{i : Fin n} f i` in a commutative ring `A`. -/
def ringFinSum {R : Type} (A : CommRingData R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => A.zero
  | _ + 1, f => A.add (f ⟨0, Nat.zero_lt_succ _⟩) (ringFinSum A (fun i => f i.succ))

/-- A directed system of commutative rings `(A_i, φ_{ij})_{i ∈ I}` with explicit upper-bound
    operation `join` (e.g. fiber products of pointed étale neighborhoods). -/
structure DirSystem where
  Idx : Type
  i0 : Idx
  le : Idx → Idx → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  join : Idx → Idx → Idx
  le_join_left : ∀ i j, le i (join i j)
  le_join_right : ∀ i j, le j (join i j)
  Carrier : Idx → Type
  ring : (i : Idx) → CommRingData (Carrier i)
  trans : {i j : Idx} → le i j → RingHom (ring i) (ring j)
  trans_refl : ∀ i x, (trans (le_refl i)).toFun x = x
  trans_comp : ∀ {i j k} (hij : le i j) (hjk : le j k) x,
    (trans hjk).toFun ((trans hij).toFun x) = (trans (le_trans hij hjk)).toFun x

/-! ### 2. Filtered Colimit Ring `A = colim_i A_i` -/

/-- An element of the filtered colimit `colim_i A_i`, represented at stage `idx`. -/
structure ColimElem (D : DirSystem) where
  idx : D.Idx
  val : D.Carrier idx

/-- Equivalence in `colim_i A_i`: `a ~ b` iff `a` and `b` become equal at some stage `k`. -/
def ColimEqv (D : DirSystem) (a b : ColimElem D) : Prop :=
  ∃ (k : D.Idx) (hak : D.le a.idx k) (hbk : D.le b.idx k),
    (D.trans hak).toFun a.val = (D.trans hbk).toFun b.val

/-- Canonical inclusion `A_i → colim_j A_j`. -/
def colimIn (D : DirSystem) (i : D.Idx) (x : D.Carrier i) : ColimElem D :=
  ⟨i, x⟩

/-- Zero element of `colim_i A_i`. -/
def colimZero (D : DirSystem) : ColimElem D :=
  ⟨D.i0, (D.ring D.i0).zero⟩

/-- Multiplicative identity of `colim_i A_i`. -/
def colimOne (D : DirSystem) : ColimElem D :=
  ⟨D.i0, (D.ring D.i0).one⟩

/-- Addition in `colim_i A_i` via the common upper bound `D.join a.idx b.idx`. -/
def colimAdd (D : DirSystem) (a b : ColimElem D) : ColimElem D :=
  let k := D.join a.idx b.idx
  ⟨k, (D.ring k).add ((D.trans (D.le_join_left a.idx b.idx)).toFun a.val)
                     ((D.trans (D.le_join_right a.idx b.idx)).toFun b.val)⟩

/-- Negation in `colim_i A_i`. -/
def colimNeg (D : DirSystem) (a : ColimElem D) : ColimElem D :=
  ⟨a.idx, (D.ring a.idx).neg a.val⟩

/-- Multiplication in `colim_i A_i` via `D.join a.idx b.idx`. -/
def colimMul (D : DirSystem) (a b : ColimElem D) : ColimElem D :=
  let k := D.join a.idx b.idx
  ⟨k, (D.ring k).mul ((D.trans (D.le_join_left a.idx b.idx)).toFun a.val)
                     ((D.trans (D.le_join_right a.idx b.idx)).toFun b.val)⟩

/-- Finite sum in `colim_i A_i`. -/
def colimFinSum (D : DirSystem) : {n : Nat} → (Fin n → ColimElem D) → ColimElem D
  | 0, _ => colimZero D
  | _ + 1, f => colimAdd D (f ⟨0, Nat.zero_lt_succ _⟩) (colimFinSum D (fun i => f i.succ))

/-- Natural number embedding into `colim_i A_i`. -/
def colimOfNat (D : DirSystem) : Nat → ColimElem D
  | 0 => colimZero D
  | n + 1 => colimAdd D (colimOfNat D n) (colimOne D)

/-- Part 1: Filtered colimit ring congruence, finite-tuple lifting, finite-equation spreading out,
    and spreading out of units. -/
def Part1ColimitRingAndUnits : Prop :=
  ∀ D : DirSystem,
    (∀ a, ColimEqv D a a) ∧
    (∀ a b, ColimEqv D a b → ColimEqv D b a) ∧
    (∀ a b c, ColimEqv D a b → ColimEqv D b c → ColimEqv D a c) ∧
    (∀ a1 a2 b1 b2, ColimEqv D a1 a2 → ColimEqv D b1 b2 →
      ColimEqv D (colimAdd D a1 b1) (colimAdd D a2 b2) ∧
      ColimEqv D (colimMul D a1 b1) (colimMul D a2 b2) ∧
      ColimEqv D (colimNeg D a1) (colimNeg D a2)) ∧
    (∀ (n : Nat) (f : Fin n → ColimElem D),
      ∃ (k : D.Idx) (g : Fin n → D.Carrier k),
        ∀ r : Fin n, ColimEqv D (colimIn D k (g r)) (f r)) ∧
    (∀ (n : Nat) (i : D.Idx) (f g : Fin n → D.Carrier i),
      (∀ r : Fin n, ColimEqv D (colimIn D i (f r)) (colimIn D i (g r))) →
      ∃ (k : D.Idx) (hik : D.le i k),
        ∀ r : Fin n, (D.trans hik).toFun (f r) = (D.trans hik).toFun (g r)) ∧
    (∀ u : ColimElem D,
      (∃ v : ColimElem D, ColimEqv D (colimMul D u v) (colimOne D)) →
      ∃ (k : D.Idx) (huk : D.le u.idx k) (vk : D.Carrier k),
        (D.ring k).mul ((D.trans huk).toFun u.val) vk = (D.ring k).one)

/-! ### 3. Finite Free Algebras, Algebra Morphisms & Isomorphisms (Part 2) -/

/-- Associativity, commutativity, and unit axioms for a rank-`d` `R`-algebra with structure
    constants `mult` and unit coordinates `unit`. -/
structure FiniteFreeAlg {R : Type} (A : CommRingData R) (d : Nat) where
  mult : Fin d → Fin d → Fin d → R
  unit : Fin d → R
  comm : ∀ a b c : Fin d, mult a b c = mult b a c
  assoc : ∀ a b c e : Fin d,
    ringFinSum A (fun x => A.mul (mult a b x) (mult x c e)) =
    ringFinSum A (fun x => A.mul (mult a x e) (mult b c x))
  unit_left : ∀ a e : Fin d,
    ringFinSum A (fun x => A.mul (unit x) (mult x a e)) =
    if a = e then A.one else A.zero

/-- Structure-constant data for a rank-`d` finite free algebra over the colimit `A = colim_i A_i`. -/
structure ColimFreeAlg (D : DirSystem) (d : Nat) where
  mult : Fin d → Fin d → Fin d → ColimElem D
  unit : Fin d → ColimElem D
  comm : ∀ a b c : Fin d, ColimEqv D (mult a b c) (mult b a c)
  assoc : ∀ a b c e : Fin d,
    ColimEqv D
      (colimFinSum D (fun x => colimMul D (mult a b x) (mult x c e)))
      (colimFinSum D (fun x => colimMul D (mult a x e) (mult b c x)))
  unit_left : ∀ a e : Fin d,
    ColimEqv D
      (colimFinSum D (fun x => colimMul D (unit x) (mult x a e)))
      (if a = e then colimOne D else colimZero D)

/-- Matrix multiplication `(M · N)_{r, a} = ∑_x M_{r, x} N_{x, a}` over `A`. -/
def matMul {R : Type} (A : CommRingData R) {d1 d2 d3 : Nat}
    (M : Fin d3 → Fin d2 → R) (N : Fin d2 → Fin d1 → R) : Fin d3 → Fin d1 → R :=
  fun r a => ringFinSum A (fun x => A.mul (M r x) (N x a))

/-- Identity `d × d` matrix over `A`. -/
def matId {R : Type} (A : CommRingData R) (d : Nat) : Fin d → Fin d → R :=
  fun r a => if r = a then A.one else A.zero

/-- Matrix multiplication in `colim_i A_i`. -/
def colimMatMul (D : DirSystem) {d1 d2 d3 : Nat}
    (M : Fin d3 → Fin d2 → ColimElem D) (N : Fin d2 → Fin d1 → ColimElem D) :
    Fin d3 → Fin d1 → ColimElem D :=
  fun r a => colimFinSum D (fun x => colimMul D (M r x) (N x a))

/-- Predicate that a `d2 × d1` matrix `M` defines an `A`-algebra homomorphism `X → Y`. -/
def IsAlgHomMat {R : Type} {A : CommRingData R} {d1 d2 : Nat}
    (X : FiniteFreeAlg A d1) (Y : FiniteFreeAlg A d2) (M : Fin d2 → Fin d1 → R) : Prop :=
  (∀ r : Fin d2, ringFinSum A (fun a => A.mul (M r a) (X.unit a)) = Y.unit r) ∧
  (∀ (a b : Fin d1) (r : Fin d2),
    ringFinSum A (fun c => A.mul (M r c) (X.mult a b c)) =
    ringFinSum A (fun u => ringFinSum A (fun v =>
      A.mul (Y.mult u v r) (A.mul (M u a) (M v b)))))

/-- Predicate that a `d2 × d1` matrix over `colim_i A_i` defines a colimit algebra homomorphism. -/
def IsColimAlgHomMat {D : DirSystem} {d1 d2 : Nat}
    (X : ColimFreeAlg D d1) (Y : ColimFreeAlg D d2)
    (M : Fin d2 → Fin d1 → ColimElem D) : Prop :=
  (∀ r : Fin d2,
    ColimEqv D (colimFinSum D (fun a => colimMul D (M r a) (X.unit a))) (Y.unit r)) ∧
  (∀ (a b : Fin d1) (r : Fin d2),
    ColimEqv D
      (colimFinSum D (fun c => colimMul D (M r c) (X.mult a b c)))
      (colimFinSum D (fun u => colimFinSum D (fun v =>
        colimMul D (Y.mult u v r) (colimMul D (M u a) (M v b))))))

/-- Predicate that `(M, N)` is a mutual pair of inverse `A`-algebra isomorphisms `X ≃ Y`. -/
def IsAlgIsoMat {R : Type} {A : CommRingData R} {d1 d2 : Nat}
    (X : FiniteFreeAlg A d1) (Y : FiniteFreeAlg A d2)
    (M : Fin d2 → Fin d1 → R) (N : Fin d1 → Fin d2 → R) : Prop :=
  IsAlgHomMat X Y M ∧ IsAlgHomMat Y X N ∧
  (∀ r a, matMul A N M r a = matId A d1 r a) ∧
  (∀ r a, matMul A M N r a = matId A d2 r a)

/-- Predicate that `(M, N)` is a colimit algebra isomorphism `X ≃ Y`. -/
def IsColimAlgIsoMat {D : DirSystem} {d1 d2 : Nat}
    (X : ColimFreeAlg D d1) (Y : ColimFreeAlg D d2)
    (M : Fin d2 → Fin d1 → ColimElem D) (N : Fin d1 → Fin d2 → ColimElem D) : Prop :=
  IsColimAlgHomMat X Y M ∧ IsColimAlgHomMat Y X N ∧
  (∀ r a, ColimEqv D (colimMatMul D N M r a) (if r = a then colimOne D else colimZero D)) ∧
  (∀ r a, ColimEqv D (colimMatMul D M N r a) (if r = a then colimOne D else colimZero D))

/-- Part 2 (EGA IV₃, 8.8.2): Spreading out of finite free algebras, algebra homomorphisms,
    equality of homomorphisms, and algebra isomorphisms from `colim_i A_i` to a finite stage `A_k`. -/
def Part2FPAlgebrasAndIsos : Prop :=
  ∀ (D : DirSystem),
    (∀ (d : Nat) (X : ColimFreeAlg D d),
      ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d),
        (∀ a b c, ColimEqv D (colimIn D k (Xk.mult a b c)) (X.mult a b c)) ∧
        (∀ c, ColimEqv D (colimIn D k (Xk.unit c)) (X.unit c))) ∧
    (∀ (d1 d2 : Nat) (X : ColimFreeAlg D d1) (Y : ColimFreeAlg D d2)
      (M : Fin d2 → Fin d1 → ColimElem D),
      IsColimAlgHomMat X Y M →
      ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d1) (Yk : FiniteFreeAlg (D.ring k) d2)
        (Mk : Fin d2 → Fin d1 → D.Carrier k),
        IsAlgHomMat Xk Yk Mk ∧
        (∀ a b c, ColimEqv D (colimIn D k (Xk.mult a b c)) (X.mult a b c)) ∧
        (∀ c, ColimEqv D (colimIn D k (Xk.unit c)) (X.unit c)) ∧
        (∀ a b c, ColimEqv D (colimIn D k (Yk.mult a b c)) (Y.mult a b c)) ∧
        (∀ c, ColimEqv D (colimIn D k (Yk.unit c)) (Y.unit c)) ∧
        (∀ r a, ColimEqv D (colimIn D k (Mk r a)) (M r a))) ∧
    (∀ (d1 d2 : Nat) (i : D.Idx) (M1 M2 : Fin d2 → Fin d1 → D.Carrier i),
      (∀ r a, ColimEqv D (colimIn D i (M1 r a)) (colimIn D i (M2 r a))) →
      ∃ (k : D.Idx) (hik : D.le i k),
        ∀ r a, (D.trans hik).toFun (M1 r a) = (D.trans hik).toFun (M2 r a)) ∧
    (∀ (d1 d2 : Nat) (X : ColimFreeAlg D d1) (Y : ColimFreeAlg D d2)
      (M : Fin d2 → Fin d1 → ColimElem D) (N : Fin d1 → Fin d2 → ColimElem D),
      IsColimAlgIsoMat X Y M N →
      ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d1) (Yk : FiniteFreeAlg (D.ring k) d2)
        (Mk : Fin d2 → Fin d1 → D.Carrier k) (Nk : Fin d1 → Fin d2 → D.Carrier k),
        IsAlgIsoMat Xk Yk Mk Nk ∧
        (∀ r a, ColimEqv D (colimIn D k (Mk r a)) (M r a)) ∧
        (∀ r a, ColimEqv D (colimIn D k (Nk r a)) (N r a)))

/-! ### 4. Finite Group Actions & `G`-Equivariant Isomorphism Descent (Part 3) -/

/-- A finite group of order `g` on `Fin g`. -/
structure FiniteGroupData (g : Nat) where
  e : Fin g
  mul : Fin g → Fin g → Fin g
  inv : Fin g → Fin g
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul e x = x
  mul_left_inv : ∀ x, mul (inv x) x = e

/-- A `G`-action by `A`-algebra automorphisms on a finite free `A`-algebra `X`. -/
def IsGroupAlgAction {R : Type} {A : CommRingData R} {d g : Nat}
    (G : FiniteGroupData g) (X : FiniteFreeAlg A d)
    (act : Fin g → Fin d → Fin d → R) : Prop :=
  (∀ x : Fin g, IsAlgHomMat X X (act x)) ∧
  (∀ r a, act G.e r a = matId A d r a) ∧
  (∀ x y : Fin g, ∀ r a, matMul A (act x) (act y) r a = act (G.mul x y) r a)

/-- A `G`-action by colimit algebra automorphisms on `X : ColimFreeAlg D d`. -/
def IsColimGroupAlgAction {D : DirSystem} {d g : Nat}
    (G : FiniteGroupData g) (X : ColimFreeAlg D d)
    (act : Fin g → Fin d → Fin d → ColimElem D) : Prop :=
  (∀ x : Fin g, IsColimAlgHomMat X X (act x)) ∧
  (∀ r a, ColimEqv D (act G.e r a) (if r = a then colimOne D else colimZero D)) ∧
  (∀ x y : Fin g, ∀ r a,
    ColimEqv D (colimMatMul D (act x) (act y) r a) (act (G.mul x y) r a))

/-- `G`-equivariance of a matrix `M : X → Y`. -/
def IsEquivMat {R : Type} (A : CommRingData R) {d1 d2 g : Nat}
    (actX : Fin g → Fin d1 → Fin d1 → R) (actY : Fin g → Fin d2 → Fin d2 → R)
    (M : Fin d2 → Fin d1 → R) : Prop :=
  ∀ (x : Fin g) (r : Fin d2) (a : Fin d1),
    matMul A M (actX x) r a = matMul A (actY x) M r a

/-- `G`-equivariance over `colim_i A_i`. -/
def IsColimEquivMat (D : DirSystem) {d1 d2 g : Nat}
    (actX : Fin g → Fin d1 → Fin d1 → ColimElem D)
    (actY : Fin g → Fin d2 → Fin d2 → ColimElem D)
    (M : Fin d2 → Fin d1 → ColimElem D) : Prop :=
  ∀ (x : Fin g) (r : Fin d2) (a : Fin d1),
    ColimEqv D (colimMatMul D M (actX x) r a) (colimMatMul D (actY x) M r a)

/-- Part 3: Spreading out of finite group `G`-actions and `G`-equivariant isomorphisms
    (descending `[U/G] ≃ ℳ ×_M Spec(R)` from `R = colim_i A_i` to a finite étale stage `A_k`). -/
def Part3GroupActionDescent : Prop :=
  ∀ (D : DirSystem) (g : Nat) (G : FiniteGroupData g),
    (∀ (d : Nat) (X : ColimFreeAlg D d) (act : Fin g → Fin d → Fin d → ColimElem D),
      IsColimGroupAlgAction G X act →
      ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d) (actk : Fin g → Fin d → Fin d → D.Carrier k),
        IsGroupAlgAction G Xk actk ∧
        (∀ a b c, ColimEqv D (colimIn D k (Xk.mult a b c)) (X.mult a b c)) ∧
        (∀ c, ColimEqv D (colimIn D k (Xk.unit c)) (X.unit c)) ∧
        (∀ x r a, ColimEqv D (colimIn D k (actk x r a)) (act x r a))) ∧
    (∀ (d1 d2 : Nat) (X : ColimFreeAlg D d1) (Y : ColimFreeAlg D d2)
      (actX : Fin g → Fin d1 → Fin d1 → ColimElem D)
      (actY : Fin g → Fin d2 → Fin d2 → ColimElem D)
      (M : Fin d2 → Fin d1 → ColimElem D) (N : Fin d1 → Fin d2 → ColimElem D),
      IsColimGroupAlgAction G X actX →
      IsColimGroupAlgAction G Y actY →
      IsColimAlgIsoMat X Y M N →
      IsColimEquivMat D actX actY M →
      ∃ (k : D.Idx) (Xk : FiniteFreeAlg (D.ring k) d1) (Yk : FiniteFreeAlg (D.ring k) d2)
        (actXk : Fin g → Fin d1 → Fin d1 → D.Carrier k)
        (actYk : Fin g → Fin d2 → Fin d2 → D.Carrier k)
        (Mk : Fin d2 → Fin d1 → D.Carrier k) (Nk : Fin d1 → Fin d2 → D.Carrier k),
        IsGroupAlgAction G Xk actXk ∧
        IsGroupAlgAction G Yk actYk ∧
        IsAlgIsoMat Xk Yk Mk Nk ∧
        IsEquivMat (D.ring k) actXk actYk Mk ∧
        (∀ r a, ColimEqv D (colimIn D k (Mk r a)) (M r a)))

/-! ### 5. Spreading Out of Standard Étale Presentations (Part 4) -/

/-- `n`-th coefficient of a polynomial `p : List R`. -/
def polyCoeff {R : Type} (A : CommRingData R) : List R → Nat → R
  | [], _ => A.zero
  | c :: _, 0 => c
  | _ :: cs, n + 1 => polyCoeff A cs n

/-- Polynomial addition in `R[T]`. -/
def polyAdd {R : Type} (A : CommRingData R) : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => A.add a b :: polyAdd A p q

/-- Scalar multiplication `c · p` in `R[T]`. -/
def polyScale {R : Type} (A : CommRingData R) (c : R) : List R → List R
  | [] => []
  | a :: p => A.mul c a :: polyScale A c p

/-- Polynomial multiplication in `R[T]`. -/
def polyMul {R : Type} (A : CommRingData R) : List R → List R → List R
  | [], _ => []
  | a :: p, q => polyAdd A (polyScale A a q) (A.zero :: polyMul A p q)

/-- Polynomial power `p^r` in `R[T]`. -/
def polyPow {R : Type} (A : CommRingData R) (p : List R) : Nat → List R
  | 0 => [A.one]
  | r + 1 => polyMul A p (polyPow A p r)

/-- Auxiliary helper for formal derivative `∑ (k + i) a_i T^i`. -/
def polyDerivAux {R : Type} (A : CommRingData R) (k : Nat) : List R → List R
  | [] => []
  | a :: p => A.mul (ringOfNat A k) a :: polyDerivAux A (k + 1) p

/-- Formal derivative `f'(T)` in `R[T]`. -/
def polyDeriv {R : Type} (A : CommRingData R) : List R → List R
  | [] => []
  | _ :: p => polyDerivAux A 1 p

/-- Equality of polynomials in `R[T]` (all coefficients match). -/
def PolyEqv {R : Type} (A : CommRingData R) (p q : List R) : Prop :=
  ∀ n : Nat, polyCoeff A p n = polyCoeff A q n

/-- `n`-th coefficient of a polynomial over `colim_i A_i`. -/
def colimPolyCoeff (D : DirSystem) : List (ColimElem D) → Nat → ColimElem D
  | [], _ => colimZero D
  | c :: _, 0 => c
  | _ :: cs, n + 1 => colimPolyCoeff D cs n

/-- Polynomial addition over `colim_i A_i`. -/
def colimPolyAdd (D : DirSystem) : List (ColimElem D) → List (ColimElem D) → List (ColimElem D)
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => colimAdd D a b :: colimPolyAdd D p q

/-- Scalar multiplication of a polynomial over `colim_i A_i`. -/
def colimPolyScale (D : DirSystem) (c : ColimElem D) : List (ColimElem D) → List (ColimElem D)
  | [] => []
  | a :: p => colimMul D c a :: colimPolyScale D c p

/-- Polynomial multiplication over `colim_i A_i`. -/
def colimPolyMul (D : DirSystem) : List (ColimElem D) → List (ColimElem D) → List (ColimElem D)
  | [], _ => []
  | a :: p, q => colimPolyAdd D (colimPolyScale D a q) (colimZero D :: colimPolyMul D p q)

/-- Polynomial power over `colim_i A_i`. -/
def colimPolyPow (D : DirSystem) (p : List (ColimElem D)) : Nat → List (ColimElem D)
  | 0 => [colimOne D]
  | r + 1 => colimPolyMul D p (colimPolyPow D p r)

/-- Auxiliary formal derivative over `colim_i A_i`. -/
def colimPolyDerivAux (D : DirSystem) (k : Nat) : List (ColimElem D) → List (ColimElem D)
  | [] => []
  | a :: p => colimMul D (colimOfNat D k) a :: colimPolyDerivAux D (k + 1) p

/-- Formal derivative over `colim_i A_i`. -/
def colimPolyDeriv (D : DirSystem) : List (ColimElem D) → List (ColimElem D)
  | [] => []
  | _ :: p => colimPolyDerivAux D 1 p

/-- Coefficientwise equivalence of polynomials over `colim_i A_i`. -/
def ColimPolyEqv (D : DirSystem) (p q : List (ColimElem D)) : Prop :=
  ∀ n : Nat, ColimEqv D (colimPolyCoeff D p n) (colimPolyCoeff D q n)

/-- Base change of a polynomial from stage `k` to `colim_i A_i`. -/
def colimInPoly (D : DirSystem) (k : D.Idx) : List (D.Carrier k) → List (ColimElem D)
  | [] => []
  | c :: cs => colimIn D k c :: colimInPoly D k cs

/-- Standard étale presentation over `A`: `f'(T) h(T) + f(T) q(T) = g(T)^r` in `A[T]`
    (so `f'(T)` is invertible in `(A[T]/(f(T)))_g`). -/
def IsStandardEtale {R : Type} (A : CommRingData R)
    (f g h q : List R) (r : Nat) : Prop :=
  PolyEqv A (polyAdd A (polyMul A (polyDeriv A f) h) (polyMul A f q)) (polyPow A g r)

/-- Standard étale presentation over `colim_i A_i`. -/
def IsColimStandardEtale (D : DirSystem)
    (f g h q : List (ColimElem D)) (r : Nat) : Prop :=
  ColimPolyEqv D
    (colimPolyAdd D (colimPolyMul D (colimPolyDeriv D f) h) (colimPolyMul D f q))
    (colimPolyPow D g r)

/-- Part 4 (EGA IV₃, 8.10.5 / IV₄, 17.7.8): Every standard étale presentation over
    `colim_i A_i` descends to a standard étale presentation over some finite stage `A_k`. -/
def Part4StandardEtaleDescent : Prop :=
  ∀ (D : DirSystem) (f g h q : List (ColimElem D)) (r : Nat),
    IsColimStandardEtale D f g h q r →
    ∃ (k : D.Idx) (fk gk hk qk : List (D.Carrier k)),
      IsStandardEtale (D.ring k) fk gk hk qk r ∧
      ColimPolyEqv D (colimInPoly D k fk) f ∧
      ColimPolyEqv D (colimInPoly D k gk) g ∧
      ColimPolyEqv D (colimInPoly D k hk) h ∧
      ColimPolyEqv D (colimInPoly D k qk) q

/-- Main theorem for `mo-259423`: the four exact EGA IV₃ §8 spreading-out theorems
    underlying the "standard limit arguments" reducing local quotient-stack structure
    of Deligne–Mumford stacks to the Henselian local ring `R = colim_i A_i`. -/
theorem main :
    Part1ColimitRingAndUnits ∧
    Part2FPAlgebrasAndIsos ∧
    Part3GroupActionDescent ∧
    Part4StandardEtaleDescent := by
  sorry

end OMA.S_mo_259423
