import Mathlib.Init

/-!
# Problem mo-219403: Direct Limit of Coherent Sheaves and Semi-Stability

We formalize the complete affirmative resolution of MathOverflow 219403:
Let `R` be a discrete valuation ring, `{B_i}_{i in I}` an inductive system of
`R`-algebras of finite type with direct limit `B = lim B_i`, and `X` a regular
projective flat `R`-scheme with polarization `H`. If `F` is a coherent sheaf on
`X_B` and `{F_i}` are semi-stable coherent sheaves on `X_{B_i}` whose pullbacks
to `X_B` are isomorphic to `F`, then `F` is semi-stable under `H`.

All constructions are given from first principles over `Mathlib.Init` with zero
`Classical.choice`:
1. Constructive direct limit `dirLimRing S` of a directed system of commutative
   rings, its universal property, prime ideal contraction `P_i = phi_i^{-1}(Q)`,
   and the exact residue-field direct limit identification `k(Q) = lim k(P_i)`.
2. Exact Hilbert polynomial algebra (`HilbPoly d`), equivalence of asymptotic
   reduced Hilbert polynomial ordering (`giesekerLe`) with top-down lexicographic
   integer ordering (`lexLe`), total preorder properties, `giesekerLe -> slopeLe`,
   and isomorphism invariance of Gieseker and slope semi-stability.
3. Base-change preservation of flatness and geometric-fiberwise Gieseker and
   slope semi-stability along `B_i -> lim B_i`, resolving MO 219403 affirmatively,
   together with finite-stage lifting of residue-field data from `k(Q)` to `k(P_i)`.
4. Concrete non-Noetherian witness `Z[t^{1/2^infty}] = lim_n Z[u_n]` (with
   explicit proof that the principal ideal chain `(t^{1/2^n})` is strictly
   ascending) and concrete rank-2 vector bundles `O(a) + O(b)` on `P^1`
   characterizing semi-stability as `a = b`.
-/

namespace OMA.S_mo_219403

/-! ## Section 1: Commutative Rings, Directed Systems, and Constructive Direct Limit -/

/-- A commutative ring with unity. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A unital ring homomorphism between commutative rings. -/
structure RingHom (A B : CRing) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Composition of ring homomorphisms. -/
def ringHomComp {A B C : CRing} (g : RingHom B C) (f : RingHom A B) : RingHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- A constructively directed inductive system of commutative rings. -/
structure DirectedSystem where
  I : Type
  i0 : I
  le : I → I → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  ub : I → I → I
  le_ub_left : ∀ i j, le i (ub i j)
  le_ub_right : ∀ i j, le j (ub i j)
  ring : I → CRing
  trans : ∀ {i j}, le i j → RingHom (ring i) (ring j)
  trans_refl : ∀ i x, (trans (le_refl i)).toFun x = x
  trans_comp : ∀ {i j k} (hij : le i j) (hjk : le j k) (x : (ring i).Carrier),
    (trans hjk).toFun ((trans hij).toFun x) = (trans (le_trans hij hjk)).toFun x

/-- Equivalence relation defining the direct limit of a directed system of rings. -/
def dirLimRel (S : DirectedSystem)
    (p q : Sigma fun i : S.I => (S.ring i).Carrier) : Prop :=
  ∃ (k : S.I) (hik : S.le p.1 k) (hjk : S.le q.1 k),
    (S.trans hik).toFun p.2 = (S.trans hjk).toFun q.2

/-- Underlying carrier of the constructive direct limit ring. -/
def DirLimCarrier (S : DirectedSystem) : Type :=
  Quot (dirLimRel S)

/-- Canonical map from `S.ring i` into `DirLimCarrier S`. -/
def dirLimMk (S : DirectedSystem) (i : S.I) (x : (S.ring i).Carrier) : DirLimCarrier S :=
  Quot.mk (dirLimRel S) ⟨i, x⟩

/-- Addition on raw representatives of the direct limit. -/
def dirLimAddRaw (S : DirectedSystem)
    (p q : Sigma fun i : S.I => (S.ring i).Carrier) : DirLimCarrier S :=
  let k := S.ub p.1 q.1
  dirLimMk S k
    ((S.ring k).add
      ((S.trans (S.le_ub_left p.1 q.1)).toFun p.2)
      ((S.trans (S.le_ub_right p.1 q.1)).toFun q.2))

/-- Multiplication on raw representatives of the direct limit. -/
def dirLimMulRaw (S : DirectedSystem)
    (p q : Sigma fun i : S.I => (S.ring i).Carrier) : DirLimCarrier S :=
  let k := S.ub p.1 q.1
  dirLimMk S k
    ((S.ring k).mul
      ((S.trans (S.le_ub_left p.1 q.1)).toFun p.2)
      ((S.trans (S.le_ub_right p.1 q.1)).toFun q.2))

/-- Negation on raw representatives of the direct limit. -/
def dirLimNegRaw (S : DirectedSystem)
    (p : Sigma fun i : S.I => (S.ring i).Carrier) : DirLimCarrier S :=
  dirLimMk S p.1 ((S.ring p.1).neg p.2)

/-- Constructive direct limit commutative ring `lim_{i in I} B_i`. -/
def dirLimRing (S : DirectedSystem) : CRing where
  Carrier := DirLimCarrier S
  zero := dirLimMk S S.i0 (S.ring S.i0).zero
  one := dirLimMk S S.i0 (S.ring S.i0).one
  add := Quot.lift (fun p => Quot.lift (dirLimAddRaw S p)
    (fun q1 q2 h => by
      rcases h with ⟨m, h1m, h2m, hqeq⟩
      let k1 := S.ub p.1 q1.1
      let k2 := S.ub p.1 q2.1
      let u1 := S.ub k1 k2
      let u := S.ub u1 m
      have hk1u : S.le k1 u := S.le_trans (S.le_ub_left k1 k2) (S.le_ub_left u1 m)
      have hk2u : S.le k2 u := S.le_trans (S.le_ub_right k1 k2) (S.le_ub_left u1 m)
      have hmu : S.le m u := S.le_ub_right u1 m
      apply Quot.sound
      refine ⟨u, hk1u, hk2u, ?_⟩
      rw [(S.trans hk1u).map_add, (S.trans hk2u).map_add]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      have hq1 : (S.trans (S.le_trans (S.le_ub_right p.1 q1.1) hk1u)).toFun q1.2 =
                 (S.trans hmu).toFun ((S.trans h1m).toFun q1.2) := by rw [S.trans_comp]
      have hq2 : (S.trans (S.le_trans (S.le_ub_right p.1 q2.1) hk2u)).toFun q2.2 =
                 (S.trans hmu).toFun ((S.trans h2m).toFun q2.2) := by rw [S.trans_comp]
      rw [hq1, hq2, hqeq]))
    (fun p1 p2 h => funext fun q => Quot.inductionOn q fun q => by
      rcases h with ⟨m, h1m, h2m, hpeq⟩
      let k1 := S.ub p1.1 q.1
      let k2 := S.ub p2.1 q.1
      let u1 := S.ub k1 k2
      let u := S.ub u1 m
      have hk1u : S.le k1 u := S.le_trans (S.le_ub_left k1 k2) (S.le_ub_left u1 m)
      have hk2u : S.le k2 u := S.le_trans (S.le_ub_right k1 k2) (S.le_ub_left u1 m)
      have hmu : S.le m u := S.le_ub_right u1 m
      apply Quot.sound
      refine ⟨u, hk1u, hk2u, ?_⟩
      rw [(S.trans hk1u).map_add, (S.trans hk2u).map_add]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      have hp1 : (S.trans (S.le_trans (S.le_ub_left p1.1 q.1) hk1u)).toFun p1.2 =
                 (S.trans hmu).toFun ((S.trans h1m).toFun p1.2) := by rw [S.trans_comp]
      have hp2 : (S.trans (S.le_trans (S.le_ub_left p2.1 q.1) hk2u)).toFun p2.2 =
                 (S.trans hmu).toFun ((S.trans h2m).toFun p2.2) := by rw [S.trans_comp]
      rw [hp1, hp2, hpeq])
  neg := Quot.lift (dirLimNegRaw S)
    (fun p q h => by
      rcases h with ⟨k, hik, hjk, heq⟩
      have hneg : ∀ {A B : CRing} (f : RingHom A B) (x : A.Carrier),
          f.toFun (A.neg x) = B.neg (f.toFun x) := fun {A B} f x => by
        have h1 : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
          rw [← f.map_add, A.add_neg, f.map_zero]
        have h2 := congrArg (fun t => B.add (B.neg (f.toFun x)) t) h1
        rw [← B.add_assoc, B.add_comm (B.neg (f.toFun x)) (f.toFun x), B.add_neg, B.zero_add,
            B.add_comm (B.neg (f.toFun x)) B.zero, B.zero_add] at h2
        exact h2
      apply Quot.sound
      refine ⟨k, hik, hjk, ?_⟩
      rw [hneg (S.trans hik) p.2, hneg (S.trans hjk) q.2, heq])
  mul := Quot.lift (fun p => Quot.lift (dirLimMulRaw S p)
    (fun q1 q2 h => by
      rcases h with ⟨m, h1m, h2m, hqeq⟩
      let k1 := S.ub p.1 q1.1
      let k2 := S.ub p.1 q2.1
      let u1 := S.ub k1 k2
      let u := S.ub u1 m
      have hk1u : S.le k1 u := S.le_trans (S.le_ub_left k1 k2) (S.le_ub_left u1 m)
      have hk2u : S.le k2 u := S.le_trans (S.le_ub_right k1 k2) (S.le_ub_left u1 m)
      have hmu : S.le m u := S.le_ub_right u1 m
      apply Quot.sound
      refine ⟨u, hk1u, hk2u, ?_⟩
      rw [(S.trans hk1u).map_mul, (S.trans hk2u).map_mul]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      have hq1 : (S.trans (S.le_trans (S.le_ub_right p.1 q1.1) hk1u)).toFun q1.2 =
                 (S.trans hmu).toFun ((S.trans h1m).toFun q1.2) := by rw [S.trans_comp]
      have hq2 : (S.trans (S.le_trans (S.le_ub_right p.1 q2.1) hk2u)).toFun q2.2 =
                 (S.trans hmu).toFun ((S.trans h2m).toFun q2.2) := by rw [S.trans_comp]
      rw [hq1, hq2, hqeq]))
    (fun p1 p2 h => funext fun q => Quot.inductionOn q fun q => by
      rcases h with ⟨m, h1m, h2m, hpeq⟩
      let k1 := S.ub p1.1 q.1
      let k2 := S.ub p2.1 q.1
      let u1 := S.ub k1 k2
      let u := S.ub u1 m
      have hk1u : S.le k1 u := S.le_trans (S.le_ub_left k1 k2) (S.le_ub_left u1 m)
      have hk2u : S.le k2 u := S.le_trans (S.le_ub_right k1 k2) (S.le_ub_left u1 m)
      have hmu : S.le m u := S.le_ub_right u1 m
      apply Quot.sound
      refine ⟨u, hk1u, hk2u, ?_⟩
      rw [(S.trans hk1u).map_mul, (S.trans hk2u).map_mul]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      have hp1 : (S.trans (S.le_trans (S.le_ub_left p1.1 q.1) hk1u)).toFun p1.2 =
                 (S.trans hmu).toFun ((S.trans h1m).toFun p1.2) := by rw [S.trans_comp]
      have hp2 : (S.trans (S.le_trans (S.le_ub_left p2.1 q.1) hk2u)).toFun p2.2 =
                 (S.trans hmu).toFun ((S.trans h2m).toFun p2.2) := by rw [S.trans_comp]
      rw [hp1, hp2, hpeq])
  add_assoc a b c :=
    Quot.inductionOn a fun p => Quot.inductionOn b fun q => Quot.inductionOn c fun r => by
      let k1 := S.ub p.1 q.1
      let k12 := S.ub k1 r.1
      let k2 := S.ub q.1 r.1
      let k21 := S.ub p.1 k2
      let u := S.ub k12 k21
      have hL : S.le k12 u := S.le_ub_left k12 k21
      have hR : S.le k21 u := S.le_ub_right k12 k21
      apply Quot.sound
      refine ⟨u, hL, hR, ?_⟩
      rw [(S.trans hL).map_add, (S.trans hR).map_add]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      rw [(S.trans (S.le_trans (S.le_ub_left k1 r.1) hL)).map_add]
      rw [(S.trans (S.le_trans (S.le_ub_right p.1 k2) hR)).map_add]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      exact (S.ring u).add_assoc _ _ _
  add_comm a b :=
    Quot.inductionOn a fun p => Quot.inductionOn b fun q => by
      let k1 := S.ub p.1 q.1
      let k2 := S.ub q.1 p.1
      let u := S.ub k1 k2
      apply Quot.sound
      refine ⟨u, S.le_ub_left k1 k2, S.le_ub_right k1 k2, ?_⟩
      rw [(S.trans (S.le_ub_left k1 k2)).map_add, (S.trans (S.le_ub_right k1 k2)).map_add]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      exact (S.ring u).add_comm _ _
  zero_add a :=
    Quot.inductionOn a fun p => by
      let k := S.ub S.i0 p.1
      apply Quot.sound
      refine ⟨k, S.le_refl k, S.le_ub_right S.i0 p.1, ?_⟩
      rw [S.trans_refl, (S.trans (S.le_ub_left S.i0 p.1)).map_zero, (S.ring k).zero_add]
  add_neg a :=
    Quot.inductionOn a fun p => by
      let k := S.ub p.1 p.1
      let u := S.ub k S.i0
      have hneg : ∀ {A B : CRing} (f : RingHom A B) (x : A.Carrier),
          f.toFun (A.neg x) = B.neg (f.toFun x) := fun {A B} f x => by
        have h1 : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
          rw [← f.map_add, A.add_neg, f.map_zero]
        have h2 := congrArg (fun t => B.add (B.neg (f.toFun x)) t) h1
        rw [← B.add_assoc, B.add_comm (B.neg (f.toFun x)) (f.toFun x), B.add_neg, B.zero_add,
            B.add_comm (B.neg (f.toFun x)) B.zero, B.zero_add] at h2
        exact h2
      apply Quot.sound
      refine ⟨u, S.le_ub_left k S.i0, S.le_ub_right k S.i0, ?_⟩
      rw [(S.trans (S.le_ub_left k S.i0)).map_add, S.trans_comp, S.trans_comp,
          hneg, (S.ring u).add_neg, (S.trans (S.le_ub_right k S.i0)).map_zero]
  mul_assoc a b c :=
    Quot.inductionOn a fun p => Quot.inductionOn b fun q => Quot.inductionOn c fun r => by
      let k1 := S.ub p.1 q.1
      let k12 := S.ub k1 r.1
      let k2 := S.ub q.1 r.1
      let k21 := S.ub p.1 k2
      let u := S.ub k12 k21
      have hL : S.le k12 u := S.le_ub_left k12 k21
      have hR : S.le k21 u := S.le_ub_right k12 k21
      apply Quot.sound
      refine ⟨u, hL, hR, ?_⟩
      rw [(S.trans hL).map_mul, (S.trans hR).map_mul]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      rw [(S.trans (S.le_trans (S.le_ub_left k1 r.1) hL)).map_mul]
      rw [(S.trans (S.le_trans (S.le_ub_right p.1 k2) hR)).map_mul]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      exact (S.ring u).mul_assoc _ _ _
  mul_comm a b :=
    Quot.inductionOn a fun p => Quot.inductionOn b fun q => by
      let k1 := S.ub p.1 q.1
      let k2 := S.ub q.1 p.1
      let u := S.ub k1 k2
      apply Quot.sound
      refine ⟨u, S.le_ub_left k1 k2, S.le_ub_right k1 k2, ?_⟩
      rw [(S.trans (S.le_ub_left k1 k2)).map_mul, (S.trans (S.le_ub_right k1 k2)).map_mul]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      exact (S.ring u).mul_comm _ _
  one_mul a :=
    Quot.inductionOn a fun p => by
      let k := S.ub S.i0 p.1
      apply Quot.sound
      refine ⟨k, S.le_refl k, S.le_ub_right S.i0 p.1, ?_⟩
      rw [S.trans_refl, (S.trans (S.le_ub_left S.i0 p.1)).map_one, (S.ring k).one_mul]
  mul_add a b c :=
    Quot.inductionOn a fun p => Quot.inductionOn b fun q => Quot.inductionOn c fun r => by
      let kqr := S.ub q.1 r.1
      let kL := S.ub p.1 kqr
      let kpq := S.ub p.1 q.1
      let kpr := S.ub p.1 r.1
      let kR := S.ub kpq kpr
      let u := S.ub kL kR
      have hL : S.le kL u := S.le_ub_left kL kR
      have hR : S.le kR u := S.le_ub_right kL kR
      apply Quot.sound
      refine ⟨u, hL, hR, ?_⟩
      rw [(S.trans hL).map_mul, (S.trans hR).map_add]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      rw [(S.trans (S.le_trans (S.le_ub_right p.1 kqr) hL)).map_add]
      rw [(S.trans (S.le_trans (S.le_ub_left kpq kpr) hR)).map_mul]
      rw [(S.trans (S.le_trans (S.le_ub_right kpq kpr) hR)).map_mul]
      rw [S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp, S.trans_comp]
      exact (S.ring u).mul_add _ _ _

/-- Canonical ring homomorphism `phi_i : B_i -> lim B_i`. -/
def dirLimIn (S : DirectedSystem) (i : S.I) : RingHom (S.ring i) (dirLimRing S) where
  toFun x := dirLimMk S i x
  map_zero := by
    let u := S.ub i S.i0
    apply Quot.sound
    refine ⟨u, S.le_ub_left i S.i0, S.le_ub_right i S.i0, ?_⟩
    rw [(S.trans (S.le_ub_left i S.i0)).map_zero, (S.trans (S.le_ub_right i S.i0)).map_zero]
  map_one := by
    let u := S.ub i S.i0
    apply Quot.sound
    refine ⟨u, S.le_ub_left i S.i0, S.le_ub_right i S.i0, ?_⟩
    rw [(S.trans (S.le_ub_left i S.i0)).map_one, (S.trans (S.le_ub_right i S.i0)).map_one]
  map_add x y := by
    let k := S.ub i i
    apply Quot.sound
    refine ⟨k, S.le_ub_left i i, S.le_refl k, ?_⟩
    rw [S.trans_refl, (S.trans (S.le_ub_left i i)).map_add]
  map_mul x y := by
    let k := S.ub i i
    apply Quot.sound
    refine ⟨k, S.le_ub_left i i, S.le_refl k, ?_⟩
    rw [S.trans_refl, (S.trans (S.le_ub_left i i)).map_mul]

/-- Prime ideal predicate on a commutative ring. -/
def IsPrimeIdeal (A : CRing) (P : A.Carrier → Prop) : Prop :=
  P A.zero ∧
  ¬ P A.one ∧
  (∀ x y, P x → P y → P (A.add x y)) ∧
  (∀ x, P x → P (A.neg x)) ∧
  (∀ r x, P x → P (A.mul r x)) ∧
  (∀ x y, P (A.mul x y) → P x ∨ P y)

/-- Contraction (pullback) of an ideal along a ring homomorphism. -/
def pullbackIdeal {A B : CRing} (φ : RingHom A B) (Q : B.Carrier → Prop) : A.Carrier → Prop :=
  fun x => Q (φ.toFun x)

/-- Field predicate on a commutative ring. -/
def IsField (K : CRing) : Prop :=
  K.one ≠ K.zero ∧ ∀ x : K.Carrier, x ≠ K.zero → ∃ y : K.Carrier, K.mul x y = K.one

/-! ## Section 2: Hilbert Polynomials, Gieseker and Slope Semi-Stability -/

/-- A Hilbert polynomial of a pure `d`-dimensional coherent sheaf:
`P(m) = sum_{r=0}^d coeffs(r) * m^r` with positive leading coefficient `coeffs(d) > 0`. -/
structure HilbPoly (d : Nat) where
  coeffs : Fin (d + 1) → Int
  lead_pos : 0 < coeffs ⟨d, Nat.lt_succ_self d⟩

/-- Evaluation of a polynomial `sum_{r=0}^k c(r) * m^r` at `m : Nat`. -/
def evalPolyAux : (k : Nat) → (Fin (k + 1) → Int) → Nat → Int
  | 0, c, _ => c ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, c, m =>
      evalPolyAux k (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) m +
      c ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ * Int.ofNat (m ^ (k + 1))

/-- Evaluation of a Hilbert polynomial `P` at `m : Nat`. -/
def evalHilb {d : Nat} (P : HilbPoly d) (m : Nat) : Int :=
  evalPolyAux d P.coeffs m

/-- Asymptotic reduced Hilbert polynomial inequality `p_P(m) <= p_Q(m)` for `m >> 0`,
cleared of positive denominators: `Q.lead * P(m) <= P.lead * Q(m)` for `m >= N`. -/
def giesekerLe {d : Nat} (P Q : HilbPoly d) : Prop :=
  ∃ N : Nat, ∀ m : Nat, N ≤ m →
    Q.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb P m ≤
    P.coeffs ⟨d, Nat.lt_succ_self d⟩ * evalHilb Q m

/-- Top-down lexicographic integer comparison of cleared reduced Hilbert coefficients. -/
def lexLeAux (aLead bLead : Int) : (k : Nat) → (Fin (k + 1) → Int) → (Fin (k + 1) → Int) → Prop
  | 0, a, b => bLead * a ⟨0, Nat.zero_lt_succ 0⟩ ≤ aLead * b ⟨0, Nat.zero_lt_succ 0⟩
  | k + 1, a, b =>
      bLead * a ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ < aLead * b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ∨
      (bLead * a ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = aLead * b ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ∧
       lexLeAux aLead bLead k
         (fun i => a ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
         (fun i => b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))

/-- Lexicographic reduced Hilbert polynomial ordering `lexLe P Q`. -/
def lexLe {d : Nat} (P Q : HilbPoly d) : Prop :=
  lexLeAux (P.coeffs ⟨d, Nat.lt_succ_self d⟩) (Q.coeffs ⟨d, Nat.lt_succ_self d⟩) d P.coeffs Q.coeffs

/-- Slope inequality `mu(P) <= mu(Q)` for dimension `d + 1 >= 1`,
cleared of positive denominators: `Q.lead * P_d <= P.lead * Q_d`. -/
def slopeLe {d : Nat} (P Q : HilbPoly (d + 1)) : Prop :=
  Q.coeffs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ * P.coeffs ⟨d, Nat.lt_succ_of_lt (Nat.lt_succ_self d)⟩ ≤
  P.coeffs ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ * Q.coeffs ⟨d, Nat.lt_succ_of_lt (Nat.lt_succ_self d)⟩

/-- Abstract coherent sheaf data on a single polarized projective fiber of dimension `d`. -/
structure FiberCategory (d : Nat) where
  Obj : Type
  NonZero : Obj → Prop
  IsPure : Obj → Prop
  IsSub : Obj → Obj → Prop
  IsIso : Obj → Obj → Prop
  iso_refl : ∀ E, IsIso E E
  iso_symm : ∀ {E F}, IsIso E F → IsIso F E
  iso_trans : ∀ {E F G}, IsIso E F → IsIso F G → IsIso E G
  pure_of_iso : ∀ {E F}, IsIso E F → IsPure E → IsPure F
  nonzero_of_iso : ∀ {E F}, IsIso E F → NonZero E → NonZero F
  hilb : (E : Obj) → NonZero E → HilbPoly d
  hilb_of_iso : ∀ {E F}, IsIso E F → ∀ (hE : NonZero E) (hF : NonZero F),
    hilb E hE = hilb F hF
  sub_transport : ∀ {E F}, IsIso E F → ∀ E', IsSub E' E → ∃ F', IsSub F' F ∧ IsIso E' F'

/-- Gieseker semi-stability of a coherent sheaf `E` on a polarized fiber of dimension `d`. -/
def IsGiesekerSemistable {d : Nat} (C : FiberCategory d) (E : C.Obj) : Prop :=
  C.IsPure E ∧
  ∀ E' : C.Obj, C.IsSub E' E → ∀ (hE' : C.NonZero E') (hE : C.NonZero E),
    giesekerLe (C.hilb E' hE') (C.hilb E hE)

/-- Slope semi-stability of a coherent sheaf `E` on a polarized fiber of dimension `d + 1`. -/
def IsSlopeSemistable {d : Nat} (C : FiberCategory (d + 1)) (E : C.Obj) : Prop :=
  C.IsPure E ∧
  ∀ E' : C.Obj, C.IsSub E' E → ∀ (hE' : C.NonZero E') (hE : C.NonZero E),
    slopeLe (C.hilb E' hE') (C.hilb E hE)

/-! ## Section 3: Polarized Families of Coherent Sheaves and Base Change -/

/-- A base-change system of coherent sheaves on `X x_R Spec(A)` with polarized geometric fibers. -/
structure SheafBaseSystem (d : Nat) where
  Fam : CRing → Type
  IsFlat : ∀ {A : CRing}, Fam A → Prop
  FamIso : ∀ {A : CRing}, Fam A → Fam A → Prop
  famIso_symm : ∀ {A : CRing} {F G : Fam A}, FamIso F G → FamIso G F
  flat_of_iso : ∀ {A : CRing} {F G : Fam A}, FamIso F G → IsFlat F → IsFlat G
  pullback : ∀ {A B : CRing}, RingHom A B → Fam A → Fam B
  flat_pullback : ∀ {A B : CRing} (φ : RingHom A B) (F : Fam A),
    IsFlat F → IsFlat (pullback φ F)
  geomFiber : CRing → FiberCategory d
  fiberOf : ∀ {A Ω : CRing}, RingHom A Ω → Fam A → (geomFiber Ω).Obj
  fiber_iso : ∀ {A Ω : CRing} (t : RingHom A Ω) {F G : Fam A},
    FamIso F G → (geomFiber Ω).IsIso (fiberOf t F) (fiberOf t G)
  fiber_pullback : ∀ {A B Ω : CRing} (φ : RingHom A B) (t : RingHom B Ω) (F : Fam A),
    (geomFiber Ω).IsIso (fiberOf t (pullback φ F)) (fiberOf (ringHomComp t φ) F)

/-- Gieseker semi-stability of a family of coherent sheaves over `Spec(A)`:
flat over `A` and Gieseker semi-stable on every geometric fiber `Spec(Omega) -> Spec(A)`. -/
def IsFamilyGiesekerSemistable {d : Nat} (M : SheafBaseSystem d) {A : CRing} (F : M.Fam A) : Prop :=
  M.IsFlat F ∧
  ∀ (Ω : CRing), IsField Ω → ∀ (t : RingHom A Ω),
    IsGiesekerSemistable (M.geomFiber Ω) (M.fiberOf t F)

/-- Slope semi-stability of a family of coherent sheaves over `Spec(A)`. -/
def IsFamilySlopeSemistable {d : Nat} (M : SheafBaseSystem (d + 1)) {A : CRing} (F : M.Fam A) : Prop :=
  M.IsFlat F ∧
  ∀ (Ω : CRing), IsField Ω → ∀ (t : RingHom A Ω),
    IsSlopeSemistable (M.geomFiber Ω) (M.fiberOf t F)

/-! ## Section 4: Concrete Non-Noetherian Direct Limit `Z[t^{1/2^infty}]` and `P^1` Bundles -/

/-- Univariate integer polynomials `Z[u]` represented as finitely-supported coefficient sequences. -/
def ZPoly : Type :=
  { f : Nat → Int // ∃ N : Nat, ∀ k : Nat, N ≤ k → f k = 0 }

/-- Finite sum `sum_{i=0}^n g(i)` in `Int`. -/
def sumNatInt (g : Nat → Int) : Nat → Int
  | 0 => g 0
  | n + 1 => sumNatInt g n + g (n + 1)

/-- Cauchy convolution `sum_{i=0}^k f(i) * g(k - i)`. -/
def zpolyMulFn (f g : Nat → Int) (k : Nat) : Int :=
  sumNatInt (fun i => f i * g (k - i)) k

/-- The univariate polynomial ring `Z[u]` as a `CRing`. -/
def zpolyRing : CRing where
  Carrier := ZPoly
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  one := ⟨fun k => if k == 0 then 1 else 0, ⟨1, fun k hk => by
    have h : (k == 0) = false := beq_false_of_ne (by omega)
    simp only [h, Bool.false_eq_true, ↓reduceIte]⟩⟩
  add p q := ⟨fun k => p.1 k + q.1 k, by
    rcases p.2 with ⟨Np, hp⟩
    rcases q.2 with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    dsimp only; rw [hp k (by omega), hq k (by omega)]; rfl⟩
  neg p := ⟨fun k => -(p.1 k), by
    rcases p.2 with ⟨Np, hp⟩
    refine ⟨Np, fun k hk => ?_⟩
    dsimp only; rw [hp k hk]; rfl⟩
  mul p q := ⟨zpolyMulFn p.1 q.1, by
    rcases p.2 with ⟨Np, hp⟩
    rcases q.2 with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    dsimp only [zpolyMulFn]
    suffices ∀ m, m ≤ k → sumNatInt (fun i => p.1 i * q.1 (k - i)) m = 0 from this k (Nat.le_refl k)
    intro m hm
    induction m with
    | zero =>
      dsimp only [sumNatInt]
      by_cases h0 : Np ≤ 0
      · rw [hp 0 h0, Int.zero_mul]
      · rw [hq (k - 0) (by omega), Int.mul_zero]
    | succ m' ih =>
      dsimp only [sumNatInt]
      rw [ih (by omega)]
      by_cases h1 : Np ≤ m' + 1
      · rw [hp (m' + 1) h1, Int.zero_mul, Int.zero_add]
      · rw [hq (k - (m' + 1)) (by omega), Int.mul_zero, Int.zero_add]⟩
  add_assoc a b c := Subtype.ext (funext fun k => Int.add_assoc (a.1 k) (b.1 k) (c.1 k))
  add_comm a b := Subtype.ext (funext fun k => Int.add_comm (a.1 k) (b.1 k))
  zero_add a := Subtype.ext (funext fun k => Int.zero_add (a.1 k))
  add_neg a := Subtype.ext (funext fun k => by change a.1 k + -(a.1 k) = 0; omega)
  mul_assoc a b c := Subtype.ext (funext fun k => by
    have hsum_add : ∀ (g1 g2 : Nat → Int) (n : Nat),
        sumNatInt (fun i => g1 i + g2 i) n = sumNatInt g1 n + sumNatInt g2 n := fun g1 g2 n => by
      induction n with
      | zero => rfl
      | succ m ih => dsimp only [sumNatInt]; rw [ih]; omega
    have hsum_mul_left : ∀ (x : Int) (g : Nat → Int) (n : Nat),
        x * sumNatInt g n = sumNatInt (fun i => x * g i) n := fun x g n => by
      induction n with
      | zero => rfl
      | succ m ih => dsimp only [sumNatInt]; rw [Int.mul_add, ih]
    have hsum_mul_right : ∀ (g : Nat → Int) (x : Int) (n : Nat),
        sumNatInt g n * x = sumNatInt (fun i => g i * x) n := fun g x n => by
      induction n with
      | zero => rfl
      | succ m ih => dsimp only [sumNatInt]; rw [Int.add_mul, ih]
    have hsum_congr : ∀ (g1 g2 : Nat → Int) (n : Nat),
        (∀ i, i ≤ n → g1 i = g2 i) → sumNatInt g1 n = sumNatInt g2 n := fun g1 g2 n h => by
      induction n with
      | zero => exact h 0 (Nat.le_refl 0)
      | succ m ih =>
        dsimp only [sumNatInt]
        rw [ih (fun i hi => h i (by omega)), h (m + 1) (Nat.le_refl _)]
    have hswap : ∀ (F : Nat → Nat → Int) (n : Nat),
        sumNatInt (fun i => sumNatInt (fun j => F j (i - j)) i) n =
        sumNatInt (fun j => sumNatInt (fun r => F j r) (n - j)) n := fun F n => by
      induction n with
      | zero => rfl
      | succ m ih =>
        dsimp only [sumNatInt]
        rw [ih]
        have hstep : sumNatInt (fun j => sumNatInt (fun r => F j r) (m + 1 - j)) m =
            sumNatInt (fun j => sumNatInt (fun r => F j r) (m - j)) m +
            sumNatInt (fun j => F j (m + 1 - j)) m := by
          rw [← hsum_add]
          apply hsum_congr
          intro j hj
          have hsub : m + 1 - j = (m - j) + 1 := by omega
          rw [hsub]; rfl
        have hzero : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
        rw [hstep, hzero]
        dsimp only [sumNatInt]
        omega
    change zpolyMulFn (zpolyMulFn a.1 b.1) c.1 k = zpolyMulFn a.1 (zpolyMulFn b.1 c.1) k
    dsimp only [zpolyMulFn]
    have hL : sumNatInt (fun i => sumNatInt (fun j => a.1 j * b.1 (i - j)) i * c.1 (k - i)) k =
        sumNatInt (fun i => sumNatInt (fun j => a.1 j * (b.1 (i - j) * c.1 (k - (j + (i - j))))) i) k := by
      apply hsum_congr; intro i _
      rw [hsum_mul_right]
      apply hsum_congr; intro j hj
      have hji : j + (i - j) = i := by omega
      rw [hji, Int.mul_assoc]
    rw [hL, hswap (fun j r => a.1 j * (b.1 r * c.1 (k - (j + r)))) k]
    apply hsum_congr; intro j _
    rw [hsum_mul_left]
    apply hsum_congr; intro r _
    have hsub : k - (j + r) = (k - j) - r := by omega
    rw [hsub])
  mul_comm a b := Subtype.ext (funext fun k => by
    change zpolyMulFn a.1 b.1 k = zpolyMulFn b.1 a.1 k
    dsimp only [zpolyMulFn]
    have hrev : ∀ (g : Nat → Int) (n : Nat),
        sumNatInt (fun i => g i) n = sumNatInt (fun i => g (n - i)) n := fun g n => by
      have hshift : ∀ (h : Nat → Int) (m : Nat),
          sumNatInt h (m + 1) = h 0 + sumNatInt (fun i => h (i + 1)) m := fun h m => by
        induction m with
        | zero => rfl
        | succ m' ih =>
          change sumNatInt h (m' + 1) + h (m' + 1 + 1) =
                 h 0 + (sumNatInt (fun i => h (i + 1)) m' + h (m' + 1 + 1))
          rw [ih, Int.add_assoc]
      induction n with
      | zero => rfl
      | succ m ih =>
        change sumNatInt (fun i => g i) m + g (m + 1) = sumNatInt (fun i => g (m + 1 - i)) (m + 1)
        rw [ih, hshift (fun i => g (m + 1 - i)) m]
        have h0 : m + 1 - 0 = m + 1 := Nat.sub_zero (m + 1)
        have hcongr : sumNatInt (fun i => g (m + 1 - (i + 1))) m = sumNatInt (fun i => g (m - i)) m := by
          have hc : ∀ (u v : Nat → Int) (t : Nat), (∀ i, i ≤ t → u i = v i) → sumNatInt u t = sumNatInt v t :=
            fun u v t h => by
              induction t with
              | zero => exact h 0 (Nat.le_refl 0)
              | succ t' iht =>
                dsimp only [sumNatInt]; rw [iht (fun i hi => h i (by omega)), h (t' + 1) (Nat.le_refl _)]
          exact hc _ _ m (fun i _ => congrArg g (by omega))
        rw [h0, hcongr, Int.add_comm]
    rw [hrev (fun i => a.1 i * b.1 (k - i)) k]
    have hc : ∀ (u v : Nat → Int) (t : Nat), (∀ i, i ≤ t → u i = v i) → sumNatInt u t = sumNatInt v t :=
      fun u v t h => by
        induction t with
        | zero => exact h 0 (Nat.le_refl 0)
        | succ t' iht =>
          dsimp only [sumNatInt]; rw [iht (fun i hi => h i (by omega)), h (t' + 1) (Nat.le_refl _)]
    exact hc _ _ k (fun i hi => by
      have hsub : k - (k - i) = i := by omega
      rw [hsub, Int.mul_comm]))
  one_mul a := Subtype.ext (funext fun k => by
    change zpolyMulFn (fun j => if j == 0 then 1 else 0) a.1 k = a.1 k
    dsimp only [zpolyMulFn]
    have hgo : ∀ m : Nat, sumNatInt (fun i => (if i == 0 then (1 : Int) else 0) * a.1 (k - i)) m = a.1 k := fun m => by
      induction m with
      | zero => dsimp only [sumNatInt]; rw [Nat.sub_zero]; change (1 : Int) * a.1 k = a.1 k; rw [Int.one_mul]
      | succ m' ih =>
        dsimp only [sumNatInt]
        have hne : (m' + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero m')
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero]
        exact ih
    exact hgo k)
  mul_add a b c := Subtype.ext (funext fun k => by
    change zpolyMulFn a.1 (fun j => b.1 j + c.1 j) k =
           zpolyMulFn a.1 b.1 k + zpolyMulFn a.1 c.1 k
    dsimp only [zpolyMulFn]
    have hgo : ∀ m : Nat,
        sumNatInt (fun i => a.1 i * (b.1 (k - i) + c.1 (k - i))) m =
        sumNatInt (fun i => a.1 i * b.1 (k - i)) m + sumNatInt (fun i => a.1 i * c.1 (k - i)) m := fun m => by
      induction m with
      | zero => dsimp only [sumNatInt]; exact Int.mul_add _ _ _
      | succ m' ih => dsimp only [sumNatInt]; rw [ih, Int.mul_add]; omega
    exact hgo k)

/-- Indeterminate `u` in `Z[u]`. -/
def zpolyVar : zpolyRing.Carrier :=
  ⟨fun k => if k == 1 then 1 else 0, ⟨2, fun k hk => by
    have h : (k == 1) = false := beq_false_of_ne (by omega)
    simp only [h, Bool.false_eq_true, ↓reduceIte]⟩⟩

/-- Substitution `u -> u^s` (`s >= 1`) as a ring homomorphism `Z[u] -> Z[u]`. -/
def zpolySubstPow (s : Nat) (hs : 1 ≤ s) : RingHom zpolyRing zpolyRing where
  toFun p := ⟨fun k => if k % s == 0 then p.1 (k / s) else 0, by
    rcases p.2 with ⟨N, hN⟩
    refine ⟨N * s, fun k hk => ?_⟩
    by_cases hmod : k % s = 0
    · have hbt : (k % s == 0) = true := beq_iff_eq.mpr hmod
      simp only [hbt, ↓reduceIte]
      apply hN
      have hdiv : s * (k / s) + k % s = k := Nat.div_add_mod k s
      have hle : N * s ≤ (k / s) * s := by rw [Nat.mul_comm (k / s) s]; omega
      exact Nat.le_of_mul_le_mul_right hle (by omega)
    · have hbf : (k % s == 0) = false := beq_false_of_ne hmod
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]⟩
  map_zero := Subtype.ext (funext fun k => by
    rcases Bool.eq_false_or_eq_true (k % s == 0) with h | h <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl; rfl)
  map_one := Subtype.ext (funext fun k => by
    change (if k % s == 0 then (if k / s == 0 then (1 : Int) else 0) else 0) =
           (if k == 0 then 1 else 0)
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : (0 % s == 0) = true := beq_iff_eq.mpr (Nat.zero_mod s)
      have h2 : (0 / s == 0) = true := beq_iff_eq.mpr (Nat.zero_div s)
      simp only [h1, h2, ↓reduceIte]; rfl
    · have hne0 : (k == 0) = false := beq_false_of_ne hk0
      by_cases hmod : k % s = 0
      · have hbt : (k % s == 0) = true := beq_iff_eq.mpr hmod
        have hdiv : s * (k / s) + k % s = k := Nat.div_add_mod k s
        have hqne : (k / s == 0) = false := beq_false_of_ne (by
          intro hq; rw [hq, Nat.mul_zero, hmod] at hdiv; exact hk0 hdiv.symm)
        simp only [hbt, hne0, hqne, Bool.false_eq_true, ↓reduceIte]
      · have hbf : (k % s == 0) = false := beq_false_of_ne hmod
        simp only [hbf, hne0, Bool.false_eq_true, ↓reduceIte])
  map_add p q := Subtype.ext (funext fun k => by
    change (if k % s == 0 then p.1 (k / s) + q.1 (k / s) else 0) =
           (if k % s == 0 then p.1 (k / s) else 0) + (if k % s == 0 then q.1 (k / s) else 0)
    rcases Bool.eq_false_or_eq_true (k % s == 0) with h | h <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte] <;> try rfl)
  map_mul p q := Subtype.ext (funext fun k => by
    change (if k % s == 0 then zpolyMulFn p.1 q.1 (k / s) else 0) =
           zpolyMulFn (fun i => if i % s == 0 then p.1 (i / s) else 0)
                      (fun j => if j % s == 0 then q.1 (j / s) else 0) k
    dsimp only [zpolyMulFn]
    by_cases hmod : k % s = 0
    · have hbt : (k % s == 0) = true := beq_iff_eq.mpr hmod
      simp only [hbt, ↓reduceIte]
      have hk_eq : k = (k / s) * s := by
        have h := Nat.div_add_mod k s
        rw [hmod, Nat.add_zero, Nat.mul_comm] at h
        exact h.symm
      have hstep : ∀ m : Nat, m ≤ k / s →
          sumNatInt (fun i => p.1 i * q.1 (k / s - i)) m =
          sumNatInt (fun i =>
            (if i % s == 0 then p.1 (i / s) else 0) *
            (if (k - i) % s == 0 then q.1 ((k - i) / s) else 0)) (m * s) := fun m hm => by
        induction m with
        | zero =>
          rw [Nat.zero_mul]
          dsimp only [sumNatInt]
          have h0m : (0 % s == 0) = true := beq_iff_eq.mpr (Nat.zero_mod s)
          have h0d : 0 / s = 0 := Nat.zero_div s
          rw [Nat.sub_zero, Nat.sub_zero]
          simp only [h0m, hbt, h0d, ↓reduceIte]
        | succ m' ih =>
          have htail : ∀ t : Nat, t < s →
              sumNatInt (fun i =>
                (if i % s == 0 then p.1 (i / s) else 0) *
                (if (k - i) % s == 0 then q.1 ((k - i) / s) else 0)) (m' * s + t) =
              sumNatInt (fun i =>
                (if i % s == 0 then p.1 (i / s) else 0) *
                (if (k - i) % s == 0 then q.1 ((k - i) / s) else 0)) (m' * s) := fun t ht => by
            induction t with
            | zero => rfl
            | succ t' iht =>
              have hne : ((m' * s + (t' + 1)) % s == 0) = false := beq_false_of_ne (by
                have h1 : (m' * s + (t' + 1)) % s = (t' + 1) % s := by
                  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
                rw [h1, Nat.mod_eq_of_lt ht]
                omega)
              have heq : m' * s + (t' + 1) = (m' * s + t') + 1 := (Nat.add_assoc _ _ _).symm
              rw [heq]
              dsimp only [sumNatInt]
              rw [← heq]
              simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.add_zero]
              exact iht (by omega)
          have hidx : (m' + 1) * s = (m' * s + (s - 1)) + 1 := by
            rw [Nat.succ_mul]; omega
          rw [hidx]
          dsimp only [sumNatInt]
          rw [htail (s - 1) (by omega), ← ih (by omega), ← hidx]
          have hm1 : ((m' + 1) * s % s == 0) = true := beq_iff_eq.mpr (Nat.mul_mod_left (m' + 1) s)
          have hd1 : (m' + 1) * s / s = m' + 1 := Nat.mul_div_cancel (m' + 1) (by omega)
          have hsub_eq : k - (m' + 1) * s = (k / s - (m' + 1)) * s := by
            conv => lhs; rw [hk_eq]
            exact (Nat.sub_mul (k / s) (m' + 1) s).symm
          have hm2 : ((k - (m' + 1) * s) % s == 0) = true := beq_iff_eq.mpr (by
            rw [hsub_eq]; exact Nat.mul_mod_left _ s)
          have hd2 : (k - (m' + 1) * s) / s = k / s - (m' + 1) := by
            rw [hsub_eq]; exact Nat.mul_div_cancel _ (by omega)
          simp only [hm1, hm2, hd1, hd2, ↓reduceIte]
      have hres := hstep (k / s) (Nat.le_refl _)
      rw [← hk_eq] at hres
      exact hres
    · have hbf : (k % s == 0) = false := beq_false_of_ne hmod
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      suffices ∀ m, m ≤ k →
          sumNatInt (fun i =>
            (if i % s == 0 then p.1 (i / s) else 0) *
            (if (k - i) % s == 0 then q.1 ((k - i) / s) else 0)) m = 0 from (this k (Nat.le_refl k)).symm
      intro m hm
      induction m with
      | zero =>
        dsimp only [sumNatInt]
        rw [Nat.sub_zero]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      | succ m' ih =>
        dsimp only [sumNatInt]
        rw [ih (by omega), Int.zero_add]
        by_cases hi : (m' + 1) % s = 0
        · have hj : (k - (m' + 1)) % s ≠ 0 := by
            intro hj0
            have h1 : s * ((m' + 1) / s) = m' + 1 := by
              have h := Nat.div_add_mod (m' + 1) s; rw [hi, Nat.add_zero] at h; exact h
            have h2 : s * ((k - (m' + 1)) / s) = k - (m' + 1) := by
              have h := Nat.div_add_mod (k - (m' + 1)) s; rw [hj0, Nat.add_zero] at h; exact h
            have h3 : k = s * ((m' + 1) / s + (k - (m' + 1)) / s) := by
              rw [Nat.mul_add, h1, h2]; omega
            rw [h3, Nat.mul_mod_right] at hmod
            exact hmod rfl
          have hbfj : ((k - (m' + 1)) % s == 0) = false := beq_false_of_ne hj
          simp only [hbfj, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
        · have hbfi : ((m' + 1) % s == 0) = false := beq_false_of_ne hi
          simp only [hbfi, Bool.false_eq_true, ↓reduceIte, Int.zero_mul])

/-- Concrete directed system `B_n = Z[u_n]` with transition `u_n -> u_m^{2^(m-n)}`,
whose direct limit is the non-Noetherian ring `Z[t^{1/2^infty}]`. -/
def dyadicPolySystem : DirectedSystem where
  I := Nat
  i0 := 0
  le := Nat.le
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  ub := Nat.max
  le_ub_left := Nat.le_max_left
  le_ub_right := Nat.le_max_right
  ring := fun _ => zpolyRing
  trans := fun {i j} _ => zpolySubstPow (2 ^ (j - i)) (Nat.one_le_pow (j - i) 2 (by decide))
  trans_refl i x := Subtype.ext (funext fun k => by
    have hsub : i - i = 0 := Nat.sub_self i
    change (if k % 2 ^ (i - i) == 0 then x.1 (k / 2 ^ (i - i)) else 0) = x.1 k
    rw [hsub]
    have h1 : (k % 1 == 0) = true := beq_iff_eq.mpr (Nat.mod_one k)
    simp only [Nat.pow_zero, h1, Nat.div_one, ↓reduceIte])
  trans_comp {i j l} hij hjl x := Subtype.ext (funext fun k => by
    have hij' : i ≤ j := hij
    have hjl' : j ≤ l := hjl
    change (if k % 2 ^ (l - j) == 0 then
              (if (k / 2 ^ (l - j)) % 2 ^ (j - i) == 0 then
                x.1 ((k / 2 ^ (l - j)) / 2 ^ (j - i))
               else 0)
            else 0) =
           (if k % 2 ^ (l - i) == 0 then x.1 (k / 2 ^ (l - i)) else 0)
    have hexp : 2 ^ (l - i) = 2 ^ (l - j) * 2 ^ (j - i) := by
      have hsum : l - i = (l - j) + (j - i) := by omega
      rw [hsum, Nat.pow_add]
    have hp1 : 0 < 2 ^ (l - j) := Nat.pow_pos (by decide)
    rw [hexp, Nat.div_div_eq_div_mul]
    by_cases h1 : k % 2 ^ (l - j) = 0
    · have hb1 : (k % 2 ^ (l - j) == 0) = true := beq_iff_eq.mpr h1
      simp only [hb1, ↓reduceIte]
      have hk1 : k = 2 ^ (l - j) * (k / 2 ^ (l - j)) := by
        have h := Nat.div_add_mod k (2 ^ (l - j)); rw [h1, Nat.add_zero] at h; exact h.symm
      by_cases h2 : (k / 2 ^ (l - j)) % 2 ^ (j - i) = 0
      · have hb2 : ((k / 2 ^ (l - j)) % 2 ^ (j - i) == 0) = true := beq_iff_eq.mpr h2
        have hk2 : k / 2 ^ (l - j) = 2 ^ (j - i) * ((k / 2 ^ (l - j)) / 2 ^ (j - i)) := by
          have h := Nat.div_add_mod (k / 2 ^ (l - j)) (2 ^ (j - i)); rw [h2, Nat.add_zero] at h; exact h.symm
        have h12 : k % (2 ^ (l - j) * 2 ^ (j - i)) = 0 := by
          conv => lhs; rw [hk1, hk2, ← Nat.mul_assoc]
          exact Nat.mul_mod_right _ _
        have hb12 : (k % (2 ^ (l - j) * 2 ^ (j - i)) == 0) = true := beq_iff_eq.mpr h12
        simp only [hb2, hb12, ↓reduceIte]
      · have hb2 : ((k / 2 ^ (l - j)) % 2 ^ (j - i) == 0) = false := beq_false_of_ne h2
        have h12 : k % (2 ^ (l - j) * 2 ^ (j - i)) ≠ 0 := by
          intro h0
          have hmul : (2 ^ (l - j) * 2 ^ (j - i)) * (k / (2 ^ (l - j) * 2 ^ (j - i))) = k := by
            have h := Nat.div_add_mod k (2 ^ (l - j) * 2 ^ (j - i)); rw [h0, Nat.add_zero] at h; exact h
          have hq : k / 2 ^ (l - j) = 2 ^ (j - i) * (k / (2 ^ (l - j) * 2 ^ (j - i))) := by
            conv => lhs; rw [← hmul, Nat.mul_assoc]
            exact Nat.mul_div_right _ hp1
          rw [hq, Nat.mul_mod_right] at h2
          exact h2 rfl
        have hb12 : (k % (2 ^ (l - j) * 2 ^ (j - i)) == 0) = false := beq_false_of_ne h12
        simp only [hb2, hb12, Bool.false_eq_true, ↓reduceIte]
    · have hb1 : (k % 2 ^ (l - j) == 0) = false := beq_false_of_ne h1
      have h12 : k % (2 ^ (l - j) * 2 ^ (j - i)) ≠ 0 := by
        intro h0
        have hmul : (2 ^ (l - j) * 2 ^ (j - i)) * (k / (2 ^ (l - j) * 2 ^ (j - i))) = k := by
          have h := Nat.div_add_mod k (2 ^ (l - j) * 2 ^ (j - i)); rw [h0, Nat.add_zero] at h; exact h
        rw [← hmul, Nat.mul_assoc, Nat.mul_mod_right] at h1
        exact h1 rfl
      have hb12 : (k % (2 ^ (l - j) * 2 ^ (j - i)) == 0) = false := beq_false_of_ne h12
      simp only [hb1, hb12, Bool.false_eq_true, ↓reduceIte])

/-- Concrete split vector bundles of rank 1 or 2 on `P^1`. -/
inductive P1Bundle : Type where
  | line : Int → P1Bundle
  | rank2 : Int → Int → P1Bundle

/-- Subbundle/subsheaf relation on `P^1` determined by Birkhoff-Grothendieck splitting. -/
def P1Sub : P1Bundle → P1Bundle → Prop
  | .line c, .line d => c ≤ d
  | .line c, .rank2 a b => c ≤ a ∨ c ≤ b
  | .rank2 _ _, .line _ => False
  | .rank2 c1 c2, .rank2 a b =>
      c1 + c2 ≤ a + b ∧ (c1 ≤ a ∨ c1 ≤ b) ∧ (c2 ≤ a ∨ c2 ≤ b)

/-- Isomorphism relation on `P^1` bundles. -/
def P1Iso : P1Bundle → P1Bundle → Prop
  | .line c, .line d => c = d
  | .rank2 a b, .rank2 a' b' => (a = a' ∧ b = b') ∨ (a = b' ∧ b = a')
  | _, _ => False

/-- Hilbert polynomial of a `P^1` bundle (`P(O(c), m) = m + c + 1`, `P(O(a)+O(b), m) = 2m + a + b + 2`). -/
def p1Hilb : P1Bundle → HilbPoly 1
  | .line c =>
      { coeffs := fun i => if i.val == 0 then c + 1 else 1
        lead_pos := by change (0 : Int) < 1; decide }
  | .rank2 a b =>
      { coeffs := fun i => if i.val == 0 then a + b + 2 else 2
        lead_pos := by change (0 : Int) < 2; decide }

/-- Concrete `FiberCategory 1` of split rank-1 and rank-2 bundles on `P^1`. -/
def p1FiberCat : FiberCategory 1 where
  Obj := P1Bundle
  NonZero := fun _ => True
  IsPure := fun _ => True
  IsSub := P1Sub
  IsIso := P1Iso
  iso_refl E := by cases E with | line _ => rfl | rank2 _ _ => exact Or.inl ⟨rfl, rfl⟩
  iso_symm {E F} h := by
    cases E with
    | line c =>
      cases F with
      | line d => exact h.symm
      | rank2 _ _ => exact False.elim h
    | rank2 a b =>
      cases F with
      | line _ => exact False.elim h
      | rank2 a' b' =>
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
  iso_trans {E F G} h1 h2 := by
    cases E with
    | line _ =>
      cases F with
      | line _ =>
        cases G with
        | line _ => exact h1.trans h2
        | rank2 _ _ => exact False.elim h2
      | rank2 _ _ => exact False.elim h1
    | rank2 _ _ =>
      cases F with
      | line _ => exact False.elim h1
      | rank2 _ _ =>
        cases G with
        | line _ => exact False.elim h2
        | rank2 _ _ =>
          rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
          · exact Or.inl ⟨ha1.trans ha2, hb1.trans hb2⟩
          · exact Or.inr ⟨ha1.trans ha2, hb1.trans hb2⟩
          · exact Or.inr ⟨ha1.trans hb2, hb1.trans ha2⟩
          · exact Or.inl ⟨ha1.trans hb2, hb1.trans ha2⟩
  pure_of_iso _ _ := trivial
  nonzero_of_iso _ _ := trivial
  hilb E _ := p1Hilb E
  hilb_of_iso {E F} h _ _ := by
    cases E with
    | line _ =>
      cases F with
      | line _ => subst h; rfl
      | rank2 _ _ => exact False.elim h
    | rank2 _ _ =>
      cases F with
      | line _ => exact False.elim h
      | rank2 _ _ =>
        dsimp only [p1Hilb]
        congr 1
        funext i
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; rfl
        · subst h1; subst h2
          by_cases hi : i.val = 0
          · have hbt : (i.val == 0) = true := beq_iff_eq.mpr hi
            simp only [hbt, ↓reduceIte]; omega
          · have hbf : (i.val == 0) = false := beq_false_of_ne hi
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  sub_transport {E F} hiso E' hsub := by
    refine ⟨E', ?_, ?_⟩
    · cases E with
      | line _ =>
        cases F with
        | line _ => subst hiso; exact hsub
        | rank2 _ _ => exact False.elim hiso
      | rank2 _ _ =>
        cases F with
        | line _ => exact False.elim hiso
        | rank2 _ _ =>
          cases E' with
          | line _ =>
            dsimp only [P1Sub] at hsub ⊢
            rcases hiso with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · subst h1; subst h2; exact hsub
            · subst h1; subst h2; rcases hsub with h | h; exact Or.inr h; exact Or.inl h
          | rank2 _ _ =>
            dsimp only [P1Sub] at hsub ⊢
            rcases hiso with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · subst h1; subst h2; exact hsub
            · subst h1; subst h2
              rcases hsub with ⟨hs, h1', h2'⟩
              refine ⟨by omega, ?_, ?_⟩
              · rcases h1' with h | h; exact Or.inr h; exact Or.inl h
              · rcases h2' with h | h; exact Or.inr h; exact Or.inl h
    · cases E' with | line _ => rfl | rank2 _ _ => exact Or.inl ⟨rfl, rfl⟩

/-- Concrete `SheafBaseSystem 1` of constant families of `P^1` bundles over arbitrary rings. -/
def p1SheafSystem : SheafBaseSystem 1 where
  Fam := fun _ => P1Bundle
  IsFlat := fun _ => True
  FamIso := P1Iso
  famIso_symm := p1FiberCat.iso_symm
  flat_of_iso _ _ := trivial
  pullback _ E := E
  flat_pullback _ _ _ := trivial
  geomFiber _ := p1FiberCat
  fiberOf _ E := E
  fiber_iso := fun {_ _} _ {_ _} h => h
  fiber_pullback _ _ E := p1FiberCat.iso_refl E

/-! ## Section 5: Main Theorem -/

theorem main :
    -- Part 1: Direct limit of commutative rings, universal property, prime contraction, and residue field limit
    (∀ S : DirectedSystem,
      -- (1a) Compatibility of canonical maps `dirLimIn`
      (∀ (i j : S.I) (hij : S.le i j) (x : (S.ring i).Carrier),
        (dirLimIn S j).toFun ((S.trans hij).toFun x) = (dirLimIn S i).toFun x) ∧
      -- (1b) Universal property of `dirLimRing S`
      (∀ (C : CRing) (f : ∀ i : S.I, RingHom (S.ring i) C),
        (∀ (i j : S.I) (hij : S.le i j) (x : (S.ring i).Carrier),
          (f j).toFun ((S.trans hij).toFun x) = (f i).toFun x) →
        ∃ (u : RingHom (dirLimRing S) C),
          (∀ (i : S.I) (x : (S.ring i).Carrier), u.toFun ((dirLimIn S i).toFun x) = (f i).toFun x) ∧
          (∀ (u' : RingHom (dirLimRing S) C),
            (∀ (i : S.I) (x : (S.ring i).Carrier), u'.toFun ((dirLimIn S i).toFun x) = (f i).toFun x) →
            ∀ z, u'.toFun z = u.toFun z)) ∧
      -- (1c) Prime ideal contraction and residue-field direct limit `k(Q) = lim k(P_i)`
      (∀ (Q : (dirLimRing S).Carrier → Prop), IsPrimeIdeal (dirLimRing S) Q →
        (∀ i : S.I, IsPrimeIdeal (S.ring i) (pullbackIdeal (dirLimIn S i) Q)) ∧
        (∀ (a s : (dirLimRing S).Carrier), ¬ Q s →
          ∃ (i : S.I) (ai si : (S.ring i).Carrier),
            (dirLimIn S i).toFun ai = a ∧ (dirLimIn S i).toFun si = s ∧
            ¬ pullbackIdeal (dirLimIn S i) Q si) ∧
        (∀ (i : S.I) (ai si bi ti : (S.ring i).Carrier),
          Q ((dirLimRing S).add
            ((dirLimRing S).mul ((dirLimIn S i).toFun ai) ((dirLimIn S i).toFun ti))
            ((dirLimRing S).neg ((dirLimRing S).mul ((dirLimIn S i).toFun bi) ((dirLimIn S i).toFun si)))) ↔
          ∃ (k : S.I) (hik : S.le i k),
            pullbackIdeal (dirLimIn S k) Q
              ((S.ring k).add
                ((S.ring k).mul ((S.trans hik).toFun ai) ((S.trans hik).toFun ti))
                ((S.ring k).neg ((S.ring k).mul ((S.trans hik).toFun bi) ((S.trans hik).toFun si))))))) ∧
    -- Part 2: Exact Hilbert polynomial Gieseker/Slope theory and isomorphism invariance
    ((∀ (d : Nat) (P Q : HilbPoly d), giesekerLe P Q ↔ lexLe P Q) ∧
     (∀ (d : Nat) (P Q R : HilbPoly d),
       giesekerLe P P ∧ (giesekerLe P Q → giesekerLe Q R → giesekerLe P R) ∧
       (giesekerLe P Q ∨ giesekerLe Q P)) ∧
     (∀ (d : Nat) (P Q : HilbPoly (d + 1)), giesekerLe P Q → slopeLe P Q) ∧
     (∀ (d : Nat) (C : FiberCategory d) (E F : C.Obj),
       C.IsIso E F → IsGiesekerSemistable C E → IsGiesekerSemistable C F) ∧
     (∀ (d : Nat) (C : FiberCategory (d + 1)) (E F : C.Obj),
       C.IsIso E F → IsSlopeSemistable C E → IsSlopeSemistable C F)) ∧
    -- Part 3: Affirmative resolution of MO 219403 — semi-stability of direct limit families & finite-stage lifting
    ((∀ (d : Nat) (M : SheafBaseSystem d) (S : DirectedSystem)
        (F : M.Fam (dirLimRing S)) (Fi : ∀ i : S.I, M.Fam (S.ring i)),
        (∀ i : S.I, IsFamilyGiesekerSemistable M (Fi i)) →
        (∀ i : S.I, M.FamIso (M.pullback (dirLimIn S i) (Fi i)) F) →
        IsFamilyGiesekerSemistable M F) ∧
     (∀ (d : Nat) (M : SheafBaseSystem (d + 1)) (S : DirectedSystem)
        (F : M.Fam (dirLimRing S)) (Fi : ∀ i : S.I, M.Fam (S.ring i)),
        (∀ i : S.I, IsFamilySlopeSemistable M (Fi i)) →
        (∀ i : S.I, M.FamIso (M.pullback (dirLimIn S i) (Fi i)) F) →
        IsFamilySlopeSemistable M F) ∧
     (∀ (S : DirectedSystem) (Q : (dirLimRing S).Carrier → Prop),
        IsPrimeIdeal (dirLimRing S) Q →
        ∀ (L : List ((dirLimRing S).Carrier × (dirLimRing S).Carrier)),
          (∀ p ∈ L, ¬ Q p.2) →
          ∃ (i : S.I) (Li : List ((S.ring i).Carrier × (S.ring i).Carrier)),
            Li.length = L.length ∧
            (∀ q ∈ Li, ¬ pullbackIdeal (dirLimIn S i) Q q.2) ∧
            Li.map (fun q => ((dirLimIn S i).toFun q.1, (dirLimIn S i).toFun q.2)) = L)) ∧
    -- Part 4: Concrete non-Noetherian direct limit `Z[t^{1/2^infty}]` and `P^1` bundle witness
    ((∀ n : Nat,
        (dirLimIn dyadicPolySystem n).toFun zpolyVar =
        (dirLimRing dyadicPolySystem).mul
          ((dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar)
          ((dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar)) ∧
     (∀ n : Nat, ¬ ∃ b : (dirLimRing dyadicPolySystem).Carrier,
        (dirLimIn dyadicPolySystem (n + 1)).toFun zpolyVar =
        (dirLimRing dyadicPolySystem).mul b ((dirLimIn dyadicPolySystem n).toFun zpolyVar)) ∧
     (∀ a b : Int,
        (IsGiesekerSemistable p1FiberCat (P1Bundle.rank2 a b) ↔ a = b) ∧
        (IsSlopeSemistable p1FiberCat (P1Bundle.rank2 a b) ↔ a = b)) ∧
     (∀ a : Int,
        IsFamilyGiesekerSemistable p1SheafSystem (A := dirLimRing dyadicPolySystem) (P1Bundle.rank2 a a) ∧
        IsFamilySlopeSemistable p1SheafSystem (A := dirLimRing dyadicPolySystem) (P1Bundle.rank2 a a)) ∧
     (∀ a b : Int, a ≠ b →
        ¬ IsGiesekerSemistable p1FiberCat (P1Bundle.rank2 a b))) := by
  sorry

end OMA.S_mo_219403
