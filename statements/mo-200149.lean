import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_200149

/-- A finite quiver with numVerts vertices and numArrs u v arrows from u to v. -/
structure FinQuiver where
  numVerts : Nat
  numArrs : Fin numVerts → Fin numVerts → Nat

/-- Directed paths from u to v in a finite quiver Q (left-to-right composition). -/
inductive Path (Q : FinQuiver) : Fin Q.numVerts → Fin Q.numVerts → Type
  | nil (u : Fin Q.numVerts) : Path Q u u
  | cons {u v w : Fin Q.numVerts} (a : Fin (Q.numArrs u v)) (p : Path Q v w) : Path Q u w

/-- Length (number of arrows) of a path. -/
def pathLen {Q : FinQuiver} {u v : Fin Q.numVerts} : Path Q u v → Nat
  | Path.nil _ => 0
  | Path.cons _ p => 1 + pathLen p

/-- Concatenation (multiplication in the path algebra) of paths. -/
def pathComp {Q : FinQuiver} {u v w : Fin Q.numVerts} :
    Path Q u v → Path Q v w → Path Q u w
  | Path.nil _, q => q
  | Path.cons a p, q => Path.cons a (pathComp p q)

/-- Decidable Boolean equality on paths with the same endpoints. -/
def pathEq {Q : FinQuiver} {u v : Fin Q.numVerts} : Path Q u v → Path Q u v → Bool
  | Path.nil _, Path.nil _ => true
  | @Path.cons _ _ v1 _ a1 p1, @Path.cons _ _ v2 _ a2 p2 =>
      if h : v1 = v2 then
        match h with
        | rfl => decide (a1 = a2) && pathEq p1 p2
      else false
  | _, _ => false

/-- Basis element of P_0 = KQ tensor_E KQ with endpoints (u, v): p tensor_mid q. -/
structure Term0 (Q : FinQuiver) (u v : Fin Q.numVerts) where
  mid : Fin Q.numVerts
  left : Path Q u mid
  right : Path Q mid v

/-- Decidable Boolean equality on Term0. -/
def term0Eq {Q : FinQuiver} {u v : Fin Q.numVerts} : Term0 Q u v → Term0 Q u v → Bool
  | ⟨m1, l1, r1⟩, ⟨m2, l2, r2⟩ =>
    if h : m1 = m2 then
      match h with
      | rfl => pathEq l1 l2 && pathEq r1 r2
    else false

/-- Basis element of P_1 = bigoplus_{a : src -> tgt} (KQ e_src) tensor (e_tgt KQ)
    with outer endpoints (u, v): pre tensor_a suf. -/
structure Term1 (Q : FinQuiver) (u v : Fin Q.numVerts) where
  src : Fin Q.numVerts
  tgt : Fin Q.numVerts
  arr : Fin (Q.numArrs src tgt)
  pre : Path Q u src
  suf : Path Q tgt v

/-- Decidable Boolean equality on Term1. -/
def term1Eq {Q : FinQuiver} {u v : Fin Q.numVerts} : Term1 Q u v → Term1 Q u v → Bool
  | ⟨s1, tg1, a1, p1, q1⟩, ⟨s2, tg2, a2, p2, q2⟩ =>
    if h1 : s1 = s2 then
      if h2 : tg1 = tg2 then
        match h1, h2 with
        | rfl, rfl => decide (a1 = a2) && pathEq p1 p2 && pathEq q1 q2
      else false
    else false

/-- Formal Z-linear combinations of paths, P_0 terms, and P_1 terms. -/
abbrev PPoly (Q : FinQuiver) (u v : Fin Q.numVerts) := List (Path Q u v × Int)
abbrev Bimod0 (Q : FinQuiver) (u v : Fin Q.numVerts) := List (Term0 Q u v × Int)
abbrev Bimod1 (Q : FinQuiver) (u v : Fin Q.numVerts) := List (Term1 Q u v × Int)

def pCoeff {Q : FinQuiver} {u v : Fin Q.numVerts}
    (x : PPoly Q u v) (p : Path Q u v) : Int :=
  match x with
  | [] => 0
  | (q, c) :: rest => (if pathEq q p then c else 0) + pCoeff rest p

def b0Coeff {Q : FinQuiver} {u v : Fin Q.numVerts}
    (x : Bimod0 Q u v) (t : Term0 Q u v) : Int :=
  match x with
  | [] => 0
  | (s, c) :: rest => (if term0Eq s t then c else 0) + b0Coeff rest t

def b1Coeff {Q : FinQuiver} {u v : Fin Q.numVerts}
    (x : Bimod1 Q u v) (t : Term1 Q u v) : Int :=
  match x with
  | [] => 0
  | (s, c) :: rest => (if term1Eq s t then c else 0) + b1Coeff rest t

/-- Scale a Bimod1 element by an integer. -/
def scale1 {Q : FinQuiver} {u v : Fin Q.numVerts}
    (c : Int) (x : Bimod1 Q u v) : Bimod1 Q u v :=
  x.map (fun tc => (tc.1, c * tc.2))

/-- Left and right path-algebra bimodule actions on P_1. -/
def leftMul1 {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (x : Bimod1 Q v w) : Bimod1 Q u w :=
  x.map (fun tc => (⟨tc.1.src, tc.1.tgt, tc.1.arr, pathComp p tc.1.pre, tc.1.suf⟩, tc.2))

def rightMul1 {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (x : Bimod1 Q u v) (q : Path Q v w) : Bimod1 Q u w :=
  x.map (fun tc => (⟨tc.1.src, tc.1.tgt, tc.1.arr, tc.1.pre, pathComp tc.1.suf q⟩, tc.2))

/-- Left and right path-algebra multiplication on PPoly. -/
def polyLeftMul {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (x : PPoly Q v w) : PPoly Q u w :=
  x.map (fun qc => (pathComp p qc.1, qc.2))

def polyRightMul {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (x : PPoly Q u v) (q : Path Q v w) : PPoly Q u w :=
  x.map (fun pc => (pathComp pc.1 q, pc.2))

/-- Fox bimodule derivation delta : Path Q u v -> P_1(u, v), sending a path
    a_1 ... a_m to sum_k (a_1 ... a_{k-1}) tensor_{a_k} (a_{k+1} ... a_m). -/
def foxDerivPath {Q : FinQuiver} {u v : Fin Q.numVerts} :
    Path Q u v → Bimod1 Q u v
  | Path.nil _ => []
  | @Path.cons _ u' v' _ a rest =>
      (⟨u', v', a, Path.nil u', rest⟩, 1) ::
        leftMul1 (Path.cons a (Path.nil v')) (foxDerivPath rest)

/-- Linear extension of the Fox derivation delta : KQ -> P_1. -/
def foxDeriv {Q : FinQuiver} {u v : Fin Q.numVerts} :
    PPoly Q u v → Bimod1 Q u v
  | [] => []
  | (p, c) :: rest => scale1 c (foxDerivPath p) ++ foxDeriv rest

/-- Bimodule differential d_1 : P_1 -> P_0, sending pre tensor_a suf to
    (pre * a) tensor suf - pre tensor (a * suf). -/
def d1 {Q : FinQuiver} {u v : Fin Q.numVerts} :
    Bimod1 Q u v → Bimod0 Q u v
  | [] => []
  | (t, c) :: rest =>
      (⟨t.tgt, pathComp t.pre (Path.cons t.arr (Path.nil t.tgt)), t.suf⟩, c) ::
      (⟨t.src, t.pre, Path.cons t.arr t.suf⟩, -c) ::
      d1 rest

/-- The boundary map x |-> x tensor e_v - e_u tensor x in P_0. -/
def boundary0 {Q : FinQuiver} {u v : Fin Q.numVerts} :
    PPoly Q u v → Bimod0 Q u v
  | [] => []
  | (p, c) :: rest =>
      (⟨v, p, Path.nil v⟩, c) ::
      (⟨u, Path.nil u, p⟩, -c) ::
      boundary0 rest

/-- Simple-module reduction of P_1 modulo J P_1 + P_1 J:
    extracts the coefficient of the bare arrow term (nil tensor_a nil). -/
def simpRed1 {Q : FinQuiver} {u v : Fin Q.numVerts}
    (x : Bimod1 Q u v) (a : Fin (Q.numArrs u v)) : Int :=
  b1Coeff x ⟨u, v, a, Path.nil u, Path.nil v⟩

/-- A path polynomial r is admissible (lies in J^2) iff every path with nonzero
    coefficient has length >= 2. -/
def IsAdmissiblePoly {Q : FinQuiver} {u v : Fin Q.numVerts} (r : PPoly Q u v) : Prop :=
  ∀ p : Path Q u v, pathLen p < 2 → pCoeff r p = 0

/-- An element of P_1 lies in J P_1 + P_1 J iff its simple-module reduction vanishes
    on every arrow (so the induced map S_v tensor P_2 tensor S_u -> S_v tensor P_1 tensor S_u
    is zero, making P_2 minimal at that generator). -/
def InRadBimod1 {Q : FinQuiver} {u v : Fin Q.numVerts} (x : Bimod1 Q u v) : Prop :=
  ∀ a : Fin (Q.numArrs u v), simpRed1 x a = 0

/-- Concrete witness quiver A_3: 0 -> 1 -> 2 (finite global dimension with relation beta*alpha). -/
def quiverA3 : FinQuiver where
  numVerts := 3
  numArrs u v := if (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2) then 1 else 0

/-- Concrete witness quiver Loop1: 0 -> 0 (infinite global dimension K[x]/(x^2)). -/
def quiverLoop1 : FinQuiver where
  numVerts := 1
  numArrs _ _ := 1

/-- Concrete witness quiver A_2: 0 -> 1 (non-admissible linear relation alpha). -/
def quiverA2 : FinQuiver where
  numVerts := 2
  numArrs u v := if u.val == 0 && v.val == 1 then 1 else 0

/-- Complete algebraic characterization for mo-200149 (recovering minimal relations on a quiver
    from its minimal bimodule resolution via the Butler-King / Fox derivation complex):
    1. Exact telescoping identity: for every element r in KQ(u, v),
       d_1(delta(r)) = r tensor e_v - e_u tensor r in P_0 (so delta maps I into ker(d_1)).
    2. Bimodule Leibniz rule: delta(p * q) = delta(p) * q + p * delta(q) on paths,
       and linearly delta(p * r) = delta(p) * r + p * delta(r) and
       delta(r * q) = delta(r) * q + r * delta(q) (so I*J + J*I maps into J*P_1 + P_1*J
       modulo I, meaning d_2 recovers minimal relations as a basis of I / (I*J + J*I)).
    3. Exact simple-module minimality criterion: for every r in KQ(u, v) and arrow a : u -> v,
       simpRed1(delta(r), a) = pCoeff(r, a). In particular, delta(r) lies in J P_1 + P_1 J
       (making the differential d_2 minimal on simple modules) iff r has zero arrow-length
       coefficients; hence admissibility (r in J^2) is sufficient without any finite global
       dimension assumption, and absence of linear terms is strictly necessary.
    4. Concrete non-degenerate witnesses:
       - Finite global dimension (A_3 with r = a_01 * a_12): delta(r) in J P_1 + P_1 J and delta(r) != 0.
       - Infinite global dimension (Loop1 with r = x^2): delta(r) in J P_1 + P_1 J and delta(r) != 0.
       - Non-admissible counterexample (A_2 with linear relation r = a_01): delta(r) not in J P_1 + P_1 J. -/
theorem main :
    -- (1) Exact telescoping identity d_1(delta(r)) = r tensor e_v - e_u tensor r
    (∀ (Q : FinQuiver) (u v : Fin Q.numVerts) (r : PPoly Q u v) (t : Term0 Q u v),
      b0Coeff (d1 (foxDeriv r)) t = b0Coeff (boundary0 r) t) ∧
    -- (2) Exact bimodule Leibniz rule on paths and polynomials
    (∀ (Q : FinQuiver) (u v w : Fin Q.numVerts) (p : Path Q u v) (q : Path Q v w),
      foxDerivPath (pathComp p q) =
        rightMul1 (foxDerivPath p) q ++ leftMul1 p (foxDerivPath q)) ∧
    (∀ (Q : FinQuiver) (u v w : Fin Q.numVerts) (p : Path Q u v) (r : PPoly Q v w)
       (t : Term1 Q u w),
      b1Coeff (foxDeriv (polyLeftMul p r)) t =
        b1Coeff (leftMul1 p (foxDeriv r)) t +
        (r.map (fun qc => qc.2 * b1Coeff (rightMul1 (foxDerivPath p) qc.1) t)).foldr (· + ·) 0) ∧
    -- (3) Exact simple-module reduction & admissibility-minimality theorem
    (∀ (Q : FinQuiver) (u v : Fin Q.numVerts) (r : PPoly Q u v) (a : Fin (Q.numArrs u v)),
      simpRed1 (foxDeriv r) a = pCoeff r (Path.cons a (Path.nil v))) ∧
    (∀ (Q : FinQuiver) (u v : Fin Q.numVerts) (r : PPoly Q u v),
      IsAdmissiblePoly r → InRadBimod1 (foxDeriv r)) ∧
    -- (4a) Finite global dimension positive witness: A_3 with relation a_01 * a_12
    (∃ (r : PPoly quiverA3 ⟨0, by decide⟩ ⟨2, by decide⟩)
       (t : Term1 quiverA3 ⟨0, by decide⟩ ⟨2, by decide⟩),
      IsAdmissiblePoly r ∧ InRadBimod1 (foxDeriv r) ∧ b1Coeff (foxDeriv r) t ≠ 0) ∧
    -- (4b) Infinite global dimension positive witness: Loop1 with relation x^2
    (∃ (r : PPoly quiverLoop1 ⟨0, by decide⟩ ⟨0, by decide⟩)
       (t : Term1 quiverLoop1 ⟨0, by decide⟩ ⟨0, by decide⟩),
      IsAdmissiblePoly r ∧ InRadBimod1 (foxDeriv r) ∧ b1Coeff (foxDeriv r) t ≠ 0) ∧
    -- (4c) Non-admissible counterexample: A_2 with linear relation a_01
    (∃ (r : PPoly quiverA2 ⟨0, by decide⟩ ⟨1, by decide⟩),
      ¬ InRadBimod1 (foxDeriv r)) := by
  sorry

end OMA.S_mo_200149
