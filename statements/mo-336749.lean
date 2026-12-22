import Mathlib.Algebra.Module.Defs

/-!
# Homotopy Transfer of Cyclic L-infinity Algebras (MO-336749)

Formalization of the sufficiency of the cyclic strong deformation retraction conditions
for homotopy transfer of cyclic L-infinity algebras (in the standard shifted L-infinity[1]
convention, equivalent via decalage to the unshifted L-infinity convention).

Given a cyclic L-infinity[1] algebra (W, b, omega_W) over a commutative ring K, a cochain
complex (V, d_V), and a strong deformation retraction (i, p, h) of W onto V satisfying the
side conditions h^2 = 0, h o i = 0, p o h = 0 together with the cyclic compatibility
conditions ker(p) perp im(i) and omega_W(h w_1, w_2) = (-1)^|w_1| omega_W(w_1, h w_2),
if the induced pairing omega_V(v_1, v_2) := omega_W(i v_1, i v_2) is non-degenerate, then
there exist an L-infinity[1] algebra structure on V extending d_V and a cyclic
L-infinity[1] morphism F : V -> W extending i making (V, b_V, omega_V) a cyclic
L-infinity[1] algebra.
-/

namespace OMA.S_mo_336749

/-- Koszul sign (-1)^e in a commutative ring K. -/
def sgn (K : Type) [CommRing K] (e : Int) : K :=
  if e % 2 = 0 then 1 else -1

/-- Sum of degrees of a list of degree-tagged elements. -/
def listDeg {α : Type} : List (Int × α) → Int
  | [] => 0
  | (d, _) :: rest => d + listDeg rest

/-- All (p, q)-unshuffles of a list of degree-tagged elements together with their Koszul
sign exponents. -/
def splits {α : Type} : List (Int × α) → List (Int × List (Int × α) × List (Int × α))
  | [] => [(0, [], [])]
  | (d, x) :: rest =>
    let prev := splits rest
    prev.map (fun (e, l, r) => (e, (d, x) :: l, r)) ++
    prev.map (fun (e, l, r) => (e + d * listDeg l, l, (d, x) :: r))

/-- Insert a degree-tagged element at the front of each existing block of a partition,
tracking the Koszul sign exponent from crossing preceding blocks. -/
def insertIntoBlocks {α : Type} (d : Int) (x : α) :
    List (List (Int × α)) → List (Int × List (List (Int × α)))
  | [] => []
  | b :: bs =>
    (0, ((d, x) :: b) :: bs) ::
    (insertIntoBlocks d x bs).map (fun (e, rest) => (e + d * listDeg b, b :: rest))

/-- All unordered set partitions of a list of degree-tagged elements into nonempty blocks,
together with their Koszul sign exponents. -/
def partitions {α : Type} : List (Int × α) → List (Int × List (List (Int × α)))
  | [] => [(0, [])]
  | (d, x) :: rest =>
    (partitions rest).flatMap fun (e, bs) =>
      (e, [(d, x)] :: bs) ::
      (insertIntoBlocks d x bs).map (fun (e', bs') => (e + e', bs'))

/-- Sum of a list of elements in an additive commutative group. -/
def listSum {M : Type} [AddCommGroup M] : List M → M
  | [] => 0
  | x :: xs => x + listSum xs

/-- A Z-grading on a K-module M: homogeneous K-submodules M^d indexed by d : Int. -/
structure Grading (K : Type) [CommRing K] (M : Type) [AddCommGroup M] [Module K M] where
  isHomog : Int → M → Prop
  homog_zero : ∀ d, isHomog d 0
  homog_add : ∀ d x y, isHomog d x → isHomog d y → isHomog d (x + y)
  homog_neg : ∀ d x, isHomog d x → isHomog d (-x)
  homog_smul : ∀ d (c : K) x, isHomog d x → isHomog d (c • x)

/-- Predicate asserting that every degree-tagged entry (d, x) in a list is homogeneous
of degree d. -/
def AllHomog {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    (G : Grading K M) : List (Int × M) → Prop
  | [] => True
  | (d, x) :: rest => G.isHomog d x ∧ AllHomog G rest

/-- A cochain differential of degree +1 on a Z-graded K-module (V, GV). -/
structure CochainDiff (K V : Type) [CommRing K] [AddCommGroup V] [Module K V]
    (GV : Grading K V) where
  d : V → V
  d_add : ∀ x y, d (x + y) = d x + d y
  d_smul : ∀ (c : K) x, d (c • x) = c • d x
  d_homog : ∀ deg x, GV.isHomog deg x → GV.isHomog (deg + 1) (d x)
  d_sq : ∀ x, d (d x) = 0

/-- An L-infinity[1] algebra structure on a Z-graded K-module (V, GV): graded symmetric
multilinear operations b_n of degree +1 satisfying the generalized Jacobi identities
at all arities n >= 1. -/
structure LInfAlg (K V : Type) [CommRing K] [AddCommGroup V] [Module K V]
    (GV : Grading K V) where
  b : List (Int × V) → V
  b_nil : b [] = 0
  b_homog : ∀ xs, AllHomog GV xs → xs ≠ [] → GV.isHomog (listDeg xs + 1) (b xs)
  b_add : ∀ pre d x y post,
    AllHomog GV pre → GV.isHomog d x → GV.isHomog d y → AllHomog GV post →
    b (pre ++ (d, x + y) :: post) =
      b (pre ++ (d, x) :: post) + b (pre ++ (d, y) :: post)
  b_smul : ∀ pre d (c : K) x post,
    AllHomog GV pre → GV.isHomog d x → AllHomog GV post →
    b (pre ++ (d, c • x) :: post) = c • b (pre ++ (d, x) :: post)
  b_symm : ∀ pre dx x dy y post,
    AllHomog GV pre → GV.isHomog dx x → GV.isHomog dy y → AllHomog GV post →
    b (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • b (pre ++ (dx, x) :: (dy, y) :: post)
  jacobi : ∀ xs, AllHomog GV xs → xs ≠ [] →
    listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : V)
      else sgn K e • b ((listDeg l + 1, b l) :: r)) = 0

/-- Cyclic structure on an L-infinity[1] algebra (V, GV, LV): a bilinear, graded
antisymmetric, non-degenerate pairing omega on V such that omega(b_n(x_1, ..., x_n), x_{n+1})
is graded symmetric in all n + 1 arguments for every n >= 1. -/
structure IsCyclicLInfAlg (K V : Type) [CommRing K] [AddCommGroup V] [Module K V]
    (GV : Grading K V) (LV : LInfAlg K V GV) (omega : V → V → K) : Prop where
  add_left : ∀ x y z, omega (x + y) z = omega x z + omega y z
  add_right : ∀ x y z, omega x (y + z) = omega x y + omega x z
  smul_left : ∀ (c : K) x y, omega (c • x) y = c * omega x y
  smul_right : ∀ (c : K) x y, omega x (c • y) = c * omega x y
  antisymm : ∀ dx x dy y, GV.isHomog dx x → GV.isHomog dy y →
    omega y x = -(sgn K (dx * dy) * omega x y)
  nondeg : ∀ x, (∀ y, omega x y = 0) → x = 0
  cyclic : ∀ pre dx x dy y,
    AllHomog GV pre → GV.isHomog dx x → GV.isHomog dy y →
    omega (LV.b (pre ++ [(dx, x)])) y =
      sgn K (dx * dy) * omega (LV.b (pre ++ [(dy, y)])) x

/-- A cyclic L-infinity[1] algebra (W, GW, alg, omega). -/
structure CyclicLInfAlg (K W : Type) [CommRing K] [AddCommGroup W] [Module K W]
    (GW : Grading K W) where
  alg : LInfAlg K W GW
  omega : W → W → K
  isCyclic : IsCyclicLInfAlg K W GW alg omega

/-- An L-infinity[1] morphism F : (V, GV, LV) -> (W, GW, LW). -/
structure LInfMorphism (K V W : Type) [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {GV : Grading K V} {GW : Grading K W}
    (LV : LInfAlg K V GV) (LW : LInfAlg K W GW) where
  f : List (Int × V) → W
  f_nil : f [] = 0
  f_homog : ∀ xs, AllHomog GV xs → xs ≠ [] → GW.isHomog (listDeg xs) (f xs)
  f_add : ∀ pre d x y post,
    AllHomog GV pre → GV.isHomog d x → GV.isHomog d y → AllHomog GV post →
    f (pre ++ (d, x + y) :: post) =
      f (pre ++ (d, x) :: post) + f (pre ++ (d, y) :: post)
  f_smul : ∀ pre d (c : K) x post,
    AllHomog GV pre → GV.isHomog d x → AllHomog GV post →
    f (pre ++ (d, c • x) :: post) = c • f (pre ++ (d, x) :: post)
  f_symm : ∀ pre dx x dy y post,
    AllHomog GV pre → GV.isHomog dx x → GV.isHomog dy y → AllHomog GV post →
    f (pre ++ (dy, y) :: (dx, x) :: post) =
      sgn K (dx * dy) • f (pre ++ (dx, x) :: (dy, y) :: post)
  morph : ∀ xs, AllHomog GV xs → xs ≠ [] →
    listSum ((partitions xs).map fun (e, bs) =>
      sgn K e • LW.b (bs.map fun blk => (listDeg blk, f blk))) =
    listSum ((splits xs).map fun (e, l, r) =>
      if l.isEmpty then (0 : W)
      else sgn K e • f ((listDeg l + 1, LV.b l) :: r))

/-- Cyclicity (symplectic compatibility) of an L-infinity[1] morphism F : V -> W:
all higher pairings omega_W(F_p(...), F_q(...)) with p + q >= 3 vanish. -/
def IsCyclicLInfMorphism (K V W : Type) [CommRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {GV : Grading K V} {GW : Grading K W}
    (LV : LInfAlg K V GV) (LW : LInfAlg K W GW) (F : LInfMorphism K V W LV LW)
    (omegaW : W → W → K) : Prop :=
  ∀ xs ys, AllHomog GV xs → AllHomog GV ys →
    xs ≠ [] → ys ≠ [] → xs.length + ys.length ≥ 3 →
    omegaW (F.f xs) (F.f ys) = 0

/-- A cyclic strong deformation retraction (i, p, h) of a cyclic L-infinity[1] algebra
(W, GW, CW) onto a cochain complex (V, GV, dV). -/
structure CyclicSDR (K W V : Type) [CommRing K]
    [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    {GW : Grading K W} {GV : Grading K V}
    (CW : CyclicLInfAlg K W GW) (dV : CochainDiff K V GV) where
  i : V → W
  p : W → V
  h : W → W
  i_add : ∀ x y, i (x + y) = i x + i y
  i_smul : ∀ (c : K) x, i (c • x) = c • i x
  i_homog : ∀ d x, GV.isHomog d x → GW.isHomog d (i x)
  p_add : ∀ x y, p (x + y) = p x + p y
  p_smul : ∀ (c : K) x, p (c • x) = c • p x
  p_homog : ∀ d x, GW.isHomog d x → GV.isHomog d (p x)
  h_add : ∀ x y, h (x + y) = h x + h y
  h_smul : ∀ (c : K) x, h (c • x) = c • h x
  h_homog : ∀ d x, GW.isHomog d x → GW.isHomog (d - 1) (h x)
  i_cochain : ∀ d v, GV.isHomog d v → CW.alg.b [(d, i v)] = i (dV.d v)
  p_cochain : ∀ d w, GW.isHomog d w → dV.d (p w) = p (CW.alg.b [(d, w)])
  pi_id : ∀ v, p (i v) = v
  homotopy : ∀ d w, GW.isHomog d w →
    CW.alg.b [(d - 1, h w)] + h (CW.alg.b [(d, w)]) = w - i (p w)
  h_sq : ∀ w, h (h w) = 0
  h_i : ∀ v, h (i v) = 0
  p_h : ∀ w, p (h w) = 0
  ker_p_perp_im_i : ∀ w v, p w = 0 → CW.omega w (i v) = 0
  h_cyclic : ∀ d1 w1 d2 w2, GW.isHomog d1 w1 → GW.isHomog d2 w2 →
    CW.omega (h w1) w2 = sgn K d1 * CW.omega w1 (h w2)

/-- Main theorem (MO-336749): The cyclic strong deformation retraction conditions
ker(p) perp im(i) and omega_W(h w_1, w_2) = (-1)^|w_1| omega_W(w_1, h w_2), together with
non-degeneracy of the induced pairing omega_V(v_1, v_2) := omega_W(i v_1, i v_2), are
sufficient for homotopy transfer to endow V with a cyclic L-infinity[1] algebra structure
extending d_V and a cyclic L-infinity[1] morphism F : V -> W extending i. -/
theorem main :
    ∀ (K W V : Type) [CommRing K]
      [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
      (GW : Grading K W) (GV : Grading K V)
      (CW : CyclicLInfAlg K W GW) (dV : CochainDiff K V GV)
      (sdr : CyclicSDR K W V CW dV),
      (∀ v1 : V, (∀ v2 : V, CW.omega (sdr.i v1) (sdr.i v2) = 0) → v1 = 0) →
      ∃ (LV : LInfAlg K V GV) (F : LInfMorphism K V W LV CW.alg),
        (∀ d v, GV.isHomog d v → LV.b [(d, v)] = dV.d v) ∧
        (∀ d v, GV.isHomog d v → F.f [(d, v)] = sdr.i v) ∧
        IsCyclicLInfAlg K V GV LV (fun v1 v2 => CW.omega (sdr.i v1) (sdr.i v2)) ∧
        IsCyclicLInfMorphism K V W LV CW.alg F CW.omega := by
  sorry

end OMA.S_mo_336749
