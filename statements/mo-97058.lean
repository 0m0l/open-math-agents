import Mathlib.Init

/-!
# MathOverflow 97058: Fixed Point Sets in Equivariant Crepant Resolutions

Question (MO 97058):
Suppose X has a C*-action and f_1 : Y_1 -> X, f_2 : Y_2 -> X are equivariant
crepant resolutions with fixed point sets F_i = Y_i^{C*}. Do F_1 and F_2 have
the same Betti numbers? What about Nakajima quiver varieties?

Main result formalized here:
1. In general the answer is NO, even for the Atiyah flop Y_1, Y_2 -> X of the
   3-fold conifold X = {x y = z w} equipped with the G_m-action of weights
   (1, 0, 1, 0), over any field K possessing a nontrivial unit lam != 0, 1
   (non-vacuously satisfied, e.g., by C, R, Q, and F_3).
   Both resolutions are crepant (exact 3x3 transition Jacobian determinant = -1)
   and G_m-equivariant, yet F_1 = Bl_0(A^2) is algebraically connected (1
   component, b_0 = 1, b_2 = 1) whereas F_2 = {p_0} \sqcup A^2 splits into two
   disjoint nonempty Zariski-closed components (an isolated point p_0 and an
   affine plane A^2, giving b_0 = 2, b_2 = 0).
2. Via the Bialynicki-Birula decomposition, the ambient Poincare polynomials
   of Y_1 and Y_2 still coincide (both equal 1 + t^2) because the negative
   normal weight at p_0 in Y_2 shifts its contribution by t^2, and the Euler
   characteristics chi(F_1) = 2 = chi(F_2) agree.
3. In general, whenever two Bialynicki-Birula decompositions have equal ambient
   Poincare polynomials (as holds for any two crepant resolutions by
   Kontsevich-Batyrev), the fixed-locus Euler characteristics always agree;
   moreover, when all fixed points are isolated (as in Nakajima quiver
   varieties under a generic torus action), the fixed loci have the exact same
   cardinality and identical Betti numbers in every degree.
-/

namespace OMA.S_mo_97058

/-- A commutative field with explicit operations and axioms. -/
structure KField where
  α : Type
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero

/-- A field possesses a nontrivial multiplicative unit (true for C, R, Q, F_q with q >= 3). -/
def HasNonTrivialUnit (K : KField) : Prop :=
  ∃ lam : K.α, lam ≠ K.zero ∧ lam ≠ K.one

/-- Subtraction in a KField. -/
def ksub (K : KField) (a b : K.α) : K.α :=
  K.add a (K.neg b)

/-- Determinant of a 3x3 matrix over K given row by row. -/
def det3x3 (K : KField)
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : K.α) : K.α :=
  K.add
    (K.mul a11 (ksub K (K.mul a22 a33) (K.mul a23 a32)))
    (K.add
      (K.neg (K.mul a12 (ksub K (K.mul a21 a33) (K.mul a23 a31))))
      (K.mul a13 (ksub K (K.mul a21 a32) (K.mul a22 a31))))

/-- The Jacobian determinant of the Atiyah flop chart transition
    (a, b, c) |-> (a * c, b * c, c^{-1}) at c != 0. -/
def flopTransitionJacDet (K : KField) (a b c : K.α) : K.α :=
  det3x3 K
    c K.zero a
    K.zero c b
    K.zero K.zero (K.neg (K.inv (K.mul c c)))

/-- Points of the 3-fold conifold X = {(x, y, z, w) in A^4 : x * y = z * w}. -/
structure ConifoldPt (K : KField) where
  x : K.α
  y : K.α
  z : K.α
  w : K.α
  eq_cone : K.mul x y = K.mul z w

/-- The singular origin (0, 0, 0, 0) of the conifold X. -/
def conifoldOrigin (K : KField) : ConifoldPt K where
  x := K.zero
  y := K.zero
  z := K.zero
  w := K.zero
  eq_cone := rfl

/-- Smooth locus X \ {0} of the conifold. -/
def isSmoothPt (K : KField) (p : ConifoldPt K) : Prop :=
  p.x ≠ K.zero ∨ p.y ≠ K.zero ∨ p.z ≠ K.zero ∨ p.w ≠ K.zero

/-- Projective equivalence on nonzero pairs in P^1(K). -/
def ProjEq (K : KField) (u1 v1 u2 v2 : K.α) : Prop :=
  ∃ c : K.α, c ≠ K.zero ∧ u2 = K.mul c u1 ∧ v2 = K.mul c v1

/-- First small resolution Y_1 = Bl_{(x, z)}(X) inside X x P^1. -/
structure Y1Pt (K : KField) where
  pt : ConifoldPt K
  u : K.α
  v : K.α
  uv_ne : u ≠ K.zero ∨ v ≠ K.zero
  eq1 : K.mul pt.x v = K.mul pt.z u
  eq2 : K.mul pt.w v = K.mul pt.y u

/-- Equivalence of points in Y_1 (same point in X and same homogeneous class in P^1). -/
def Y1Eq (K : KField) (q1 q2 : Y1Pt K) : Prop :=
  q1.pt = q2.pt ∧ ProjEq K q1.u q1.v q2.u q2.v

/-- Second small resolution Y_2 = Bl_{(x, w)}(X) inside X x P^1. -/
structure Y2Pt (K : KField) where
  pt : ConifoldPt K
  s : K.α
  t : K.α
  st_ne : s ≠ K.zero ∨ t ≠ K.zero
  eq1 : K.mul pt.x t = K.mul pt.w s
  eq2 : K.mul pt.z t = K.mul pt.y s

/-- Equivalence of points in Y_2 (same point in X and same homogeneous class in P^1). -/
def Y2Eq (K : KField) (q1 q2 : Y2Pt K) : Prop :=
  q1.pt = q2.pt ∧ ProjEq K q1.s q1.t q2.s q2.t

/-- The G_m-action on X with weights (1, 0, 1, 0): lam . (x, y, z, w) = (lam x, y, lam z, w). -/
def actX (K : KField) (lam : K.α) (p : ConifoldPt K) : ConifoldPt K where
  x := K.mul lam p.x
  y := p.y
  z := K.mul lam p.z
  w := p.w
  eq_cone := by
    rw [K.mul_assoc, K.mul_assoc, p.eq_cone]

/-- Equivariant lift of the G_m-action to Y_1 (trivial action on P^1_{[u:v]}). -/
def actY1 (K : KField) (lam : K.α) (q : Y1Pt K) : Y1Pt K where
  pt := actX K lam q.pt
  u := q.u
  v := q.v
  uv_ne := q.uv_ne
  eq1 := by
    change K.mul (K.mul lam q.pt.x) q.v = K.mul (K.mul lam q.pt.z) q.u
    rw [K.mul_assoc, K.mul_assoc, q.eq1]
  eq2 := q.eq2

/-- Equivariant lift of the G_m-action to Y_2 (weight (1, 0) on P^1_{[s:t]}). -/
def actY2 (K : KField) (lam : K.α) (hlam : lam ≠ K.zero) (q : Y2Pt K) : Y2Pt K where
  pt := actX K lam q.pt
  s := K.mul lam q.s
  t := q.t
  st_ne := by
    cases q.st_ne with
    | inl hs =>
      left
      intro h
      have h1 : K.mul (K.inv lam) (K.mul lam q.s) = K.mul (K.inv lam) K.zero := by rw [h]
      have hmul0 : ∀ a, K.mul a K.zero = K.zero := by
        intro a
        have h0 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
          rw [← K.left_distrib, K.zero_add]
        have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h0
        rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
        exact h2
      rw [← K.mul_assoc, K.mul_comm (K.inv lam) lam, K.mul_inv_cancel lam hlam,
          K.one_mul, hmul0] at h1
      exact hs h1
    | inr ht => exact Or.inr ht
  eq1 := by
    change K.mul (K.mul lam q.pt.x) q.t = K.mul q.pt.w (K.mul lam q.s)
    rw [K.mul_assoc, q.eq1, ← K.mul_assoc, K.mul_comm lam q.pt.w, K.mul_assoc]
  eq2 := by
    change K.mul (K.mul lam q.pt.z) q.t = K.mul q.pt.y (K.mul lam q.s)
    rw [K.mul_assoc, q.eq2, ← K.mul_assoc, K.mul_comm lam q.pt.y, K.mul_assoc]

/-- Fixed point locus F_1 = Y_1^{G_m}. -/
def isFixedY1 (K : KField) (q : Y1Pt K) : Prop :=
  ∀ lam : K.α, lam ≠ K.zero → Y1Eq K (actY1 K lam q) q

/-- Fixed point locus F_2 = Y_2^{G_m}. -/
def isFixedY2 (K : KField) (q : Y2Pt K) : Prop :=
  ∀ (lam : K.α) (hlam : lam ≠ K.zero), Y2Eq K (actY2 K lam hlam q) q

/-- The isolated fixed component C_0 = {p_0} of F_2 (defined by t = 0). -/
def isF2Comp0 (K : KField) (q : Y2Pt K) : Prop :=
  q.pt = conifoldOrigin K ∧ q.t = K.zero

/-- The affine plane fixed component C_1 = A^2 of F_2 (defined by x = z = 0, s = 0). -/
def isF2Comp1 (K : KField) (q : Y2Pt K) : Prop :=
  q.pt.x = K.zero ∧ q.pt.z = K.zero ∧ q.s = K.zero

/-- A Bool-valued function on F_1 that respects projective equivalence and is constant
    along the natural affine A^1-lines inside F_1 = Bl_0(A^2) (radial fiber lines and
    the two affine charts of the exceptional P^1). -/
def IsLocallyConstF1 (K : KField) (χ : Y1Pt K → Bool) : Prop :=
  (∀ q1 q2, Y1Eq K q1 q2 → χ q1 = χ q2) ∧
  (∀ (q : Y1Pt K), isFixedY1 K q →
    ∀ (q0 : Y1Pt K), q0.pt = conifoldOrigin K → ProjEq K q.u q.v q0.u q0.v → χ q = χ q0) ∧
  (∀ (q1 q2 : Y1Pt K), q1.pt = conifoldOrigin K → q2.pt = conifoldOrigin K →
    q1.u ≠ K.zero → q2.u ≠ K.zero → χ q1 = χ q2) ∧
  (∀ (q1 q2 : Y1Pt K), q1.pt = conifoldOrigin K → q2.pt = conifoldOrigin K →
    q1.v ≠ K.zero → q2.v ≠ K.zero → χ q1 = χ q2)

/-- Univariate integer polynomials represented by coefficient lists. -/
abbrev Poly := List Int

/-- Coefficient of t^k in a polynomial. -/
def polyCoeff : Poly → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k + 1 => polyCoeff p k

/-- Pointwise addition of polynomials. -/
def polyAdd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Multiplication of a polynomial by t^d. -/
def polyShift : Nat → Poly → Poly
  | 0, p => p
  | d + 1, p => 0 :: polyShift d p

/-- Evaluation of a polynomial at t = -1 (topological Euler characteristic). -/
def polyEvalNegOne : Poly → Int
  | [] => 0
  | a :: p => a - polyEvalNegOne p

/-- Extensional equality of polynomials (identical Betti numbers in all degrees). -/
def polyEq (p q : Poly) : Prop :=
  ∀ k : Nat, polyCoeff p k = polyCoeff q k

/-- A connected component of a G_m-fixed locus with its Betti polynomial and
    linearized tangent G_m-weights on the ambient variety. -/
structure BBComponent where
  betti : Poly
  weights : List Int

/-- Number of strictly negative tangent weights (the Bialynicki-Birula index shift). -/
def negIndex (c : BBComponent) : Nat :=
  (c.weights.filter (fun w => decide (w < 0))).length

/-- Ambient Poincare polynomial reconstructed by the Bialynicki-Birula theorem:
    sum_Z t^{2 * negIndex(Z)} * P(Z; t). -/
def bbPoincare : List BBComponent → Poly
  | [] => []
  | c :: cs => polyAdd (polyShift (2 * negIndex c) c.betti) (bbPoincare cs)

/-- Total Betti polynomial of the fixed point locus F = \bigsqcup Z. -/
def fixedBetti : List BBComponent → Poly
  | [] => []
  | c :: cs => polyAdd c.betti (fixedBetti cs)

/-- Euler characteristic chi(F) = P(F; -1) of the fixed point locus. -/
def fixedEuler (ds : List BBComponent) : Int :=
  polyEvalNegOne (fixedBetti ds)

/-- Bialynicki-Birula decomposition of Y_1 under the (1, 0, 1, 0) action:
    F_1 = Bl_0(A^2) ~ P^1 (Betti [1, 0, 1]) with tangent weights (1, 0, 0). -/
def bbY1 : List BBComponent :=
  [⟨[1, 0, 1], [1, 0, 0]⟩]

/-- Bialynicki-Birula decomposition of Y_2 under the (1, 0, 1, 0) action:
    F_2 = {p_0} \sqcup A^2, with tangent weights (1, 1, -1) at p_0 and (0, 0, 1) on A^2. -/
def bbY2 : List BBComponent :=
  [⟨[1], [1, 1, -1]⟩, ⟨[1], [0, 0, 1]⟩]

/-- A fixed-locus decomposition has only isolated fixed points (each component has P(Z; t) = 1). -/
def AllIsolated (ds : List BBComponent) : Prop :=
  ∀ c, c ∈ ds → c.betti = [1]

/--
Main theorem answering MathOverflow 97058:
0. Non-vacuity: there exists a field K with a nontrivial multiplicative unit.
1. Over every field K with a nontrivial unit, the Atiyah flop Y_1, Y_2 -> X
   consists of two crepant (transition Jacobian determinant = -1) G_m-equivariant
   resolutions of the conifold X = {xy = zw} (bijections over X \ {0} with
   exceptional fiber P^1).
2. Their fixed loci under the (1, 0, 1, 0) action are F_1 = Bl_0(A^2) (which is
   algebraically connected: every locally constant Bool map is constant) and
   F_2 = {p_0} \sqcup A^2 (which splits into two disjoint nonempty Zariski-closed
   Y_2-invariant components: a unique isolated point C_0 and an affine plane C_1).
3. In the corresponding Bialynicki-Birula decompositions, the ambient Poincare
   polynomials and fixed-locus Euler characteristics match, while the Betti
   numbers b_0 and b_2 of F_1 and F_2 strictly disagree.
4. For any two Bialynicki-Birula decompositions with equal ambient Poincare
   polynomials, the fixed-locus Euler characteristics always agree, and when all
   fixed points are isolated (as in Nakajima quiver varieties under a generic
   torus action), the fixed loci have the same cardinality and identical Betti
   numbers in every degree.
-/
theorem main :
    (∃ K : KField, HasNonTrivialUnit K) ∧
    (∀ (K : KField), HasNonTrivialUnit K →
      -- (1a) Crepantness: transition Jacobian determinant is identically -1
      (∀ a b c : K.α, c ≠ K.zero → flopTransitionJacDet K a b c = K.neg K.one) ∧
      -- (1b) Unique preimage over the smooth locus X \ {0} for both Y_1 and Y_2
      (∀ p : ConifoldPt K, isSmoothPt K p →
        (∃ q1 : Y1Pt K, q1.pt = p ∧ ∀ q1' : Y1Pt K, q1'.pt = p → Y1Eq K q1 q1') ∧
        (∃ q2 : Y2Pt K, q2.pt = p ∧ ∀ q2' : Y2Pt K, q2'.pt = p → Y2Eq K q2 q2')) ∧
      -- (1c) Exact characterization of F_1 and its algebraic connectedness (1 component)
      (∀ q : Y1Pt K, isFixedY1 K q ↔ q.pt.x = K.zero ∧ q.pt.z = K.zero) ∧
      (∀ χ : Y1Pt K → Bool, IsLocallyConstF1 K χ →
        ∀ q1 q2 : Y1Pt K, isFixedY1 K q1 → isFixedY1 K q2 → χ q1 = χ q2) ∧
      -- (1d) Exact decomposition of F_2 = C_0 \sqcup C_1 into 2 disjoint nonempty
      --      Y_2-invariant Zariski-closed components (isolated point p_0 and plane A^2)
      (∀ q : Y2Pt K, isFixedY2 K q ↔ isF2Comp0 K q ∨ isF2Comp1 K q) ∧
      (∀ q : Y2Pt K, ¬ (isF2Comp0 K q ∧ isF2Comp1 K q)) ∧
      (∃ q0 : Y2Pt K, isF2Comp0 K q0 ∧ ∀ q' : Y2Pt K, isF2Comp0 K q' → Y2Eq K q0 q') ∧
      (∀ y w : K.α, ∃ q1 : Y2Pt K, isF2Comp1 K q1 ∧ q1.pt.y = y ∧ q1.pt.w = w) ∧
      (∀ q1 q2 : Y2Pt K, Y2Eq K q1 q2 →
        (isF2Comp0 K q1 ↔ isF2Comp0 K q2) ∧ (isF2Comp1 K q1 ↔ isF2Comp1 K q2))) ∧
    -- (2) Bialynicki-Birula comparison for the Atiyah flop: same ambient Poincare polynomial
    --     and Euler characteristic, but strictly different fixed-locus Betti numbers b_0 and b_2
    (polyEq (bbPoincare bbY1) (bbPoincare bbY2) ∧
      fixedEuler bbY1 = fixedEuler bbY2 ∧
      polyCoeff (fixedBetti bbY1) 0 ≠ polyCoeff (fixedBetti bbY2) 0 ∧
      polyCoeff (fixedBetti bbY1) 2 ≠ polyCoeff (fixedBetti bbY2) 2) ∧
    -- (3) General Bialynicki-Birula Euler invariance and isolated-fixed-point (Nakajima) theorem
    (∀ D1 D2 : List BBComponent,
      polyEq (bbPoincare D1) (bbPoincare D2) →
      fixedEuler D1 = fixedEuler D2 ∧
      (AllIsolated D1 → AllIsolated D2 →
        D1.length = D2.length ∧ polyEq (fixedBetti D1) (fixedBetti D2))) := by
  sorry

end OMA.S_mo_97058
