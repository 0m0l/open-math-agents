import Mathlib.Data.Real.Basic

/-!
A criterion on smooth sections, with an existence quantifier over ALL
complements to a given distribution. Use E = smooth vector fields and
R = smooth real functions. Scalars act by multiplication; values of a
field at p are in the additive tangent fiber. Smooth R-linear projections
are the bundle projections. The input form can be any symmetric extension
of the prescribed horizontal metric; only its horizontal restriction enters.
The test consists of Frobenius involutivity, transverse invariance of the
given horizontal metric, and existence of a positive solution of the
linear horizontal transport equations on vertical forms. There is no
full ambient metric or geodesic equation in the test. In the converse
direction we build the metric and check tensoriality and positivity
pointwise, as well as both Koszul equations. Involutivity is the usual
distribution formulation of the regular foliation condition.
-/
namespace OMA.S_mo_239330
structure LieAlgAct (R E : Type) where
  rZero : R
  rAdd : R → R → R
  rNeg : R → R
  rAdd_comm : ∀ a b, rAdd a b = rAdd b a
  rAdd_assoc : ∀ a b c, rAdd (rAdd a b) c = rAdd a (rAdd b c)
  rZero_add : ∀ a, rAdd rZero a = a
  rAdd_neg : ∀ a, rAdd a (rNeg a) = rZero
  rTwo_cancel : ∀ a, rAdd a a = rZero → a = rZero
  eZero : E
  eAdd : E → E → E
  eNeg : E → E
  bracket : E → E → E
  bracket_skew : ∀ X Y, bracket Y X = eNeg (bracket X Y)
  bracket_self : ∀ X, bracket X X = eZero
  bracket_add_left : ∀ X Y Z, bracket (eAdd X Y) Z = eAdd (bracket X Z) (bracket Y Z)
  bracket_jacobi : ∀ X Y Z,
    bracket X (bracket Y Z) = eAdd (bracket (bracket X Y) Z) (bracket Y (bracket X Z))
  act : E → R → R
  act_add_left : ∀ X Y f, act (eAdd X Y) f = rAdd (act X f) (act Y f)
  act_add_right : ∀ X f g, act X (rAdd f g) = rAdd (act X f) (act X g)
  act_bracket : ∀ X Y f,
    act (bracket X Y) f = rAdd (act X (act Y f)) (rNeg (act Y (act X f)))

/-- Subtraction in `R`. -/
def rSub {R E : Type} (L : LieAlgAct R E) (a b : R) : R := L.rAdd a (L.rNeg b)

/-- A direct-sum splitting $E = \mathcal{H} \oplus \mathcal{V}$ via complementary projections. -/
structure Splitting {R E : Type} (L : LieAlgAct R E) where
  projH : E → E
  projV : E → E
  decomp : ∀ X, L.eAdd (projH X) (projV X) = X
  projH_idem : ∀ X, projH (projH X) = projH X
  projV_idem : ∀ X, projV (projV X) = projV X
  projH_projV : ∀ X, projH (projV X) = L.eZero
  projV_projH : ∀ X, projV (projH X) = L.eZero
  projH_add : ∀ X Y, projH (L.eAdd X Y) = L.eAdd (projH X) (projH Y)
  projV_add : ∀ X Y, projV (L.eAdd X Y) = L.eAdd (projV X) (projV Y)
  projH_neg : ∀ X, projH (L.eNeg X) = L.eNeg (projH X)
  projV_neg : ∀ X, projV (L.eNeg X) = L.eNeg (projV X)

/-- Horizontal vector field predicate ($X \in \mathcal{H}$). -/
def IsHoriz {R E : Type} {L : LieAlgAct R E} (S : Splitting L) (X : E) : Prop :=
  S.projH X = X ∧ S.projV X = L.eZero

/-- Vertical vector field predicate ($V \in \mathcal{V}$). -/
def IsVert {R E : Type} {L : LieAlgAct R E} (S : Splitting L) (V : E) : Prop :=
  S.projV V = V ∧ S.projH V = L.eZero

/-- Frobenius involutivity of the vertical distribution ($[\mathcal{V}, \mathcal{V}] \subseteq \mathcal{V}$). -/
def IsInvolutive {R E : Type} {L : LieAlgAct R E} (S : Splitting L) : Prop :=
  ∀ U V, IsVert S U → IsVert S V → IsVert S (L.bracket U V)

/-- Symmetric bilinear form on `E` valued in `R`. -/
structure SymForm {R E : Type} (L : LieAlgAct R E) where
  val : E → E → R
  symm : ∀ X Y, val X Y = val Y X
  add_left : ∀ X Y Z, val (L.eAdd X Y) Z = L.rAdd (val X Z) (val Y Z)
  neg_left : ∀ X Y, val (L.eNeg X) Y = L.rNeg (val X Y)
  zero_left : ∀ Y, val L.eZero Y = L.rZero

/-- Orthogonal direct-sum metric $g = g_{\mathcal{H}} \oplus g_{\mathcal{V}}$
with $g|_{\mathcal{H}} = g_{\mathcal{H}}$, $g|_{\mathcal{V}} = g_{\mathcal{V}}$,
and $\mathcal{H} \perp_g \mathcal{V}$. -/
def orthSum {R E : Type} {L : LieAlgAct R E} (S : Splitting L)
    (gH gV : SymForm L) : SymForm L where
  val X Y := L.rAdd (gH.val (S.projH X) (S.projH Y)) (gV.val (S.projV X) (S.projV Y))
  symm X Y := by
    rw [gH.symm (S.projH X) (S.projH Y), gV.symm (S.projV X) (S.projV Y)]
  add_left X Y Z := by
    rw [S.projH_add, S.projV_add, gH.add_left, gV.add_left]
    rw [L.rAdd_assoc, L.rAdd_assoc]
    congr 1
    rw [← L.rAdd_assoc (gH.val (S.projH Y) (S.projH Z)),
        L.rAdd_comm (gH.val (S.projH Y) (S.projH Z)),
        L.rAdd_assoc]
  neg_left X Y := by
    rw [S.projH_neg, S.projV_neg, gH.neg_left, gV.neg_left]
    have hinv : L.rAdd (L.rAdd (gH.val (S.projH X) (S.projH Y)) (gV.val (S.projV X) (S.projV Y)))
        (L.rAdd (L.rNeg (gH.val (S.projH X) (S.projH Y))) (L.rNeg (gV.val (S.projV X) (S.projV Y)))) = L.rZero := by
      rw [L.rAdd_assoc, ← L.rAdd_assoc (gV.val (S.projV X) (S.projV Y)),
          L.rAdd_comm (gV.val (S.projV X) (S.projV Y)),
          L.rAdd_assoc, L.rAdd_neg, L.rAdd_comm _ L.rZero, L.rZero_add, L.rAdd_neg]
    have huniq : ∀ a b : R, L.rAdd a b = L.rZero → b = L.rNeg a := by
      intro a b hab
      have h1 : L.rAdd (L.rNeg a) (L.rAdd a b) = L.rAdd (L.rNeg a) L.rZero := congrArg (L.rAdd (L.rNeg a)) hab
      rw [← L.rAdd_assoc, L.rAdd_comm (L.rNeg a) a, L.rAdd_neg, L.rZero_add,
          L.rAdd_comm (L.rNeg a) L.rZero, L.rZero_add] at h1
      exact h1
    exact huniq _ _ hinv
  zero_left Y := by
    have hH0 : S.projH L.eZero = L.eZero := by
      have h6 := S.projH_projV (S.projH L.eZero)
      rw [S.projV_projH] at h6
      exact h6
    have hV0 : S.projV L.eZero = L.eZero := by
      have h6 := S.projV_projH (S.projV L.eZero)
      rw [S.projH_projV] at h6
      exact h6
    rw [hH0, hV0, gH.zero_left, gV.zero_left, L.rZero_add]

/-- The Koszul pairing $2 g(\nabla_A B, C)$ of the Levi-Civita connection of `g`. -/
def koszul {R E : Type} (L : LieAlgAct R E) (g : SymForm L) (A B C : E) : R :=
  L.rAdd
    (rSub L (L.rAdd (L.act A (g.val B C)) (L.act B (g.val A C))) (L.act C (g.val A B)))
    (rSub L (rSub L (g.val (L.bracket A B) C) (g.val (L.bracket A C) B)) (g.val (L.bracket B C) A))

/-- Transverse Lie derivative $(\mathcal{L}_V^{\mathcal{H}} g_{\mathcal{H}})(X, Y)
= V(g_{\mathcal{H}}(X, Y)) - g_{\mathcal{H}}([V, X]_{\mathcal{H}}, Y) - g_{\mathcal{H}}(X, [V, Y]_{\mathcal{H}})$. -/
def lieDerivH {R E : Type} (L : LieAlgAct R E) (S : Splitting L)
    (gH : SymForm L) (V X Y : E) : R :=
  rSub L (rSub L (L.act V (gH.val X Y)) (gH.val (S.projH (L.bracket V X)) Y))
    (gH.val X (S.projH (L.bracket V Y)))

/-- Horizontal Lie derivative $(\mathcal{L}_X^{\mathcal{V}} g_{\mathcal{V}})(U, V)
= X(g_{\mathcal{V}}(U, V)) - g_{\mathcal{V}}([X, U]_{\mathcal{V}}, V) - g_{\mathcal{V}}(U, [X, V]_{\mathcal{V}})$. -/
def lieDerivV {R E : Type} (L : LieAlgAct R E) (S : Splitting L)
    (gV : SymForm L) (X U V : E) : R :=
  rSub L (rSub L (L.act X (gV.val U V)) (gV.val (S.projV (L.bracket X U)) V))
    (gV.val U (S.projV (L.bracket X V)))

/-- Totally geodesic leaves: $(\nabla_U V)_{\mathcal{H}} = 0$ for all $U, V \in \mathcal{V}$. -/
def IsTotallyGeodesic {R E : Type} (L : LieAlgAct R E) (S : Splitting L) (g : SymForm L) : Prop :=
  ∀ U V X, IsVert S U → IsVert S V → IsHoriz S X → koszul L g U V X = L.rZero

/-- Bundle-like metric (Reinhart's horizontal geodesic condition):
$(\nabla_X X)_{\mathcal{V}} = 0$ for all $X \in \mathcal{H}$. -/
def IsBundleLike {R E : Type} (L : LieAlgAct R E) (S : Splitting L) (g : SymForm L) : Prop :=
  ∀ X V, IsHoriz S X → IsVert S V → koszul L g X X V = L.rZero

/-- Transverse invariance of the horizontal metric: $\mathcal{L}_V^{\mathcal{H}} g_{\mathcal{H}} = 0$. -/
def IsTransverselyInvariant {R E : Type} (L : LieAlgAct R E) (S : Splitting L)
    (gH : SymForm L) : Prop :=
  ∀ V X Y, IsVert S V → IsHoriz S X → IsHoriz S Y → lieDerivH L S gH V X Y = L.rZero

/-- Horizontal parallelism of the vertical metric: $\mathcal{L}_X^{\mathcal{V}} g_{\mathcal{V}} = 0$. -/
def IsHorizontallyParallel {R E : Type} (L : LieAlgAct R E) (S : Splitting L)
    (gV : SymForm L) : Prop :=
  ∀ X U V, IsHoriz S X → IsVert S U → IsVert S V → lieDerivV L S gV X U V = L.rZero


structure Fields {R E : Type} (L : LieAlgAct R E) where
  M : Type
  smul : R → E → E
  mul : R → R → R
  val : M → R → ℝ
  add : ∀ p a b, val p (L.rAdd a b) = val p a + val p b
  zeroAt : M → E → Prop
  vanish : ∀ p X Y, zeroAt p X → zeroAt p Y → zeroAt p (L.eAdd X Y)

variable {R E : Type} {L : LieAlgAct R E}

def Tensor (D : Fields L) (g : SymForm L) : Prop :=
  (∀ a X Y, g.val (D.smul a X) Y = D.mul a (g.val X Y)) ∧
  ∀ p X Y, D.zeroAt p X → D.val p (g.val X Y) = 0

def PositiveOn (D : Fields L) (H : E → Prop) (g : SymForm L) : Prop :=
  ∀ p X, H X → ¬D.zeroAt p X → 0 < D.val p (g.val X X)

def Adapted (D : Fields L) (H : E → Prop) (S : Splitting L) : Prop :=
  (∀ X, IsHoriz S X ↔ H X) ∧
  (∀ a X, S.projH (D.smul a X) = D.smul a (S.projH X)) ∧
  (∀ a X, S.projV (D.smul a X) = D.smul a (S.projV X)) ∧
  (∀ p X, D.zeroAt p X → D.zeroAt p (S.projH X) ∧ D.zeroAt p (S.projV X))

theorem main : ∀ {R E : Type} (L : LieAlgAct R E) (D : Fields L)
    (H : E → Prop) (h : SymForm L), Tensor D h → PositiveOn D H h →
    (∀ a b c, D.mul a (L.rAdd b c) = L.rAdd (D.mul a b) (D.mul a c)) →
    ((∃ (S : Splitting L) (g : SymForm L), Adapted D H S ∧ IsInvolutive S ∧
      Tensor D g ∧ PositiveOn D (fun _ => True) g ∧
      (∀ X Y, H X → H Y → g.val X Y = h.val X Y) ∧
      (∀ X V, H X → IsVert S V → g.val X V = L.rZero) ∧
      IsBundleLike L S g ∧ IsTotallyGeodesic L S g) ↔
    (∃ (S : Splitting L), Adapted D H S ∧ IsInvolutive S ∧
      IsTransverselyInvariant L S h ∧ ∃ v : SymForm L,
      Tensor D v ∧ PositiveOn D (IsVert S) v ∧ IsHorizontallyParallel L S v)) := by
  sorry
end OMA.S_mo_239330
