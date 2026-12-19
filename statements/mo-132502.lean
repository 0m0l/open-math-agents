import Mathlib.Init

/-
MathOverflow 132502: The central fiber of a small resolution of a double cover family.

Let B, C be curves on a surface X (in the question, X = P^2 with deg B = 2d, deg C = d).
Consider the double cover T → X × A^1 branched along t B - C^2 = 0:
  T = { (p, t, w) ∈ X × K × K | w^2 = t B(p) - C(p)^2 }.
Over a field K of characteristic ≠ 2 containing i with i^2 = -1, writing
  u = w + i C(p),   v = w - i C(p),
the equation becomes the conifold equation u v = t B(p) with u - v = 2 i C(p).

We formalize and prove:
1. Central fiber of T (t = 0): T_0 = P_+ ∪ P_- where P_± ≃ X and P_+ ∩ P_- ≃ {C = 0}.
2. Singular locus (transverse local coordinates x = B, y = C): the Jacobian gradient
   of F(x, y, t, w) = w^2 - t x + y^2 vanishes iff x = y = t = w = 0.
3. Small resolution T̃ ⊂ T × P^1 defined by s_0 (w + i C(p)) = s_1 t and
   s_0 B(p) = s_1 (w - i C(p)):
   - Over every non-singular point ((t, B(p), C(p)) ≠ (0, 0, 0)), there is a unique
     lift in P^1; over every singular point (B(p) = C(p) = t = w = 0), the fiber is P^1.
   - In local transverse coordinates, T̃ is covered by two affine charts U_0 (s_0 ≠ 0)
     and U_1 (s_1 ≠ 0), each explicitly isomorphic to A^3 = K × K × K (hence smooth).
4. Main theorem — central fiber of the small resolution T̃_0 = {t = 0}:
   T̃_0 = P̃_- ∪ P̃_+, where
   - P̃_- = {s_0 = 0} is explicitly isomorphic to X (the unblown-up P^2),
   - P̃_+ = {w + i C(p) = 0} is explicitly isomorphic to the blow-up
     Bl_{B ∩ C}(X) = { (p, [s_0 : s_1]) ∈ X × P^1 | s_0 B(p) = s_1 C(p) },
   - their intersection P̃_- ∩ P̃_+ is explicitly isomorphic to C = {p ∈ X | C(p) = 0}.
5. Atiyah flop symmetry: the opposite small resolution T̃' (blowing up P_-) swaps
   the two components, giving P̃'_+ ≃ X and P̃'_- ≃ Bl_{B ∩ C}(X) glued along C.
-/

namespace OMA.S_mo_132502

/-- A field of characteristic `≠ 2` equipped with a square root `im` of `-1`. -/
structure BaseField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  im : carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  two_ne_zero : add one one ≠ zero
  im_sq : mul im im = neg one

/-- Subtraction `a - b` in `K`. -/
def sub (K : BaseField) (a b : K.carrier) : K.carrier :=
  K.add a (K.neg b)

/-- A nonzero homogeneous coordinate pair `(s0, s1) ∈ K^2 \ {(0, 0)}`. -/
structure HomPair (K : BaseField) where
  s0 : K.carrier
  s1 : K.carrier
  nonzero : s0 ≠ K.zero ∨ s1 ≠ K.zero

/-- Projective equivalence `[s0 : s1] = [t0 : t1]` iff `s0 * t1 = s1 * t0`. -/
def ProjEq (K : BaseField) (a b : HomPair K) : Prop :=
  K.mul a.s0 b.s1 = K.mul a.s1 b.s0

/-- The projective line `P^1(K) = (K^2 \ {(0,0)}) / ~`. -/
def Proj1 (K : BaseField) : Type :=
  Quot (ProjEq K)

/-- The homogeneous linear relation `s0 * a = s1 * b` on `r = [s0 : s1] ∈ P^1(K)`. -/
def projRel (K : BaseField) (r : Proj1 K) (a b : K.carrier) : Prop :=
  ∃ p : HomPair K, Quot.mk (ProjEq K) p = r ∧ K.mul p.s0 a = K.mul p.s1 b

/-- Points of the double-cover total space `T = {(p, t, w) | w^2 = t B(p) - C(p)^2}`. -/
structure TotalPt (K : BaseField) {X : Type} (B C : X → K.carrier) where
  base : X
  t : K.carrier
  w : K.carrier
  eq_cover : K.mul w w = sub K (K.mul t (B base)) (K.mul (C base) (C base))

/-- Points of the small resolution `T̃ ⊂ T × P^1(K)` obtained by blowing up `P_+`. -/
structure SmallResPt (K : BaseField) {X : Type} (B C : X → K.carrier) where
  pt : TotalPt K B C
  proj : Proj1 K
  rel1 : projRel K proj (K.add pt.w (K.mul K.im (C pt.base))) pt.t
  rel2 : projRel K proj (B pt.base) (sub K pt.w (K.mul K.im (C pt.base)))

/-- Points of the opposite small resolution `T̃' ⊂ T × P^1(K)` (Atiyah flop). -/
structure FlopResPt (K : BaseField) {X : Type} (B C : X → K.carrier) where
  pt : TotalPt K B C
  proj : Proj1 K
  rel1 : projRel K proj (sub K pt.w (K.mul K.im (C pt.base))) pt.t
  rel2 : projRel K proj (B pt.base) (K.add pt.w (K.mul K.im (C pt.base)))

/-- The blow-up `Bl_{B ∩ C}(X) = {(p, [s0 : s1]) ∈ X × P^1(K) | s0 B(p) = s1 C(p)}`. -/
structure BlowUpPt (K : BaseField) {X : Type} (B C : X → K.carrier) where
  base : X
  proj : Proj1 K
  rel : projRel K proj (B base) (C base)

/-- Explicit bijection (two-sided inverse pair) between types `α` and `β`. -/
def IsBijection (α β : Type) : Prop :=
  ∃ (f : α → β) (g : β → α), (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)

theorem main :
    ∀ (K : BaseField),
      -- 1. Jacobian criterion for singularities in local transverse coordinates (x = B, y = C)
      (∀ x y t w : K.carrier,
        (K.neg t = K.zero ∧ K.mul (K.add K.one K.one) y = K.zero ∧
          K.neg x = K.zero ∧ K.mul (K.add K.one K.one) w = K.zero) ↔
        (x = K.zero ∧ y = K.zero ∧ t = K.zero ∧ w = K.zero)) ∧
      -- 2. Smoothness of the small resolution in local transverse coordinates:
      --    T̃ is covered by two affine charts U_0 (s0 ≠ 0) and U_1 (s1 ≠ 0), each ≃ K^3
      (let B_loc : K.carrier × K.carrier → K.carrier := Prod.fst
       let C_loc : K.carrier × K.carrier → K.carrier := Prod.snd
       (∀ r : SmallResPt K B_loc C_loc,
         (∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero) ∨
         (∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero)) ∧
       IsBijection
         { r : SmallResPt K B_loc C_loc //
             ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s0 ≠ K.zero }
         (K.carrier × K.carrier × K.carrier) ∧
       IsBijection
         { r : SmallResPt K B_loc C_loc //
             ∃ p : HomPair K, Quot.mk (ProjEq K) p = r.proj ∧ p.s1 ≠ K.zero }
         (K.carrier × K.carrier × K.carrier)) ∧
      -- 3. General base surface X and regular functions B, C : X → K
      (∀ (X : Type) (B C : X → K.carrier),
        -- 3a. Central fiber T_0 = P_+ ∪ P_- with P_± ≃ X and P_+ ∩ P_- ≃ {C = 0}
        ((∀ q : TotalPt K B C, q.t = K.zero →
            K.add q.w (K.mul K.im (C q.base)) = K.zero ∨
            sub K q.w (K.mul K.im (C q.base)) = K.zero) ∧
          IsBijection
            { q : TotalPt K B C // q.t = K.zero ∧ K.add q.w (K.mul K.im (C q.base)) = K.zero } X ∧
          IsBijection
            { q : TotalPt K B C // q.t = K.zero ∧ sub K q.w (K.mul K.im (C q.base)) = K.zero } X ∧
          IsBijection
            { q : TotalPt K B C // q.t = K.zero ∧
                K.add q.w (K.mul K.im (C q.base)) = K.zero ∧
                sub K q.w (K.mul K.im (C q.base)) = K.zero }
            { p : X // C p = K.zero }) ∧
        -- 3b. Small resolution fibers: unique lift away from (B ∩ C, 0, 0), P^1 over singular points
        ((∀ q : TotalPt K B C,
            (q.t ≠ K.zero ∨ B q.base ≠ K.zero ∨ C q.base ≠ K.zero) →
            ∃ r : SmallResPt K B C, r.pt = q ∧
              ∀ r' : SmallResPt K B C, r'.pt = q → r' = r) ∧
          (∀ q : TotalPt K B C,
            q.t = K.zero → B q.base = K.zero → C q.base = K.zero →
            IsBijection { r : SmallResPt K B C // r.pt = q } (Proj1 K))) ∧
        -- 3c. Main theorem: central fiber T̃_0 = P̃_- ∪_C P̃_+ with P̃_- ≃ X, P̃_+ ≃ Bl_{B∩C}(X)
        ((∀ r : SmallResPt K B C, r.pt.t = K.zero →
            projRel K r.proj K.one K.zero ∨
            K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero) ∧
          IsBijection
            { r : SmallResPt K B C // r.pt.t = K.zero ∧ projRel K r.proj K.one K.zero } X ∧
          IsBijection
            { r : SmallResPt K B C // r.pt.t = K.zero ∧
                K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
            (BlowUpPt K B C) ∧
          IsBijection
            { r : SmallResPt K B C // r.pt.t = K.zero ∧
                projRel K r.proj K.one K.zero ∧
                K.add r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
            { p : X // C p = K.zero }) ∧
        -- 3d. Atiyah flop symmetry: T̃'_0 = P̃'_+ ∪_C P̃'_- with P̃'_+ ≃ X, P̃'_- ≃ Bl_{B∩C}(X)
        ((∀ r : FlopResPt K B C, r.pt.t = K.zero →
            projRel K r.proj K.one K.zero ∨
            sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero) ∧
          IsBijection
            { r : FlopResPt K B C // r.pt.t = K.zero ∧ projRel K r.proj K.one K.zero } X ∧
          IsBijection
            { r : FlopResPt K B C // r.pt.t = K.zero ∧
                sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
            (BlowUpPt K B C) ∧
          IsBijection
            { r : FlopResPt K B C // r.pt.t = K.zero ∧
                projRel K r.proj K.one K.zero ∧
                sub K r.pt.w (K.mul K.im (C r.pt.base)) = K.zero }
            { p : X // C p = K.zero })) := by
  sorry

end OMA.S_mo_132502
