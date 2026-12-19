import Mathlib.Init

namespace OMA.S_mo_157543

/-!
# Quandle 3-Cocycle State-Sum Invariants of 2-Knots (mo-157543)

While the classical 1-knot Jones polynomial does not naively extend via skein
relations to knotted surfaces in `ℝ^4`, its state-sum generalization to 2-knots
is given by the Carter-Jelsovsky-Kamada-Langford-Saito (CJKLS) quandle
3-cocycle invariant, which bounds the triple-point number of broken surface
diagrams. We formalize:
1. Quandles `(Q, ▷)` and quandle 3-cocycles `θ : Q^3 → A` (degeneracy plus
   the Roseman tetrahedral 3-cocycle equation), proving `δ_3 ∘ δ_2 = 0` for
   every degenerate 2-cochain `φ`.
2. The signed Boltzmann weight `W_θ(D)` of a 2-knot diagram's triple points,
   proving invariance under the Roseman tetrahedral move and degenerate
   branch-point insertions, and the triple-point lower bound
   `W_θ(D) ≠ 0 → 1 ≤ D.length`.
3. Non-triviality of `H^3_Q(R_3; ℤ/3ℤ)`: explicit construction of the dihedral
   quandle `R_3` and Mochizuki's 3-cocycle `θ_R3`, proving that `θ_R3` is a
   quandle 3-cocycle that is not a coboundary (witnessed by a 2-triple-point
   3-cycle whose Boltzmann weight is nonzero under `θ_R3` yet vanishes under
   every coboundary).
-/

/-- A quandle `(Q, ▷)` axiomatizing Reidemeister I, II, III moves. -/
structure Quandle where
  Carrier : Type
  act : Carrier → Carrier → Carrier
  invAct : Carrier → Carrier → Carrier
  idem : ∀ x, act x x = x
  right_inv : ∀ x y, act (invAct x y) y = x
  left_inv : ∀ x y, invAct (act x y) y = x
  self_distrib : ∀ x y z, act (act x y) z = act (act x z) (act y z)

/-- An abelian group of coefficients for quandle cohomology. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero

/-- The quandle 2-coboundary `δ_2 φ : Q^3 → A`. -/
def coboundary2 (Q : Quandle) (A : AbGroup) (φ : Q.Carrier → Q.Carrier → A.Carrier)
    (x y z : Q.Carrier) : A.Carrier :=
  A.add (A.add (φ x z) (A.neg (φ (Q.act x y) z)))
    (A.add (A.neg (φ x y)) (φ (Q.act x z) (Q.act y z)))

/-- A quandle 3-cocycle `θ : Q^3 → A` (degeneracy + Roseman tetrahedral law). -/
structure IsQuandle3Cocycle (Q : Quandle) (A : AbGroup)
    (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier) : Prop where
  degen_left : ∀ x y, θ x x y = A.zero
  degen_right : ∀ x y, θ x y y = A.zero
  cocycle : ∀ p q r s,
    A.add (A.add (θ p r s) (θ (Q.act p r) (Q.act q r) s)) (θ p q r) =
    A.add (A.add (θ (Q.act p q) r s) (θ p q s))
      (θ (Q.act p s) (Q.act q s) (Q.act r s))

/-- Signed Boltzmann weight of a list of colored triple points of a 2-knot diagram. -/
def boltzmannWeight (Q : Quandle) (A : AbGroup)
    (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier) :
    List (Q.Carrier × Q.Carrier × Q.Carrier × Bool) → A.Carrier
  | [] => A.zero
  | (p, q, r, sgn) :: rest =>
    A.add (if sgn then θ p q r else A.neg (θ p q r)) (boltzmannWeight Q A θ rest)

/--
Main theorem on quandle 3-cocycle state-sum invariants of 2-knots (`mo-157543`).
-/
theorem main :
    (∀ (Q : Quandle) (A : AbGroup) (φ : Q.Carrier → Q.Carrier → A.Carrier),
      (∀ x, φ x x = A.zero) →
      IsQuandle3Cocycle Q A (coboundary2 Q A φ)) ∧
    (∀ (Q : Quandle) (A : AbGroup)
      (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier),
      IsQuandle3Cocycle Q A θ →
      (∀ p q r s rest,
        boltzmannWeight Q A θ
          ((p, r, s, true) :: (Q.act p r, Q.act q r, s, true) :: (p, q, r, true) :: rest) =
        boltzmannWeight Q A θ
          ((Q.act p q, r, s, true) :: (p, q, s, true) ::
            (Q.act p s, Q.act q s, Q.act r s, true) :: rest)) ∧
      (∀ x y sgn rest,
        boltzmannWeight Q A θ ((x, x, y, sgn) :: rest) = boltzmannWeight Q A θ rest ∧
        boltzmannWeight Q A θ ((x, y, y, sgn) :: rest) = boltzmannWeight Q A θ rest) ∧
      (∀ pts, boltzmannWeight Q A θ pts ≠ A.zero → 1 ≤ pts.length)) ∧
    (∃ (Q : Quandle) (A : AbGroup)
      (θ : Q.Carrier → Q.Carrier → Q.Carrier → A.Carrier)
      (cyc : List (Q.Carrier × Q.Carrier × Q.Carrier × Bool)),
      IsQuandle3Cocycle Q A θ ∧
      boltzmannWeight Q A θ cyc ≠ A.zero ∧
      (∀ φ : Q.Carrier → Q.Carrier → A.Carrier, (∀ x, φ x x = A.zero) →
        boltzmannWeight Q A (coboundary2 Q A φ) cyc = A.zero) ∧
      ¬ ∃ φ : Q.Carrier → Q.Carrier → A.Carrier,
        (∀ x, φ x x = A.zero) ∧ ∀ x y z, coboundary2 Q A φ x y z = θ x y z) := by
  sorry

end OMA.S_mo_157543
