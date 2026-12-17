import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_443768

/-!
Blowup of the affine A_1 ordinary double point surface X = {x * y = z^2} in K^3
at the origin o = (0, 0, 0) over an arbitrary field K:
1. Unique singularity of X at o = (0, 0, 0) via the Jacobian criterion.
2. Exact isomorphism of the strict transform \tilde{X} in Bl_0(K^3) with the total space
   of the line bundle O_{P^1}(-2) glued from two copies of A^2_K by (x, t) ~ (t^2 * x, t^{-1}),
   identifying the zero section with the exceptional fiber over o and recovering the
   chart pullback formulas \pi_0(x, t) = (x, x * t^2, x * t) and \pi_1(y, s) = (y * s^2, y, y * s).
3. Explicit bijection between the exceptional divisor E = \pi^{-1}(o) and P^1(K) via the
   Veronese conic [a : b] |-> [a^2 : b^2 : a * b].
4. Explicit isomorphism \tilde{X} \setminus E \simeq X \setminus {o}.
5. Crepant smoothness of the gluing transition (Jacobian determinant -1 on t != 0) and
   closure of every ruling line \lambda |-> (\lambda a^2, \lambda b^2, \lambda a b) onto E.
-/

/-- The affine A_1 ordinary double point surface X = {(x, y, z) in K^3 | x * y = z^2}. -/
def ConeA1 (K : Type) [Field K] : Type :=
  { p : K × K × K // p.1 * p.2.1 = p.2.2 * p.2.2 }

/-- The ordinary double point o = (0, 0, 0) on ConeA1 K. -/
def coneOrigin (K : Type) [Field K] : ConeA1 K :=
  ⟨(0, 0, 0), by rw [mul_zero]⟩

/-- Projective scaling equivalence on nonzero pairs in K^2. -/
def p1Rel {K : Type} [Field K]
    (u v : { p : K × K // p.1 ≠ 0 ∨ p.2 ≠ 0 }) : Prop :=
  ∃ c : K, c ≠ 0 ∧ u.1.1 = c * v.1.1 ∧ u.1.2 = c * v.1.2

/-- The projective line P^1(K). -/
abbrev P1 (K : Type) [Field K] : Type :=
  Quot (@p1Rel K _)

/-- Projective scaling equivalence on nonzero triples in K^3. -/
def p2Rel {K : Type} [Field K]
    (u v : { p : K × K × K // p.1 ≠ 0 ∨ p.2.1 ≠ 0 ∨ p.2.2 ≠ 0 }) : Prop :=
  ∃ c : K, c ≠ 0 ∧ u.1.1 = c * v.1.1 ∧ u.1.2.1 = c * v.1.2.1 ∧ u.1.2.2 = c * v.1.2.2

/-- The projective plane P^2(K). -/
abbrev P2 (K : Type) [Field K] : Type :=
  Quot (@p2Rel K _)

/-- Defining equations of the strict transform of {x * y = z^2} in Bl_0(K^3) subset K^3 x P^2(K):
    blowup incidence equations x*X1 = y*X0, x*X2 = z*X0, y*X2 = z*X1 together with the
    strict-transform conic equation X0*X1 = X2^2. -/
def StrictTransformProp {K : Type} [Field K] (p : K × K × K) (q : P2 K) : Prop :=
  ∃ v : { w : K × K × K // w.1 ≠ 0 ∨ w.2.1 ≠ 0 ∨ w.2.2 ≠ 0 },
    Quot.mk p2Rel v = q ∧
    p.1 * v.1.2.1 = p.2.1 * v.1.1 ∧
    p.1 * v.1.2.2 = p.2.2 * v.1.1 ∧
    p.2.1 * v.1.2.2 = p.2.2 * v.1.2.1 ∧
    v.1.1 * v.1.2.1 = v.1.2.2 * v.1.2.2

/-- The strict transform \tilde{X} of the ordinary double point surface under Bl_0(K^3). -/
def StrictTransform (K : Type) [Field K] : Type :=
  { pq : (K × K × K) × P2 K // StrictTransformProp pq.1 pq.2 }

/-- Chart gluing relation for the total space of O_{P^1}(-2):
    Sum.inl (x, t) ~ Sum.inr (t^2 * x, t^{-1}) for t != 0. -/
def glueRel {K : Type} [Field K] (u v : (K × K) ⊕ (K × K)) : Prop :=
  ∃ x t : K, t ≠ 0 ∧ u = Sum.inl (x, t) ∧ v = Sum.inr (t * t * x, t⁻¹)

/-- The total space of the line bundle O_{P^1}(-2) glued from two copies of A^2_K. -/
abbrev O_P1_neg2 (K : Type) [Field K] : Type :=
  Quot (@glueRel K _)

/-- The zero section {x = 0} U {y = 0} inside the total space O_{P^1}(-2). -/
def IsZeroSection {K : Type} [Field K] (z : O_P1_neg2 K) : Prop :=
  (∃ t : K, z = Quot.mk glueRel (Sum.inl (0, t))) ∨
  (∃ s : K, z = Quot.mk glueRel (Sum.inr (0, s)))

theorem main :
    ∀ (K : Type) [Field K],
      (∀ p : ConeA1 K,
        (p.1.2.1 = 0 ∧ p.1.1 = 0 ∧ -(2 * p.1.2.2) = 0) ↔ p = coneOrigin K) ∧
      (∀ p : StrictTransform K, p.1.1.1 * p.1.1.2.1 = p.1.1.2.2 * p.1.1.2.2) ∧
      (∃ (toBundle : StrictTransform K → O_P1_neg2 K)
         (fromBundle : O_P1_neg2 K → StrictTransform K),
        (∀ p, fromBundle (toBundle p) = p) ∧
        (∀ q, toBundle (fromBundle q) = q) ∧
        (∀ x t : K,
          (fromBundle (Quot.mk glueRel (Sum.inl (x, t)))).1.1 = (x, x * t * t, x * t)) ∧
        (∀ y s : K,
          (fromBundle (Quot.mk glueRel (Sum.inr (y, s)))).1.1 = (y * s * s, y, y * s)) ∧
        (∀ p, IsZeroSection (toBundle p) ↔ p.1.1 = (0, 0, 0))) ∧
      (∃ (toP1 : { p : StrictTransform K // p.1.1 = (0, 0, 0) } → P1 K)
         (fromP1 : P1 K → { p : StrictTransform K // p.1.1 = (0, 0, 0) }),
        (∀ e, fromP1 (toP1 e) = e) ∧
        (∀ u, toP1 (fromP1 u) = u) ∧
        (∀ (a b : K) (h : a ≠ 0 ∨ b ≠ 0),
          ∃ hv : a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0,
            (fromP1 (Quot.mk p1Rel ⟨(a, b), h⟩)).1.1.2 =
              Quot.mk p2Rel ⟨(a * a, b * b, a * b), hv⟩)) ∧
      (∃ lift : { q : ConeA1 K // q ≠ coneOrigin K } → StrictTransform K,
        (∀ q, (lift q).1.1 = q.1.1) ∧
        (∀ p : StrictTransform K, p.1.1 ≠ (0, 0, 0) →
          ∀ q : { q : ConeA1 K // q ≠ coneOrigin K }, q.1.1 = p.1.1 → lift q = p)) ∧
      (∀ t : K, t ≠ 0 → (t * t) * (-(t⁻¹ * t⁻¹)) = -1) ∧
      (∀ (a b : K) (h : a ≠ 0 ∨ b ≠ 0),
        ∃ hv : a * a ≠ 0 ∨ b * b ≠ 0 ∨ a * b ≠ 0,
          ∀ lam : K,
            StrictTransformProp (lam * (a * a), lam * (b * b), lam * (a * b))
              (Quot.mk p2Rel ⟨(a * a, b * b, a * b), hv⟩)) := by
  sorry

end OMA.S_mo_443768
