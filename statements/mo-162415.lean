import Mathlib.Init

namespace OMA.S_mo_162415

/-!
# Units of a ring spectrum (mo-162415)

Problem: The standard spectrum of units gl_1(R) of an E_\infty-ring spectrum R is defined
as the pullback of \Omega^\infty(R) \to \pi_0(R) over the units \pi_0(R)^\times \subset \pi_0(R),
which always outputs a connective spectrum. Is there a better non-connective spectrum of units
when R is not assumed connective?

Answer: No canonical non-connective extension can arise as a right adjoint to the spherical
group-ring functor \Sigma^\infty_+ \Omega^\infty : Sp \to CAlg(Sp):
1. Pullback structure & connective-cover invariance: The pullback gl_1(R) is a multiplicative
   commutative monoid with canonical projection to \pi_0(R)^\times, and depends only on the
   connective cover \tau_{\ge 0} R (bijection gl_1(R) \cong gl_1(\tau_{\ge 0} R)), completely
   independent of all negative homotopy groups \pi_{-k-1}(R).
2. Connective-forcing adjunction obstruction: Any right adjoint U : CAlg \to Sp to a functor
   F : Sp \to CAlg sending negatively suspended spheres \Sigma^k \mathbb{S} (k < 0) to the
   initial E_\infty-ring \mathbb{S} (as \Sigma^\infty_+ \Omega^\infty does) MUST have trivial
   negative homotopy groups \pi_k(U(R)) = [\Sigma^k \mathbb{S}, U(R)] = 0 for every k < 0
   and every R.
3. Non-degeneracy witness: A concrete non-connective ring spectrum model (with nontrivial
   negative homotopy and \pi_0(R) = \mathbb{Z}) has nontrivial units {\pm 1} \subsetneq \mathbb{Z}.
-/

/-- Commutative multiplicative monoid (modeling \Omega^\infty R or \pi_0(R)). -/
structure CommMonoid where
  M : Type
  one : M
  mul : M → M → M
  mul_assoc : ∀ a b c : M, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : M, mul a b = mul b a
  one_mul : ∀ a : M, mul one a = a

/-- Invertible elements of a commutative monoid. -/
def IsUnit (M : CommMonoid) (x : M.M) : Prop :=
  ∃ y : M.M, M.mul x y = M.one

/-- The group of multiplicative units M^\times. -/
def Units (M : CommMonoid) : Type :=
  { x : M.M // IsUnit M x }

/-- Data of a (possibly non-connective) E_\infty-ring spectrum R relevant to gl_1(R):
    its underlying multiplicative space \Omega^\infty R, its \pi_0(R) with canonical map
    \Omega^\infty R \to \pi_0(R), and its negative homotopy groups \pi_{-k-1}(R). -/
structure RingSpectrumData where
  OmegaInf : CommMonoid
  Pi0 : CommMonoid
  pi0Map : OmegaInf.M → Pi0.M
  pi0Map_one : pi0Map OmegaInf.one = Pi0.one
  pi0Map_mul : ∀ x y, pi0Map (OmegaInf.mul x y) = Pi0.mul (pi0Map x) (pi0Map y)
  NegPi : Nat → Type

/-- The connective cover \tau_{\ge 0} R, killing all negative homotopy groups while
    preserving \Omega^\infty R \to \pi_0(R). -/
def connectiveCover (R : RingSpectrumData) : RingSpectrumData where
  OmegaInf := R.OmegaInf
  Pi0 := R.Pi0
  pi0Map := R.pi0Map
  pi0Map_one := R.pi0Map_one
  pi0Map_mul := R.pi0Map_mul
  NegPi := fun _ => Unit

/-- The standard space/spectrum of units gl_1(R), defined as the pullback of
    \Omega^\infty(R) \to \pi_0(R) over \pi_0(R)^\times \subset \pi_0(R). -/
def GL1 (R : RingSpectrumData) : Type :=
  { x : R.OmegaInf.M // IsUnit R.Pi0 (R.pi0Map x) }

/-- Explicit bijection between two types. -/
def IsBijection {α β : Type} (f : α → β) : Prop :=
  ∃ g : β → α, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

/-- A type is contractible / trivial (singleton), representing vanishing homotopy \pi_k = 0. -/
def IsTrivialHom (α : Type) : Prop :=
  (∃ _ : α, True) ∧ (∀ x y : α, x = y)

/-- Adjunction F \dashv U between spectra (with spheres \Sigma^k \mathbb{S} for k : Int)
    and E_\infty-ring spectra (with initial sphere spectrum S0), where F sends all
    negatively suspended spheres to S0 (as \Sigma^\infty_+ \Omega^\infty does). -/
structure AdjunctionData where
  SpObj : Type
  SpHom : SpObj → SpObj → Type
  sphere : Int → SpObj
  CAlgObj : Type
  CAlgHom : CAlgObj → CAlgObj → Type
  S0 : CAlgObj
  S0_initial : ∀ R, IsTrivialHom (CAlgHom S0 R)
  F : SpObj → CAlgObj
  U : CAlgObj → SpObj
  adjFwd : ∀ E R, CAlgHom (F E) R → SpHom E (U R)
  adjBwd : ∀ E R, SpHom E (U R) → CAlgHom (F E) R
  adj_left : ∀ E R f, adjBwd E R (adjFwd E R f) = f
  adj_right : ∀ E R g, adjFwd E R (adjBwd E R g) = g
  F_neg_initial : ∀ k : Int, k < 0 → F (sphere k) = S0

/--
Main theorem (mo-162415):
1. Pullback closure & projection: For every (possibly non-connective) E_\infty-ring spectrum R,
   gl_1(R) contains 1, is closed under multiplication, and projects to \pi_0(R)^\times
   commuting with \Omega^\infty R \to \pi_0(R).
2. Connective-cover invariance: gl_1(R) \cong gl_1(\tau_{\ge 0} R) via an explicit bijection,
   confirming that the pullback construction is invariant under killing negative homotopy.
3. Connective-forcing adjunction obstruction: For every adjunction F \dashv U where
   F(\Sigma^k \mathbb{S}) = \mathbb{S} for k < 0, every negative homotopy group
   \pi_k(U(R)) = SpHom(\Sigma^k \mathbb{S}, U(R)) (k < 0) is trivial (singleton).
4. Non-degenerate non-connective witness: There exists a non-connective R with nontrivial
   negative homotopy group, two distinct elements in gl_1(R), and a non-unit in \Omega^\infty R
   excluded from gl_1(R).
-/
theorem main :
    (∀ R : RingSpectrumData,
      IsUnit R.Pi0 (R.pi0Map R.OmegaInf.one) ∧
      (∀ x y : GL1 R, IsUnit R.Pi0 (R.pi0Map (R.OmegaInf.mul x.1 y.1))) ∧
      (∃ proj : GL1 R → Units R.Pi0, ∀ x : GL1 R, (proj x).1 = R.pi0Map x.1) ∧
      (∃ f : GL1 R → GL1 (connectiveCover R), IsBijection f)) ∧
    (∀ (Adj : AdjunctionData) (R : Adj.CAlgObj) (k : Int),
      k < 0 → IsTrivialHom (Adj.SpHom (Adj.sphere k) (Adj.U R))) ∧
    (∃ R : RingSpectrumData,
      (∃ a b : R.NegPi 1, a ≠ b) ∧
      (∃ u v : GL1 R, u ≠ v) ∧
      (∃ z : R.OmegaInf.M, ¬ IsUnit R.Pi0 (R.pi0Map z))) := by
  sorry

end OMA.S_mo_162415
