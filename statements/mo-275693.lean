import Mathlib.Logic.Basic

/-!
# Formalization of MO-275693: Barratt-Eccles Gamma-functor filtration quotients

In Barratt and Eccles, A free group functor for stable homotopy theory,
the free simplicial monoid Gamma^+ X on a pointed simplicial set X admits
a filtration Gamma^+_0 X <= Gamma^+_1 X <= ... <= Gamma^+ X with filtration
quotients D_p X = Gamma^+_p X / Gamma^+_{p-1} X = (W Sigma_p)_+ smash_{Sigma_p} X^{smash p}.

This statement formalizes:
1. The simplicial Barratt-Eccles extended power D_p X in each simplicial degree
   and its canonical bijection with the filtration quotient Gamma^+_{<= p} / Gamma^+_{<= p-1},
   plus vanishing on trivial (reduced) simplicial degrees.
2. The cellular connectivity theorem: if a pointed CW complex X has all non-basepoint
   cells of dimension >= n (i.e. X is (n-1)-connected), then both X^{smash p} and
   D_p X = (E Sigma_p)_+ smash_{Sigma_p} X^{smash p} have all non-basepoint cells of
   dimension >= n * p, hence are (n * p - 1)-connected.
3. The homological Kunneth and homotopy-orbit (Serre) spectral sequence proof that
   reduced homology of X^{smash p} and D_p X vanishes in degrees i < n * p.
4. The deduction of Barratt-Eccles Proposition 6.2: H_i(Gamma^+_p X, X) = 0 for all
   p >= 1 and i < 2 * n, and H_i(Gamma^+ X, X) = 0 for all i < 2 * n.
5. Sharpness on the n-sphere S^n: the p-fold smash power of S^n has a non-basepoint
   cell of exact dimension n * p.
-/

namespace OMA.S_mo_275693

/-- A pointed set (modeling a single simplicial degree X_q of a pointed simplicial set). -/
structure PointedSet where
  carrier : Type
  pt : carrier

/-- The p-fold smash product X^{smash p} of a pointed set X:
    none represents the collapsed basepoint (any tuple with at least one coordinate equal to pt),
    and some represents a p-tuple of strictly non-basepoint elements. -/
def SmashPow (X : PointedSet) (p : Nat) : Type :=
  Option { f : Fin p → X.carrier // ∀ i, f i ≠ X.pt }

/-- Permutations of Fin p (the symmetric group Sigma_p). -/
structure Perm (p : Nat) where
  toFun : Fin p → Fin p
  invFun : Fin p → Fin p
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Composition in Sigma_p. -/
def Perm.comp {p : Nat} (σ τ : Perm p) : Perm p where
  toFun := fun i => σ.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (σ.invFun i)
  left_inv := fun i => by rw [σ.left_inv, τ.left_inv]
  right_inv := fun i => by rw [τ.right_inv, σ.right_inv]

/-- q-simplices of the Barratt-Eccles acyclic free Sigma_p-simplicial set W Sigma_p = E Sigma_p. -/
def WPerm (p q : Nat) : Type :=
  Fin (q + 1) → Perm p

/-- Diagonal left Sigma_p-action on q-simplices of W Sigma_p. -/
def actW {p q : Nat} (σ : Perm p) (w : WPerm p q) : WPerm p q :=
  fun k => Perm.comp σ (w k)

/-- Left Sigma_p-action on X^{smash p} permuting the p smash factors. -/
def actSmash {X : PointedSet} {p : Nat} (σ : Perm p) : SmashPow X p → SmashPow X p
  | none => none
  | some ⟨f, hf⟩ => some ⟨fun i => f (σ.invFun i), fun i => hf (σ.invFun i)⟩

/-- Equivalence relation defining D_p(X)_q = ((W Sigma_p)_q x X_q^{smash p}) / ~:
    all elements with basepoint in X^{smash p} collapse to a single basepoint,
    and non-basepoint elements are identified modulo the diagonal Sigma_p-action. -/
inductive DpRel (X : PointedSet) (p q : Nat) :
    (WPerm p q × SmashPow X p) → (WPerm p q × SmashPow X p) → Prop
  | base (w1 w2 : WPerm p q) : DpRel X p q (w1, none) (w2, none)
  | orbit (σ : Perm p) (w : WPerm p q) (t : { f : Fin p → X.carrier // ∀ i, f i ≠ X.pt }) :
      DpRel X p q (w, some t) (actW σ w, actSmash σ (some t))

/-- The q-simplices of the p-th Barratt-Eccles filtration quotient D_p X. -/
def DpSimplex (X : PointedSet) (p q : Nat) : Type :=
  Quot (DpRel X p q)

/-- Identity permutation in Sigma_p. -/
def Perm.id (p : Nat) : Perm p where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Canonical basepoint of D_p(X)_q. -/
def dpPt (X : PointedSet) (p q : Nat) : DpSimplex X p q :=
  Quot.mk (DpRel X p q) (fun _ => Perm.id p, none)

/-- Filtered Barratt-Eccles level Gamma^+_{<= p}(X)_q as disjoint union of D_k(X)_q for k <= p. -/
def GammaFilt (X : PointedSet) (p q : Nat) : Type :=
  Sigma (fun k : Fin (p + 1) => DpSimplex X k.val q)

/-- Quotient relation collapsing the subcomplex Gamma^+_{<= p-1}(X)_q (all k < p)
    and the basepoint of D_p(X)_q to a single basepoint. -/
inductive FiltQuotRel (X : PointedSet) (p q : Nat) :
    GammaFilt X p q → GammaFilt X p q → Prop
  | collapse_lower (a b : GammaFilt X p q) (ha : a.1.val < p) (hb : b.1.val < p) :
      FiltQuotRel X p q a b
  | collapse_to_top_pt (a : GammaFilt X p q) (ha : a.1.val < p) :
      FiltQuotRel X p q a ⟨⟨p, Nat.lt_succ_self p⟩, dpPt X p q⟩

/-- The filtration quotient Gamma^+_p(X)_q / Gamma^+_{p-1}(X)_q. -/
def FiltQuot (X : PointedSet) (p q : Nat) : Type :=
  Quot (FiltQuotRel X p q)

/-- A pointed CW complex represented by its type of non-basepoint cells and cell dimensions. -/
structure PointedCW where
  Cell : Type
  dim : Cell → Nat

/-- A pointed CW complex is (m-1)-connected (m-reduced) if every non-basepoint cell has dim >= m. -/
def IsReducedAbove (C : PointedCW) (m : Nat) : Prop :=
  ∀ c : C.Cell, m ≤ C.dim c

/-- Sum of a function f : Fin p → Nat. -/
def finSum : {p : Nat} → (Fin p → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i => f i.succ)

/-- Cellular p-fold smash product C^{smash p}: non-basepoint cells are p-tuples of non-basepoint cells
    with dimension equal to the sum of the component dimensions. -/
def cwSmashPow (C : PointedCW) (p : Nat) : PointedCW where
  Cell := Fin p → C.Cell
  dim := fun e => finSum (fun i => C.dim (e i))

/-- Cellular extended power (E Sigma_p)_+ smash_{Sigma_p} C^{smash p}:
    each non-basepoint cell has dimension s + sum_i dim(e_i) where s >= 0 is the dimension
    of a free Sigma_p-cell in E Sigma_p. -/
def cwExtendedPower (C : PointedCW) (p : Nat) : PointedCW where
  Cell := Nat × (Fin p → C.Cell)
  dim := fun c => c.1 + finSum (fun i => C.dim (c.2 i))

/-- The n-sphere S^n as a pointed CW complex with one non-basepoint n-cell. -/
def sphereCW (n : Nat) : PointedCW where
  Cell := Unit
  dim := fun _ => n

/-- Homological Kunneth and Serre spectral sequence vanishing system for X^{smash p} and D_p X. -/
structure BarrattEcclesHomology (n : Nat) where
  /-- H_smash p i asserts that reduced homology of X^{smash p} vanishes in degree i. -/
  H_smash : Nat → Nat → Prop
  /-- E2 p s t asserts that the E^2_{s,t} = H_s(Sigma_p; H_t(X^{smash p})) term vanishes. -/
  E2 : Nat → Nat → Nat → Prop
  /-- H_Dp p i asserts that reduced homology of D_p X vanishes in degree i. -/
  H_Dp : Nat → Nat → Prop
  /-- X = X^{smash 1} is (n-1)-connected, so reduced homology vanishes below n. -/
  base_vanish : ∀ i, i < n → H_smash 1 i
  /-- Reduced Kunneth theorem: if tensor and Tor_1 terms vanish in degree i, H_i(X^{smash (p+1)}) = 0. -/
  kunneth_step : ∀ p i, 1 ≤ p →
    (∀ a b, a + b = i → H_smash p a ∨ H_smash 1 b) →
    (∀ a b, a + b + 1 = i → H_smash p a ∨ H_smash 1 b) →
    H_smash (p + 1) i
  /-- Vanishing of coefficients implies vanishing of group homology E^2_{s,t}. -/
  e2_from_coeff : ∀ p s t, H_smash p t → E2 p s t
  /-- Spectral sequence convergence: if E^2_{s,t} = 0 for all s + t = i, then H_i(D_p X) = 0. -/
  serre_converge : ∀ p i, (∀ s t, s + t = i → E2 p s t) → H_Dp p i

/-- Filtration homology system for Barratt-Eccles Proposition 6.2. -/
structure BarrattEcclesFiltration (n : Nat) (H_Dp : Nat → Nat → Prop) where
  /-- H_rel p i asserts H_i(Gamma^+_p X, X) = 0. -/
  H_rel : Nat → Nat → Prop
  /-- H_inf i asserts H_i(Gamma^+ X, X) = 0. -/
  H_inf : Nat → Prop
  /-- Base p = 1: H_i(X, X) = 0 for all i. -/
  rel_base : ∀ i, H_rel 1 i
  /-- Long exact sequence of the triple (Gamma^+_{p+1} X, Gamma^+_p X, X) with excision
      H_i(Gamma^+_{p+1} X, Gamma^+_p X) = H_i(D_{p+1} X). -/
  les_step : ∀ p i, 1 ≤ p → H_rel p i → H_Dp (p + 1) i → H_rel (p + 1) i
  /-- Homology commutes with the filtered colimit Gamma^+ X = colim_p Gamma^+_p X. -/
  colimit_step : ∀ i, (∀ p, 1 ≤ p → H_rel p i) → H_inf i

/-- Main theorem for MO-275693:
    1. Simplicial Barratt-Eccles quotient D_p(X)_q is trivial in any reduced degree (X_q = {pt})
       for p >= 1, and is in canonical bijection with Gamma^+_p(X)_q / Gamma^+_{p-1}(X)_q.
    2. Cellular (np-1)-connectedness: if X is (n-1)-connected (all non-basepoint cells have dim >= n),
       then both X^{smash p} and D_p X = (E Sigma_p)_+ smash_{Sigma_p} X^{smash p} have all
       non-basepoint cells of dimension >= n * p.
    3. Kunneth + Serre spectral sequence vanishing: for every p >= 1 and i < n * p,
       both H_i(X^{smash p}) = 0 and H_i(D_p X) = 0.
    4. Barratt-Eccles Proposition 6.2: for n >= 1, H_i(Gamma^+_p X, X) = 0 for all p >= 1, i < 2 * n,
       and H_i(Gamma^+ X, X) = 0 for all i < 2 * n.
    5. Sharpness on S^n: sphereCW n is (n-1)-connected and (S^n)^{smash p} has a cell of exact dim n * p. -/
theorem main :
    (∀ (X : PointedSet) (p q : Nat), 1 ≤ p →
      (∀ x : X.carrier, x = X.pt) →
      ∀ z : DpSimplex X p q, z = dpPt X p q)
    ∧
    (∀ (X : PointedSet) (p q : Nat), 1 ≤ p →
      ∃ (f : FiltQuot X p q → DpSimplex X p q) (g : DpSimplex X p q → FiltQuot X p q),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y))
    ∧
    (∀ (C : PointedCW) (n p : Nat),
      IsReducedAbove C n →
      IsReducedAbove (cwSmashPow C p) (n * p) ∧
      IsReducedAbove (cwExtendedPower C p) (n * p))
    ∧
    (∀ (n : Nat) (H : BarrattEcclesHomology n) (p i : Nat),
      1 ≤ p → i < n * p → H.H_smash p i ∧ H.H_Dp p i)
    ∧
    (∀ (n : Nat) (H : BarrattEcclesHomology n) (F : BarrattEcclesFiltration n H.H_Dp),
      1 ≤ n →
      (∀ p i, 1 ≤ p → i < 2 * n → F.H_rel p i) ∧
      (∀ i, i < 2 * n → F.H_inf i))
    ∧
    (∀ (n p : Nat),
      IsReducedAbove (sphereCW n) n ∧
      ∃ c : (cwSmashPow (sphereCW n) p).Cell,
        (cwSmashPow (sphereCW n) p).dim c = n * p) := by
  sorry

end OMA.S_mo_275693
