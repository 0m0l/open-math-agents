import Mathlib.Init

/-!
# Formalization of MathOverflow 425664
## Configurations of points in a spectrum

Let $X$ be a pointed space. The **singular configuration space** $F^*(X, k)$ is
defined as
$$F^*(X, k) = \{(x_1, \dots, x_k) \in X^k \mid (\forall i, j,\; x_i = x_j \implies i = j) \;\lor\; (\forall i,\; x_i = *)\},$$
with basepoint $(*, \dots, *)$. Given a sequential spectrum $\{\Sigma^n X\}_n$,
the product spectrum $\{(\Sigma^n X)^k\}_n$ has gluing maps
$\Sigma((\Sigma^n X)^k) \to (\Sigma^{n+1} X)^k$ given on each coordinate by the
suspension projection $[t, (y_1, \dots, y_k)] \mapsto ([t, y_1], \dots, [t, y_k])$.

We formalize:
1. **Concrete Singular Configuration Space & Reduced Suspension**:
   Pointed types `PointedType`, pointed maps `PointedMap`, reduced suspension
   `ReducedSusp I X` (as an explicit quotient of `I × X.carrier` collapsing
   `t = i0`, `t = i1`, and `x = X.pt`), and `ConfStar X k`.
2. **Well-Definedness of the Spectrum Gluing Map**:
   We prove that the diagonal suspension map
   $[t, (x_1, \dots, x_k)] \mapsto ([t, x_1], \dots, [t, x_k])$
   descends to a well-defined pointed map
   $\sigma : \Sigma F^*(X, k) \to F^*(\Sigma X, k)$,
   yielding the sequential spectrum $F^*(\Sigma^\infty X, k)$ (`confStarSpectrum`).
3. **Exact Behavior for $k = 1$ and Disjoint Basepoint Comparison**:
   For $k = 1$, `ConfStar X 1` is in pointed bijection with `X` and
   `ConfStar (withDisjointPt Y) 1` is in pointed bijection with `withDisjointPt (ClassicalConf Y 1)`.
   For $k = 2$ and $Y = \mathrm{Unit}$, `ConfStar (withDisjointPt Unit) 2` has $3$
   points while `withDisjointPt (ClassicalConf Unit 2)` has $1$ point.
4. **Non-Surjectivity of $\sigma$ for $k = 2$**:
   For $X = S^0$ and a $4$-point interval $I = \mathrm{Fin}\,4$ ($i_0 = 0, i_1 = 3$),
   the gluing map $\sigma : \Sigma F^*(S^0, 2) \to F^*(\Sigma S^0, 2)$ is not
   surjective: points $([1, \mathrm{true}], [2, \mathrm{true}]) \in F^*(\Sigma S^0, 2)$
   with distinct interior suspension coordinates do not lie in the image of $\sigma$.
-/

namespace OMA.S_mo_425664

/-! ### Section 1: Pointed Types, Reduced Suspension & Singular Configurations -/

structure PointedType where
  carrier : Type
  pt : carrier

structure PointedMap (A B : PointedType) where
  toFun : A.carrier → B.carrier
  map_pt : toFun A.pt = B.pt

def PointedIso (A B : PointedType) : Prop :=
  ∃ (f : PointedMap A B) (g : PointedMap B A),
    (∀ a, g.toFun (f.toFun a) = a) ∧ (∀ b, f.toFun (g.toFun b) = b)

structure IntervalData where
  I : Type
  i0 : I
  i1 : I

def IsSuspBase (J : IntervalData) (X : PointedType) (p : J.I × X.carrier) : Prop :=
  p.1 = J.i0 ∨ p.1 = J.i1 ∨ p.2 = X.pt

def SuspRel (J : IntervalData) (X : PointedType) (p q : J.I × X.carrier) : Prop :=
  p = q ∨ (IsSuspBase J X p ∧ IsSuspBase J X q)

def SuspCarrier (J : IntervalData) (X : PointedType) : Type :=
  Quot (SuspRel J X)

def suspPt (J : IntervalData) (X : PointedType) : SuspCarrier J X :=
  Quot.mk (SuspRel J X) (J.i0, X.pt)

def ReducedSusp (J : IntervalData) (X : PointedType) : PointedType where
  carrier := SuspCarrier J X
  pt := suspPt J X

def iterSusp (J : IntervalData) : Nat → PointedType → PointedType
  | 0, X => X
  | n + 1, X => ReducedSusp J (iterSusp J n X)

def IsConfStarTuple (X : PointedType) (k : Nat) (xs : Fin k → X.carrier) : Prop :=
  (∀ i j : Fin k, xs i = xs j → i = j) ∨ (∀ i : Fin k, xs i = X.pt)

def ConfStar (X : PointedType) (k : Nat) : PointedType where
  carrier := { xs : Fin k → X.carrier // IsConfStarTuple X k xs }
  pt := ⟨fun _ => X.pt, Or.inr (fun _ => rfl)⟩

/-! ### Section 2: Gluing Maps & Sequential Spectrum -/

def suspDiagRaw (J : IntervalData) (X : PointedType) (k : Nat)
    (p : J.I × (ConfStar X k).carrier) : Fin k → SuspCarrier J X :=
  fun i => Quot.mk (SuspRel J X) (p.1, p.2.val i)

structure PointedSpectrum (J : IntervalData) where
  level : Nat → PointedType
  glue : ∀ n, PointedMap (ReducedSusp J (level n)) (level (n + 1))

/-! ### Section 3: Classical Configuration Space & Disjoint Basepoint -/

def ClassicalConf (Y : Type) (k : Nat) : Type :=
  { ys : Fin k → Y // ∀ i j : Fin k, ys i = ys j → i = j }

def withDisjointPt (Y : Type) : PointedType where
  carrier := Option Y
  pt := none

def S0 : PointedType where
  carrier := Bool
  pt := false

def I4 : IntervalData where
  I := Fin 4
  i0 := ⟨0, by decide⟩
  i1 := ⟨3, by decide⟩

/-! ### Section 4: Main Theorem -/

/-- **Main Theorem (MathOverflow 425664 — Configurations of Points in a Spectrum)**:
1. **Well-Defined Spectrum Gluing**: For any interval `J`, pointed type `X`,
   and `k : Nat`, the diagonal suspension map `suspDiagRaw J X k` preserves
   `IsConfStarTuple` and descends to a pointed map
   `Σ F^*(X, k) →* F^*(Σ X, k)`, forming a sequential spectrum `F^*(Σ^∞ X, k)`.
2. **$k = 1$ Suspension Spectrum Equivalence**: For any `X`, `ConfStar X 1 ≃* X`
   and `ConfStar (withDisjointPt Y) 1 ≃* withDisjointPt (ClassicalConf Y 1)`.
3. **Strict Inclusion for Disjoint Basepoint ($k = 2$)**: `ConfStar (withDisjointPt Unit) 2`
   contains an element not equal to `pt`, whereas `ClassicalConf Unit 2` is empty.
4. **Non-Surjectivity of $\sigma$ for $k = 2$**: On `S0` with interval `I4`,
   the point `([1, true], [2, true])` lies in `ConfStar (ReducedSusp I4 S0) 2`
   but not in the image of the gluing map `Σ F^*(S0, 2) →* F^*(Σ S0, 2)`. -/
theorem main :
    (∀ (J : IntervalData) (X : PointedType) (k : Nat),
      ∃ σ : PointedMap (ReducedSusp J (ConfStar X k)) (ConfStar (ReducedSusp J X) k),
        ∀ (t : J.I) (xs : (ConfStar X k).carrier),
          (σ.toFun (Quot.mk (SuspRel J (ConfStar X k)) (t, xs))).val =
            suspDiagRaw J X k (t, xs)) ∧
    (∀ (J : IntervalData) (X : PointedType) (k : Nat),
      ∃ S : PointedSpectrum J, ∀ n, S.level n = ConfStar (iterSusp J n X) k) ∧
    (∀ X : PointedType, PointedIso (ConfStar X 1) X) ∧
    (∀ Y : Type, PointedIso (ConfStar (withDisjointPt Y) 1) (withDisjointPt (ClassicalConf Y 1))) ∧
    ((∃ x : (ConfStar (withDisjointPt Unit) 2).carrier,
        x ≠ (ConfStar (withDisjointPt Unit) 2).pt) ∧
      (ClassicalConf Unit 2 → False)) ∧
    (∃ (σ : PointedMap (ReducedSusp I4 (ConfStar S0 2)) (ConfStar (ReducedSusp I4 S0) 2))
       (y : (ConfStar (ReducedSusp I4 S0) 2).carrier),
      (∀ t xs, (σ.toFun (Quot.mk (SuspRel I4 (ConfStar S0 2)) (t, xs))).val =
        suspDiagRaw I4 S0 2 (t, xs)) ∧
      (∀ z : (ReducedSusp I4 (ConfStar S0 2)).carrier, σ.toFun z ≠ y)) := by
  sorry

end OMA.S_mo_425664
