import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 165424: Naturality of the Nullhomotopies in Waldhausen's Fibration Theorem

Formalization of Bruno Stonek's question and Tom Goodwillie's answer on the strict
naturality of the induced map into the functorial homotopy fiber in Waldhausen's
fibration (localization) theorem:
$$Kv\mathcal{C}^w \xrightarrow{i} Kv\mathcal{C} \xrightarrow{j} Kw\mathcal{C}.$$

1. **Exact Necessary & Sufficient Criterion for Strict Naturality into Functorial Homotopy Fibers**:
   Given any interval `(I, t0, t1)`, two pointed sequences $(A \xrightarrow{i} B \xrightarrow{j} C, H)$
   and $(A' \xrightarrow{i'} B' \xrightarrow{j'} C', H')$ with nullhomotopies $H : j \circ i \simeq *$,
   $H' : j' \circ i' \simeq *$, and a strictly commuting pointed ladder $(f_0, f_1, f_2)$,
   the induced square into the functorial homotopy fibers
   $$\mathrm{hofib}(f_1, f_2) \circ \Phi(i, H) = \Phi(i', H') \circ f_0$$
   strictly commutes if and only if the nullhomotopies strictly match:
   $$\forall a \in A,\; \forall t \in I,\quad f_2(H(a, t)) = H'(f_0(a), t).$$

2. **Goodwillie's Contractible-Space Factorization ($Kw\mathcal{C}^w$)**:
   When the nullhomotopy factors through a canonically contractible space $D$ (modeling $Kw\mathcal{C}^w$)
   via $A \xrightarrow{q} D \xrightarrow{k} C$ with $k \circ q = j \circ i$ and contraction $c : D \times I \to D$,
   any strictly commuting ladder $(f_0, f_1, f_2, f_c)$ whose map $f_c : D \to D'$ strictly preserves
   the contraction ($f_c(c(d, t)) = c'(f_c(d), t)$) yields strict compatibility of nullhomotopies
   and hence strict commutativity of the homotopy fiber square.

3. **Categorical Origin of Strict Naturality (Waldhausen Prop. 1.3.1)**:
   In categories with a distinguished initial (zero) object `0`, every strict zero-preserving functor
   $F : \mathcal{C} \to \mathcal{C}'$ ($F(0) = 0'$) automatically sends the canonical initial morphism
   $\eta_X : 0 \to X$ to $\eta'_{F(X)} : 0' \to F(X)$. Consequently, the induced nerve-level contraction
   and homotopy fiber square strictly commute.

4. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* A concrete non-trivial Waldhausen-type ladder over a 3-point interval `Fin 3`
     with non-trivial spaces ($|C| \ge 2$, $|\mathrm{hofib}(j)| \ge 2$) where Goodwillie's
     contraction factorization holds and the homotopy fiber square strictly commutes.
   - *(Negative)* On the exact same strictly commuting ladder $(f_0, f_1, f_2)$, choosing a valid
     alternative nullhomotopy $H'$ that agrees at both endpoints `t0, t1` but differs at an interior
     point breaks strict commutativity of the homotopy fiber square.
-/

namespace OMA.S_mo_165424

/-- A pointed set / space. -/
structure PtSpace where
  Carrier : Type
  pt : Carrier

/-- A basepoint-preserving map between pointed spaces. -/
structure PtMap (X Y : PtSpace) where
  toFun : X.Carrier → Y.Carrier
  map_pt : toFun X.pt = Y.pt

/-- An abstract interval `(I, t0, t1)` with distinguished start and end points. -/
structure Interval where
  Carrier : Type
  t0 : Carrier
  t1 : Carrier

/-- A nullhomotopy of the composite `j ∘ i : A → C` over an interval `I`:
    a homotopy `H : A × I → C` with `H(a, t0) = *` and `H(a, t1) = j(i(a))`. -/
structure Nullhomotopy (I : Interval) {A B C : PtSpace}
    (i : PtMap A B) (j : PtMap B C) where
  hom : A.Carrier → I.Carrier → C.Carrier
  at_t0 : ∀ a, hom a I.t0 = C.pt
  at_t1 : ∀ a, hom a I.t1 = j.toFun (i.toFun a)

/-- Functorial homotopy fiber of a pointed map `j : B → C` over interval `I`:
    pairs `(b, γ)` where `b ∈ B` and `γ : I → C` is a path from `C.pt` to `j(b)`. -/
structure Hofib (I : Interval) {B C : PtSpace} (j : PtMap B C) where
  val : B.Carrier
  path : I.Carrier → C.Carrier
  path_t0 : path I.t0 = C.pt
  path_t1 : path I.t1 = j.toFun val

/-- Pointed space structure on `Hofib I j` with basepoint `(B.pt, const C.pt)`. -/
def hofibSpace (I : Interval) {B C : PtSpace} (j : PtMap B C) : PtSpace where
  Carrier := Hofib I j
  pt :=
    { val := B.pt
      path := fun _ => C.pt
      path_t0 := rfl
      path_t1 := j.map_pt.symm }

/-- Functorial map `hofib(f1, f2) : Hofib I j → Hofib I j'` induced by a strictly
    commuting square `f2 ∘ j = j' ∘ f1`. -/
def hofibMap (I : Interval) {B C B' C' : PtSpace}
    {j : PtMap B C} {j' : PtMap B' C'}
    (f1 : PtMap B B') (f2 : PtMap C C')
    (hsq : ∀ b, f2.toFun (j.toFun b) = j'.toFun (f1.toFun b)) :
    PtMap (hofibSpace I j) (hofibSpace I j') where
  toFun x :=
    { val := f1.toFun x.val
      path := fun t => f2.toFun (x.path t)
      path_t0 := by rw [x.path_t0, f2.map_pt]
      path_t1 := by rw [x.path_t1, hsq x.val] }
  map_pt := by
    have hExt : ∀ {u v : Hofib I j'}, u.val = v.val → u.path = v.path → u = v := by
      intro u v hv hp; cases u; cases v; dsimp only at hv hp; subst hv; subst hp; rfl
    exact hExt f1.map_pt (funext fun _ => f2.map_pt)

/-- Canonical comparison map `Φ(i, H) : A → Hofib I j` induced by a nullhomotopy `H`
    of `j ∘ i`. -/
def comparisonMap (I : Interval) {A B C : PtSpace}
    (i : PtMap A B) (j : PtMap B C) (H : Nullhomotopy I i j) :
    A.Carrier → Hofib I j :=
  fun a =>
    { val := i.toFun a
      path := fun t => H.hom a t
      path_t0 := H.at_t0 a
      path_t1 := H.at_t1 a }

/-- A strictly commuting ladder between two pointed sequences `A → B → C` and `A' → B' → C'`. -/
structure SequenceLadder {A B C A' B' C' : PtSpace}
    (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C') where
  f0 : PtMap A A'
  f1 : PtMap B B'
  f2 : PtMap C C'
  comm_left : ∀ a, f1.toFun (i.toFun a) = i'.toFun (f0.toFun a)
  comm_right : ∀ b, f2.toFun (j.toFun b) = j'.toFun (f1.toFun b)

/-- A canonical contraction of a pointed space `D` to its basepoint over interval `I`. -/
structure Contraction (I : Interval) (D : PtSpace) where
  hom : D.Carrier → I.Carrier → D.Carrier
  at_t0 : ∀ d, hom d I.t0 = D.pt
  at_t1 : ∀ d, hom d I.t1 = d

/-- Goodwillie's factorization of `j ∘ i : A → C` through a contractible intermediate space `D`
    (modeling `KwC^w`): `q : A → D`, `k : D → C`, `k ∘ q = j ∘ i`, and a contraction `c` of `D`. -/
structure GoodwillieFactorization (I : Interval) {A B C : PtSpace}
    (i : PtMap A B) (j : PtMap B C) where
  D : PtSpace
  q : PtMap A D
  k : PtMap D C
  contr : Contraction I D
  factor : ∀ a, k.toFun (q.toFun a) = j.toFun (i.toFun a)

/-- The canonical nullhomotopy induced by a `GoodwillieFactorization`: `H(a, t) = k(c(q(a), t))`. -/
def GoodwillieFactorization.nullhomotopy {I : Interval} {A B C : PtSpace}
    {i : PtMap A B} {j : PtMap B C} (G : GoodwillieFactorization I i j) :
    Nullhomotopy I i j where
  hom a t := G.k.toFun (G.contr.hom (G.q.toFun a) t)
  at_t0 a := by rw [G.contr.at_t0, G.k.map_pt]
  at_t1 a := by rw [G.contr.at_t1, G.factor]

/-- A strict morphism of Goodwillie factorizations extending a sequence ladder:
    a pointed map `fc : D → D'` strictly commuting with `q, k` and the contractions. -/
structure GoodwillieLadder {I : Interval} {A B C A' B' C' : PtSpace}
    {i : PtMap A B} {j : PtMap B C} {i' : PtMap A' B'} {j' : PtMap B' C'}
    (L : SequenceLadder i j i' j')
    (G : GoodwillieFactorization I i j) (G' : GoodwillieFactorization I i' j') where
  fc : PtMap G.D G'.D
  comm_q : ∀ a, fc.toFun (G.q.toFun a) = G'.q.toFun (L.f0.toFun a)
  comm_k : ∀ d, L.f2.toFun (G.k.toFun d) = G'.k.toFun (fc.toFun d)
  comm_contr : ∀ d t, fc.toFun (G.contr.hom d t) = G'.contr.hom (fc.toFun d) t

/-- Minimal category with a distinguished initial (zero) object `zero`, modeling the
    initial morphism `0 → X` in Waldhausen Prop. 1.3.1. -/
structure ZeroCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  zero : Obj
  fromZero : (X : Obj) → Hom zero X
  unique_fromZero : ∀ {X : Obj} (f : Hom zero X), f = fromZero X

/-- A strict zero-preserving functor between categories with initial zero objects. -/
structure StrictZeroFunctor (C D : ZeroCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_zero : obj C.zero = D.zero
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/--
Main theorem for MathOverflow 165424 (Naturality of the nullhomotopies in Waldhausen's
fibration theorem):

1. **Exact Necessary & Sufficient Criterion**:
   For any interval `I`, pointed sequences `(i, j, H)` and `(i', j', H')`, and strictly
   commuting ladder `L`, the homotopy fiber naturality square
   `hofibMap L.f1 L.f2 L.comm_right ∘ comparisonMap i j H = comparisonMap i' j' H' ∘ L.f0`
   strictly commutes if and only if `∀ a t, L.f2.toFun (H.hom a t) = H'.hom (L.f0.toFun a) t`.

2. **Goodwillie's Contractible-Space Factorization**:
   For any `GoodwillieLadder L G G'` strictly preserving the canonical contraction on `D`,
   the induced nullhomotopies strictly match and the homotopy fiber square strictly commutes.

3. **Categorical Origin (Waldhausen Prop. 1.3.1)**:
   For any `StrictZeroFunctor F : C → D`, `F` automatically sends the canonical initial morphism
   `C.fromZero X : C.zero → X` to `D.fromZero (F.obj X) : D.zero → F.obj X` (up to `HEq` along
   `F.map_zero`).

4. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   There exist an interval `I` (with `I.t0 ≠ I.t1`), pointed spaces `A, B, C, A', B', C'` with
   `|C'| ≥ 2` (two distinct points `c0 ≠ c1`), a strictly commuting ladder `L`, and a
   `GoodwillieLadder L G G'` such that:
   - *(Positive)* For the Goodwillie-induced nullhomotopies `G.nullhomotopy` and `G'.nullhomotopy`,
     the homotopy fiber square **strictly commutes** and `Hofib I j'` has at least two distinct elements.
   - *(Negative)* There exists an alternative valid nullhomotopy `H'_alt : Nullhomotopy I i' j'`
     on the **exact same** ladder `L` for which the homotopy fiber square **strictly fails** to commute.
-/
theorem main :
    (∀ (I : Interval) (A B C A' B' C' : PtSpace)
        (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
        (H : Nullhomotopy I i j) (H' : Nullhomotopy I i' j')
        (L : SequenceLadder i j i' j'),
      (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j H a) =
            comparisonMap I i' j' H' (L.f0.toFun a)) ↔
      (∀ a t, L.f2.toFun (H.hom a t) = H'.hom (L.f0.toFun a) t)) ∧
    (∀ (I : Interval) (A B C A' B' C' : PtSpace)
        (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
        (L : SequenceLadder i j i' j')
        (G : GoodwillieFactorization I i j) (G' : GoodwillieFactorization I i' j'),
      GoodwillieLadder L G G' →
      (∀ a t, L.f2.toFun (G.nullhomotopy.hom a t) = G'.nullhomotopy.hom (L.f0.toFun a) t) ∧
      (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j G.nullhomotopy a) =
            comparisonMap I i' j' G'.nullhomotopy (L.f0.toFun a))) ∧
    (∀ (C D : ZeroCat) (F : StrictZeroFunctor C D) (X : C.Obj),
      HEq (F.map (C.fromZero X)) (D.fromZero (F.obj X))) ∧
    (∃ (I : Interval) (A B C A' B' C' : PtSpace)
        (i : PtMap A B) (j : PtMap B C) (i' : PtMap A' B') (j' : PtMap B' C')
        (L : SequenceLadder i j i' j')
        (G : GoodwillieFactorization I i j) (G' : GoodwillieFactorization I i' j')
        (_GL : GoodwillieLadder L G G')
        (x1 x2 : Hofib I j')
        (H'_alt : Nullhomotopy I i' j') (a0 : A.Carrier),
      I.t0 ≠ I.t1 ∧
      x1 ≠ x2 ∧
      (∀ a, (hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j G.nullhomotopy a) =
            comparisonMap I i' j' G'.nullhomotopy (L.f0.toFun a)) ∧
      ((hofibMap I L.f1 L.f2 L.comm_right).toFun (comparisonMap I i j G.nullhomotopy a0) ≠
       comparisonMap I i' j' H'_alt (L.f0.toFun a0))) := by
  sorry

end OMA.S_mo_165424
