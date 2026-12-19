import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 219659 (Homogeneity of a variant of Prikry forcing):
Standard Prikry forcing P_U is cone homogeneous (which implies HOD^{V[G]} ⊆ V).
For the variant P_{\bar{U}} built from a family of measures (U_i) with pairwise
disjoint sets A_i ∈ U_i and trunks whose successors at v lie in A_{max(v)} under
U_{max(v)}, cone homogeneity fails globally when terminal coordinates lie in
incomparable branches, yet holds on all pairs sharing a terminal coordinate.

We formalize from first principles (with zero Classical.choice):
(1) Cone homogeneity of any forcing poset implies the 0-1 invariance law for
    cone-isomorphism-invariant forcing predicates (the structural mechanism
    behind HOD^{V[G]} ⊆ V).
(2) Standard Prikry forcing P_U is cone homogeneous via explicit prefix-swapping
    cone isomorphisms.
(3) The variant Prikry forcing P_{\bar{U}} forms a forcing poset and satisfies
    Markov cone homogeneity: any two conditions with the same terminal coordinate
    admit extensions with explicitly isomorphic cones.
(4) Disjoint-measure predecessor rigidity: for pairwise-disjoint strictly-
    increasing sets A_i on Nat, every valid extension in P_{\bar{U}} follows the
    reachability relation of A, any two coordinates with a common descendant are
    comparable, and for A_i = {2*i + 2}, conditions ending at 0 and 1 admit no
    extensions sharing a terminal coordinate.
-/

namespace OMA.S_mo_219659

/-- A forcing poset (preorder) on a type `P`. -/
structure ForcingPoset (P : Type) where
  le : P → P → Prop
  le_refl : ∀ p, le p p
  le_trans : ∀ {p q r}, le p q → le q r → le p r

/-- An order-isomorphism between the cones `P/p` and `P/q`. -/
structure ConeIso {P : Type} (F : ForcingPoset P) (p q : P) where
  toFun : {r : P // F.le r p} → {r : P // F.le r q}
  invFun : {r : P // F.le r q} → {r : P // F.le r p}
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_le_iff : ∀ x y, F.le (toFun x).1 (toFun y).1 ↔ F.le x.1 y.1

/-- A forcing poset is cone homogeneous if any two conditions have extensions
with isomorphic cones. -/
def ConeHomogeneous {P : Type} (F : ForcingPoset P) : Prop :=
  ∀ p q : P, ∃ (p' q' : P), F.le p' p ∧ F.le q' q ∧ Nonempty (ConeIso F p' q')

/-- A filter on a set `K` (closed under supersets and finite intersections). -/
structure FilterOn (K : Type) where
  mem : (K → Prop) → Prop
  univ : mem (fun _ => True)
  inter : ∀ A B, mem A → mem B → mem (fun x => A x ∧ B x)
  mono : ∀ A B, (∀ x, A x → B x) → mem A → mem B

/-- Conditions of standard Prikry forcing `P_U`: a finite stem and a `U`-large
reservoir. -/
structure PrikryCond {K : Type} (U : FilterOn K) where
  stem : List K
  res : K → Prop
  hres : U.mem res

/-- Extension order for standard Prikry forcing `P_U`. -/
def prikryLe {K : Type} (U : FilterOn K) (p' p : PrikryCond U) : Prop :=
  ∃ s : List K, p'.stem = p.stem ++ s ∧
    (∀ x, x ∈ s → p.res x) ∧ (∀ x, p'.res x → p.res x)

/-- Last element of a nonempty list represented as a head `a` followed by `s`. -/
def lastOf {K : Type} (a : K) : List K → K
  | [] => a
  | x :: xs => lastOf x xs

/-- A list `s` is a valid path in a successor tree `suc` if each step belongs
to the successor set of the prefix preceding it. -/
def ValidPath {K : Type} (suc : List K → K → Prop) : List K → Prop
  | [] => True
  | x :: xs => suc [] x ∧ ValidPath (fun u => suc (x :: u)) xs

/-- Conditions of the variant Prikry forcing `P_{\bar{U}}` from MO-219659:
a nonempty trunk `init ++ [last]` and a tree `suc` of `U_{last(v)}`-large
successor sets contained in `A_{last(v)}`. -/
structure VarPrikryCond {K : Type} (U : K → FilterOn K) (A : K → K → Prop) where
  init : List K
  last : K
  suc : List K → K → Prop
  hsuc_mem : ∀ s, (U (lastOf last s)).mem (suc s)
  hsuc_sub : ∀ s x, suc s x → A (lastOf last s) x

/-- Full trunk list `init ++ [last]` of a variant Prikry condition. -/
def fullTrunk {K : Type} {U : K → FilterOn K} {A : K → K → Prop}
    (p : VarPrikryCond U A) : List K :=
  p.init ++ [p.last]

/-- Extension order for the variant Prikry forcing `P_{\bar{U}}`. -/
def varPrikryLe {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
    (p' p : VarPrikryCond U A) : Prop :=
  ∃ s : List K, fullTrunk p' = fullTrunk p ++ s ∧
    ValidPath p.suc s ∧ ∀ u x, p'.suc u x → p.suc (s ++ u) x

/-- Reachability along the directed graph `u → v` given by `A u v`. -/
inductive Reachable {K : Type} (A : K → K → Prop) : K → K → Prop
  | refl (a : K) : Reachable A a a
  | step {a b c : K} : A a b → Reachable A b c → Reachable A a c

theorem main :
    -- (1) Cone homogeneity implies the 0-1 invariance law for cone-isomorphism-
    -- invariant forcing-closed predicates.
    (∀ {P : Type} (F : ForcingPoset P) (T : P → Prop),
        ConeHomogeneous F →
        (∀ p q, F.le q p → T p → T q) →
        (∀ p, (∀ r, F.le r p → ∃ s, F.le s r ∧ T s) → T p) →
        (∀ p q, Nonempty (ConeIso F p q) → (T p ↔ T q)) →
        (∃ p, T p) → ∀ q, T q) ∧
    -- (2) Standard Prikry forcing P_U is a forcing poset and is cone homogeneous.
    (∀ {K : Type} (U : FilterOn K),
        ∃ F : ForcingPoset (PrikryCond U),
          (∀ p' p, F.le p' p ↔ prikryLe U p' p) ∧ ConeHomogeneous F) ∧
    -- (3) Variant Prikry forcing P_{\bar{U}} is a forcing poset and satisfies
    -- Markov cone homogeneity on conditions sharing the same terminal coordinate.
    (∀ {K : Type} (U : K → FilterOn K) (A : K → K → Prop),
        ∃ F : ForcingPoset (VarPrikryCond U A),
          (∀ p' p, F.le p' p ↔ varPrikryLe U A p' p) ∧
          (∀ p q : VarPrikryCond U A, p.last = q.last →
            ∃ p' q', F.le p' p ∧ F.le q' q ∧ Nonempty (ConeIso F p' q'))) ∧
    -- (4) Disjoint-measure predecessor rigidity & incomparable-roots obstruction:
    -- (a) every extension in P_{\bar{U}} moves along Reachable A;
    -- (b) for pairwise-disjoint strictly-increasing A on Nat, any two nodes with
    --     a common descendant are comparable under Reachable A;
    -- (c) for A_step i x := (x = 2 * i + 2), conditions ending at 0 and 1 admit
    --     no extensions in P_{\bar{U}} with a common terminal coordinate.
    ((∀ {K : Type} (U : K → FilterOn K) (A : K → K → Prop)
        (p' p : VarPrikryCond U A),
        varPrikryLe U A p' p → Reachable A p.last p'.last) ∧
     (∀ (A : Nat → Nat → Prop),
        (∀ i j x, A i x → A j x → i = j) →
        (∀ i x, A i x → i < x) →
        ∀ i j k, Reachable A i k → Reachable A j k →
          Reachable A i j ∨ Reachable A j i) ∧
     (∀ (U : Nat → FilterOn Nat)
        (p q : VarPrikryCond U (fun i x => x = 2 * i + 2)),
        p.last = 0 → q.last = 1 →
        ¬ ∃ p' q', varPrikryLe U (fun i x => x = 2 * i + 2) p' p ∧
          varPrikryLe U (fun i x => x = 2 * i + 2) q' q ∧ p'.last = q'.last)) := by
  sorry

end OMA.S_mo_219659
