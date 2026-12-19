import Mathlib.Logic.Basic

/-!
# MO 480752: Can fusion categories have an adjoint?

Given only the fusion rules $N_{i,j}^k$ of a fusion category $\mathcal{F}$,
this formalization studies which fusion-rule tests can obstruct $\mathcal{F}$
from arising from representations of a quantum simple Lie algebra (class $L$)
via properties of the adjoint object $A$, and establishes both the sharpness and
limitations of such tests:

1. **General fusion-rule obstructions (necessary tests for an adjoint)**:
   For any fusion ring $F$ and any simple object $A$ satisfying the adjoint
   fusion property ($A \neq 1$, $A^* = A$, $N_{A,A}^A \ge 1$):
   - $A$ is non-invertible, and $\sum_k N_{A,A}^k \ge 2$;
   - for every grading $g : I \to G$ of $F$, $A$ lies in the trivial component
     $g(A) = 1_G$;
   - consequently, no pointed fusion ring (in particular no cyclic group ring
     $\mathbb{Z}/n\mathbb{Z}$) and no Tambara-Yamagami fusion ring
     $\mathrm{TY}(n)$ (including Ising at $n = 2$) admits any simple object
     with the adjoint fusion property.

2. **Exact classification in quantum $\mathfrak{sl}_2$ (Verlinde) fusion rings**:
   For every level $k \ge 1$, the Verlinde fusion ring $\mathrm{SU}(2)_k$
   is a valid fusion ring in which:
   - a simple object $j \in \{0,\dots,k\}$ satisfies the adjoint fusion property
     iff $j > 0$, $j$ is even, and $3j \le 2k$;
   - levels $k \in \{1, 2\}$ admit no such object, while for every $k \ge 3$
     the adjoint $A = 2$ satisfies both the adjoint fusion property and the
     strong adjoint property ($N_{A,j}^j \ge 1$ for every non-invertible $j$);
   - for every $k \ge 3$, $A = 2$ is the unique simple object of $\mathrm{SU}(2)_k$
     satisfying the strong adjoint property.

3. **Sharpness (non-uniqueness and non-sufficiency)**:
   - *Non-uniqueness within class $L$*: for every $k \ge 6$, $\mathrm{SU}(2)_k$
     contains a non-adjoint simple object ($R = 4 \neq 2$) satisfying the
     adjoint fusion property.
   - *Non-sufficiency for class $L$*: both the finite-group representation ring
     $\mathrm{Rep}(S_3)$ and every generalized rank-2 fusion ring
     $X \otimes X = 1 \oplus m X$ ($m \ge 1$) possess a simple object satisfying
     the strong adjoint property, yet none of them is isomorphic to any
     $\mathrm{SU}(2)_k$.
-/

namespace OMA.S_mo_480752

/-- Partial sum $\sum_{m < k} f(m)$ over `Fin r`. -/
def finSumAux {r : Nat} (f : Fin r → Nat) : (k : Nat) → k ≤ r → Nat
  | 0, _ => 0
  | k + 1, hk => finSumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Finite sum $\sum_{m : \mathrm{Fin}\,r} f(m)$. -/
def finSum {r : Nat} (f : Fin r → Nat) : Nat :=
  finSumAux f r (Nat.le_refl r)

/-- A fusion ring (Grothendieck ring of a fusion category) of finite rank `rank`
with unit `unit`, duality involution `dual`, and non-negative integer structure
constants `N i j k` ($N_{i,j}^k$). -/
structure FusionRing where
  rank : Nat
  unit : Fin rank
  dual : Fin rank → Fin rank
  N : Fin rank → Fin rank → Fin rank → Nat
  dual_dual : ∀ i, dual (dual i) = i
  dual_unit : dual unit = unit
  unit_mul_left : ∀ j k, N unit j k = if j = k then 1 else 0
  unit_mul_right : ∀ i k, N i unit k = if i = k then 1 else 0
  assoc : ∀ i j k l,
    finSum (fun m => N i j m * N m k l) = finSum (fun m => N i m l * N j k m)
  frobenius_left : ∀ i j k, N i j k = N (dual i) k j
  frobenius_right : ∀ i j k, N i j k = N k (dual j) i

/-- An isomorphism of fusion rings preserving unit, duality, and all fusion
coefficients $N_{i,j}^k$. -/
structure FusionRingIso (F₁ F₂ : FusionRing) where
  toFun : Fin F₁.rank → Fin F₂.rank
  invFun : Fin F₂.rank → Fin F₁.rank
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ j, toFun (invFun j) = j
  map_unit : toFun F₁.unit = F₂.unit
  map_dual : ∀ i, toFun (F₁.dual i) = F₂.dual (toFun i)
  map_N : ∀ i j k, F₂.N (toFun i) (toFun j) (toFun k) = F₁.N i j k

/-- A simple object `i` is invertible if $i \otimes i^* = 1$. -/
def Invertible (F : FusionRing) (i : Fin F.rank) : Prop :=
  ∀ k, F.N i (F.dual i) k = if k = F.unit then 1 else 0

/-- A fusion ring is pointed if every simple object is invertible. -/
def Pointed (F : FusionRing) : Prop :=
  ∀ i, Invertible F i

/-- A group used to grade a fusion ring. -/
structure GradingGroup where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- A grading of a fusion ring `F` by a group `G`: whenever $N_{i,j}^k > 0$,
we have $g(i) \cdot g(j) = g(k)$. -/
structure FusionGrading (F : FusionRing) (G : GradingGroup) where
  deg : Fin F.rank → G.carrier
  deg_mul : ∀ i j k, F.N i j k > 0 → G.mul (deg i) (deg j) = deg k

/-- The basic fusion-rule adjoint property: $A \neq 1$, $A^* = A$, and
$N_{A,A}^A \ge 1$ ($A$ appears in $A \otimes A$). -/
def AdjointProp (F : FusionRing) (A : Fin F.rank) : Prop :=
  A ≠ F.unit ∧ F.dual A = A ∧ F.N A A A ≥ 1

/-- The strengthened adjoint fusion property: `AdjointProp F A` together with
non-trivial coupling $N_{A,X}^X \ge 1$ on every non-invertible simple object $X$. -/
def StrongAdjointProp (F : FusionRing) (A : Fin F.rank) : Prop :=
  AdjointProp F A ∧ ∀ X, ¬ Invertible F X → F.N A X X ≥ 1

/-- Cyclic pointed fusion coefficients on `Fin n` ($n \ge 1$). -/
def cyclicN (n : Nat) (i j k : Fin n) : Nat :=
  if (i.val + j.val) % n = k.val then 1 else 0

/-- Dual in the cyclic group $\mathbb{Z}/n\mathbb{Z}$. -/
def cyclicDual (n : Nat) (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Tambara-Yamagami fusion coefficients on `Fin (n + 1)` ($n \ge 1$), where
$0,\dots,n-1$ form $\mathbb{Z}/n\mathbb{Z}$ and $n$ is the non-invertible object $\sigma$. -/
def tyN (n : Nat) (i j k : Fin (n + 1)) : Nat :=
  if i.val < n then
    if j.val < n then
      if k.val < n ∧ (i.val + j.val) % n = k.val then 1 else 0
    else
      if k.val = n then 1 else 0
  else
    if j.val < n then
      if k.val = n then 1 else 0
    else
      if k.val < n then 1 else 0

/-- Duality involution in $\mathrm{TY}(n)$. -/
def tyDual (n : Nat) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val < n then
    ⟨(n - i.val) % n, Nat.lt_trans (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) h))
      (Nat.lt_succ_self n)⟩
  else
    ⟨n, Nat.lt_succ_self n⟩

/-- Truncated Clebsch-Gordan (Verlinde) fusion coefficients for quantum
$\mathfrak{sl}_2$ at level $k$ on `Fin (k + 1)`. -/
def su2N (k : Nat) (i j m : Fin (k + 1)) : Nat :=
  if i.val + j.val ≥ m.val ∧ j.val + m.val ≥ i.val ∧ m.val + i.val ≥ j.val ∧
      i.val + j.val + m.val ≤ 2 * k ∧ (i.val + j.val + m.val) % 2 = 0 then
    1
  else
    0

/-- Generalized rank-2 fusion coefficients ($X \otimes X = 1 \oplus m X$) on `Fin 2`. -/
def rank2N (m : Nat) (i j k : Fin 2) : Nat :=
  if i.val = 0 then
    if j = k then 1 else 0
  else if j.val = 0 then
    if i = k then 1 else 0
  else
    if k.val = 0 then 1 else m

/-- Fusion coefficients of $\mathrm{Rep}(S_3)$ on `Fin 3` ($0 = 1$, $1 = \varepsilon$, $2 = V$). -/
def repS3N (i j k : Fin 3) : Nat :=
  if i.val = 0 then
    if j = k then 1 else 0
  else if j.val = 0 then
    if i = k then 1 else 0
  else if i.val = 1 ∧ j.val = 1 then
    if k.val = 0 then 1 else 0
  else if i.val = 1 ∨ j.val = 1 then
    if k.val = 2 then 1 else 0
  else
    1

/-- Predicate stating that a fusion ring `F` realizes the cyclic group ring $\mathbb{Z}/n\mathbb{Z}$. -/
def IsCyclicRing (n : Nat) (hn : n ≥ 1) (F : FusionRing) : Prop :=
  ∃ hrank : F.rank = n,
    F.unit = ⟨0, hrank ▸ hn⟩ ∧
    (∀ i : Fin n, F.dual (hrank ▸ i) = hrank ▸ cyclicDual n i) ∧
    (∀ i j k : Fin n, F.N (hrank ▸ i) (hrank ▸ j) (hrank ▸ k) = cyclicN n i j k)

/-- Predicate stating that a fusion ring `F` realizes the Tambara-Yamagami ring $\mathrm{TY}(n)$. -/
def IsTYRing (n : Nat) (F : FusionRing) : Prop :=
  ∃ hrank : F.rank = n + 1,
    F.unit = ⟨0, hrank ▸ Nat.zero_lt_succ n⟩ ∧
    (∀ i : Fin (n + 1), F.dual (hrank ▸ i) = hrank ▸ tyDual n i) ∧
    (∀ i j k : Fin (n + 1), F.N (hrank ▸ i) (hrank ▸ j) (hrank ▸ k) = tyN n i j k)

/-- Predicate stating that a fusion ring `F` realizes the Verlinde ring $\mathrm{SU}(2)_k$. -/
def IsSU2Verlinde (k : Nat) (F : FusionRing) : Prop :=
  ∃ hrank : F.rank = k + 1,
    F.unit = ⟨0, hrank ▸ Nat.zero_lt_succ k⟩ ∧
    (∀ i : Fin (k + 1), F.dual (hrank ▸ i) = hrank ▸ i) ∧
    (∀ i j m : Fin (k + 1), F.N (hrank ▸ i) (hrank ▸ j) (hrank ▸ m) = su2N k i j m)

/-- Predicate stating that a fusion ring `F` realizes the rank-2 ring $X \otimes X = 1 \oplus m X$. -/
def IsRank2Ring (m : Nat) (F : FusionRing) : Prop :=
  ∃ hrank : F.rank = 2,
    F.unit = ⟨0, hrank ▸ Nat.zero_lt_succ 1⟩ ∧
    (∀ i : Fin 2, F.dual (hrank ▸ i) = hrank ▸ i) ∧
    (∀ i j k : Fin 2, F.N (hrank ▸ i) (hrank ▸ j) (hrank ▸ k) = rank2N m i j k)

/-- Predicate stating that a fusion ring `F` realizes $\mathrm{Rep}(S_3)$. -/
def IsRepS3Ring (F : FusionRing) : Prop :=
  ∃ hrank : F.rank = 3,
    F.unit = ⟨0, hrank ▸ Nat.zero_lt_succ 2⟩ ∧
    (∀ i : Fin 3, F.dual (hrank ▸ i) = hrank ▸ i) ∧
    (∀ i j k : Fin 3, F.N (hrank ▸ i) (hrank ▸ j) (hrank ▸ k) = repS3N i j k)

theorem main :
    -- Part 1: General fusion-rule obstructions (necessary tests for an adjoint)
    (∀ (F : FusionRing) (A : Fin F.rank),
      AdjointProp F A →
        ¬ Invertible F A ∧
        finSum (fun k => F.N A A k) ≥ 2 ∧
        ∀ (G : GradingGroup) (g : FusionGrading F G), g.deg A = G.one) ∧
    (∀ (F : FusionRing), Pointed F → ∀ A, ¬ AdjointProp F A) ∧
    (∀ (n : Nat) (hn : n ≥ 1),
      ∃ F : FusionRing, IsCyclicRing n hn F ∧ Pointed F ∧ ∀ A, ¬ AdjointProp F A) ∧
    (∀ (n : Nat), n ≥ 1 →
      ∃ F : FusionRing, IsTYRing n F ∧ ∀ A, ¬ AdjointProp F A) ∧
    -- Part 2: Exact classification in quantum sl_2 (Verlinde) fusion rings SU(2)_k
    (∀ (k : Nat), k ≥ 1 →
      ∃ F : FusionRing,
        IsSU2Verlinde k F ∧
        (∀ (h : F.rank = k + 1) (j : Fin (k + 1)),
          AdjointProp F (h ▸ j) ↔ j.val > 0 ∧ j.val % 2 = 0 ∧ 3 * j.val ≤ 2 * k) ∧
        (k ≤ 2 → ∀ A, ¬ AdjointProp F A) ∧
        (∀ (hk3 : k ≥ 3) (h : F.rank = k + 1),
          StrongAdjointProp F (h ▸ ⟨2, by omega⟩) ∧
          ∀ A, StrongAdjointProp F A → A = h ▸ ⟨2, by omega⟩)) ∧
    -- Part 3: Sharpness (non-uniqueness inside class L and non-sufficiency for class L)
    (∀ (k : Nat) (hk6 : k ≥ 6),
      ∃ (F : FusionRing) (h : F.rank = k + 1),
        IsSU2Verlinde k F ∧
        AdjointProp F (h ▸ ⟨2, by omega⟩) ∧
        AdjointProp F (h ▸ ⟨4, by omega⟩) ∧
        (h ▸ (⟨4, by omega⟩ : Fin (k + 1))) ≠ (h ▸ (⟨2, by omega⟩ : Fin (k + 1)))) ∧
    (∃ F : FusionRing,
      IsRepS3Ring F ∧
      (∃ A, StrongAdjointProp F A) ∧
      (∀ (k : Nat) (V : FusionRing), IsSU2Verlinde k V → FusionRingIso F V → False)) ∧
    (∀ (m : Nat), m ≥ 1 →
      ∃ F : FusionRing,
        IsRank2Ring m F ∧
        (∃ A, StrongAdjointProp F A) ∧
        (∀ (k : Nat) (V : FusionRing), IsSU2Verlinde k V → FusionRingIso F V → False)) := by
  sorry

end OMA.S_mo_480752
