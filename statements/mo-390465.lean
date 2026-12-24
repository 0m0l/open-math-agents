import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Alternating.Basic

namespace OMA.S_mo_390465

universe u v

/-- The maximal nilpotent subalgebra `n_n(K)` of strictly upper-triangular `n x n` matrices over a
field `K` inside `sl_n(K)`. -/
def StrictUpperTriangular (K : Type u) [Field K] (n : ℕ) :
    @LieSubalgebra K (Matrix (Fin n) (Fin n) K) _
      LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra :=
  let _ : LieRing (Matrix (Fin n) (Fin n) K) := LieRing.ofAssociativeRing
  let _ : LieAlgebra K (Matrix (Fin n) (Fin n) K) := LieAlgebra.ofAssociativeAlgebra
  { carrier := {A | ∀ i j : Fin n, j ≤ i → A i j = 0},
    add_mem' := fun hA hB i j h => (congrArg₂ (· + ·) (hA i j h) (hB i j h)).trans (add_zero 0),
    zero_mem' := fun _ _ _ => rfl,
    smul_mem' := fun c {_} hA i j h => (congrArg (c * ·) (hA i j h)).trans (mul_zero c),
    lie_mem' := fun {A B} hA hB i j hij =>
    (Matrix.sub_apply (A * B) (B * A) i j).trans <|
    (congrArg₂ (· - ·)
      ((Matrix.mul_apply).trans <| Finset.sum_eq_zero (s := Finset.univ) fun k _ =>
        (le_or_gt k i).elim
          (fun h => (congrArg (· * B k j) (hA i k h)).trans (zero_mul _))
          (fun h => (congrArg (A i k * ·) (hB k j (le_trans hij (le_of_lt h)))).trans (mul_zero _)))
      ((Matrix.mul_apply).trans <| Finset.sum_eq_zero (s := Finset.univ) fun k _ =>
        (le_or_gt k i).elim
          (fun h => (congrArg (· * A k j) (hB i k h)).trans (zero_mul _))
          (fun h => (congrArg (B i k * ·) (hA k j (le_trans hij (le_of_lt h)))).trans
            (mul_zero _)))).trans (sub_zero 0) }

/-- Lie ring structure on `StrictUpperTriangular K n` via the matrix commutator. -/
instance instLieRingStrictUpperTriangular (K : Type u) [Field K] (n : ℕ) :
    LieRing (StrictUpperTriangular K n) :=
  @LieSubalgebra.lieRing K _ _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra _

/-- `K`-Lie algebra structure on `StrictUpperTriangular K n`. -/
instance instLieAlgebraStrictUpperTriangular (K : Type u) [Field K] (n : ℕ) :
    LieAlgebra K (StrictUpperTriangular K n) :=
  @LieSubalgebra.lieAlgebra K _ _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra _

/-- Alternating `p`-cochains on a `K`-Lie algebra `L` with trivial `K`-coefficients. -/
abbrev Cochain (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] (p : ℕ) :
    Type (max u v) :=
  L [⋀^Fin p]→ₗ[K] K

/-- Argument tuple `([x_r, x_{s+1}], x_0, ..., hat x_r, ..., hat x_{s+1}, ...)` in the
Chevalley-Eilenberg differential. -/
def ceArg {L : Type v} [Bracket L L] {p : ℕ} (r s : Fin (p + 1)) (x : Fin (p + 2) → L) :
    Fin (p + 1) → L :=
  Fin.cases ⁅x r.castSucc, x s.succ⁆ fun t => x (r.castSucc.succAbove (s.succAbove t))

/-- Chevalley-Eilenberg differential `d : C^p(L, K) -> ((Fin (p + 1) -> L) -> K)` with trivial
coefficients. -/
def ceDiff (K : Type u) [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] :
    (p : ℕ) → Cochain K L p → (Fin (p + 1) → L) → K
  | 0, _, _ => 0
  | _ + 1, f, x =>
    ∑ r : Fin _, ∑ s ∈ Finset.univ.filter (r ≤ ·),
      ((-1 : K) ^ (r.1 + s.1 + 1)) * f (ceArg r s x)

/-- Subspace `Z^p(L, K)` of Chevalley-Eilenberg `p`-cocycles. -/
def Cocycle (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] :
    (p : ℕ) → Submodule K (Cochain K L p)
  | 0 => ⊤
  | q + 1 =>
    { carrier := {f | ∀ x, ceDiff K (q + 1) f x = 0}
      zero_mem' _ := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => mul_zero _
      add_mem' {f g} hf hg x :=
        ((Finset.sum_congr rfl fun r _ => (Finset.sum_congr rfl fun s _ =>
          mul_add ((-1 : K) ^ (r.1 + s.1 + 1)) (f (ceArg r s x)) (g (ceArg r s x))).trans
          Finset.sum_add_distrib).trans Finset.sum_add_distrib).trans
          ((congrArg₂ (· + ·) (hf x) (hg x)).trans (add_zero 0))
      smul_mem' c {f} hf x :=
        ((Finset.sum_congr rfl fun r _ => (Finset.sum_congr rfl fun s _ =>
          (mul_left_comm ((-1 : K) ^ (r.1 + s.1 + 1)) c (f (ceArg r s x)))).trans
          (Finset.mul_sum _ _ c).symm).trans (Finset.mul_sum _ _ c).symm).trans
          ((congrArg (c * ·) (hf x)).trans (mul_zero c)) }

/-- Subspace `B^p(L, K)` of Chevalley-Eilenberg `p`-coboundaries. -/
def Coboundary (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] :
    (p : ℕ) → Submodule K (Cochain K L p)
  | 0 => ⊥
  | q + 1 => Submodule.span K {f | ∃ g : Cochain K L q, ∀ x, f x = ceDiff K q g x}

/-- Additive group structure on `p`-cocycles `Z^p(L, K)`. -/
instance instAddCommGroupCocycle (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
    (p : ℕ) : AddCommGroup (Cocycle K L p) :=
  (Cocycle K L p).addCommGroup

/-- Degree-`p` Chevalley-Eilenberg cohomology `H^p(L, K) = Z^p(L, K) / B^p(L, K)`. -/
abbrev LieCohomology (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] (p : ℕ) :
    Type (max u v) :=
  Cocycle K L p ⧸ (Coboundary K L p).comap (Cocycle K L p).subtype

/-- Unit `0`-cocycle `1 in Z^0(L, K)`. -/
def unitCocycle (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L] :
    Cocycle K L 0 :=
  ⟨AlternatingMap.constOfIsEmpty K L (Fin 0) (1 : K), trivial⟩

/-- `(p, q)`-shuffle permutations of `Fin (p + q)`. -/
def IsShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  StrictMono (fun i : Fin p => σ (Fin.castAdd q i)) ∧
  StrictMono (fun j : Fin q => σ (Fin.natAdd p j))

/-- Shuffle wedge product `(f wedge g)(x)` of a `p`-cochain and a `q`-cochain. -/
noncomputable def wedgeVal {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
    {p q : ℕ} (f : Cochain K L p) (g : Cochain K L q) (x : Fin (p + q) → L) : K :=
  let _ : DecidablePred (IsShuffle p q) := Classical.decPred _
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p + q)))).filter (IsShuffle p q),
    ((Equiv.Perm.sign σ : ℤ) : K) *
      f (fun i => x (σ (Fin.castAdd q i))) * g (fun j => x (σ (Fin.natAdd p j)))

/-- An `N`-graded `K`-algebra `(A, Adeg)` represents the Chevalley-Eilenberg cohomology cup-product
algebra `(H^*(L, K), cup)` when `A = bigoplus_p Adeg p` with degreewise linear isomorphisms
`H^p(L, K) ~= Adeg p` carrying `[1]` to `1` and `[f], [g]` to `[f wedge g]`. -/
def IsCohomologyAlgebra (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
    {A : Type (max u v)} [Ring A] [Algebra K A] (Adeg : ℕ → Submodule K A) : Prop :=
  DirectSum.IsInternal Adeg ∧
  ∃ e : (p : ℕ) → LieCohomology K L p ≃ₗ[K] Adeg p,
    (e 0 (Submodule.Quotient.mk (unitCocycle K L))).1 = 1 ∧
    ∀ (p q : ℕ) (f : Cocycle K L p) (g : Cocycle K L q) (w : Cocycle K L (p + q)),
      (∀ x, w.1 x = wedgeVal f.1 g.1 x) →
        (e p (Submodule.Quotient.mk f)).1 * (e q (Submodule.Quotient.mk g)).1 =
          (e (p + q) (Submodule.Quotient.mk w)).1

/-- Degree-preserving `K`-algebra isomorphism between two `N`-graded `K`-algebras. -/
structure GradedAlgEquiv (K : Type u) [Field K]
    {A : Type*} {B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (Adeg : ℕ → Submodule K A) (Bdeg : ℕ → Submodule K B) where
  toAlgEquiv : A ≃ₐ[K] B
  map_mem_deg : ∀ (p : ℕ) (a : A), a ∈ Adeg p ↔ toAlgEquiv a ∈ Bdeg p

/-- Defining relation of the free graded-commutative (supercommutative) `K`-algebra on
generators `i : iota` in degrees `deg i`: `X_i X_j = (-1)^{(deg i)(deg j)} X_j X_i` and
`X_i^2 = 0` for odd `deg i`. -/
def gcommRel (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) :
    FreeAlgebra K ι → FreeAlgebra K ι → Prop := fun a b =>
  (∃ i j : ι, a = FreeAlgebra.ι K i * FreeAlgebra.ι K j ∧
    b = ((-1 : K) ^ (deg i * deg j)) • (FreeAlgebra.ι K j * FreeAlgebra.ι K i)) ∨
  (∃ i : ι, Odd (deg i) ∧ a = FreeAlgebra.ι K i * FreeAlgebra.ι K i ∧ b = 0)

/-- Free graded-commutative (supercommutative) `K`-algebra on generators `i : iota` in degrees
`deg i`. -/
abbrev FreeGradedCommAlgebra (K : Type u) [Field K] (ι : Type*) (deg : ι → ℕ) : Type _ :=
  RingQuot (gcommRel K deg)

/-- Canonical generator `X_i` in `FreeGradedCommAlgebra K iota deg`. -/
def fgcGen (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (i : ι) :
    FreeGradedCommAlgebra K ι deg :=
  RingQuot.mkAlgHom K (gcommRel K deg) (FreeAlgebra.ι K i)

/-- Homogeneous degree-`p` subspace of `FreeGradedCommAlgebra K iota deg`. -/
def fgcDeg (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (p : ℕ) :
    Submodule K (FreeGradedCommAlgebra K ι deg) :=
  Submodule.span K {x | ∃ l : List ι, (l.map deg).sum = p ∧
    x = (l.map (fgcGen K deg)).prod}

/-- Word-length-`k` subspace of `FreeGradedCommAlgebra K iota deg`. -/
def fgcWord (K : Type u) [Field K] {ι : Type*} (deg : ι → ℕ) (k : ℕ) :
    Submodule K (FreeGradedCommAlgebra K ι deg) :=
  Submodule.span K {x | ∃ l : List ι, l.length = k ∧ x = (l.map (fgcGen K deg)).prod}

/-- A permutation `sigma in S_r` is simple if `r >= 2` and `sigma` maps no proper non-singleton
contiguous interval `[a, b)` onto a contiguous interval `[c, c + (b - a))`. -/
def IsSimplePerm {r : ℕ} (σ : Equiv.Perm (Fin r)) : Prop :=
  2 ≤ r ∧ ∀ a b : ℕ, a < b → b ≤ r →
    (∃ c : ℕ, ∀ i : Fin r, (a ≤ i.1 ∧ i.1 < b) ↔ (c ≤ (σ i).1 ∧ (σ i).1 < c + (b - a))) →
      b - a = 1 ∨ b - a = r

/-- Inflated simple-permutation generators of `H^*(n_n(K), K)`: an arity `r >= 2`, strictly
increasing boundary cuts `0 <= c_0 < c_1 < ... < c_r <= n`, and a nontrivial simple permutation
`quot in S_r`. -/
structure GenIndex (n : ℕ) where
  arity : ℕ
  cut : Fin (arity + 1) → Fin (n + 1)
  cut_strictMono : StrictMono cut
  quot : Equiv.Perm (Fin arity)
  quot_simple : IsSimplePerm quot
  quot_ne_one : quot ≠ 1

/-- Lexicographic strict order on `GenIndex n` (by arity, then cuts, then quotient permutation). -/
def genLt {n : ℕ} (g h : GenIndex n) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (List.Lex (· < ·)) (List.Lex (· < ·)))
    (g.arity, List.ofFn (fun i => (g.cut i).1), List.ofFn (fun i => (g.quot i).1))
    (h.arity, List.ofFn (fun i => (h.cut i).1), List.ofFn (fun i => (h.quot i).1))

/-- Upper-triangular pairs `{(i, j) : 0 <= i < j < n}` ordered lexicographically. -/
def PosPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Inflated inversion set `Inv(g)` of a generator `g : GenIndex n`. -/
def genInvSet {n : ℕ} (g : GenIndex n) : Finset (PosPair n) :=
  let _ : Fintype (PosPair n) := Subtype.fintype _
  Finset.univ.filter fun p => ∃ a b : Fin g.arity, a < b ∧ g.quot b < g.quot a ∧
    (g.cut a.castSucc).1 ≤ p.1.1.1 ∧ p.1.1.1 < (g.cut a.succ).1 ∧
    (g.cut b.castSucc).1 ≤ p.1.2.1 ∧ p.1.2.1 < (g.cut b.succ).1

/-- Cohomological degree `|Inv(g)|` of `g : GenIndex n`. -/
def genDeg {n : ℕ} (g : GenIndex n) : ℕ := (genInvSet g).card

/-- Biconvexity of a subset `S` of upper-triangular pairs (characterizing permutation inversion
sets). -/
def IsBiconvex {n : ℕ} (S : Finset (PosPair n)) : Prop :=
  (∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    ⟨(i, j), hij⟩ ∈ S → ⟨(j, k), hjk⟩ ∈ S → ⟨(i, k), lt_trans hij hjk⟩ ∈ S) ∧
  (∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    ⟨(i, k), lt_trans hij hjk⟩ ∈ S → ⟨(i, j), hij⟩ ∈ S ∨ ⟨(j, k), hjk⟩ ∈ S)

/-- Shuffle sign `(-1)^{#{(p, q) in A x B : q <_{lex} p}}` on upper-triangular pair sets. -/
def pairShuffleSign {n : ℕ} (A B : Finset (PosPair n)) : ℤ :=
  (-1 : ℤ) ^ ((A ×ˢ B).filter fun pq =>
    Prod.Lex (· < ·) (· < ·) pq.2.1 pq.1.1).card

/-- Predicate identifying the arity-`2` block generator `b(c_0, c_1, c_2)`. -/
def IsBlockGen {n : ℕ} (g : GenIndex n) (c₀ c₁ c₂ : Fin (n + 1)) : Prop :=
  g.arity = 2 ∧ g.cut 0 = c₀ ∧
    (∀ h : 1 < g.arity + 1, g.cut ⟨1, h⟩ = c₁) ∧ g.cut (Fin.last g.arity) = c₂

/-- Predicate identifying `g'` as the value-reversed partner of `g` (same arity and cuts,
`g'.quot(i) = r - 1 - g.quot(i)`). -/
def IsRevPartner {n : ℕ} (g g' : GenIndex n) : Prop :=
  ∃ h : g.arity = g'.arity,
    (∀ i : Fin (g.arity + 1), g.cut i = g'.cut (i.cast (congrArg (· + 1) h))) ∧
    (∀ i : Fin g.arity, (g'.quot (i.cast h)).1 + (g.quot i).1 + 1 = g.arity)

/-- Defining relations `(R1)` (incompatible-pair monomial vanishing `X_{g_1} X_{g_2} = 0`). -/
def relR1 (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  let _ : DecidableEq (PosPair n) := inferInstanceAs (DecidableEq {p : Fin n × Fin n // p.1 < p.2})
  {x | ∃ g₁ g₂ : GenIndex n, (genLt g₁ g₂ ∨ (g₁ = g₂ ∧ Even (genDeg g₁))) ∧
    ¬ (Disjoint (genInvSet g₁) (genInvSet g₂) ∧ IsBiconvex (genInvSet g₁ ∪ genInvSet g₂)) ∧
    x = fgcGen K genDeg g₁ * fgcGen K genDeg g₂}

/-- Defining relations `(R2)` (signed `4`-cut quadratic block relations). -/
def relR2 (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (c₀ c₁ c₂ c₃ : Fin (n + 1)) (g₁₂ g₂₃ g₁₃ g₂₃' : GenIndex n),
    c₀ < c₁ ∧ c₁ < c₂ ∧ c₂ < c₃ ∧
    IsBlockGen g₁₂ c₀ c₁ c₂ ∧ IsBlockGen g₂₃ c₀ c₂ c₃ ∧
    IsBlockGen g₁₃ c₀ c₁ c₃ ∧ IsBlockGen g₂₃' c₁ c₂ c₃ ∧
    x = fgcGen K genDeg g₁₂ * fgcGen K genDeg g₂₃ -
        ((-1 : K) ^ ((c₁.1 - c₀.1).choose 2 * (c₂.1 - c₁.1) * (c₃.1 - c₂.1))) •
          (fgcGen K genDeg g₁₃ * fgcGen K genDeg g₂₃')}

/-- Defining relations `(R3)` (simple-permutation complementarity relations for arity `r >= 4`). -/
def relR3 (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  {x | ∃ (g g' : GenIndex n) (chain : Fin (g.arity - 1) → GenIndex n),
    4 ≤ g.arity ∧ IsRevPartner g g' ∧ genLt g g' ∧
    (∀ (t : Fin (g.arity - 1)) (h0 : t.1 < g.arity + 1) (h1 : t.1 + 1 < g.arity + 1),
      IsBlockGen (chain t) (g.cut ⟨t.1, h0⟩) (g.cut ⟨t.1 + 1, h1⟩) (g.cut (Fin.last g.arity))) ∧
    x = fgcGen K genDeg g * fgcGen K genDeg g' -
        (pairShuffleSign (genInvSet g) (genInvSet g') : K) •
          (List.ofFn (fun t => fgcGen K genDeg (chain t))).prod}

/-- Minimal defining relation set `DefiningRel K n = R1 u R2 u R3`. -/
def DefiningRel (K : Type u) [Field K] (n : ℕ) :
    Set (FreeGradedCommAlgebra K (GenIndex n) genDeg) :=
  relR1 K n ∪ relR2 K n ∪ relR3 K n

/-- Quotient algebra of a `K`-algebra by the two-sided ideal generated by a relation set `R`. -/
abbrev RelQuot (K : Type u) [Field K] {A : Type*} [Ring A] [Algebra K A] (R : Set A) : Type _ :=
  RingQuot (fun x y : A => x ∈ R ∧ y = 0)

/-- Two-sided ideal of `FreeGradedCommAlgebra K (GenIndex n) genDeg` generated by a set `R`. -/
def twoSidedIdeal (K : Type u) [Field K] {A : Type*} [Ring A] [Algebra K A] (R : Set A) :
    Submodule K A :=
  LinearMap.ker (RingQuot.mkAlgHom K (fun x y : A => x ∈ R ∧ y = 0)).toLinearMap

/-- Degree-`p` homogeneous subspace of the presented algebra
`FreeGradedCommAlgebra K (GenIndex n) genDeg / (DefiningRel K n)`. -/
def presentedDeg (K : Type u) [Field K] (n p : ℕ) :
    Submodule K (RelQuot K (DefiningRel K n)) :=
  Submodule.map (RingQuot.mkAlgHom K (fun x y => x ∈ DefiningRel K n ∧ y = 0)).toLinearMap
    (fgcDeg K (@genDeg n) p)

/-- A positively `N`-graded `K`-algebra `(A, Adeg)` is quadratic if it has a minimal positive-degree
graded-commutative presentation (generators linearly independent modulo `A_+^2`) whose defining
relations are purely quadratic (word-length `2`). -/
def IsQuadraticGradedComm (K : Type u) [Field K] {A : Type u} [Ring A] [Algebra K A]
    (Adeg : ℕ → Submodule K A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (deg : ι → ℕ) (R : Set (FreeGradedCommAlgebra K ι deg))
    (e : GradedAlgEquiv K
      (fun p => Submodule.map (RingQuot.mkAlgHom K (fun x y => x ∈ R ∧ y = 0)).toLinearMap
        (fgcDeg K deg p))
      Adeg),
    (∀ i, 1 ≤ deg i) ∧ R ⊆ (fgcWord K deg 2 : Set _) ∧
    let Aplus : Submodule K A := ⨆ p ∈ {q : ℕ | 1 ≤ q}, Adeg p
    let Asq : Submodule K A := Submodule.span K {z | ∃ x ∈ Aplus, ∃ y ∈ Aplus, z = x * y}
    LinearIndependent K (fun i : ι =>
      Asq.mkQ (e.toAlgEquiv (RingQuot.mkAlgHom K (fun x y => x ∈ R ∧ y = 0) (fgcGen K deg i))))

/-- Complete resolution of Dotsenko's cohomology-algebra presentation problem (MathOverflow 390465)
for the maximal nilpotent subalgebra `n_n(K)` of `sl_n(K)`: over every field `K` of characteristic
`0` and for every `n >= 2`, the Chevalley-Eilenberg cohomology cup-product algebra `H^*(n_n(K), K)`
is canonically isomorphic as an `N`-graded `K`-algebra to the graded-commutative algebra on
`GenIndex n` modulo the strictly minimal homogeneous relation set `DefiningRel K n = R1 u R2 u R3`,
and is quadratic if and only if `n <= 3`. -/
theorem main :
    ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
      (∃ (A : Type u) (_ : Ring A) (_ : Algebra K A) (Adeg : ℕ → Submodule K A),
        IsCohomologyAlgebra K (StrictUpperTriangular K n) Adeg) ∧
      (∃ R₀ : Finset (FreeGradedCommAlgebra K (GenIndex n) genDeg),
        (R₀ : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) = DefiningRel K n ∧
        ∀ R : Finset (FreeGradedCommAlgebra K (GenIndex n) genDeg),
          (R : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) ⊆
            twoSidedIdeal K (DefiningRel K n) →
          twoSidedIdeal K (R : Set (FreeGradedCommAlgebra K (GenIndex n) genDeg)) =
            twoSidedIdeal K (DefiningRel K n) →
            R₀.card ≤ R.card) ∧
      (∀ (A : Type u) [Ring A] [Algebra K A] (Adeg : ℕ → Submodule K A),
        IsCohomologyAlgebra K (StrictUpperTriangular K n) Adeg →
          Nonempty (GradedAlgEquiv K (presentedDeg K n) Adeg) ∧
          (IsQuadraticGradedComm K Adeg ↔ n ≤ 3)) := by
  sorry

end OMA.S_mo_390465
