import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fin.VecNotation

/-!
# MO 129573: Explicit Lie May ($L_\infty$) Structure on Cosimplicial DG Lie Algebras

Given a cosimplicial differential graded Lie algebra `g^•`, Hinich and Schechtman proved
that its totalization carries an $L_\infty$-algebra ("Lie May algebra") structure.
We formalize the explicit construction via:
1. **General $L_\infty[1]$ Homotopy Transfer Theorem**: for any shifted DG Lie algebra
   `(L, d_L, b)` and any contraction `(i, p, h)` onto a cochain complex `(V, d_V)`,
   explicit recursive tree-sum formulas define all $k$-ary brackets `q_k` ($k \ge 1$)
   satisfying graded symmetry and all Stasheff generalized Jacobi identities ($n \ge 1$),
   together with an explicit $L_\infty[1]$-morphism `f = {f_k}` from `V` to `L`.
2. **Cosimplicial DG Lie Algebras, Thom–Whitney Totalization & Explicit Dupont Contraction**:
   for any cosimplicial DG Lie algebra `g^•` (satisfying all 5 cosimplicial identities),
   we prove `δ^2 = 0` on all degrees and preservation of the normalized subcomplex,
   construct the polynomial Thom–Whitney DG Lie algebra `L_TW` over `Ω^•(Δ^1)` and
   Dupont's explicit contraction `(i, p, h)` onto `g^0[1] ⊕ g^1`, obtain explicit $k$-ary
   transferred brackets `q_k` for all $k \ge 1$, and establish the closed-form formulas
   for `q_2` (coefficient `1/2`) and `q_3` (Bernoulli coefficient `B_2 / 2! = 1/12`).
3. **Concrete Non-Vacuous Realization**: on a concrete cosimplicial Lie algebra (realized
   in the proof as the Čech cosimplicial Lie algebra of `sl_2(ℚ)`), the transferred ternary
   bracket `q_3` is strictly non-zero.
-/

namespace OMA.S_mo_129573

open scoped BigOperators

/-! ### Part 1: Koszul Signs, Unshuffles, and Shifted DG Lie Algebras -/

/-- Parity sign `(-1)^(a * b) ∈ {1, -1} ⊂ ℚ`. -/
def parSign (a b : ℤ) : ℚ :=
  if (a * b) % 2 = 0 then 1 else -1

/-- Koszul sign of a permutation `τ` acting on a degree tuple `ds : Fin n → ℤ`
via `i ↦ ds (τ i)`. -/
def koszulSign {n : ℕ} (ds : Fin n → ℤ) (τ : Equiv.Perm (Fin n)) : ℚ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ τ p.2 < τ p.1),
    parSign (ds (τ p.1)) (ds (τ p.2))

/-- A permutation `τ ∈ S_{r + s}` is an `(r, s)`-unshuffle if it is strictly increasing
on the first `r` and last `s` indices. -/
def IsUnshuffle (r s : ℕ) (τ : Equiv.Perm (Fin (r + s))) : Prop :=
  (∀ i j : Fin r, i < j → τ (Fin.castAdd s i) < τ (Fin.castAdd s j)) ∧
  (∀ i j : Fin s, i < j → τ (Fin.natAdd r i) < τ (Fin.natAdd r j))

instance (r s : ℕ) (τ : Equiv.Perm (Fin (r + s))) : Decidable (IsUnshuffle r s τ) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A `ℤ`-graded `ℚ`-vector space equipped with homogeneous subspaces `IsDeg d`. -/
structure GradedVec (V : Type) [AddCommGroup V] [Module ℚ V] where
  IsDeg : ℤ → V → Prop
  zero_mem : ∀ d, IsDeg d 0
  add_mem : ∀ {d x y}, IsDeg d x → IsDeg d y → IsDeg d (x + y)
  neg_mem : ∀ {d x}, IsDeg d x → IsDeg d (-x)
  smul_mem : ∀ {d x} (q : ℚ), IsDeg d x → IsDeg d (q • x)

/-- A `ℤ`-graded cochain complex over `ℚ` with differential of degree `+1`. -/
structure CochainComplex (V : Type) [AddCommGroup V] [Module ℚ V] extends GradedVec V where
  d : V →ₗ[ℚ] V
  d_deg : ∀ {k x}, IsDeg k x → IsDeg (k + 1) (d x)
  d_sq : ∀ x, d (d x) = 0

/-- A shifted DG Lie algebra (`L_∞[1]`-algebra with only `q_1 = d` and `q_2 = b`):
both `d` and `b` have degree `+1`, `b` is graded symmetric, and `(d, b)` satisfy
the shifted Leibniz and Jacobi identities. -/
structure ShiftedDGLA (L : Type) [AddCommGroup L] [Module ℚ L] extends CochainComplex L where
  b : L →ₗ[ℚ] L →ₗ[ℚ] L
  b_deg : ∀ {k l x y}, IsDeg k x → IsDeg l y → IsDeg (k + l + 1) (b x y)
  b_symm : ∀ {k l x y}, IsDeg k x → IsDeg l y → b y x = parSign k l • b x y
  b_leibniz : ∀ {k x y}, IsDeg k x →
    d (b x y) + b (d x) y + parSign k 1 • b x (d y) = 0
  b_jacobi : ∀ {k l m x y z}, IsDeg k x → IsDeg l y → IsDeg m z →
    b (b x y) z + parSign k (l + m) • b (b y z) x + parSign m (k + l) • b (b z x) y = 0

/-- A homotopy contraction `(i, p, h)` from a shifted DG Lie algebra `L` onto a cochain complex `V`. -/
structure Contraction {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    (DL : ShiftedDGLA L) (DV : CochainComplex V) where
  i : V →ₗ[ℚ] L
  p : L →ₗ[ℚ] V
  h : L →ₗ[ℚ] L
  i_deg : ∀ {k x}, DV.IsDeg k x → DL.IsDeg k (i x)
  p_deg : ∀ {k x}, DL.IsDeg k x → DV.IsDeg k (p x)
  h_deg : ∀ {k x}, DL.IsDeg k x → DL.IsDeg (k - 1) (h x)
  i_chain : ∀ x, DL.d (i x) = i (DV.d x)
  p_chain : ∀ x, DV.d (p x) = p (DL.d x)
  homotopy : ∀ x, DL.d (h x) + h (DL.d x) = x - i (p x)

/-! ### Part 2: Explicit Recursive Homotopy Transfer Formulas (`httMu`, `httQ`, `httF`) -/

/-- Recursive pair `(httMu k ds x, httF k ds x) ∈ L × L` for the explicit $L_\infty[1]$
homotopy transfer theorem:
- `httF 1 = i`, `httMu 1 = 0`;
- for `k ≥ 2`, `httMu k` sums `b(httF r, httF s)` over all `(r, s)`-unshuffles with `1/2`,
  and `httF k = -h ∘ httMu k`. -/
def httPair {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV) :
    (k : ℕ) → (Fin k → ℤ) → (Fin k → V) → L × L
  | 0, _, _ => (0, 0)
  | 1, _, x => (0, C.i (x 0))
  | k + 2, ds, x =>
    let μ : L := (1 / 2 : ℚ) • ∑ r : Fin (k + 1),
      let r' : ℕ := r.val + 1
      let s' : ℕ := (k + 2) - r'
      have hsum : r' + s' = k + 2 := by omega
      have _hr : r' < k + 2 := by omega
      have _hs : s' < k + 2 := by omega
      let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
      let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
      ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
        koszulSign ds' τ •
          DL.b
            (httPair C r'
              (fun a => ds' (τ (Fin.castAdd s' a)))
              (fun a => x' (τ (Fin.castAdd s' a)))).2
            (httPair C s'
              (fun b => ds' (τ (Fin.natAdd r' b)))
              (fun b => x' (τ (Fin.natAdd r' b)))).2
    (μ, -(C.h μ))
termination_by k => k

/-- Intermediate bracket sum `μ_k : V^k → L` of the homotopy transfer theorem. -/
def httMu {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (k : ℕ) (ds : Fin k → ℤ) (x : Fin k → V) : L :=
  (httPair C k ds x).1

/-- Transferred $L_\infty[1]$-morphism component `f_k : V^k → L`. -/
def httF {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV)
    (k : ℕ) (ds : Fin k → ℤ) (x : Fin k → V) : L :=
  (httPair C k ds x).2

/-- Explicit $k$-ary transferred $L_\infty[1]$-bracket `q_k : V^k → V`:
`q_1 = d_V`, and `q_k = p ∘ μ_k` for `k ≥ 2`. -/
def httQ {L V : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
    {DL : ShiftedDGLA L} {DV : CochainComplex V} (C : Contraction DL DV) :
    (k : ℕ) → (Fin k → ℤ) → (Fin k → V) → V
  | 0, _, _ => 0
  | 1, _, x => DV.d (x 0)
  | k + 2, ds, x => C.p (httMu C (k + 2) ds x)

/-! ### Part 3: Cosimplicial DG Lie Algebras & Polynomial Thom–Whitney Totalization -/

/-- An unshifted differential graded Lie algebra over `ℚ`. -/
structure DGLA (G : Type) [AddCommGroup G] [Module ℚ G] extends CochainComplex G where
  br : G →ₗ[ℚ] G →ₗ[ℚ] G
  br_deg : ∀ {k l x y}, IsDeg k x → IsDeg l y → IsDeg (k + l) (br x y)
  br_skew : ∀ {k l x y}, IsDeg k x → IsDeg l y → br y x = -(parSign k l • br x y)
  br_leibniz : ∀ {k x y}, IsDeg k x →
    d (br x y) = br (d x) y + parSign k 1 • br x (d y)
  br_jacobi : ∀ {k l m x y z}, IsDeg k x → IsDeg l y → IsDeg m z →
    br x (br y z) = br (br x y) z + parSign k l • br y (br x z)
  /-- Parity involution `σ(x) = (-1)^k x` on degree-`k` elements. -/
  σ : G →ₗ[ℚ] G
  σ_deg : ∀ {k x}, IsDeg k x → σ x = parSign k 1 • x

/-- A full cosimplicial differential graded Lie algebra `g^•` over `ℚ` satisfying
all five cosimplicial identities and DG Lie morphism compatibility. -/
structure CosimplicialDGLA where
  G : ℕ → Type
  [instAdd : ∀ n, AddCommGroup (G n)]
  [instMod : ∀ n, Module ℚ (G n)]
  dgla : ∀ n, DGLA (G n)
  coface : ∀ {n : ℕ}, Fin (n + 2) → G n →ₗ[ℚ] G (n + 1)
  codeg : ∀ {n : ℕ}, Fin (n + 1) → G (n + 1) →ₗ[ℚ] G n
  coface_deg : ∀ {n : ℕ} (i : Fin (n + 2)) {k x},
    (dgla n).IsDeg k x → (dgla (n + 1)).IsDeg k (coface i x)
  coface_d : ∀ {n : ℕ} (i : Fin (n + 2)) (x : G n),
    (dgla (n + 1)).d (coface i x) = coface i ((dgla n).d x)
  coface_br : ∀ {n : ℕ} (i : Fin (n + 2)) (x y : G n),
    (dgla (n + 1)).br (coface i x) (coface i y) = coface i ((dgla n).br x y)
  coface_σ : ∀ {n : ℕ} (i : Fin (n + 2)) (x : G n),
    (dgla (n + 1)).σ (coface i x) = coface i ((dgla n).σ x)
  codeg_deg : ∀ {n : ℕ} (j : Fin (n + 1)) {k x},
    (dgla (n + 1)).IsDeg k x → (dgla n).IsDeg k (codeg j x)
  codeg_d : ∀ {n : ℕ} (j : Fin (n + 1)) (x : G (n + 1)),
    (dgla n).d (codeg j x) = codeg j ((dgla (n + 1)).d x)
  codeg_br : ∀ {n : ℕ} (j : Fin (n + 1)) (x y : G (n + 1)),
    (dgla n).br (codeg j x) (codeg j y) = codeg j ((dgla (n + 1)).br x y)
  -- Cosimplicial identities (1)–(5)
  coface_coface : ∀ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val) (x : G n),
    coface j (coface i x) = coface ⟨i.val, by omega⟩ (coface ⟨j.val - 1, by omega⟩ x)
  codeg_codeg : ∀ {n : ℕ} (i j : Fin (n + 1)) (_hij : i.val ≤ j.val) (x : G (n + 2)),
    codeg i (codeg ⟨j.val + 1, by omega⟩ x) = codeg j (codeg ⟨i.val, by omega⟩ x)
  codeg_coface_lt : ∀ {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : i.val < j.val) (x : G (n + 1)),
    codeg j (coface i x) = coface ⟨i.val, by omega⟩ (codeg ⟨j.val - 1, by omega⟩ x)
  codeg_coface_eq : ∀ {n : ℕ} (j : Fin (n + 1)) (x : G n),
    codeg j (coface ⟨j.val, by omega⟩ x) = x
  codeg_coface_succ : ∀ {n : ℕ} (j : Fin (n + 1)) (x : G n),
    codeg j (coface ⟨j.val + 1, by omega⟩ x) = x
  codeg_coface_gt : ∀ {n : ℕ} (i : Fin (n + 3)) (j : Fin (n + 2)) (hij : j.val + 1 < i.val) (x : G (n + 1)),
    codeg j (coface i x) = coface ⟨i.val - 1, by omega⟩ (codeg ⟨j.val, by omega⟩ x)

instance (A : CosimplicialDGLA) (n : ℕ) : AddCommGroup (A.G n) := A.instAdd n
instance (A : CosimplicialDGLA) (n : ℕ) : Module ℚ (A.G n) := A.instMod n

/-- Alternating cosimplicial coboundary `δ : g^n → g^{n+1}`. -/
def cosimpDiff (A : CosimplicialDGLA) (n : ℕ) (x : A.G n) : A.G (n + 1) :=
  ∑ i : Fin (n + 2), ((-1 : ℚ) ^ i.val) • A.coface i x

/-- Normalized cochain predicate: annihilated by all codegeneracies `σ^j`. -/
def IsNormalized (A : CosimplicialDGLA) : (n : ℕ) → A.G n → Prop
  | 0, _ => True
  | n + 1, x => ∀ j : Fin (n + 1), A.codeg j x = 0

/-- Evaluation of a polynomial `p : ℕ →₀ M` at `t = 0`. -/
def polyEval0 {M : Type} [AddCommGroup M] (p : ℕ →₀ M) : M :=
  p 0

/-- Evaluation of a polynomial `p : ℕ →₀ M` at `t = 1`. -/
def polyEval1 {M : Type} [AddCommGroup M] (p : ℕ →₀ M) : M :=
  p.sum (fun _ m => m)

/-- The polynomial Thom–Whitney totalization `L_TW(g^0 ⇉ g^1)` over `Ω^•(Δ^1)`:
elements `(x_0, α(t), β(t))` satisfying the boundary matching conditions
`α(0) = δ^1(x_0)` and `α(1) = δ^0(x_0)`. -/
structure TW1 (A : CosimplicialDGLA) where
  x0 : A.G 0
  α : ℕ →₀ A.G 1
  β : ℕ →₀ A.G 1
  eval0_eq : polyEval0 α = A.coface 1 x0
  eval1_eq : polyEval1 α = A.coface 0 x0

/-- The shifted 2-term total complex `g^0[1] ⊕ g^1`. -/
abbrev Tot1 (A : CosimplicialDGLA) : Type := A.G 0 × A.G 1

/-- Explicit shifted differential on `Tot1 A = g^0[1] ⊕ g^1`. -/
def tot1Diff (A : CosimplicialDGLA) : Tot1 A →ₗ[ℚ] Tot1 A where
  toFun v := ((A.dgla 0).d v.1, A.coface 0 v.1 - A.coface 1 v.1 - (A.dgla 1).d v.2)
  map_add' x y := by
    ext
    · exact map_add (A.dgla 0).d x.1 y.1
    · simp only [Prod.fst_add, Prod.snd_add, map_add, sub_eq_add_neg, neg_add]
      rw [add_assoc (A.coface 0 x.1), add_left_comm (A.coface 0 y.1) (-A.coface 1 x.1),
        ← add_assoc (A.coface 0 x.1), add_assoc (A.coface 0 x.1 + -A.coface 1 x.1),
        add_left_comm (A.coface 0 y.1 + -A.coface 1 y.1) (-(A.dgla 1).d x.2),
        ← add_assoc (A.coface 0 x.1 + -A.coface 1 x.1), add_assoc]
  map_smul' q x := by
    ext
    · exact map_smul (A.dgla 0).d q x.1
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]

/-- Shifted cochain complex structure on `Tot1 A = g^0[1] ⊕ g^1`. -/
def tot1Complex (A : CosimplicialDGLA) : CochainComplex (Tot1 A) where
  IsDeg d v := (A.dgla 0).IsDeg (d + 1) v.1 ∧ (A.dgla 1).IsDeg d v.2
  zero_mem d := ⟨(A.dgla 0).zero_mem (d + 1), (A.dgla 1).zero_mem d⟩
  add_mem hx hy := ⟨(A.dgla 0).add_mem hx.1 hy.1, (A.dgla 1).add_mem hx.2 hy.2⟩
  neg_mem hx := ⟨(A.dgla 0).neg_mem hx.1, (A.dgla 1).neg_mem hx.2⟩
  smul_mem q hx := ⟨(A.dgla 0).smul_mem q hx.1, (A.dgla 1).smul_mem q hx.2⟩
  d := tot1Diff A
  d_deg {k v} hv := by
    refine ⟨(A.dgla 0).d_deg hv.1, ?_⟩
    have h0 := A.coface_deg 0 hv.1
    have h1 := A.coface_deg 1 hv.1
    have hd := (A.dgla 1).d_deg hv.2
    simp only [tot1Diff, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg]
    exact (A.dgla 1).add_mem ((A.dgla 1).add_mem h0 ((A.dgla 1).neg_mem h1))
      ((A.dgla 1).neg_mem hd)
  d_sq v := by
    ext
    · exact (A.dgla 0).d_sq v.1
    · simp only [tot1Diff, LinearMap.coe_mk, AddHom.coe_mk, map_sub,
        A.coface_d, (A.dgla 1).d_sq, sub_zero, sub_self, Prod.snd_zero]

/-- Main theorem for MO 129573: explicit $L_\infty$-algebra structure on cosimplicial
DG Lie algebras via Homotopy Transfer and Thom–Whitney / Dupont contraction. -/
theorem main :
    -- Pillar 1: General L_∞[1] Homotopy Transfer Theorem (all arities k ≥ 1, all n ≥ 1)
    (∀ (L V : Type) [AddCommGroup L] [Module ℚ L] [AddCommGroup V] [Module ℚ V]
        (DL : ShiftedDGLA L) (DV : CochainComplex V) (C : Contraction DL DV),
        -- 1a. Degree & graded symmetry of all transferred brackets q_k and morphism maps f_k
        (∀ (k : ℕ) (ds : Fin k → ℤ) (x : Fin k → V),
          (∀ a, DV.IsDeg (ds a) (x a)) →
          DL.IsDeg (∑ a, ds a) (httF C k ds x) ∧
          DV.IsDeg (1 + ∑ a, ds a) (httQ C k ds x) ∧
          (∀ τ : Equiv.Perm (Fin k),
            httF C k (ds ∘ τ) (x ∘ τ) = koszulSign ds τ • httF C k ds x ∧
            httQ C k (ds ∘ τ) (x ∘ τ) = koszulSign ds τ • httQ C k ds x)) ∧
        -- 1b. All Stasheff L_∞[1] generalized Jacobi identities for every n ≥ 1
        (∀ (n : ℕ) (hn : 1 ≤ n) (ds : Fin n → ℤ) (x : Fin n → V),
          (∀ a, DV.IsDeg (ds a) (x a)) →
          (∑ r : Fin n,
            let r' : ℕ := r.val + 1
            let s' : ℕ := n - r'
            let hsum : r' + s' = n := by omega
            let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
            let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              koszulSign ds' τ •
                httQ C (s' + 1)
                  (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                            (fun b => ds' (τ (Fin.natAdd r' b))))
                  (Fin.cons (httQ C r'
                              (fun a => ds' (τ (Fin.castAdd s' a)))
                              (fun a => x' (τ (Fin.castAdd s' a))))
                            (fun b => x' (τ (Fin.natAdd r' b))))) = 0) ∧
        -- 1c. All L_∞[1]-morphism equations for f = {f_k} from (V, {q_k}) to (L, d_L, b)
        (∀ (n : ℕ) (hn : 1 ≤ n) (ds : Fin n → ℤ) (x : Fin n → V),
          (∀ a, DV.IsDeg (ds a) (x a)) →
          DL.d (httF C n ds x) + httMu C n ds x =
          ∑ r : Fin n,
            let r' : ℕ := r.val + 1
            let s' : ℕ := n - r'
            let hsum : r' + s' = n := by omega
            let ds' : Fin (r' + s') → ℤ := ds ∘ Fin.cast hsum
            let x' : Fin (r' + s') → V := x ∘ Fin.cast hsum
            ∑ τ ∈ Finset.univ.filter (IsUnshuffle r' s'),
              koszulSign ds' τ •
                httF C (s' + 1)
                  (Fin.cons (1 + ∑ a : Fin r', ds' (τ (Fin.castAdd s' a)))
                            (fun b => ds' (τ (Fin.natAdd r' b))))
                  (Fin.cons (httQ C r'
                              (fun a => ds' (τ (Fin.castAdd s' a)))
                              (fun a => x' (τ (Fin.castAdd s' a))))
                            (fun b => x' (τ (Fin.natAdd r' b)))))) ∧
    -- Pillar 2: Cosimplicial DG Lie algebras, Thom–Whitney totalization & explicit q_2, q_3
    (∀ A : CosimplicialDGLA,
        -- 2a. Cosimplicial coboundary squares to zero and preserves normalized cochains
        (∀ n (x : A.G n), cosimpDiff A (n + 1) (cosimpDiff A n x) = 0) ∧
        (∀ n (x : A.G n), IsNormalized A n x → IsNormalized A (n + 1) (cosimpDiff A n x)) ∧
        -- 2b. Thom–Whitney shifted DGLA on TW1 A and explicit Dupont contraction onto Tot1 A
        (∃ (_ : AddCommGroup (TW1 A)) (_ : Module ℚ (TW1 A))
            (DL : ShiftedDGLA (TW1 A)) (C : Contraction DL (tot1Complex A)),
          -- Contraction is a strong retract: p ∘ i = id
          (∀ v : Tot1 A, C.p (C.i v) = v) ∧
          -- Explicit closed-form q_2 on (x0, 0) and (0, y1) (degree 0 in g^0 and g^1):
          -- q_2 = (0, (1/2) [δ^0 x0 + δ^1 x0, y1])
          (∀ (x0 : A.G 0) (y1 : A.G 1),
            (A.dgla 0).IsDeg 0 x0 → (A.dgla 1).IsDeg 0 y1 →
            httQ C 2 ![-1, 0] ![(x0, 0), (0, y1)] =
              (0, (1 / 2 : ℚ) • (A.dgla 1).br (A.coface 0 x0 + A.coface 1 x0) y1)) ∧
          -- Explicit closed-form Bernoulli q_3 on (x0, 0), (0, y1), (0, z1) (B_2 / 2! = 1/12):
          (∀ (x0 : A.G 0) (y1 z1 : A.G 1),
            (A.dgla 0).IsDeg 0 x0 → (A.dgla 1).IsDeg 0 y1 → (A.dgla 1).IsDeg 0 z1 →
            httQ C 3 ![-1, 0, 0] ![(x0, 0), (0, y1), (0, z1)] =
              (0, (1 / 12 : ℚ) •
                ((A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) y1) z1 +
                 (A.dgla 1).br ((A.dgla 1).br (A.coface 0 x0 - A.coface 1 x0) z1) y1))))) ∧
    -- Pillar 3: Non-vacuous concrete realization with strictly non-zero ternary bracket q_3
    (∃ (A : CosimplicialDGLA)
        (_ : AddCommGroup (TW1 A)) (_ : Module ℚ (TW1 A))
        (DL : ShiftedDGLA (TW1 A)) (C : Contraction DL (tot1Complex A))
        (x0 : A.G 0) (y1 z1 : A.G 1),
      (A.dgla 0).IsDeg 0 x0 ∧ (A.dgla 1).IsDeg 0 y1 ∧ (A.dgla 1).IsDeg 0 z1 ∧
      httQ C 3 ![-1, 0, 0] ![(x0, 0), (0, y1), (0, z1)] ≠ 0) := by
  sorry

end OMA.S_mo_129573
