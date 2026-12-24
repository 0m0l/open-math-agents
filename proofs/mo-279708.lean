import OMAStatements.S_mo_279708
import Mathlib.Analysis.Convex.Extreme
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orlicz Renormings and Polytope Complexity of Gowers ST-Spaces

We resolve the open problem posed by Yemon Choi en a marre on MathOverflow (Question 279708,
August 27, 2017) asking about the questions of W. Timothy Gowers, *Polytope Approximations of the
Unit Ball of $\ell_p^n$*, in *Convex Geometric Analysis (Berkeley, CA, 1996)*, Math. Sci. Res.
Inst. Publ., vol. 34, Cambridge Univ. Press, Cambridge, 1999, pp. 89--109 (Section 7(A) and
Section 7(C), p. 107):

1. **Discrete and sequence ST-spaces (sharp constant `2`)**: Every discrete Gowers ST-space
   `(ℝ^n, ν)` admits an explicit nondegenerate piecewise-linear convex Orlicz function `F`
   (determined solely by its fundamental function) satisfying the simultaneous
   Luxemburg--Gowers--Amemiya sandwich `‖x‖_F^{Lux} ≤ ν(x) ≤ ‖x‖_F^{Orl} ≤ 2 ‖x‖_F^{Lux}` for all
   `x ∈ ℝ^n`, and the same
   sandwich extends to every infinite-dimensional Gowers sequence space `ℓ_U`. Conversely, on the
   single interleaved three-block family `Y_m = S^{m^3 - m^2} T^{m^2 - m} S^{m - 1}(ℝ)` (`m ≥ 2`),
   every (even degenerate) convex Orlicz function incurs identity distortion at least
   `2 - 2/m + 1/m^2` for both the Luxemburg and the Amemiya--Orlicz norms simultaneously, so the
   exact universal minimax Orlicz renorming constant is `2`.
2. **Function ST-spaces, Gowers limit spaces, and bijective converse**: Every continuous function
   ST-space on `[0, t]` and every Gowers limit space `L_λ^t` or `L_λ(0, ∞)` associated with an
   arbitrary (not necessarily concave) growth function `λ` obeys the same sharp factor-`2`
   Luxemburg--Gowers--Amemiya sandwich, with exact isometric duality `λ(s) ↦ s / λ(s)` intertwined
   with exact Legendre--Fenchel conjugation `F_λ^* = F_{s / λ(s)}`. Inverting `u Φ'(u) = s^{-1}`
   gives an exact canonical self-dual factor-`2` Gowers renorming of every smooth Young N-function
   space, alongside an explicit greedy discrete ST-space renorming of every finite-dimensional
   normalized Orlicz space.
3. **Polytope complexity dichotomy (Section 7(C))**: Every `α`-geometric block ST-space (`α > 1`,
   `O(log n)` alternations) has unit ball with at most `exp((3 + 4 / (√α - 1)) n)` vertices and
   facets simultaneously, confirming Gowers's Section 7(C) conjecture for his dyadic `ℓ_2^{4^L}`
   spaces as well as for uniform all-`p`, all-`n` `ℓ_p^n` and normalized Orlicz approximations;
   whereas the unit-step alternating `ℓ_2`-approximating spaces `(ST)^m(ℝ)` and `(TS)^m(ℝ)` have
   both vertex and facet counts at least `(2/3) 2^m (2m + 1)! > (2m + 1)!` for all `m ≥ 1`.
-/

namespace Mathoverflow279708

/-! ### Section 1: Public Definitions — Discrete, Sequence, Continuous, and Polytopal ST-Spaces -/

/-- A normalized `1`-symmetric norm on `ℝ^n` (Gowers's class `F_n`, Section 2, p. 90). -/
def IsOneSymmetricNorm (n : ℕ) (ν : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ x : Fin n → ℝ, 0 ≤ ν x) ∧
  (∀ x : Fin n → ℝ, ν x = 0 ↔ x = 0) ∧
  (∀ (c : ℝ) (x : Fin n → ℝ), ν (c • x) = |c| * ν x) ∧
  (∀ x y : Fin n → ℝ, ν (x + y) ≤ ν x + ν y) ∧
  (∀ i : Fin n, ν (Pi.single i 1) = 1) ∧
  (∀ (x ε : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
    (∀ i : Fin n, |ε i| = 1) → ν (fun i => ε i * x (σ i)) = ν x)

/-- The dual norm on `ℝ^n` with respect to the standard coordinate pairing. -/
noncomputable def dualNorm {n : ℕ} (ν : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin n → ℝ, ν x ≤ 1 ∧ r = ∑ i : Fin n, x i * y i}

/-- Gowers's operation `T : F_n → F_{n+1}`, assigning to `ν` the smallest `1`-symmetric norm on
`ℝ^{n+1}` whose restriction to every `n` coordinates equals `ν`. -/
noncomputable def opT {n : ℕ} (ν : (Fin n → ℝ) → ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ j : Fin (n + 1), r = ν (fun i : Fin n => x (j.succAbove i))}

/-- Gowers's dual operation `S : F_n → F_{n+1}`, defined by `S(X) = (T(X^*))^*`. -/
noncomputable def opS {n : ℕ} (ν : (Fin n → ℝ) → ℝ) : (Fin (n + 1) → ℝ) → ℝ :=
  dualNorm (opT (dualNorm ν))

/-- Discrete ST-spaces `(ℝ^n, ν)` in the sense of Gowers (1999, Section 2), obtained from
`(ℝ, |·|)` by iterating the operations `T` and `S`. -/
inductive IsSTSpace : (n : ℕ) → ((Fin n → ℝ) → ℝ) → Prop
  | base : IsSTSpace 1 (fun x => |x 0|)
  | stepT {n : ℕ} {ν : (Fin n → ℝ) → ℝ} : IsSTSpace n ν → IsSTSpace (n + 1) (opT ν)
  | stepS {n : ℕ} {ν : (Fin n → ℝ) → ℝ} : IsSTSpace n ν → IsSTSpace (n + 1) (opS ν)

/-- Dimension-indexed syntactic ST-words recording the construction of an `n`-dimensional
ST-space from `(ℝ, |·|)`. -/
inductive STWord : ℕ → Type
  | base : STWord 1
  | stepT {n : ℕ} : STWord n → STWord (n + 1)
  | stepS {n : ℕ} : STWord n → STWord (n + 1)

/-- The formal dual of an ST-word, interchanging `T` and `S` at every step. -/
def STWord.dual : {n : ℕ} → STWord n → STWord n
  | _, .base => .base
  | _, .stepT w => .stepS w.dual
  | _, .stepS w => .stepT w.dual

/-- The ST-space norm on `ℝ^n` generated by an ST-word `w : STWord n`. -/
noncomputable def stNorm : {n : ℕ} → STWord n → (Fin n → ℝ) → ℝ
  | _, .base => fun x => |x 0|
  | _, .stepT w => opT (stNorm w)
  | _, .stepS w => opS (stNorm w)

/-- The fundamental function `λ_w(m) = ‖∑_{i < m} e_i‖_w` (`1 ≤ m ≤ n`) of an ST-word `w`. -/
noncomputable def stFund : {n : ℕ} → STWord n → ℕ → ℝ
  | _, .base, _ => 1
  | n + 1, .stepT w, m => stFund w (min m n)
  | n + 1, .stepS w, m =>
      if m ≤ n then stFund w m else (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * stFund w n

/-- The nonincreasing rearrangement `(x_1^*, ..., x_n^*)` of `(|x_1|, ..., |x_n|)`. -/
noncomputable def descRearr {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ((List.ofFn (fun j : Fin n => |x j|)).mergeSort (· ≥ ·)).getD i.1 0

/-- The unique water-filling threshold `γ ≥ 0` from Gowers's Lemma 5 (Section 3, p. 93). -/
noncomputable def waterFillLevel {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  sInf {γ : ℝ | 0 ≤ γ ∧
    ∑ j : Fin (n + 1), |x j| ≤ ∑ i : Fin n, max (descRearr x i.castSucc) γ}

/-- The water-filling compression `R^{n+1} → R^n` computing `opS ν x = ν (waterFill x)`. -/
noncomputable def waterFill {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  max (descRearr x i.castSucc) (waterFillLevel x)

/-- Iterated application of `T` (`b` times). -/
def iterT : (b : ℕ) → {n : ℕ} → STWord n → STWord (n + b)
  | 0, _, w => w
  | b + 1, _, w => .stepT (iterT b w)

/-- Iterated application of `S` (`a` times). -/
def iterS : (a : ℕ) → {n : ℕ} → STWord n → STWord (n + a)
  | 0, _, w => w
  | a + 1, _, w => .stepS (iterS a w)

/-- The interleaved three-block ST-word `S^{m^3 - m^2} T^{m^2 - m} S^{m - 1}(ℝ)`, simultaneously
witnessing asymptotic factor-`2` optimality for both Luxemburg and Amemiya--Orlicz norms. -/
def interleavedWord (m : ℕ) :
    STWord (1 + (m - 1) + (m ^ 2 - m) + (m ^ 3 - m ^ 2)) :=
  iterS (m ^ 3 - m ^ 2) (iterT (m ^ 2 - m) (iterS (m - 1) .base))

/-- A nondegenerate convex Orlicz function `Φ : [0, ∞) → [0, ∞)` (represented as a total function
`ℝ → ℝ` on `Set.Ici 0`): continuous and convex on `[0, ∞)` with `Φ(0) = 0` and `Φ(u) > 0` for all
`u > 0`. -/
def IsOrliczFunction (Φ : ℝ → ℝ) : Prop :=
  Φ 0 = 0 ∧ ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧
    ∀ u : ℝ, 0 < u → 0 < Φ u

/-- A general (possibly degenerate) convex Orlicz function on `[0, ∞)`, allowed to vanish on a
nontrivial initial interval `[0, u_0]`. -/
def IsGenOrliczFunction (Φ : ℝ → ℝ) : Prop :=
  Φ 0 = 0 ∧ ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧
    (∀ u : ℝ, 0 ≤ u → 0 ≤ Φ u) ∧ ∃ u : ℝ, 0 < u ∧ 0 < Φ u

/-- The Luxemburg norm on `ℝ^n` associated with an Orlicz function `Φ`. -/
noncomputable def orliczNorm {n : ℕ} (Φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∑ i : Fin n, Φ (|x i| / r) ≤ 1}

/-- The Amemiya--Orlicz norm `inf_{k > 0} (1 + ∑_i Φ(k |x_i|)) / k` on `ℝ^n`. -/
noncomputable def amemiyaNorm {n : ℕ} (Φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧ r = (1 + ∑ i : Fin n, Φ (k * |x i|)) / k}

/-- The piecewise-linear convex `T`-step operator `g_k(s) = max((k/(k+1)) s, s - 1/(k(k+1)))`. -/
noncomputable def gowersStep (k : ℕ) (s : ℝ) : ℝ :=
  max (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s) (s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))

/-- The canonical nondegenerate piecewise-linear convex Gowers--Orlicz function `F_w : ℝ → ℝ`
associated with an ST-word `w : STWord n`. -/
noncomputable def gowersOrlicz : {n : ℕ} → STWord n → ℝ → ℝ
  | _, .base, u => |u|
  | _, .stepS w, u => gowersOrlicz w u
  | n + 1, .stepT w, u => gowersStep n (gowersOrlicz w u)

/-- The explicit piecewise-constant right derivative of `gowersOrlicz w` on `[0, ∞)`, expressed
purely in terms of the ambient dimension `n` and fundamental function `stFund w`. -/
noncomputable def gowersOrliczDeriv {n : ℕ} (w : STWord n) (ξ : ℝ) : ℝ :=
  if ξ < 1 / stFund w n then stFund w n / (n : ℝ)
  else if 1 ≤ ξ then 1
  else sSup {r : ℝ | ∃ m ∈ Finset.Icc 1 (n - 1),
    1 / stFund w (m + 1) ≤ ξ ∧ r = stFund w m / (m : ℝ)}

/-- The closed-form Fenchel minorant
`Φ_w(u) = max((λ(n)/n)|u|, max_{1 ≤ m ≤ n} (λ(m)|u| - 1)/m)`. -/
noncomputable def fenchelMinorant {n : ℕ} (w : STWord n) (u : ℝ) : ℝ :=
  sSup (insert ((stFund w n / (n : ℝ)) * |u|)
    {r : ℝ | ∃ m ∈ Finset.Icc 1 n, r = (stFund w m * |u| - 1) / (m : ℝ)})

/-- Two-symbol alphabet `{S, T}` for infinite ST-sequences. -/
inductive STOp : Type
  | S : STOp
  | T : STOp

/-- The `(k + 1)`-dimensional prefix ST-word generated by an infinite operation sequence `U`. -/
def prefixSTWord (U : ℕ → STOp) : (k : ℕ) → STWord (k + 1)
  | 0 => .base
  | k + 1 =>
      match U k with
      | .S => .stepS (prefixSTWord U k)
      | .T => .stepT (prefixSTWord U k)

/-- The canonical limit Gowers--Orlicz function `F_U(u) = lim_{k → ∞} F_{U_{< k}}(u)`. -/
noncomputable def seqGowersOrlicz (U : ℕ → STOp) (u : ℝ) : ℝ :=
  sInf (Set.range fun k : ℕ => gowersOrlicz (prefixSTWord U k) u)

/-- Membership in the infinite-dimensional Gowers ST sequence space `ℓ_U`. -/
def MemSTSeqSpace (U : ℕ → STOp) (x : ℕ → ℝ) : Prop :=
  BddAbove (Set.range fun k : ℕ => stNorm (prefixSTWord U k) (fun i : Fin (k + 1) => x i.1))

/-- The norm `sup_k ‖(x_0, ..., x_k)‖_{U_{< k}}` on the Gowers sequence space `ℓ_U`. -/
noncomputable def stSeqNorm (U : ℕ → STOp) (x : ℕ → ℝ) : ℝ :=
  sSup (Set.range fun k : ℕ => stNorm (prefixSTWord U k) (fun i : Fin (k + 1) => x i.1))

/-- Membership in the Orlicz sequence space `ℓ_Φ` of a (possibly degenerate) Orlicz function `Φ`. -/
def MemOrliczSeqSpace (Φ : ℝ → ℝ) (x : ℕ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, ∑ i ∈ Finset.range N, Φ (|x i| / r) ≤ 1

/-- The Luxemburg sequence norm on `ℓ_Φ`. -/
noncomputable def seqOrliczNorm (Φ : ℝ → ℝ) (x : ℕ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ N : ℕ, ∑ i ∈ Finset.range N, Φ (|x i| / r) ≤ 1}

/-- The Amemiya--Orlicz sequence norm `inf_{k > 0} (1 + ∑_i Φ(k |x_i|)) / k` on `ℓ_Φ`. -/
noncomputable def seqAmemiyaNorm (Φ : ℝ → ℝ) (x : ℕ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧
    0 ≤ k * r - 1 ∧ ∀ N : ℕ, ∑ i ∈ Finset.range N, Φ (k * |x i|) ≤ k * r - 1}

/-- Right-continuous finite step functions supported on `[0, t)` (Gowers's `F[0, t]`, p. 94). -/
def IsStepFuncOn (t : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < t ∧ (∀ s : ℝ, s < 0 ∨ t ≤ s → f s = 0) ∧
  ∃ (m : ℕ) (pts : Fin (m + 1) → ℝ) (vals : Fin m → ℝ),
    pts 0 = 0 ∧ pts (Fin.last m) = t ∧ StrictMono pts ∧
    ∀ (j : Fin m) (s : ℝ), pts j.castSucc ≤ s → s < pts j.succ → f s = vals j

/-- Compactly supported right-continuous step functions on `[0, ∞)`. -/
def IsCompactStepFunc (f : ℝ → ℝ) : Prop :=
  ∃ t : ℝ, IsStepFuncOn t f

/-- The decreasing rearrangement `f^* : ℝ → ℝ` (supported on `[0, ∞)`) of `f : ℝ → ℝ`. -/
noncomputable def funcRearr (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < 0 then 0
  else sInf {y : ℝ | 0 ≤ y ∧ (MeasureTheory.volume {x : ℝ | y < |f x|}).toReal ≤ s}

/-- Gowers's canonical step-function embedding `I_n : ℝ^n → F[0, n)` (Section 4, p. 94). -/
noncomputable def embedStepVec {n : ℕ} (x : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin n, if (i.1 : ℝ) ≤ s ∧ s < ((i.1 + 1 : ℕ) : ℝ) then x i else 0

/-- Dual norm on step functions `F[0, t)` under the `L^2[0, t]` pairing. -/
noncomputable def funcDualNorm (t : ℝ) (ν : (ℝ → ℝ) → ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : ℝ → ℝ, IsStepFuncOn t f ∧ ν f ≤ 1 ∧ r = ∫ s in (0 : ℝ)..t, f s * g s}

/-- Gowers's continuous operation `T_β : G_t → G_{β t}` (`β > 1`, Section 4, p. 94). -/
noncomputable def funcOpT (t : ℝ) (ν : (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ν (fun s => if 0 ≤ s ∧ s < t then funcRearr f s else 0)

/-- Gowers's continuous operation `S_α : G_t → G_{α t}` (`α > 1`, Section 4, p. 94), defined via
the continuous water-filling threshold of Lemma 6. -/
noncomputable def funcWaterFillLevel (t α : ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {γ : ℝ | 0 ≤ γ ∧
    ∫ s in (0 : ℝ)..(α * t), |f s| ≤ ∫ s in (0 : ℝ)..t, max (funcRearr f s) γ}

/-- Continuous operation `S_α(X)` mapping a rearrangement-invariant norm on `F[0, t)` to
`F[0, α t)`. -/
noncomputable def funcOpS (t α : ℝ) (ν : (ℝ → ℝ) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ν (fun s => if 0 ≤ s ∧ s < t then max (funcRearr f s) (funcWaterFillLevel t α f) else 0)

/-- Continuous ST-operations `S_α` and `T_β` with dilation parameter exceeding `1`. -/
inductive FuncSTOp : Type
  | S : ℝ → FuncSTOp
  | T : ℝ → FuncSTOp

/-- Validity predicate (`α > 1` or `β > 1`) on a continuous ST-operation. -/
def FuncSTOp.Valid : FuncSTOp → Prop
  | .S α => 1 < α
  | .T β => 1 < β

/-- Dilation factor of a continuous ST-operation. -/
def FuncSTOp.factor : FuncSTOp → ℝ
  | .S α => α
  | .T β => β

/-- Formal dual of a continuous ST-operation, swapping `S_α` and `T_α`. -/
def FuncSTOp.dual : FuncSTOp → FuncSTOp
  | .S α => .T α
  | .T β => .S β

/-- Specification of a continuous function ST-space obtained from `c L_1^u` by applying a finite
list of operations `S_α, T_β` (head = outermost operation). -/
structure FuncSTSpec where
  /-- Base interval length `u > 0`. -/
  u : ℝ
  /-- Base `L_1^u` scale factor `c > 0`. -/
  c : ℝ
  /-- Outermost-first list of continuous `S_α` and `T_β` operations. -/
  ops : List FuncSTOp

/-- Validity of a `FuncSTSpec`: positive `u, c` and all dilation factors strictly above `1`. -/
def FuncSTSpec.Valid (sp : FuncSTSpec) : Prop :=
  0 < sp.u ∧ 0 < sp.c ∧ ∀ op ∈ sp.ops, op.Valid

/-- Horizon `t = u · ∏ op.factor` of a list of continuous ST-operations over base length `u`. -/
def funcHorizon (u : ℝ) : List FuncSTOp → ℝ
  | [] => u
  | op :: ops => op.factor * funcHorizon u ops

/-- The continuous function ST-space norm on `F[0, t)` generated by `sp : FuncSTSpec`. -/
noncomputable def funcSTNormAux (u c : ℝ) : List FuncSTOp → (ℝ → ℝ) → ℝ
  | [], f => c * ∫ s in (0 : ℝ)..u, |f s|
  | .T _ :: ops, f => funcOpT (funcHorizon u ops) (funcSTNormAux u c ops) f
  | .S α :: ops, f => funcOpS (funcHorizon u ops) α (funcSTNormAux u c ops) f

/-- The continuous function ST-space norm associated with `sp : FuncSTSpec`. -/
noncomputable def funcSTNorm (sp : FuncSTSpec) : (ℝ → ℝ) → ℝ :=
  funcSTNormAux sp.u sp.c sp.ops

/-- The piecewise-linear/constant ST-growth function `λ_{sp}(s)` on `(0, horizon]`. -/
noncomputable def funcSTGrowthAux (u c : ℝ) : List FuncSTOp → ℝ → ℝ
  | [], s => c * min s u
  | .T _ :: ops, s => funcSTGrowthAux u c ops (min s (funcHorizon u ops))
  | .S α :: ops, s =>
      if s ≤ funcHorizon u ops then funcSTGrowthAux u c ops s
      else (min s (α * funcHorizon u ops) / funcHorizon u ops) *
        funcSTGrowthAux u c ops (funcHorizon u ops)

/-- The ST-growth function `λ_{sp}(s) = ‖1_{[0, s)}‖_{sp}` of `sp : FuncSTSpec`. -/
noncomputable def funcSTGrowth (sp : FuncSTSpec) : ℝ → ℝ :=
  funcSTGrowthAux sp.u sp.c sp.ops

/-- The continuous `T_β`-step operator `G_{t, β}(s) = max(s / β, s - (1/t)(1 - 1/β))`. -/
noncomputable def contGowersStep (t β s : ℝ) : ℝ :=
  max (s / β) (s - (1 / t) * (1 - 1 / β))

/-- Recursive helper for the canonical convex Orlicz function of a continuous function ST-space. -/
noncomputable def funcGowersOrliczAux (u c : ℝ) : List FuncSTOp → ℝ → ℝ
  | [], w => c * |w|
  | .S _ :: ops, w => funcGowersOrliczAux u c ops w
  | .T β :: ops, w => contGowersStep (funcHorizon u ops) β (funcGowersOrliczAux u c ops w)

/-- The canonical nondegenerate convex Orlicz function `F_{sp}` of `sp : FuncSTSpec`. -/
noncomputable def funcGowersOrlicz (sp : FuncSTSpec) : ℝ → ℝ :=
  funcGowersOrliczAux sp.u sp.c sp.ops

/-- The canonical continuous function ST-space on `[0, n)` into which `w : STWord n` embeds
isometrically via `I_n`. -/
noncomputable def wordToFuncOps : {n : ℕ} → STWord n → List FuncSTOp
  | _, .base => []
  | n + 1, .stepT w => .T (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :: wordToFuncOps w
  | n + 1, .stepS w => .S (((n + 1 : ℕ) : ℝ) / (n : ℝ)) :: wordToFuncOps w

/-- The `FuncSTSpec` associated with a discrete word `w : STWord n` (`u = 1, c = 1`). -/
noncomputable def wordToFuncSpec {n : ℕ} (w : STWord n) : FuncSTSpec :=
  ⟨1, 1, wordToFuncOps w⟩

/-- The Luxemburg Orlicz function norm on `[0, t]`. -/
noncomputable def funcOrliczNorm (t : ℝ) (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∫ s in (0 : ℝ)..t, Φ (|f s| / r) ≤ 1}

/-- The Amemiya--Orlicz function norm `inf_{k > 0} (1 + ∫_0^t Φ(k |f(s)|) ds) / k` on `[0, t]`. -/
noncomputable def funcAmemiyaNorm (t : ℝ) (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧ r = (1 + ∫ s in (0 : ℝ)..t, Φ (k * |f s|)) / k}

/-- A Gowers growth function `λ : (0, t] → (0, ∞)` (Section 5, p. 101): strictly positive with
`λ(x) ≤ λ(y) ≤ (y / x) λ(x)` for all `0 < x ≤ y ≤ t` (not assumed concave). -/
def IsGrowthFunction (t : ℝ) (lam : ℝ → ℝ) : Prop :=
  0 < t ∧ ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ t →
    0 < lam x ∧ lam x ≤ lam y ∧ lam y ≤ (y / x) * lam x

/-- The dual growth function `μ(s) = s / λ(s)` (Section 5, p. 104). -/
noncomputable def dualGrowth (lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  s / lam s

/-- The canonical Gowers limit norm `‖f‖_{L_λ^t}` on `F[0, t)` (Section 5, p. 101), coinciding
with `lim_{k → ∞} ‖f‖_{sp_k}` for every uniformly approximating sequence of ST-functions. -/
noncomputable def limitGowersNorm (t : ℝ) (lam : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ sp : FuncSTSpec, sp.Valid ∧ funcHorizon sp.u sp.ops = t ∧
    (∀ s : ℝ, sp.u ≤ s → s ≤ t → lam s ≤ funcSTGrowth sp s) ∧
    (∀ s : ℝ, 0 ≤ s → s < sp.u → funcRearr f s = funcRearr f 0) ∧
    r = funcSTNorm sp f}

/-- Inverse crossing level `s_λ(w) = inf {s ∈ (0, t] : w λ(s) ≥ 1}` on `(0, t]`. -/
noncomputable def growthCross (t : ℝ) (lam : ℝ → ℝ) (w : ℝ) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ s ≤ t ∧ 1 ≤ w * lam s}

/-- The canonical nondegenerate convex Gowers--Orlicz function `F_λ^t` of any growth function `λ`
on `(0, t]`, integrating `1 / (w s_λ(w))` above `1 / λ(t)`. -/
noncomputable def growthOrlicz (t : ℝ) (lam : ℝ → ℝ) (u : ℝ) : ℝ :=
  if |u| ≤ 1 / lam t then (lam t / t) * |u|
  else 1 / t + ∫ w in (1 / lam t)..|u|, 1 / (w * growthCross t lam w)

/-- A half-line Gowers growth function `λ : (0, ∞) → (0, ∞)` satisfying `λ(0^+) = 0` and
`λ(∞) = ∞`. -/
def IsHalfLineGrowth (lam : ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, 0 < x → x ≤ y → 0 < lam x ∧ lam x ≤ lam y ∧ lam y ≤ (y / x) * lam x) ∧
  Filter.Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
  Filter.Tendsto lam Filter.atTop Filter.atTop

/-- A bi-regular half-line growth function: both `λ` and `s ↦ s / λ(s)` are half-line growth
functions. -/
def IsBiHalfLineGrowth (lam : ℝ → ℝ) : Prop :=
  IsHalfLineGrowth lam ∧ IsHalfLineGrowth (dualGrowth lam)

/-- Half-line crossing level `s_λ(w) = inf {s > 0 : w λ(s) ≥ 1}`. -/
noncomputable def halfLineCross (lam : ℝ → ℝ) (w : ℝ) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ 1 ≤ w * lam s}

/-- The canonical half-line Gowers--Orlicz function `F_λ(u) = ∫_0^{|u|} (w s_λ(w))^{-1} dw`. -/
noncomputable def halfLineGrowthOrlicz (lam : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..|u|, if w ≤ 0 then 0 else 1 / (w * halfLineCross lam w)

/-- The half-line Gowers limit norm `‖f‖_{L_λ(0, ∞)}` on compactly supported step functions. -/
noncomputable def halfLineGowersNorm (lam : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ t : ℝ, IsStepFuncOn t f ∧ r = limitGowersNorm t lam f}

/-- The half-line Luxemburg norm on compactly supported step functions. -/
noncomputable def halfLineOrliczNorm (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∀ t : ℝ, 0 < t → ∫ s in (0 : ℝ)..t, Φ (|f s| / r) ≤ 1}

/-- The half-line Amemiya--Orlicz norm on compactly supported step functions. -/
noncomputable def halfLineAmemiyaNorm (Φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧
    ∀ t : ℝ, 0 < t → (1 + ∫ s in (0 : ℝ)..t, Φ (k * |f s|)) / k ≤ r}

/-- The Legendre--Fenchel conjugate `Φ^*(v) = sup_{u ≥ 0} (u |v| - Φ(u))` of an even function. -/
noncomputable def fenchelConj (Φ : ℝ → ℝ) (v : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u : ℝ, 0 ≤ u ∧ r = u * |v| - Φ u}

/-- A Young N-function `Φ(u) = ∫_0^{|u|} ϕ(w) dw` generated by a continuous, positive, unbounded
nondecreasing density `ϕ : [0, ∞) → [0, ∞)` with `ϕ(0) = 0`. -/
def IsSmoothNFunction (Φ ϕ : ℝ → ℝ) : Prop :=
  ContinuousOn ϕ (Set.Ici 0) ∧ MonotoneOn ϕ (Set.Ici 0) ∧ ϕ 0 = 0 ∧
  (∀ u : ℝ, 0 < u → 0 < ϕ u) ∧ Filter.Tendsto ϕ Filter.atTop Filter.atTop ∧
  ∀ u : ℝ, Φ u = ∫ w in (0 : ℝ)..|u|, ϕ w

/-- The canonical Gowers growth function `λ_ϕ(s) = u(s)^{-1}` (`u ϕ(u) = s^{-1}`) inverting
`λ ↦ F_λ` on Young N-functions. -/
noncomputable def orliczToGrowth (ϕ : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then 1 / sInf {u : ℝ | 0 < u ∧ 1 ≤ s * (u * ϕ u)} else 0

/-- Inverse of an Orlicz function `Φ` on `[0, ∞)`: `Φ^{-1}(y) = inf {u ≥ 0 : y ≤ Φ(u)}`. -/
noncomputable def orliczInv (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ y ≤ Φ u}

/-- Greedy discrete ST-word of dimension `k + 1` matching a normalized Orlicz function `Φ`. -/
noncomputable def greedyOrliczWord (Φ : ℝ → ℝ) : (k : ℕ) → STWord (k + 1)
  | 0 => .base
  | k + 1 =>
      let w := greedyOrliczWord Φ k
      if stFund w (k + 1) * orliczInv Φ (1 / ((k + 2 : ℕ) : ℝ)) < 1 then .stepS w
      else .stepT w

/-- The closed unit ball `B_w = {x ∈ ℝ^n : ‖x‖_w ≤ 1}` of a discrete ST-space. -/
def stUnitBall {n : ℕ} (w : STWord n) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | stNorm w x ≤ 1}

/-- The vertex set (extreme points) of the ST-space unit ball `B_w`. -/
def stVertices {n : ℕ} (w : STWord n) : Set (Fin n → ℝ) :=
  (stUnitBall w).extremePoints ℝ

/-- A proper exposed face of a symmetric convex body `K ⊆ ℝ^n` cut out by `⟨·, y⟩ = 1`. -/
def IsUnitExposedFace {n : ℕ} (K F : Set (Fin n → ℝ)) : Prop :=
  F.Nonempty ∧ ∃ y : Fin n → ℝ,
    (∀ x ∈ K, ∑ i : Fin n, x i * y i ≤ 1) ∧ F = {x ∈ K | ∑ i : Fin n, x i * y i = 1}

/-- A facet (inclusion-maximal proper exposed face) of the ST-space unit ball `B_w`. -/
def stFacets {n : ℕ} (w : STWord n) : Set (Set (Fin n → ℝ)) :=
  {F : Set (Fin n → ℝ) | IsUnitExposedFace (stUnitBall w) F ∧
    ∀ G : Set (Fin n → ℝ), IsUnitExposedFace (stUnitBall w) G → F ⊆ G → F = G}

/-- Ambient dimension `1 + ∑ (a_j + b_j)` of a block sequence `[(a_L, b_L), ..., (a_1, b_1)]`. -/
def blockDim : List (ℕ × ℕ) → ℕ
  | [] => 1
  | p :: bs => blockDim bs + p.1 + p.2

/-- The block ST-word `T^{b_L} S^{a_L} ⋯ T^{b_1} S^{a_1}(ℝ)` of dimension `blockDim bs`. -/
def blockSTWord : (bs : List (ℕ × ℕ)) → STWord (blockDim bs)
  | [] => .base
  | p :: bs => iterT p.2 (iterS p.1 (blockSTWord bs))

/-- An `α`-geometric block sequence: each block scales the cumulative dimension by at least `α`. -/
def IsGeometricBlocks (α : ℝ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: bs =>
      α * (blockDim bs : ℝ) ≤ ((blockDim bs + p.1 + p.2 : ℕ) : ℝ) ∧ IsGeometricBlocks α bs

/-- The explicit single-exponential rate `3 + 4 / (√α - 1)` governing both vertices and facets
of `α`-geometric block ST-polytopes. -/
noncomputable def blockExpConst (α : ℝ) : ℝ :=
  3 + 4 / (Real.sqrt α - 1)

/-- Outermost operation tag of an ST-word (`none` for `base`). -/
def STWord.headOp : {n : ℕ} → STWord n → Option STOp
  | _, .base => none
  | _, .stepT _ => some .T
  | _, .stepS _ => some .S

/-- Number of alternations (changes between `S` and `T`) along an ST-word (Gowers, pp. 100, 107). -/
def altCount : {n : ℕ} → STWord n → ℕ
  | _, .base => 0
  | _, .stepT w => altCount w + match w.headOp with | some .S => 1 | _ => 0
  | _, .stepS w => altCount w + match w.headOp with | some .T => 1 | _ => 0

/-- The `ℓ_p^n` norm `(∑_i |x_i|^p)^{1/p}` on `ℝ^n`. -/
noncomputable def lpNorm {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |x i| ^ p) ^ (1 / p)

/-- Gowers's dyadic `ℓ_2^{4^L}` block list `[(4^{L-1}, 2·4^{L-1}), ..., (1, 2)]` (p. 100). -/
def gowersDyadicBlocks : ℕ → List (ℕ × ℕ)
  | 0 => []
  | L + 1 => (4 ^ L, 2 * 4 ^ L) :: gowersDyadicBlocks L

/-- The unit-step alternating ST-word `(ST)^m(ℝ) = S(T(⋯S(T(ℝ))⋯))` in dimension `2m + 1`. -/
def altSTWord : (m : ℕ) → STWord (2 * m + 1)
  | 0 => .base
  | m + 1 => .stepS (.stepT (altSTWord m))

/-- The dual alternating ST-word `(TS)^m(ℝ) = T(S(⋯T(S(ℝ))⋯))` in dimension `2m + 1`. -/
def altTSWord : (m : ℕ) → STWord (2 * m + 1)
  | 0 => .base
  | m + 1 => .stepT (.stepS (altTSWord m))

/-! ### Section 2: Discrete and Sequence ST-Spaces — Sharp Constant `2` Resolution -/

section

open Finset Filter Topology
private theorem s1_55 {n : ℕ} (w : STWord n) : 1 ≤ n := by
 cases w <;> omega
private theorem s1_47 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x : Fin n → ℝ) : 0 ≤ ν x := hν.1 x
private theorem s1_54 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν) :
 ν 0 = 0 := (hν.2.1 0).2 rfl
private theorem s1_53 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ν (fun i => x (σ i)) = ν x := by
 have h := hν.2.2.2.2.2 x (fun _ => 1) σ (fun _ => by norm_num)
 simpa using h
private theorem s1_57 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x : Fin n → ℝ) : ν (fun i => |x i|) = ν x := by
 let ε : Fin n → ℝ := fun i => if 0 ≤ x i then 1 else -1
 have hε : ∀ i : Fin n, |ε i| = 1 := by
  intro i; dsimp only [ε]; split_ifs <;> norm_num
 have hEq : (fun i => ε i * x i) = fun i => |x i| := by
  funext i; dsimp only [ε]
  split_ifs with hi
  · rw [one_mul, abs_of_nonneg hi]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
 simpa [hEq] using hν.2.2.2.2.2 x ε (Equiv.refl (Fin n)) hε
private theorem s1_34 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (y : Fin n → ℝ) (i₀ : Fin n) (a : ℝ) (ha : |a| ≤ |y i₀|) :
 ν (Function.update y i₀ a) ≤ ν y := by
 rw [← s1_57 hν (Function.update y i₀ a), ← s1_57 hν y]
 set z : Fin n → ℝ := fun i => |y i|
 have hupd : (fun i => |Function.update y i₀ a i|) = Function.update z i₀ |a| := by
  funext i; by_cases h : i = i₀
  · subst h; simp [z]
  · simp [h, z]
 rw [hupd]
 by_cases hzi : z i₀ = 0
 · have ha0 : |a| = 0 := le_antisymm (ha.trans (le_of_eq hzi)) (abs_nonneg a)
   have : Function.update z i₀ |a| = z := by
    funext i; by_cases h : i = i₀
    · subst h; simp [ha0, hzi]
    · simp [h]
   rw [this]
 · have hzp : 0 < z i₀ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzi)
   set t : ℝ := (z i₀ + |a|) / (2 * z i₀)
   have ht0 : 0 ≤ t := by positivity
   have ht1 : 0 ≤ 1 - t := by
    have : 1 - t = (z i₀ - |a|) / (2 * z i₀) := by dsimp only [t]; field_simp; ring
    rw [this]; exact div_nonneg (sub_nonneg.2 ha) (by positivity)
   let z' : Fin n → ℝ := fun i => (if i = i₀ then (-1 : ℝ) else 1) * z i
   have hz' : ν z' = ν z :=
    hν.2.2.2.2.2 z (fun i => if i = i₀ then -1 else 1) (Equiv.refl _)
     (fun i => by split_ifs <;> norm_num)
   have hcomb : Function.update z i₀ |a| = t • z + (1 - t) • z' := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z']
    by_cases h : i = i₀
    · subst h; simp only [Function.update_self, ↓reduceIte]
      dsimp only [t]; field_simp; ring
    · simp only [Function.update_of_ne h, if_neg h, one_mul]; ring
   rw [hcomb]
   calc ν (t • z + (1 - t) • z')
       ≤ ν (t • z) + ν ((1 - t) • z') := hν.2.2.2.1 _ _
     _ = |t| * ν z + |1 - t| * ν z' := by rw [hν.2.2.1, hν.2.2.1]
     _ = t * ν z + (1 - t) * ν z := by rw [abs_of_nonneg ht0, abs_of_nonneg ht1, hz']
     _ = ν z := by ring
private theorem s1_52 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 {x y : Fin n → ℝ} (h : ∀ i : Fin n, |x i| ≤ |y i|) : ν x ≤ ν y := by
 suffices ∀ (S : Finset (Fin n)) (u v : Fin n → ℝ),
  (∀ i, i ∉ S → u i = v i) → (∀ i, |u i| ≤ |v i|) → ν u ≤ ν v from
  this univ x y (fun _ hi => absurd (mem_univ _) hi) h
 intro S
 refine Finset.induction_on S ?_ ?_
 · intro u v huv _; have : u = v := funext (fun i => huv i (notMem_empty i)); rw [this]
 · intro j s hjs ih u v huv hle
   let w := Function.update v j (u j)
   have huw : ∀ i, i ∉ s → u i = w i := by
    intro i his; by_cases hij : i = j
    · subst hij; simp [w]
    · simp [w, hij, huv i (by simp [his, hij])]
   have hlew : ∀ i, |u i| ≤ |w i| := by
    intro i; by_cases hij : i = j
    · subst hij; simp [w]
    · simp [w, hij, hle i]
   exact (ih u w huw hlew).trans (s1_34 hν v j (u j) (hle j))
private theorem s1_40 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ ν x := by
 have h1 : ν (x i • Pi.single i (1 : ℝ)) = |x i| := by
  rw [hν.2.2.1, hν.2.2.2.2.1 i, mul_one]
 rw [← h1]
 refine s1_52 hν (fun j => ?_)
 by_cases h : j = i
 · subst h; simp
 · simp [h]
private theorem s1_46 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x : Fin n → ℝ) : ν x ≤ ∑ i : Fin n, |x i| := by
 have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
  funext j; simp [Pi.single_apply]
 conv_lhs => rw [hx]
 suffices ∀ (S : Finset (Fin n)),
  ν (∑ i ∈ S, x i • Pi.single i (1 : ℝ)) ≤ ∑ i ∈ S, |x i| from this univ
 intro S; refine Finset.induction_on S ?_ ?_
 · simp [s1_54 hν]
 · intro j s hjs ih
   rw [sum_insert hjs, sum_insert hjs]
   calc ν (x j • Pi.single j 1 + ∑ i ∈ s, x i • Pi.single i 1)
       ≤ ν (x j • Pi.single j 1) + ν (∑ i ∈ s, x i • Pi.single i 1) := hν.2.2.2.1 _ _
     _ ≤ |x j| + ∑ i ∈ s, |x i| := by
         rw [hν.2.2.1, hν.2.2.2.2.1 j, mul_one]; linarith
private theorem s1_22 {α : Type*} :
 ∀ {l₁ l₂ : List α}, l₁.Perm l₂ →
  ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i.1] = l₂[(e i).1]
 | _, _, .nil => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
 | _, _, .cons x (l₁ := l₁) (l₂ := l₂) h => by
  obtain ⟨e, he⟩ := s1_22 h
  refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm), ?_⟩
  intro i; refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simpa using he j
 | _, _, .swap x y l => by
  let e : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  refine ⟨e, fun i => ?_⟩
  rcases i with ⟨_ | _ | k, hk⟩
  · simp [e]
  · simp [e]
  · have h0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ ⟨0, by omega⟩ := fun h => by
     have := congrArg Fin.val h; dsimp only at this; omega
    have h1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ ⟨1, by omega⟩ := fun h => by
     have := congrArg Fin.val h; dsimp only at this; omega
    have hek : e ⟨k + 2, hk⟩ = ⟨k + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne h0 h1
    simp [hek]
 | _, _, .trans h₁ h₂ => by
  obtain ⟨e₁, he₁⟩ := s1_22 h₁
  obtain ⟨e₂, he₂⟩ := s1_22 h₂
  exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩
private theorem s1_27 {n : ℕ} (x : Fin n → ℝ) :
 ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, descRearr x i = |x (σ i)| := by
 set l := List.ofFn (fun j : Fin n => |x j|)
 set s := l.mergeSort (· ≥ ·)
 have hp : s.Perm l := List.mergeSort_perm l (· ≥ ·)
 obtain ⟨e, he⟩ := s1_22 hp
 have hsl : s.length = n := by simp [s, l]
 have hll : l.length = n := by simp [l]
 let σ : Equiv.Perm (Fin n) :=
  (finCongr hsl.symm).trans (e.trans (finCongr hll))
 refine ⟨σ, fun i => ?_⟩
 have hi : i.1 < s.length := Nat.lt_of_lt_of_eq i.2 hsl.symm
 have hgd : descRearr x i = s[i.1] := by
  change s.getD i.1 0 = s[i.1]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
 rw [hgd, he ⟨i.1, hi⟩]
 have h1 : (e ⟨i.1, hi⟩).1 = (σ i).1 := rfl
 simp only [h1, l, List.getElem_ofFn]
private theorem s1_15 {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
 0 ≤ descRearr x i := by
 obtain ⟨σ, hσ⟩ := s1_27 x; rw [hσ]; exact abs_nonneg _
private theorem s1_25 {n : ℕ} (x : Fin n → ℝ) : Antitone (descRearr x) := by
 intro i j hij
 rcases eq_or_lt_of_le hij with rfl | hlt
 · exact le_rfl
 · set l := List.ofFn (fun k : Fin n => |x k|)
   set s := l.mergeSort (· ≥ ·)
   have hsl : s.length = n := by simp [s, l]
   have hpw : s.Pairwise (· ≥ ·) :=
    @List.pairwise_mergeSort' ℝ (· ≥ ·) _
     ⟨fun a b => le_total b a⟩ ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩ l
   have hi : i.1 < s.length := Nat.lt_of_lt_of_eq i.2 hsl.symm
   have hj : j.1 < s.length := Nat.lt_of_lt_of_eq j.2 hsl.symm
   have hrel := List.pairwise_iff_getElem.1 hpw i.1 j.1 hi hj hlt
   have hdi : descRearr x i = s[i.1] := by
    change s.getD i.1 0 = s[i.1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
   have hdj : descRearr x j = s[j.1] := by
    change s.getD j.1 0 = s[j.1]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
   rw [hdi, hdj]; exact hrel
private theorem s1_30 {n : ℕ} (x : Fin n → ℝ) :
 ∑ i : Fin n, descRearr x i = ∑ i : Fin n, |x i| := by
 obtain ⟨σ, hσ⟩ := s1_27 x
 simp_rw [hσ]; exact Equiv.sum_comp σ (fun i => |x i|)
private theorem s1_10 {n : ℕ} (g : ℝ → ℝ) (x : Fin n → ℝ) :
 ∑ i : Fin n, g (descRearr x i) = ∑ i : Fin n, g |x i| := by
 obtain ⟨σ, hσ⟩ := s1_27 x
 simp_rw [hσ]; exact Equiv.sum_comp σ (fun i => g |x i|)
private theorem s1_26 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x : Fin n → ℝ) : ν (descRearr x) = ν x := by
 obtain ⟨σ, hσ⟩ := s1_27 x
 have : descRearr x = fun i => |x (σ i)| := funext hσ
 rw [this, s1_57 hν, s1_53 hν]
private theorem s1_6 {n : ℕ} {x : Fin n → ℝ}
 (hx0 : ∀ i, 0 ≤ x i) (hxa : Antitone x) : descRearr x = x := by
 set l := List.ofFn (fun k : Fin n => |x k|)
 set s := l.mergeSort (· ≥ ·)
 have hlabs : l = List.ofFn x := congrArg List.ofFn (funext fun k => abs_of_nonneg (hx0 k))
 have hpw_s : s.Pairwise (· ≥ ·) :=
  @List.pairwise_mergeSort' ℝ (· ≥ ·) _
   ⟨fun a b => le_total b a⟩ ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩ l
 have hpw_l : l.Pairwise (· ≥ ·) := by
  rw [hlabs, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_ofFn]
  exact hxa (Fin.mk_le_mk.2 (le_of_lt hij))
 have hEq : s = l :=
  (List.mergeSort_perm l (· ≥ ·)).eq_of_pairwise
   (fun a b _ _ h1 h2 => le_antisymm h2 h1) hpw_s hpw_l
 funext i
 change s.getD i.1 0 = x i
 rw [hEq, hlabs]; simp [List.getD_eq_getElem?_getD]
private theorem s1_38 {n : ℕ} (x y : Fin n → ℝ) :
 ∑ i : Fin n, x i * y i ≤ ∑ i : Fin n, descRearr x i * descRearr y i := by
 calc ∑ i : Fin n, x i * y i
     ≤ ∑ i : Fin n, |x i| * |y i| :=
       sum_le_sum (fun i _ => by rw [← abs_mul]; exact le_abs_self _)
   _ ≤ ∑ i : Fin n, descRearr x i * descRearr y i := by
       obtain ⟨σx, hσx⟩ := s1_27 x
       obtain ⟨σy, hσy⟩ := s1_27 y
       set a := descRearr x
       set b := descRearr y
       have hax : ∀ i, |x i| = a (σx.symm i) := fun i => by simp [a, hσx]
       have hby : ∀ i, |y i| = b (σy.symm i) := fun i => by simp [b, hσy]
       simp_rw [hax, hby]
       let τ₀ : Equiv.Perm (Fin n) := σx.trans σy.symm
       have hsum : ∑ i : Fin n, a (σx.symm i) * b (σy.symm i) =
           ∑ i : Fin n, a i * b (τ₀ i) := by
         rw [← Equiv.sum_comp σx.symm (fun j => a j * b (τ₀ j))]
         refine sum_congr rfl (fun i _ => ?_); simp [τ₀]
       rw [hsum]
       have ha : Antitone a := s1_25 x
       have hb : Antitone b := s1_25 y
       let f : Equiv.Perm (Fin n) → ℝ := fun π => ∑ i : Fin n, a i * b (π i)
       let inv : Equiv.Perm (Fin n) → ℕ := fun π =>
         ((univ ×ˢ univ).filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1)).card
       obtain ⟨π, -, hπmax⟩ := univ.exists_max_image f univ_nonempty
       have hle0 : f τ₀ ≤ f π := hπmax τ₀ (mem_univ _)
       let S : Finset (Equiv.Perm (Fin n)) := univ.filter (fun ρ => f π ≤ f ρ)
       have hSne : S.Nonempty := ⟨π, mem_filter.2 ⟨mem_univ _, le_rfl⟩⟩
       obtain ⟨ρ, hρS, hρmin⟩ := S.exists_min_image inv hSne
       have hρf : f π ≤ f ρ := (mem_filter.1 hρS).2
       suffices hinv0 : inv ρ = 0 by
         have hmono : StrictMono ρ := by
           intro i j hij
           by_contra hji
           have hlt : ρ j < ρ i := lt_of_le_of_ne (le_of_not_gt hji) (ρ.injective.ne hij.ne')
           have hmem : (i, j) ∈ (univ ×ˢ univ).filter
               (fun p : Fin n × Fin n => p.1 < p.2 ∧ ρ p.2 < ρ p.1) := by
             simp [hij, hlt]
           exact absurd (Finset.card_pos.2 ⟨(i, j), hmem⟩) (by dsimp only [inv] at hinv0; omega)
         have hρid : ρ = Equiv.refl (Fin n) := by
           ext i
           have := StrictMono.id_le hmono
           have h2 : StrictMono ρ.symm := by
             intro u v huv; by_contra hvu
             have hle : ρ.symm v ≤ ρ.symm u := le_of_not_gt hvu
             rcases eq_or_lt_of_le hle with heq | hlt2
             · exact huv.ne (ρ.symm.injective heq).symm
             · exact not_lt_of_ge huv.le (by simpa using hmono hlt2)
           exact le_antisymm (by simpa using StrictMono.id_le h2 (ρ i)) (this i)
         exact hle0.trans (hρf.trans (by simp [f, hρid]))
       by_contra hne
       obtain ⟨⟨p₀, q₀⟩, hpq₀⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
       simp only [mem_filter, mem_product, mem_univ, true_and] at hpq₀
       have hadj : ∃ p q : Fin n, p.1 + 1 = q.1 ∧ ρ q < ρ p := by
         have hstep : ∀ d : ℕ, ∀ a b : Fin n, a.1 + (d + 1) = b.1 → ρ b < ρ a →
             ∃ p q : Fin n, p.1 + 1 = q.1 ∧ ρ q < ρ p := by
           intro d; induction d with
           | zero => intro a b hab hlt; exact ⟨a, b, hab, hlt⟩
           | succ d ih =>
             intro a b hab hlt
             let mid : Fin n := ⟨a.1 + 1, by have := b.2; omega⟩
             by_cases hm : ρ mid < ρ a
             · exact ⟨a, mid, rfl, hm⟩
             · exact ih mid b (by change a.1 + 1 + (d + 1) = b.1; omega)
                 (lt_of_lt_of_le hlt (le_of_not_gt hm))
         exact hstep (q₀.1 - p₀.1 - 1) p₀ q₀
           (by have : p₀.1 < q₀.1 := hpq₀.1; omega)
           hpq₀.2
       obtain ⟨p, q, hpq_adj, hpq2⟩ := hadj
       have hpq1 : p < q := Fin.mk_lt_mk.2 (by omega)
       let ρ' : Equiv.Perm (Fin n) := ρ * Equiv.swap p q
       have hf_le : f ρ ≤ f ρ' := by
         have hsub : f ρ' - f ρ = (a p - a q) * (b (ρ q) - b (ρ p)) := by
           dsimp only [f, ρ']
           simp only [Equiv.Perm.coe_mul, Function.comp_apply]
           rw [← sum_sub_distrib]
           have h1 : ∀ i : Fin n, i ≠ p → i ≠ q →
               a i * b (ρ (Equiv.swap p q i)) - a i * b (ρ i) = 0 := by
             intro i hip hiq; rw [Equiv.swap_apply_of_ne_of_ne hip hiq, sub_self]
           rw [← add_sum_erase _ _ (mem_univ p),
               ← add_sum_erase _ _ (mem_erase.2 ⟨hpq1.ne', mem_univ q⟩)]
           have hrest : ∑ i ∈ (univ.erase p).erase q,
               (a i * b (ρ (Equiv.swap p q i)) - a i * b (ρ i)) = 0 :=
             sum_eq_zero (fun i hi => by
               simp only [mem_erase] at hi; exact h1 i hi.2.1 hi.1)
           rw [hrest, add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
         linarith [mul_nonneg (sub_nonneg.2 (ha hpq1.le)) (sub_nonneg.2 (hb hpq2.le))]
       have hinv_lt : inv ρ' < inv ρ := by
         dsimp only [inv]
         let T := fun σ : Equiv.Perm (Fin n) =>
           (univ ×ˢ univ).filter (fun r : Fin n × Fin n => r.1 < r.2 ∧ σ r.2 < σ r.1)
         let φ : Fin n × Fin n → Fin n × Fin n := fun r =>
           (Equiv.swap p q r.1, Equiv.swap p q r.2)
         have hφ_inj : Set.InjOn φ (T ρ') := fun ⟨_, _⟩ _ ⟨_, _⟩ _ h =>
           Prod.ext ((Equiv.swap p q).injective (Prod.mk.inj h).1)
             ((Equiv.swap p q).injective (Prod.mk.inj h).2)
         have hφ_maps : ∀ r, r ∈ T ρ' → φ r ∈ (T ρ).erase (p, q) := by
           rintro ⟨i, j⟩ hr
           have hr' := (mem_filter.1 hr).2
           simp only [ρ', Equiv.Perm.coe_mul, Function.comp_apply] at hr'
           rcases hr' with ⟨hij, hρij⟩
           have hne_pq : ¬(i = p ∧ j = q) := by
             rintro ⟨rfl, rfl⟩
             rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hρij
             exact not_lt_of_ge hpq2.le hρij
           have huv : Equiv.swap p q i < Equiv.swap p q j := by
             by_cases hip : i = p
             · subst hip
               have hjq : j ≠ q := fun h => hne_pq ⟨rfl, h⟩
               rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.ne' hjq]
               exact Fin.mk_lt_mk.2
                 (by have : i.1 < j.1 := hij; have : j.1 ≠ q.1 := Fin.val_ne_of_ne hjq; omega)
             · by_cases hiq : i = q
               · subst hiq
                 rw [Equiv.swap_apply_right,
                     Equiv.swap_apply_of_ne_of_ne (lt_trans hpq1 hij).ne' hij.ne']
                 exact lt_trans hpq1 hij
               · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
                 by_cases hjp : j = p
                 · subst hjp; rw [Equiv.swap_apply_left]; exact lt_trans hij hpq1
                 · by_cases hjq : j = q
                   · subst hjq; rw [Equiv.swap_apply_right]
                     exact Fin.mk_lt_mk.2
                       (by have : i.1 < j.1 := hij; have := Fin.val_ne_of_ne hip; omega)
                   · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]; exact hij
           have hne2 : φ (i, j) ≠ (p, q) := by
             intro h
             have hi : i = q := by
               simpa using congrArg (Equiv.swap p q) (Prod.mk.inj h).1
             have hj : j = p := by
               simpa using congrArg (Equiv.swap p q) (Prod.mk.inj h).2
             exact not_lt_of_ge hij.le (hj ▸ hi ▸ hpq1)
           exact mem_erase.2
             ⟨hne2, mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, huv, hρij⟩⟩
         exact lt_of_le_of_lt (Finset.card_le_card_of_injOn φ (fun r hr => hφ_maps r hr) hφ_inj)
           (Finset.card_erase_lt_of_mem
             (mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, hpq1, hpq2⟩))
       have hρ'S : ρ' ∈ S := mem_filter.2 ⟨mem_univ _, hρf.trans hf_le⟩
       exact not_lt_of_ge (hρmin ρ' hρ'S) hinv_lt
private theorem s1_48 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (y : Fin n → ℝ) :
 BddAbove {r : ℝ | ∃ x : Fin n → ℝ, ν x ≤ 1 ∧ r = ∑ i : Fin n, x i * y i} := by
 refine ⟨∑ i : Fin n, |y i|, ?_⟩
 rintro _ ⟨x, hx, rfl⟩
 refine sum_le_sum (fun i _ => ?_)
 calc x i * y i ≤ |x i * y i| := le_abs_self _
   _ = |x i| * |y i| := abs_mul _ _
   _ ≤ 1 * |y i| :=
       mul_le_mul_of_nonneg_right ((s1_40 hν x i).trans hx) (abs_nonneg _)
   _ = |y i| := one_mul _
private theorem s1_56 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (y : Fin n → ℝ) :
 {r : ℝ | ∃ x : Fin n → ℝ, ν x ≤ 1 ∧ r = ∑ i : Fin n, x i * y i}.Nonempty :=
 ⟨0, 0, by rw [s1_54 hν]; norm_num, by simp⟩
private theorem s1_41 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x y : Fin n → ℝ) : ∑ i : Fin n, x i * y i ≤ ν x * dualNorm ν y := by
 by_cases hx : x = 0
 · subst hx; simp [s1_54 hν]
 · have hxp : 0 < ν x := lt_of_le_of_ne (hν.1 x) (fun h => hx ((hν.2.1 x).1 h.symm))
   have hmem : ∑ i : Fin n, ((1 / ν x) * x i) * y i ≤ dualNorm ν y := by
    refine le_csSup (s1_48 hν y) ⟨(1 / ν x) • x, ?_, by simp⟩
    rw [hν.2.2.1, abs_of_pos (one_div_pos.2 hxp), one_div_mul_cancel hxp.ne']
   have hfactor : ∑ i : Fin n, ((1 / ν x) * x i) * y i =
    (1 / ν x) * ∑ i : Fin n, x i * y i := by
    rw [mul_sum]; refine sum_congr rfl (fun i _ => by ring)
   rw [hfactor, one_div_mul_eq_div, div_le_iff₀ hxp] at hmem
   linarith
private theorem s1_31 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν) :
 IsOneSymmetricNorm n (dualNorm ν) := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro y; exact le_csSup (s1_48 hν y) ⟨0, by rw [s1_54 hν]; norm_num, by simp⟩
 · intro y; constructor
   · intro hy; funext i; by_contra hne
     let x : Fin n → ℝ := (if 0 ≤ y i then (1 : ℝ) else -1) • Pi.single i 1
     have hx1 : ν x ≤ 1 := by
      dsimp only [x]; rw [hν.2.2.1, hν.2.2.2.2.1 i, mul_one]
      split_ifs <;> norm_num
     have hle : ∑ j : Fin n, x j * y j ≤ dualNorm ν y :=
      le_csSup (s1_48 hν y) ⟨x, hx1, rfl⟩
     have hval : ∑ j : Fin n, x j * y j = |y i| := by
      simp only [x, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
       ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
     linarith [abs_pos.2 hne]
   · rintro rfl
     refine le_antisymm (csSup_le (s1_56 hν 0) ?_)
      (le_csSup (s1_48 hν 0) ⟨0, by rw [s1_54 hν]; norm_num, by simp⟩)
     rintro _ ⟨x, -, rfl⟩; simp
 · intro c y
   by_cases hc : c = 0
   · subst hc; simp only [zero_smul, abs_zero, zero_mul]
     refine le_antisymm (csSup_le (s1_56 hν 0) (by rintro _ ⟨x, -, rfl⟩; simp))
      (le_csSup (s1_48 hν 0) ⟨0, by rw [s1_54 hν]; norm_num, by simp⟩)
   · have hcp : 0 < |c| := abs_pos.2 hc
     have hsgn : |(c / |c|)| = 1 := by rw [abs_div, abs_abs, div_self hcp.ne']
     refine le_antisymm (csSup_le (s1_56 hν _) ?_) ?_
     · rintro _ ⟨x, hx, rfl⟩
       let x' : Fin n → ℝ := (c / |c|) • x
       have hx' : ν x' ≤ 1 := by dsimp only [x']; rw [hν.2.2.1, hsgn, one_mul]; exact hx
       have heq : ∑ i : Fin n, x i * ((c • y) i) = |c| * ∑ i : Fin n, x' i * y i := by
        rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_)
        simp only [x', Pi.smul_apply, smul_eq_mul]; field_simp
       rw [heq]; exact mul_le_mul_of_nonneg_left
        (le_csSup (s1_48 hν y) ⟨x', hx', rfl⟩) hcp.le
     · rw [← le_div_iff₀' hcp]
       refine csSup_le (s1_56 hν y) ?_
       rintro _ ⟨x, hx, rfl⟩
       rw [le_div_iff₀' hcp]
       let x' : Fin n → ℝ := (c / |c|) • x
       have hx' : ν x' ≤ 1 := by dsimp only [x']; rw [hν.2.2.1, hsgn, one_mul]; exact hx
       have heq : |c| * ∑ i : Fin n, x i * y i = ∑ i : Fin n, x' i * (c * y i) := by
        rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_)
        simp only [x', Pi.smul_apply, smul_eq_mul]
        have hc2 : c * c = |c| * |c| := by rw [← sq, ← sq, sq_abs]
        have hc2' : |c| ^ 2 = c ^ 2 := sq_abs c
        field_simp; rw [hc2']; ring
       rw [heq]; exact le_csSup (s1_48 hν (c • y)) ⟨x', hx', by simp⟩
 · intro y₁ y₂
   refine csSup_le (s1_56 hν _) ?_
   rintro _ ⟨x, hx, rfl⟩
   have hsplit : ∑ i : Fin n, x i * (y₁ + y₂) i =
    (∑ i : Fin n, x i * y₁ i) + ∑ i : Fin n, x i * y₂ i := by
    rw [← sum_add_distrib]; refine sum_congr rfl (fun i _ => by simp [mul_add])
   rw [hsplit]
   exact add_le_add (le_csSup (s1_48 hν y₁) ⟨x, hx, rfl⟩)
    (le_csSup (s1_48 hν y₂) ⟨x, hx, rfl⟩)
 · intro i
   refine le_antisymm (csSup_le (s1_56 hν _) ?_) ?_
   · rintro _ ⟨x, hx, rfl⟩
     simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
     exact (le_abs_self _).trans ((s1_40 hν x i).trans hx)
   · refine le_csSup (s1_48 hν _) ⟨Pi.single i 1, (hν.2.2.2.2.1 i).le, ?_⟩
     simp [Pi.single_apply]
 · intro y ε σ hε
   have hle : ∀ (z δ : Fin n → ℝ) (τ : Equiv.Perm (Fin n)), (∀ i, |δ i| = 1) →
    dualNorm ν (fun i => δ i * z (τ i)) ≤ dualNorm ν z := by
    intro z δ τ hδ
    refine csSup_le (s1_56 hν _) ?_
    rintro _ ⟨x, hx, rfl⟩
    let x' : Fin n → ℝ := fun j => δ (τ.symm j) * x (τ.symm j)
    have hx' : ν x' ≤ 1 := by
     rw [hν.2.2.2.2.2 x (fun j => δ (τ.symm j)) τ.symm (fun j => hδ _)]; exact hx
    have heq : ∑ i : Fin n, x i * (δ i * z (τ i)) = ∑ j : Fin n, x' j * z j := by
     rw [← Equiv.sum_comp τ (fun j => x' j * z j)]
     refine sum_congr rfl (fun i _ => by simp [x']; ring)
    rw [heq]; exact le_csSup (s1_48 hν z) ⟨x', hx', rfl⟩
   refine le_antisymm (hle y ε σ hε) ?_
   have hinv : y = fun j => ε (σ.symm j) * (fun i => ε i * y (σ i)) (σ.symm j) := by
    funext j; dsimp only
    have h2 : ε (σ.symm j) * ε (σ.symm j) = 1 := by
     have := hε (σ.symm j); rw [← sq, ← sq_abs, this, one_pow]
    rw [Equiv.apply_symm_apply, ← mul_assoc, h2, one_mul]
   conv_lhs => rw [hinv]
   exact hle (fun i => ε i * y (σ i)) (fun j => ε (σ.symm j)) σ.symm (fun j => hε _)
private theorem s1_51 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν) :
 Continuous ν := by
 rw [Metric.continuous_iff]
 intro x ε hε
 refine ⟨ε / ((n : ℝ) + 1), by positivity, fun y hxy => ?_⟩
 have h1 : ν y - ν x ≤ ν (y - x) := by
  have := hν.2.2.2.1 x (y - x); simp only [add_sub_cancel] at this; linarith
 have h2 : ν x - ν y ≤ ν (y - x) := by
  have hneg : ν (x - y) = ν (y - x) := by
   have : x - y = (-1 : ℝ) • (y - x) := by funext i; simp
   rw [this, hν.2.2.1]; norm_num
  have := hν.2.2.2.1 y (x - y); simp only [add_sub_cancel, hneg] at this; linarith
 have h3 : ν (y - x) ≤ ∑ i : Fin n, |y i - x i| := s1_46 hν (y - x)
 have h4 : ∀ i : Fin n, |y i - x i| ≤ dist y x := fun i => dist_le_pi_dist y x i
 have h5 : ∑ i : Fin n, |y i - x i| ≤ (n : ℝ) * dist y x := by
  calc ∑ i : Fin n, |y i - x i| ≤ ∑ _i : Fin n, dist y x := sum_le_sum (fun i _ => h4 i)
    _ = (n : ℝ) * dist y x := by simp
 have h6 : (n : ℝ) * dist y x < ε := by
  have hlt : (n : ℝ) * dist y x ≤ (n : ℝ) * (ε / ((n : ℝ) + 1)) :=
   mul_le_mul_of_nonneg_left hxy.le (Nat.cast_nonneg n)
  have hlt2 : (n : ℝ) * (ε / ((n : ℝ) + 1)) < ε := by
   have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
   rw [← mul_div_assoc, div_lt_iff₀ hnp]; linarith
  exact lt_of_le_of_lt hlt hlt2
 rw [Real.dist_eq, abs_lt]; constructor <;> linarith
private theorem s1_58 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν) :
 dualNorm (dualNorm ν) = ν := by
 have hd : IsOneSymmetricNorm n (dualNorm ν) := s1_31 hν
 funext x₀
 refine le_antisymm ?_ ?_
 · refine csSup_le (s1_56 hd x₀) ?_
   rintro _ ⟨y, hy, rfl⟩
   calc ∑ i : Fin n, y i * x₀ i = ∑ i : Fin n, x₀ i * y i :=
         sum_congr rfl (fun i _ => mul_comm _ _)
     _ ≤ ν x₀ * dualNorm ν y := s1_41 hν x₀ y
     _ ≤ ν x₀ * 1 := mul_le_mul_of_nonneg_left hy (hν.1 x₀)
     _ = ν x₀ := mul_one _
 · by_cases hx0 : x₀ = 0
   · subst hx0; rw [s1_54 hν, s1_54 (s1_31 hd)]
   · have hpos : 0 < ν x₀ := lt_of_le_of_ne (hν.1 x₀) (fun h => hx0 ((hν.2.1 x₀).1 h.symm))
     set u : Fin n → ℝ := (1 / ν x₀) • x₀
     have hu1 : ν u = 1 := by
      dsimp only [u]; rw [hν.2.2.1, abs_of_pos (one_div_pos.2 hpos), one_div_mul_cancel hpos.ne']
     suffices h1 : 1 ≤ dualNorm (dualNorm ν) u by
      have hx₀eq : x₀ = ν x₀ • u := by
       funext i; simp [u, hpos.ne']
      calc ν x₀ = ν x₀ * 1 := (mul_one _).symm
        _ ≤ ν x₀ * dualNorm (dualNorm ν) u := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = dualNorm (dualNorm ν) x₀ := by
            conv_rhs => rw [hx₀eq, (s1_31 hd).2.2.1, abs_of_pos hpos]
     by_contra hlt
     have hlt' : dualNorm (dualNorm ν) u < 1 := lt_of_not_ge hlt
     obtain ⟨r, hr1, hr2⟩ := exists_between hlt'
     have hrp : 0 < r := lt_of_le_of_lt ((s1_31 hd).1 u) hr1
     set c : ℝ := 1 / r
     have hc1 : 1 < c := one_lt_one_div hrp hr2
     let K : Set (Fin n → ℝ) := {x | ν x ≤ 1}
     have hKclosed : IsClosed K := isClosed_le (s1_51 hν) continuous_const
     have hKbdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
      intro i; simpa [Real.dist_eq] using (s1_40 hν x i).trans hx
     have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKclosed hKbdd
     have hKne : K.Nonempty := ⟨0, by simp [K, s1_54 hν]⟩
     let g : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, (x i - c * u i) ^ 2
     have hgcont : Continuous g :=
      continuous_finsetSum _ (fun i _ => ((continuous_apply i).sub continuous_const).pow 2)
     obtain ⟨z, hzK, hzmin⟩ := hKcomp.exists_isMinOn hKne hgcont.continuousOn
     let y : Fin n → ℝ := fun i => c * u i - z i
     have hy_sq : 0 < ∑ i : Fin n, y i ^ 2 := by
      have hne : c • u ≠ z := by
       intro heq
       have : ν z = c := by rw [← heq, hν.2.2.1, hu1, mul_one, abs_of_pos (by linarith)]
       have hzle : ν z ≤ 1 := hzK
       linarith
      obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
       by_contra hall
       exact hne (funext fun i => sub_eq_zero.1 (not_not.1 fun h => hall ⟨i, h⟩))
      exact sum_pos' (fun i _ => sq_nonneg (y i)) ⟨i₀, mem_univ _, sq_pos_of_ne_zero hi₀⟩
     have hsep : ∀ x ∈ K, ∑ i : Fin n, x i * y i ≤ ∑ i : Fin n, z i * y i := by
      intro x hxK
      set A : ℝ := ∑ i : Fin n, (x i - z i) * y i
      set B : ℝ := ∑ i : Fin n, (x i - z i) ^ 2
      have hineq : ∀ t : ℝ, 0 < t → t ≤ 1 → 2 * A ≤ t * B := by
       intro t ht0 ht1
       let xt : Fin n → ℝ := (1 - t) • z + t • x
       have hxtK : xt ∈ K := by
        change ν xt ≤ 1
        calc ν xt ≤ ν ((1 - t) • z) + ν (t • x) := hν.2.2.2.1 _ _
          _ = (1 - t) * ν z + t * ν x := by
              rw [hν.2.2.1, hν.2.2.1, abs_of_nonneg (by linarith), abs_of_nonneg ht0.le]
          _ ≤ (1 - t) * 1 + t * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hzK (by linarith))
                (mul_le_mul_of_nonneg_left hxK ht0.le)
          _ = 1 := by ring
       have hgz : g z ≤ g xt := hzmin hxtK
       have hexp : g xt - g z = -2 * t * A + t ^ 2 * B := by
        dsimp only [g, xt, A, B, y]
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl (fun i _ => ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
       have : 0 ≤ t * (-2 * A + t * B) := by linarith
       have := nonneg_of_mul_nonneg_right this ht0
       linarith
      have hA0 : A ≤ 0 := by
       by_contra hAp
       have hAp' : 0 < A := lt_of_not_ge hAp
       by_cases hB0 : B ≤ 0
       · have := hineq 1 zero_lt_one le_rfl; linarith
       · have hBp : 0 < B := lt_of_not_ge hB0
         set t := min 1 (A / B)
         have ht0 : 0 < t := lt_min zero_lt_one (div_pos hAp' hBp)
         have htb : t * B ≤ A := by
          calc t * B ≤ (A / B) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hBp.le
            _ = A := div_mul_cancel₀ A hBp.ne'
         linarith [hineq t ht0 (min_le_left _ _)]
      have : A = (∑ i : Fin n, x i * y i) - ∑ i : Fin n, z i * y i := by
       dsimp only [A]; rw [← sum_sub_distrib]; refine sum_congr rfl (fun i _ => by ring)
      linarith
     have hzy0 : 0 ≤ ∑ i : Fin n, z i * y i := by
      simpa using hsep 0 (by simp [K, s1_54 hν])
     set M : ℝ := (∑ i : Fin n, z i * y i) + (1 / 2) * ∑ i : Fin n, y i ^ 2
     have hMp : 0 < M := by positivity
     have hdy : dualNorm ν ((1 / M) • y) ≤ 1 := by
      refine csSup_le (s1_56 hν _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : ∑ i : Fin n, x i * (((1 / M) • y) i) = (∑ i : Fin n, x i * y i) / M := by
       rw [sum_div]; refine sum_congr rfl (fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
      rw [h1, div_le_one hMp]
      have hzy_le : ∑ i : Fin n, z i * y i ≤ M := by dsimp only [M]; linarith
      exact (hsep x hx).trans hzy_le
     have hcu : M < c * ∑ i : Fin n, u i * y i := by
      have hdiff_cu : c * (∑ i : Fin n, u i * y i) - ∑ i : Fin n, z i * y i =
       ∑ i : Fin n, y i ^ 2 := by
       rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl (fun i _ => by dsimp only [y]; ring)
      dsimp only [M]; linarith
     have hpair : 1 / c < ∑ i : Fin n, ((1 / M) • y) i * u i := by
      have hcpos : 0 < c := by linarith
      have h1 : ∑ i : Fin n, ((1 / M) • y) i * u i = (∑ i : Fin n, u i * y i) / M := by
       rw [sum_div]; refine sum_congr rfl (fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
      rw [h1, div_lt_div_iff₀ hcpos hMp, one_mul]; linarith
     have hdd : 1 / c < dualNorm (dualNorm ν) u :=
      lt_of_lt_of_le hpair (le_csSup (s1_48 hd u) ⟨(1 / M) • y, hdy, rfl⟩)
     have hrc : 1 / c = r := one_div_one_div r
     linarith
private theorem s1_35 {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hν : IsOneSymmetricNorm n ν)
 (x : Fin n → ℝ) :
 ∃ y : Fin n → ℝ, (∀ i, 0 ≤ y i) ∧ Antitone y ∧ dualNorm ν y ≤ 1 ∧
  ∑ i : Fin n, descRearr x i * y i = ν x := by
 have hd : IsOneSymmetricNorm n (dualNorm ν) := s1_31 hν
 let K : Set (Fin n → ℝ) := {y | dualNorm ν y ≤ 1}
 have hKc : IsCompact K :=
  Metric.isCompact_of_isClosed_isBounded
   (isClosed_le (s1_51 hd) continuous_const)
   ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun y hy => by
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro i; simpa [Real.dist_eq] using (s1_40 hd y i).trans hy⟩)
 have hcont : Continuous (fun y : Fin n → ℝ => ∑ i : Fin n, y i * descRearr x i) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
 obtain ⟨y₀, hy₀K, hy₀max⟩ :=
  hKc.exists_isMaxOn ⟨0, by simp [K, s1_54 hd]⟩ hcont.continuousOn
 have heq0 : ∑ i : Fin n, y₀ i * descRearr x i = ν x := by
  rw [← s1_26 hν x, ← s1_58 hν]
  refine le_antisymm (le_csSup (s1_48 hd _) ⟨y₀, hy₀K, rfl⟩)
   (csSup_le (s1_56 hd _) ?_)
  rintro _ ⟨z, hz, rfl⟩; exact hy₀max hz
 refine ⟨descRearr y₀, s1_15 y₀, s1_25 y₀,
  by rw [s1_26 hd]; exact hy₀K, ?_⟩
 refine le_antisymm ?_ ?_
 · calc ∑ i : Fin n, descRearr x i * descRearr y₀ i
      ≤ ν (descRearr x) * dualNorm ν (descRearr y₀) := s1_41 hν _ _
      _ ≤ ν x * 1 := by
       rw [s1_26 hν, s1_26 hd]
       exact mul_le_mul_of_nonneg_left hy₀K (hν.1 x)
      _ = ν x := mul_one _
 · have h1 := s1_38 y₀ (descRearr x)
   rw [s1_6 (s1_15 x) (s1_25 x)] at h1
   calc ν x = ∑ i : Fin n, y₀ i * descRearr x i := heq0.symm
     _ ≤ ∑ i : Fin n, descRearr y₀ i * descRearr x i := h1
     _ = ∑ i : Fin n, descRearr x i * descRearr y₀ i :=
         sum_congr rfl (fun i _ => mul_comm _ _)
private theorem s1_19 {n : ℕ} {ν : (Fin n → ℝ) → ℝ}
 (hν : IsOneSymmetricNorm n ν) (x : Fin (n + 1) → ℝ) :
 opT ν x = ν (fun i : Fin n => descRearr x i.castSucc) := by
 have hne : {r : ℝ | ∃ j : Fin (n + 1), r = ν (fun i : Fin n => x (j.succAbove i))}.Nonempty :=
  ⟨_, 0, rfl⟩
 have hfin : {r : ℝ | ∃ j : Fin (n + 1), r = ν (fun i : Fin n => x (j.succAbove i))}.Finite :=
  (Set.finite_range (fun j : Fin (n + 1) => ν (fun i : Fin n => x (j.succAbove i)))).subset
   (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
 obtain ⟨σ, hσ⟩ := s1_27 x
 have hle_j : ∀ j : Fin (n + 1),
  ν (fun i : Fin n => x (j.succAbove i)) ≤ ν (fun i : Fin n => descRearr x i.castSucc) := by
  intro j
  let k : Fin (n + 1) := σ.symm j
  let φ : Fin n → Fin n := fun i =>
   if h : (σ.symm (j.succAbove i)).1 < k.1 then
    ⟨(σ.symm (j.succAbove i)).1, lt_of_lt_of_le h (Nat.le_of_lt_succ k.2)⟩
   else
    ⟨(σ.symm (j.succAbove i)).1 - 1, by
     have hne0 : (σ.symm (j.succAbove i)).1 ≠ k.1 := fun he =>
      j.succAbove_ne i (by simpa [k] using congrArg σ (Fin.ext he))
     have := (σ.symm (j.succAbove i)).2; omega⟩
  have hφ_inj : Function.Injective φ := by
   intro i₁ i₂ heq
   set u₁ := σ.symm (j.succAbove i₁)
   set u₂ := σ.symm (j.succAbove i₂)
   have hu1 : u₁ ≠ k := fun h => j.succAbove_ne i₁ (by simpa [u₁, k] using congrArg σ h)
   have hu2 : u₂ ≠ k := fun h => j.succAbove_ne i₂ (by simpa [u₂, k] using congrArg σ h)
   have hval := congrArg Fin.val heq
   dsimp only [φ] at hval
   have hu12 : u₁.1 = u₂.1 := by
    have hn1k : u₁.1 ≠ k.1 := fun h => hu1 (Fin.ext h)
    have hn2k : u₂.1 ≠ k.1 := fun h => hu2 (Fin.ext h)
    have hv1 : (φ i₁).1 = if u₁.1 < k.1 then u₁.1 else u₁.1 - 1 := by
     dsimp only [φ]; split_ifs <;> rfl
    have hv2 : (φ i₂).1 = if u₂.1 < k.1 then u₂.1 else u₂.1 - 1 := by
     dsimp only [φ]; split_ifs <;> rfl
    have hval' : (if u₁.1 < k.1 then u₁.1 else u₁.1 - 1) =
     (if u₂.1 < k.1 then u₂.1 else u₂.1 - 1) := hv1.symm.trans (hval.trans hv2)
    split_ifs at hval' <;> omega
   exact Fin.succAbove_right_inj.1 (σ.symm.injective (Fin.ext hu12))
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ_inj)
  have hdom : ∀ i : Fin n, |x (j.succAbove i)| ≤ descRearr x (τ i).castSucc := by
   intro i
   set u := σ.symm (j.succAbove i)
   have hx : |x (j.succAbove i)| = descRearr x u := by simp [u, hσ]
   rw [hx]; refine s1_25 x ?_
   have hτv : (τ i).1 = (φ i).1 := rfl
   refine Fin.mk_le_mk.2 ?_
   change (τ i).1 ≤ u.1; rw [hτv]; dsimp only [φ]; split_ifs with hc
   · exact le_rfl
   · exact Nat.sub_le _ _
  calc ν (fun i => x (j.succAbove i))
      ≤ ν (fun i => descRearr x (τ i).castSucc) :=
        s1_52 hν (fun i => (hdom i).trans (le_abs_self _))
    _ = ν (fun i => descRearr x i.castSucc) :=
        s1_53 hν (fun i => descRearr x i.castSucc) τ
 refine le_antisymm (csSup_le hne (by rintro _ ⟨j, rfl⟩; exact hle_j j)) ?_
 let j₀ : Fin (n + 1) := σ (Fin.last n)
 refine le_trans ?_ (le_csSup hfin.bddAbove ⟨j₀, rfl⟩)
 let ψ : Fin n → Fin n := fun i =>
  ⟨(σ.symm (j₀.succAbove i)).1, by
   have hne0 : σ.symm (j₀.succAbove i) ≠ Fin.last n := fun h =>
    j₀.succAbove_ne i (by simpa [j₀] using congrArg σ h)
   have := (σ.symm (j₀.succAbove i)).2
   have : (σ.symm (j₀.succAbove i)).1 ≠ n := fun h => hne0 (Fin.ext h)
   omega⟩
 have hψ_inj : Function.Injective ψ := fun i₁ i₂ h =>
  Fin.succAbove_right_inj.1
   (σ.symm.injective (Fin.ext (show (ψ i₁).1 = (ψ i₂).1 from congrArg Fin.val h)))
 let τ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective ψ (Finite.injective_iff_bijective.1 hψ_inj)
 have heq : (fun i : Fin n => |x (j₀.succAbove i)|) =
  fun i : Fin n => descRearr x (τ₀ i).castSucc := by
  funext i
  have h1 : (τ₀ i).castSucc = σ.symm (j₀.succAbove i) := Fin.ext rfl
  rw [h1, hσ, Equiv.apply_symm_apply]
 rw [← s1_57 hν (fun i => x (j₀.succAbove i)), heq,
  s1_53 hν (fun i => descRearr x i.castSucc) τ₀]
private theorem s1_37 {n : ℕ} (hn : 1 ≤ n) {ν : (Fin n → ℝ) → ℝ}
 (hν : IsOneSymmetricNorm n ν) : IsOneSymmetricNorm (n + 1) (opT ν) := by
 have hbdd : ∀ x : Fin (n + 1) → ℝ,
  BddAbove {r : ℝ | ∃ j : Fin (n + 1), r = ν (fun i : Fin n => x (j.succAbove i))} := fun x =>
  ((Set.finite_range (fun j : Fin (n + 1) => ν (fun i => x (j.succAbove i)))).subset
   (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)).bddAbove
 have hne : ∀ x : Fin (n + 1) → ℝ,
  {r : ℝ | ∃ j : Fin (n + 1), r = ν (fun i : Fin n => x (j.succAbove i))}.Nonempty :=
  fun x => ⟨_, 0, rfl⟩
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro x; rw [s1_19 hν]; exact hν.1 _
 · intro x; rw [s1_19 hν, hν.2.1]; constructor
   · intro h0
     have hd0 : descRearr x ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, hn⟩
     funext j
     obtain ⟨σ, hσ⟩ := s1_27 x
     have : |x j| ≤ 0 := by
      have : |x j| = descRearr x (σ.symm j) := by simp [hσ]
      rw [this, ← hd0]; exact s1_25 x (Fin.zero_le _)
     exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
   · rintro rfl; funext i
     obtain ⟨σ, hσ⟩ := s1_27 (0 : Fin (n + 1) → ℝ)
     simp [hσ]
 · intro c x
   refine le_antisymm (csSup_le (hne _) ?_) ?_
   · rintro _ ⟨j, rfl⟩
     change ν (c • fun i => x (j.succAbove i)) ≤ |c| * opT ν x
     rw [hν.2.2.1]
     exact mul_le_mul_of_nonneg_left (le_csSup (hbdd x) ⟨j, rfl⟩) (abs_nonneg c)
   · by_cases hc : c = 0
     · subst hc; simp [s1_19 hν, hν.1]
     · have hcp : 0 < |c| := abs_pos.2 hc
       rw [← le_div_iff₀' hcp]
       refine csSup_le (hne x) ?_
       rintro _ ⟨j, rfl⟩
       rw [le_div_iff₀' hcp]
       have : |c| * ν (fun i => x (j.succAbove i)) = ν (fun i => (c • x) (j.succAbove i)) :=
        (hν.2.2.1 c _).symm
       rw [this]; exact le_csSup (hbdd (c • x)) ⟨j, rfl⟩
 · intro x y
   refine csSup_le (hne _) ?_
   rintro _ ⟨j, rfl⟩
   calc ν (fun i => (x + y) (j.succAbove i))
       ≤ ν (fun i => x (j.succAbove i)) + ν (fun i => y (j.succAbove i)) := hν.2.2.2.1 _ _
     _ ≤ opT ν x + opT ν y :=
         add_le_add (le_csSup (hbdd x) ⟨j, rfl⟩) (le_csSup (hbdd y) ⟨j, rfl⟩)
 · intro j
   rw [s1_19 hν]
   have h1 : (fun i : Fin n => descRearr (Pi.single j (1 : ℝ)) i.castSucc) =
    Pi.single ⟨0, hn⟩ (1 : ℝ) := by
    have hsum := s1_30 (Pi.single j (1 : ℝ))
    have hsr : ∑ k : Fin (n + 1), |(Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) k| = 1 := by
     simp [Pi.single_apply, apply_ite abs]
    rw [hsr] at hsum
    have hd0_le : descRearr (Pi.single j (1 : ℝ)) 0 ≤ 1 := by
     obtain ⟨σ, hσ⟩ := s1_27 (Pi.single j (1 : ℝ))
     rw [hσ]; simp [Pi.single_apply]; split_ifs <;> norm_num
    have hd0_ge : 1 ≤ descRearr (Pi.single j (1 : ℝ)) 0 := by
     obtain ⟨σ, hσ⟩ := s1_27 (Pi.single j (1 : ℝ))
     have h1j : (1 : ℝ) = descRearr (Pi.single j (1 : ℝ)) (σ.symm j) := by simp [hσ]
     exact h1j.trans_le (s1_25 _ (Fin.zero_le (σ.symm j)))
    have hd0 : descRearr (Pi.single j (1 : ℝ)) 0 = 1 := le_antisymm hd0_le hd0_ge
    have hrest : ∑ k ∈ univ.erase (0 : Fin (n + 1)),
     descRearr (Pi.single j (1 : ℝ)) k = 0 := by
     have := add_sum_erase univ (descRearr (Pi.single j (1 : ℝ))) (mem_univ 0)
     linarith
    have hzero : ∀ k : Fin (n + 1), k ≠ 0 → descRearr (Pi.single j (1 : ℝ)) k = 0 := fun k hk =>
     (sum_eq_zero_iff_of_nonneg (fun m _ => s1_15 _ m)).1 hrest k
      (mem_erase.2 ⟨hk, mem_univ _⟩)
    funext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simpa using hd0
    · have hne0 : i.castSucc ≠ (0 : Fin (n + 1)) := fun h =>
       hi (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hi, hzero _ hne0]
   rw [h1, hν.2.2.2.2.1]
 · intro x ε σ hε
   simp only [s1_19 hν]
   have hdeq : descRearr (fun i => ε i * x (σ i)) = descRearr x := by
    set y : Fin (n + 1) → ℝ := fun i => ε i * x (σ i)
    obtain ⟨σy, hσy⟩ := s1_27 y
    have hdy_eq : descRearr y = fun i => |x (σ (σy i))| := by
     funext i; rw [hσy i]; dsimp only [y]; rw [abs_mul, hε _, one_mul]
    have hpl : (List.ofFn (descRearr y)).Perm (List.ofFn (descRearr x)) := by
     obtain ⟨σx, hσx⟩ := s1_27 x
     let τ : Equiv.Perm (Fin (n + 1)) := (σy.trans σ).trans σx.symm
     have hcomp : ∀ i, descRearr y i = descRearr x (τ i) := fun i => by
      simp [τ, hdy_eq, hσx]
     rw [List.perm_iff_count]; intro a
     have hcnt : ∀ (m : ℕ) (f : Fin m → ℝ),
      (List.ofFn f).count a = (univ.filter (fun i => f i = a)).card := by
      intro m; induction m with
      | zero => intro f; simp
      | succ m ih =>
       intro f
       rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ),
        Fin.card_filter_univ_succ']
       by_cases h0 : f 0 = a <;> simp [h0, Nat.add_comm]
     rw [hcnt, hcnt]
     refine Finset.card_bij (fun i _ => τ i)
      (fun i hi => mem_filter.2 ⟨mem_univ _, (hcomp i).symm.trans (mem_filter.1 hi).2⟩)
      (fun _ _ _ _ h => τ.injective h)
      (fun j hj => ⟨τ.symm j, mem_filter.2 ⟨mem_univ _, by
       simpa [hcomp (τ.symm j)] using (mem_filter.1 hj).2⟩, τ.apply_symm_apply j⟩)
    have hp1 : (List.ofFn (descRearr y)).Pairwise (· ≥ ·) :=
     List.pairwise_iff_getElem.2 (fun i j hi hj hij => by
      simp only [List.getElem_ofFn]
      exact s1_25 y (Fin.mk_le_mk.2 hij.le))
    have hp2 : (List.ofFn (descRearr x)).Pairwise (· ≥ ·) :=
     List.pairwise_iff_getElem.2 (fun i j hi hj hij => by
      simp only [List.getElem_ofFn]
      exact s1_25 x (Fin.mk_le_mk.2 hij.le))
    have hleq : List.ofFn (descRearr y) = List.ofFn (descRearr x) :=
     hpl.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1) hp1 hp2
    funext i
    have h1 : (List.ofFn (descRearr y))[i.1]? = some (descRearr y i) := by
     simp only [List.getElem?_ofFn, i.2, ↓reduceDIte]
    have h2 : (List.ofFn (descRearr x))[i.1]? = some (descRearr x i) := by
     simp only [List.getElem?_ofFn, i.2, ↓reduceDIte]
    exact Option.some.inj (h1.symm.trans ((congrArg (fun l : List ℝ => l[i.1]?) hleq).trans h2))
   rw [hdeq]
private theorem s1_36 {n : ℕ} (hn : 1 ≤ n) {ν : (Fin n → ℝ) → ℝ}
 (hν : IsOneSymmetricNorm n ν) : IsOneSymmetricNorm (n + 1) (opS ν) :=
 s1_31 (s1_37 hn (s1_31 hν))

/-- Equivalence between the inductive predicate `IsSTSpace` and syntactic ST-words `STWord`. -/
theorem isSTSpace_iff_stWord (n : ℕ) (ν : (Fin n → ℝ) → ℝ) :
    IsSTSpace n ν ↔ ∃ w : STWord n, ν = stNorm w := by
 constructor
 · intro h; induction h with
   | base => exact ⟨.base, rfl⟩
   | stepT _ ih => rcases ih with ⟨w, rfl⟩; exact ⟨.stepT w, rfl⟩
   | stepS _ ih => rcases ih with ⟨w, rfl⟩; exact ⟨.stepS w, rfl⟩
 · rintro ⟨w, rfl⟩; induction w with
   | base => exact .base
   | stepT _ ih => exact .stepT ih
   | stepS _ ih => exact .stepS ih

/-- Every discrete ST-space has positive dimension and belongs to Gowers's class `F_n` of
normalized `1`-symmetric norms on `ℝ^n`. -/
theorem stNorm_isOneSymmetricNorm {n : ℕ} (w : STWord n) :
    1 ≤ n ∧ IsOneSymmetricNorm n (stNorm w) := by
 induction w with
 | base =>
  refine ⟨le_rfl, fun x => abs_nonneg _, fun x => ?_, fun c x => ?_, fun x y => ?_,
   fun i => ?_, fun x ε σ hε => ?_⟩
  · simp [stNorm, funext_iff, Fin.forall_fin_one]
  · simp [stNorm, abs_mul]
  · exact abs_add_le (x 0) (y 0)
  · rw [Fin.eq_zero i]; simp [stNorm]
  · have hσ : σ 0 = 0 := Fin.eq_zero _; simp [stNorm, hσ, abs_mul, hε 0]
 | stepT w ih => exact ⟨by omega, s1_37 ih.1 ih.2⟩
 | stepS w ih => exact ⟨by omega, s1_36 ih.1 ih.2⟩
private theorem s1_24 {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) :
 0 ≤ waterFillLevel x ∧
 ∑ i : Fin n, waterFill x i = ∑ j : Fin (n + 1), |x j| ∧
 (waterFillLevel x = 0 ∧ descRearr x (Fin.last n) = 0 ∨
  descRearr x (Fin.last n) ≤ waterFillLevel x ∧
  descRearr x ⟨n - 1, by omega⟩ ≤ waterFillLevel x) := by
 set a := descRearr x
 set S : ℝ := ∑ j : Fin (n + 1), |x j|
 have hSa : S = (∑ i : Fin n, a i.castSucc) + a (Fin.last n) := by
  dsimp only [S, a]; rw [← s1_30 x, Fin.sum_univ_castSucc]
 let g : ℝ → ℝ := fun γ => ∑ i : Fin n, max (a i.castSucc) γ
 let A : Set ℝ := {γ : ℝ | 0 ≤ γ ∧ S ≤ g γ}
 have hAne : A.Nonempty := by
  refine ⟨S, sum_nonneg (fun j _ => abs_nonneg _), ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS0 : 0 ≤ S := sum_nonneg (fun j _ => abs_nonneg _)
  calc S ≤ (n : ℝ) * S := le_mul_of_one_le_left hS0 hn1
    _ = ∑ _i : Fin n, S := by simp
    _ ≤ g S := sum_le_sum (fun i _ => le_max_right _ _)
 have hAbdd : BddBelow A := ⟨0, fun γ hγ => hγ.1⟩
 have hgcont : Continuous g :=
  continuous_finsetSum _ (fun i _ => continuous_const.max continuous_id)
 have hAclosed : IsClosed A :=
  (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const hgcont)
 have hmem : waterFillLevel x ∈ A := hAclosed.csInf_mem hAne hAbdd
 have hγ0 : 0 ≤ waterFillLevel x := hmem.1
 have hS_le : S ≤ g (waterFillLevel x) := hmem.2
 have hg0 : g 0 = ∑ i : Fin n, a i.castSucc :=
  sum_congr rfl (fun i _ => max_eq_left (s1_15 x _))
 by_cases han : a (Fin.last n) = 0
 · have h0A : (0 : ℝ) ∈ A := ⟨le_rfl, by rw [hg0, hSa, han, add_zero]⟩
   have hγeq : waterFillLevel x = 0 := le_antisymm (csInf_le hAbdd h0A) hγ0
   refine ⟨hγ0, ?_, Or.inl ⟨hγeq, han⟩⟩
   change g (waterFillLevel x) = S
   rw [hγeq, hg0, hSa, han, add_zero]
 · have hanp : 0 < a (Fin.last n) := lt_of_le_of_ne (s1_15 x _) (Ne.symm han)
   have hγp : 0 < waterFillLevel x := by
    refine lt_of_le_of_ne hγ0 (fun h => ?_)
    rw [← h, hg0, hSa] at hS_le; linarith
   have hgeq : g (waterFillLevel x) = S := by
    refine le_antisymm ?_ hS_le
    by_contra hgt
    have hlt : S < g (waterFillLevel x) := lt_of_not_ge hgt
    have hev := (hgcont.tendsto (waterFillLevel x)).eventually (lt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδp, hδ⟩ := hev
    set γ' := max 0 (waterFillLevel x - δ / 2)
    have hγ'lt : γ' < waterFillLevel x := max_lt hγp (by linarith)
    have hdist : dist γ' (waterFillLevel x) < δ := by
     rw [Real.dist_eq, abs_of_neg (sub_neg.2 hγ'lt)]
     have : waterFillLevel x - δ / 2 ≤ γ' := le_max_right _ _
     linarith
    have hγ'A : γ' ∈ A := ⟨le_max_left _ _, (hδ hdist).le⟩
    exact not_lt_of_ge (csInf_le hAbdd hγ'A) hγ'lt
   have hlast_le : a ⟨n - 1, by omega⟩ ≤ waterFillLevel x := by
    by_contra hgt
    have hlt : waterFillLevel x < a ⟨n - 1, by omega⟩ := lt_of_not_ge hgt
    have hgall : g (waterFillLevel x) = ∑ i : Fin n, a i.castSucc := by
     refine sum_congr rfl (fun i _ => max_eq_left (hlt.le.trans ?_))
     exact s1_25 x (Fin.mk_le_mk.2 (by omega))
    linarith
   have hfn_le : a (Fin.last n) ≤ a ⟨n - 1, by omega⟩ :=
    s1_25 x (Fin.mk_le_mk.2 (by omega))
   exact ⟨hγ0, hgeq, Or.inr ⟨hfn_le.trans hlast_le, hlast_le⟩⟩

/-- Gowers's Lemma 5 (Section 3, p. 93): for every `1`-symmetric norm `ν ∈ F_n` (`n ≥ 1`), the
dual operation `S` is computed by the exact `ℓ_1`-conserving water-filling operator `waterFill`. -/
theorem opS_eq_waterFill {n : ℕ} {ν : (Fin n → ℝ) → ℝ} (hn : 1 ≤ n)
    (hν : IsOneSymmetricNorm n ν) (x : Fin (n + 1) → ℝ) :
    opS ν x = ν (waterFill x) ∧ 0 ≤ waterFillLevel x ∧
      ∑ i : Fin n, waterFill x i = ∑ j : Fin (n + 1), |x j| := by
 obtain ⟨hγ0, hsum, hcase⟩ := s1_24 hn x
 refine ⟨?_, hγ0, hsum⟩
 have hd : IsOneSymmetricNorm n (dualNorm ν) := s1_31 hν
 have hTd : IsOneSymmetricNorm (n + 1) (opT (dualNorm ν)) := s1_37 hn hd
 have hS : IsOneSymmetricNorm (n + 1) (opS ν) := s1_31 hTd
 set a := descRearr x
 set γ := waterFillLevel x
 set w := waterFill x
 have hw_anti : Antitone w := fun i j hij =>
  max_le_max_right γ (s1_25 x (Fin.castSucc_le_castSucc_iff.2 hij))
 have hw_nonneg : ∀ i, 0 ≤ w i := fun i => le_trans hγ0 (le_max_right _ _)
 have hdiff : ∑ i : Fin n, (w i - a i.castSucc) = a (Fin.last n) := by
  rw [sum_sub_distrib, hsum, ← s1_30 x, Fin.sum_univ_castSucc]; ring
 refine le_antisymm ?_ ?_
 · refine csSup_le (s1_56 hTd x) ?_
   rintro _ ⟨y, hy, rfl⟩
   rw [s1_19 hd] at hy
   set b : Fin n → ℝ := fun i => descRearr y i.castSucc
   have hstep1 : ∑ j : Fin (n + 1), x j * y j ≤
    (∑ i : Fin n, a i.castSucc * b i) + a (Fin.last n) * descRearr y (Fin.last n) := by
    simpa [Fin.sum_univ_castSucc, a, b] using s1_38 x y
   let i_last : Fin n := ⟨n - 1, by omega⟩
   have hblast : descRearr y (Fin.last n) ≤ b i_last :=
    s1_25 y (Fin.mk_le_mk.2 (by omega))
   have hstep2 : (∑ i : Fin n, a i.castSucc * b i) + a (Fin.last n) * descRearr y (Fin.last n) ≤
    ∑ i : Fin n, w i * b i := by
    have h1 : a (Fin.last n) * descRearr y (Fin.last n) ≤ a (Fin.last n) * b i_last :=
     mul_le_mul_of_nonneg_left hblast (s1_15 x _)
    have h2 : (∑ i : Fin n, w i * b i) -
     ((∑ i : Fin n, a i.castSucc * b i) + a (Fin.last n) * b i_last) =
     ∑ i : Fin n, (w i - a i.castSucc) * (b i - b i_last) := by
     have hmul_d : a (Fin.last n) * b i_last = ∑ i : Fin n, (w i - a i.castSucc) * b i_last := by
      rw [← hdiff, sum_mul]
     rw [hmul_d, ← sum_add_distrib, ← sum_sub_distrib]
     exact sum_congr rfl (fun i _ => by ring)
    have h3 : 0 ≤ ∑ i : Fin n, (w i - a i.castSucc) * (b i - b i_last) :=
     sum_nonneg (fun i _ => mul_nonneg
      (sub_nonneg.2 (le_max_left _ _))
      (sub_nonneg.2 (s1_25 y (Fin.mk_le_mk.2 (by
       have := i.2; change i.1 ≤ n - 1; omega)))))
    exact (add_le_add_right h1 _).trans (sub_nonneg.1 (h2.symm ▸ h3))
   have hstep3 : ∑ i : Fin n, w i * b i ≤ ν w := by
    calc ∑ i : Fin n, w i * b i ≤ ν w * dualNorm ν b := s1_41 hν w b
      _ ≤ ν w * 1 := mul_le_mul_of_nonneg_left hy (hν.1 w)
      _ = ν w := mul_one _
   have hcomm : ∑ j : Fin (n + 1), y j * x j = ∑ j : Fin (n + 1), x j * y j :=
    sum_congr rfl (fun j _ => mul_comm _ _)
   exact hcomm.trans_le (hstep1.trans (hstep2.trans hstep3))
 · rw [← s1_26 hS x]
   obtain ⟨b, hb0, hba, hbn, hbdot⟩ := s1_35 hν w
   rw [s1_6 hw_nonneg hw_anti] at hbdot
   rcases hcase with ⟨hγz, hanz⟩ | ⟨-, hlast⟩
   · let y : Fin (n + 1) → ℝ := Fin.snoc b 0
     have hy_anti : Antitone y := by
      refine Fin.lastCases ?_ (fun i' => ?_)
      · refine Fin.lastCases (fun _ => by simp [y]) (fun j' h => ?_)
        exact absurd (Fin.le_def.1 h)
         (by have := j'.2; simp only [Fin.val_last, Fin.val_castSucc]; omega)
      · refine Fin.lastCases (fun _ => by simp [y, hb0 i']) (fun j' h => ?_)
        simpa [y] using hba (Fin.castSucc_le_castSucc_iff.1 h)
     have hy_nonneg : ∀ j, 0 ≤ y j :=
      Fin.lastCases (by simp [y]) (fun i => by simp [y, hb0 i])
     have hyT : opT (dualNorm ν) y ≤ 1 := by
      rw [s1_19 hd, s1_6 hy_nonneg hy_anti]
      simpa [y] using hbn
     have hydot : ∑ j : Fin (n + 1), y j * a j = ν w := by
      rw [Fin.sum_univ_castSucc]
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      rw [← hbdot]; refine sum_congr rfl (fun i _ => ?_)
      have : w i = a i.castSucc := by
       change max (a i.castSucc) γ = a i.castSucc
       rw [hγz]; exact max_eq_left (s1_15 x _)
      rw [this, mul_comm]
     exact hydot ▸ le_csSup (s1_48 hTd a) ⟨y, hyT, rfl⟩
   · let i_last : Fin n := ⟨n - 1, by omega⟩
     let P : Finset (Fin n) := univ.filter (fun i => a i.castSucc ≤ γ)
     have hPne : P.Nonempty := ⟨i_last, mem_filter.2 ⟨mem_univ _, hlast⟩⟩
     have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.2 hPne.card_pos
     set β : ℝ := (∑ i ∈ P, b i) / (P.card : ℝ)
     have hβ0 : 0 ≤ β := div_nonneg (sum_nonneg (fun i _ => hb0 i)) hPpos.le
     let b' : Fin n → ℝ := fun i => if i ∈ P then β else b i
     have hb'0 : ∀ i, 0 ≤ b' i := fun i => by dsimp only [b']; split_ifs; exacts [hβ0, hb0 i]
     have hPup : ∀ i j : Fin n, i ≤ j → i ∈ P → j ∈ P := fun i j hij hi =>
      mem_filter.2 ⟨mem_univ _, (s1_25 x (Fin.castSucc_le_castSucc_iff.2 hij)).trans
       (mem_filter.1 hi).2⟩
     have hb'a : Antitone b' := by
      intro i j hij; dsimp only [b']
      by_cases hi : i ∈ P
      · rw [if_pos hi, if_pos (hPup i j hij hi)]
      · rw [if_neg hi]; split_ifs with hj
        · have hall : ∀ k ∈ P, b k ≤ b i := fun k hk => by
           refine hba (le_of_not_gt fun hki => hi (hPup k i hki.le hk))
          rw [div_le_iff₀ hPpos]
          calc ∑ k ∈ P, b k ≤ ∑ _k ∈ P, b i := sum_le_sum hall
            _ = b i * (P.card : ℝ) := by simp [mul_comm]
        · exact hba hij
     have hb'n : dualNorm ν b' ≤ 1 := by
      let eP : {i // i ∈ P} ≃ Fin P.card := P.equivFin
      let rot : Fin P.card → Equiv.Perm (Fin P.card) := fun t =>
       { toFun := fun u => ⟨(u.1 + t.1) % P.card, Nat.mod_lt _ hPne.card_pos⟩
         invFun := fun u => ⟨(u.1 + (P.card - t.1 % P.card)) % P.card,
          Nat.mod_lt _ hPne.card_pos⟩
         left_inv := fun u => by
          ext; dsimp only
          have ht : t.1 % P.card = t.1 := Nat.mod_eq_of_lt t.2
          have := t.2
          rw [ht, Nat.mod_add_mod,
           show u.1 + t.1 + (P.card - t.1) = u.1 + P.card by omega,
           Nat.add_mod_right, Nat.mod_eq_of_lt u.2]
         right_inv := fun u => by
          ext; dsimp only
          have ht : t.1 % P.card = t.1 := Nat.mod_eq_of_lt t.2
          have := t.2
          rw [ht, Nat.mod_add_mod,
           show u.1 + (P.card - t.1) + t.1 = u.1 + P.card by omega,
           Nat.add_mod_right, Nat.mod_eq_of_lt u.2] }
      let σt : Fin P.card → Equiv.Perm (Fin n) := fun t =>
       Equiv.Perm.subtypeCongr (eP.trans ((rot t).trans eP.symm)) (Equiv.refl _)
      have havg : b' = (1 / (P.card : ℝ)) • ∑ t : Fin P.card, fun i => b (σt t i) := by
       funext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, b']
       by_cases hi : i ∈ P
       · rw [if_pos hi]
         set u₀ := eP ⟨i, hi⟩
         let φ : Fin P.card ≃ Fin P.card := rot u₀
         have hsum_eq : ∑ t : Fin P.card, b (σt t i) = ∑ v : Fin P.card, b (eP.symm v).1 := by
          rw [← Equiv.sum_comp φ (fun v => b (eP.symm v).1)]
          refine sum_congr rfl (fun t _ => ?_)
          have : σt t i = (eP.symm (φ t)).1 := by
           simp [σt, Equiv.Perm.subtypeCongr, hi, φ, rot, u₀, Nat.add_comm]
          rw [this]
         have hsum_P : ∑ v : Fin P.card, b (eP.symm v).1 = ∑ k ∈ P, b k := by
          rw [← Finset.sum_attach P b]
          exact Equiv.sum_comp eP.symm (fun k => b k.1)
         rw [hsum_eq, hsum_P]; dsimp only [β]; ring
       · rw [if_neg hi]
         have : ∀ t : Fin P.card, σt t i = i := fun t => by
          simp [σt, Equiv.Perm.subtypeCongr, hi]
         simp [this, hPpos.ne']
      have hsum_norm : ∀ (S : Finset (Fin P.card)),
       dualNorm ν (∑ t ∈ S, fun i => b (σt t i)) ≤ (S.card : ℝ) := by
       intro S; refine Finset.induction_on S (by simp [s1_54 hd]) ?_
       intro t s hts ih
       rw [sum_insert hts, card_insert_of_notMem hts, Nat.cast_add, Nat.cast_one]
       calc dualNorm ν ((fun i => b (σt t i)) + ∑ r ∈ s, fun i => b (σt r i))
           ≤ dualNorm ν (fun i => b (σt t i)) +
               dualNorm ν (∑ r ∈ s, fun i => b (σt r i)) := hd.2.2.2.1 _ _
         _ ≤ 1 + (s.card : ℝ) := by rw [s1_53 hd]; linarith
         _ = (s.card : ℝ) + 1 := add_comm _ _
      rw [havg, hd.2.2.1, abs_of_pos (one_div_pos.2 hPpos), one_div_mul_eq_div,
       div_le_one hPpos]
      simpa using hsum_norm univ
     let y : Fin (n + 1) → ℝ := Fin.snoc b' β
     have hy0 : ∀ j, 0 ≤ y j :=
      Fin.lastCases (by simpa [y] using hβ0) (fun i => by simp [y, hb'0 i])
     have hya : Antitone y := by
      refine Fin.lastCases ?_ (fun i' => ?_)
      · refine Fin.lastCases (fun _ => by simp [y]) (fun j' h => ?_)
        exact absurd (Fin.le_def.1 h)
         (by have := j'.2; simp only [Fin.val_last, Fin.val_castSucc]; omega)
      · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_)
        · have hbil : b' i_last = β := if_pos (mem_filter.2 ⟨mem_univ i_last, hlast⟩)
          have hle_il : i' ≤ i_last :=
           Fin.mk_le_mk.2 (by have := i'.2; change i'.1 ≤ n - 1; omega)
          simpa [y, hbil] using hb'a hle_il
        · simpa [y] using hb'a (Fin.castSucc_le_castSucc_iff.1 h)
     have hyT : opT (dualNorm ν) y ≤ 1 := by
      rw [s1_19 hd, s1_6 hy0 hya]
      simpa [y] using hb'n
     have hw_dot : ∑ i : Fin n, w i * b' i = ν w := by
      rw [← hbdot, ← sum_filter_add_sum_filter_not univ (fun i : Fin n => i ∈ P),
       ← sum_filter_add_sum_filter_not univ (fun i : Fin n => i ∈ P)]
      congr 1
      · have hPeq : univ.filter (fun i : Fin n => i ∈ P) = P := by
         ext i; simp
        rw [hPeq]
        have h1 : ∑ i ∈ P, w i * b' i = γ * ∑ i ∈ P, β :=
         (sum_congr rfl fun i hi => by
          have hwi : w i = γ := max_eq_right (mem_filter.1 hi).2
          rw [hwi]; simp [b', hi]).trans (mul_sum _ _ _).symm
        have h2 : ∑ i ∈ P, w i * b i = γ * ∑ i ∈ P, b i :=
         (sum_congr rfl fun i hi => by
          have hwi : w i = γ := max_eq_right (mem_filter.1 hi).2
          rw [hwi]).trans (mul_sum _ _ _).symm
        rw [h1, h2]; simp [β, mul_div_cancel₀ _ hPpos.ne']
      · refine sum_congr rfl (fun i hi => ?_)
        simp only [mem_filter, mem_univ, true_and] at hi
        simp [b', hi]
     have hydot : ∑ j : Fin (n + 1), y j * a j = ν w := by
      rw [← hw_dot, Fin.sum_univ_castSucc]
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last]
      have : (∑ i : Fin n, b' i * a i.castSucc) + β * a (Fin.last n) -
       ∑ i : Fin n, w i * b' i =
       ∑ i : Fin n, (w i - a i.castSucc) * (β - b' i) := by
       rw [← hdiff, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
       refine sum_congr rfl (fun i _ => by ring)
      have hzero : ∑ i : Fin n, (w i - a i.castSucc) * (β - b' i) = 0 := by
       refine sum_eq_zero (fun i _ => ?_)
       by_cases hi : i ∈ P
       · simp [b', hi]
       · have hgt : γ < a i.castSucc := lt_of_not_ge fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
         have hwi : w i = a i.castSucc := max_eq_left hgt.le
         rw [hwi, sub_self, zero_mul]
      linarith
     exact hydot ▸ le_csSup (s1_48 hTd a) ⟨y, hyT, rfl⟩

/-- Isometric duality `(X_w)^* = X_{w.dual}` and exact fundamental-function identity
`λ_w(m) · λ_{w.dual}(m) = m` (`1 ≤ m ≤ n`) for all discrete Gowers ST-spaces. -/
theorem stNorm_dual_and_fundamental {n : ℕ} (w : STWord n) :
    dualNorm (stNorm w) = stNorm w.dual ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ n →
      stNorm w (fun i : Fin n => if i.1 < m then 1 else 0) = stFund w m ∧
      stFund w m * stFund w.dual m = (m : ℝ) := by
 induction w with
 | base =>
  refine ⟨?_, fun m hm1 hmn => ?_⟩
  · funext y; dsimp only [STWord.dual, stNorm]
    have h1 := (stNorm_isOneSymmetricNorm .base).2
    refine le_antisymm (csSup_le (s1_56 h1 y) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      simp only [Fin.sum_univ_one]
      calc x 0 * y 0 ≤ |x 0 * y 0| := le_abs_self _
        _ = |x 0| * |y 0| := abs_mul _ _
        _ ≤ 1 * |y 0| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
        _ = |y 0| := one_mul _
    · let s : Fin 1 → ℝ := fun _ => if 0 ≤ y 0 then 1 else -1
      refine le_csSup (s1_48 h1 y) ⟨s, by dsimp only [s]; split_ifs <;> norm_num, ?_⟩
      simp only [Fin.sum_univ_one, s]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  · have hm : m = 1 := by omega
    subst hm; simp [stNorm, stFund, STWord.dual]
 | @stepT k w ih =>
  obtain ⟨hk1, hsym⟩ := stNorm_isOneSymmetricNorm w
  have hdual : dualNorm (stNorm (.stepT w)) = stNorm (STWord.stepT w).dual := by
   change dualNorm (opT (stNorm w)) = opS (stNorm w.dual)
   rw [← ih.1]; dsimp only [opS]; rw [s1_58 hsym]
  refine ⟨hdual, fun m hm1 hmn => ?_⟩
  set v : Fin (k + 1) → ℝ := fun i => if i.1 < m then 1 else 0
  have hv0 : ∀ i, 0 ≤ v i := fun i => by dsimp only [v]; split_ifs <;> norm_num
  have hva : Antitone v := fun i j hij => by
   dsimp only [v]; split_ifs with h1 h2 h2
   · exact le_rfl
   · exact absurd (lt_of_le_of_lt (Fin.le_def.1 hij) h1) h2
   · exact zero_le_one
   · exact le_rfl
  have hfn : stNorm (.stepT w) v = stFund (.stepT w) m := by
   change opT (stNorm w) v = stFund w (min m k)
   rw [s1_19 hsym, s1_6 hv0 hva]
   have : (fun i : Fin k => v i.castSucc) = fun i : Fin k => if i.1 < min m k then 1 else 0 := by
    funext i; simp [v, i.2]
   rw [this, (ih.2 (min m k) (by omega) (Nat.min_le_right _ _)).1]
  refine ⟨hfn, ?_⟩
  change stFund w (min m k) *
   (if m ≤ k then stFund w.dual m else (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w.dual k) = m
  by_cases hmk : m ≤ k
  · rw [if_pos hmk, Nat.min_eq_left hmk]; exact (ih.2 m hm1 hmk).2
  · have hm : m = k + 1 := by omega
    rw [if_neg hmk, Nat.min_eq_right (by omega), hm]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hprod := (ih.2 k hk1 le_rfl).2
    calc stFund w k * ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w.dual k)
        = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (stFund w k * stFund w.dual k) := by ring
      _ = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (k : ℝ) := by rw [hprod]
      _ = ((k + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hk0
 | @stepS k w ih =>
  obtain ⟨hk1, hsym⟩ := stNorm_isOneSymmetricNorm w
  have hsym_d : IsOneSymmetricNorm k (stNorm w.dual) := (stNorm_isOneSymmetricNorm w.dual).2
  have hdual : dualNorm (stNorm (.stepS w)) = stNorm (STWord.stepS w).dual := by
   change dualNorm (dualNorm (opT (dualNorm (stNorm w)))) = opT (stNorm w.dual)
   rw [ih.1, s1_58 (s1_37 hk1 hsym_d)]
  refine ⟨hdual, fun m hm1 hmn => ?_⟩
  set v : Fin (k + 1) → ℝ := fun i => if i.1 < m then 1 else 0
  have hv0 : ∀ i, 0 ≤ v i := fun i => by dsimp only [v]; split_ifs <;> norm_num
  have hva : Antitone v := fun i j hij => by
   dsimp only [v]; split_ifs with h1 h2 h2
   · exact le_rfl
   · exact absurd (lt_of_le_of_lt (Fin.le_def.1 hij) h1) h2
   · exact zero_le_one
   · exact le_rfl
  have hwf := opS_eq_waterFill hk1 hsym v
  have hfn : stNorm (.stepS w) v = stFund (.stepS w) m := by
   change opS (stNorm w) v =
    if m ≤ k then stFund w m else (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k
   rw [hwf.1]
   have hdv : descRearr v = v := s1_6 hv0 hva
   have hsum_v : ∑ j : Fin (k + 1), |v j| = (m : ℝ) := by
    have : ∑ j : Fin (k + 1), |v j| =
     ((univ.filter (fun j : Fin (k + 1) => j.1 < m)).card : ℝ) := by
     simp [v, apply_ite abs]
    rw [this]; congr 1
    have hbij : (univ.filter (fun j : Fin (k + 1) => j.1 < m)).card =
     (Finset.range m).card := by
     refine Finset.card_bij (fun j _ => j.1) (fun j hj => mem_range.2 (mem_filter.1 hj).2)
      (fun _ _ _ _ h => Fin.ext h) (fun r hr => ?_)
     exact ⟨⟨r, lt_of_lt_of_le (mem_range.1 hr) hmn⟩,
      mem_filter.2 ⟨mem_univ _, mem_range.1 hr⟩, rfl⟩
    rw [hbij, card_range]
   by_cases hmk : m ≤ k
   · rw [if_pos hmk]
     have hsum_k : ∑ i : Fin k, v i.castSucc = (m : ℝ) := by
      have := hsum_v
      rw [Fin.sum_univ_castSucc] at this
      have hlast : |v (Fin.last k)| = 0 := by simp [v, show ¬(k < m) by omega]
      rw [hlast, add_zero] at this
      exact (sum_congr rfl fun i _ => (abs_of_nonneg (hv0 _)).symm).trans this
     have hγ0 : waterFillLevel v = 0 := by
      refine le_antisymm ?_ hwf.2.1
      refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, ?_⟩
      rw [hdv, hsum_v]
      have : ∑ i : Fin k, max (v i.castSucc) 0 = ∑ i : Fin k, v i.castSucc :=
       sum_congr rfl (fun i _ => max_eq_left (hv0 _))
      rw [this, hsum_k]
     have hweq : waterFill v = fun i : Fin k => if i.1 < m then 1 else 0 := by
      funext i
      change max (descRearr v i.castSucc) (waterFillLevel v) = _
      rw [hdv, hγ0, max_eq_left (hv0 _)]; rfl
     rw [hweq, (ih.2 m hm1 hmk).1]
   · rw [if_neg hmk]
     have hm : m = k + 1 := by omega
     have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
     set γ₀ : ℝ := ((k + 1 : ℕ) : ℝ) / (k : ℝ)
     have hγ1 : 1 < γ₀ := by rw [one_lt_div hk0]; exact_mod_cast (show k < k + 1 by omega)
     have hvi : ∀ i : Fin k, v i.castSucc = 1 := fun i => by simp [v, show i.1 < m by omega]
     have hsum_wf := hwf.2.2
     rw [hsum_v, hm] at hsum_wf
     simp only [waterFill, hdv, hvi] at hsum_wf
     have hconst : (k : ℝ) * max 1 (waterFillLevel v) = ((k + 1 : ℕ) : ℝ) := by
      simpa using hsum_wf
     have hmax : max 1 (waterFillLevel v) = γ₀ := by
      dsimp only [γ₀]; rw [eq_div_iff hk0.ne']; linarith
     have hweq : waterFill v = γ₀ • (fun i : Fin k => if i.1 < k then (1 : ℝ) else 0) := by
      funext i; simp [waterFill, hdv, hvi, hmax]
     rw [hweq, hsym.2.2.1, abs_of_pos (by linarith), (ih.2 k hk1 le_rfl).1]
  refine ⟨hfn, ?_⟩
  change (if m ≤ k then stFund w m else (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k) *
   stFund w.dual (min m k) = m
  by_cases hmk : m ≤ k
  · rw [if_pos hmk, Nat.min_eq_left hmk]; exact (ih.2 m hm1 hmk).2
  · have hm : m = k + 1 := by omega
    rw [if_neg hmk, Nat.min_eq_right (by omega), hm]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    calc (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k * stFund w.dual k
        = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (stFund w k * stFund w.dual k) := by ring
      _ = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (k : ℝ) := by rw [(ih.2 k hk1 le_rfl).2]
      _ = ((k + 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hk0

end

section

open Finset Filter Topology
private theorem s1_28 {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ) :
 MonotoneOn Φ (Set.Ici 0) := by
 intro u hu v hv huv
 rcases eq_or_lt_of_le huv with rfl | hlt
 · exact le_rfl
 · have hvp : 0 < v := lt_of_le_of_lt hu hlt
   have hθ0 : 0 ≤ u / v := div_nonneg hu hvp.le
   have hθ1 : 0 ≤ 1 - u / v := sub_nonneg.2 ((div_le_one hvp).2 hlt.le)
   have hconv := hΦ.2.2.1.2 (Set.mem_Ici.2 le_rfl) hv hθ1 hθ0 (by ring)
   simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ u hvp.ne', hΦ.1] at hconv
   calc Φ u ≤ (u / v) * Φ v := hconv
     _ ≤ 1 * Φ v := mul_le_mul_of_nonneg_right ((div_le_one hvp).2 hlt.le) (hΦ.2.2.2.1 v hv)
     _ = Φ v := one_mul _
private theorem s1_21 {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ)
 {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) : Φ (t * u) ≤ t * Φ u := by
 have h := hΦ.2.2.1.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu) (sub_nonneg.2 ht1) ht0 (by ring)
 simpa [smul_eq_mul, hΦ.1] using h
private theorem s1_7 {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ) :
 Tendsto Φ atTop atTop := by
 obtain ⟨u₀, hu₀p, hΦu₀⟩ := hΦ.2.2.2.2
 rw [Filter.tendsto_atTop_atTop]
 intro B
 refine ⟨max u₀ (u₀ * (max B 0 / Φ u₀)), fun u hu => ?_⟩
 have hu1 : u₀ ≤ u := (le_max_left _ _).trans hu
 have hu2 : u₀ * (max B 0 / Φ u₀) ≤ u := (le_max_right _ _).trans hu
 have hup : 0 < u := lt_of_lt_of_le hu₀p hu1
 have hsc := s1_21 hΦ (div_nonneg hu₀p.le hup.le) ((div_le_one hup).2 hu1) hup.le
 rw [div_mul_cancel₀ u₀ hup.ne', div_mul_eq_mul_div, le_div_iff₀ hup] at hsc
 have hge : (Φ u₀ / u₀) * u ≤ Φ u := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hu₀p]; linarith
 have hB : max B 0 ≤ (Φ u₀ / u₀) * u := by
  calc max B 0 = (Φ u₀ / u₀) * (u₀ * (max B 0 / Φ u₀)) := by
        field_simp
    _ ≤ (Φ u₀ / u₀) * u := mul_le_mul_of_nonneg_left hu2 (div_nonneg hΦu₀.le hu₀p.le)
 exact (le_max_left B 0).trans (hB.trans hge)
private theorem s1_33 {Φ : ℝ → ℝ} (hΦ : IsOrliczFunction Φ) :
 IsGenOrliczFunction Φ :=
 ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1,
  fun u hu => by rcases eq_or_lt_of_le hu with rfl | hp; exacts [hΦ.1.ge, (hΦ.2.2.2 u hp).le],
  ⟨1, zero_lt_one, hΦ.2.2.2 1 zero_lt_one⟩⟩
private theorem s1_14 {Φ : ℝ → ℝ} (hΦ : IsOrliczFunction Φ) :
 StrictMonoOn Φ (Set.Ici 0) := by
 intro u hu v hv hlt
 have hvp : 0 < v := lt_of_le_of_lt hu hlt
 have hsc := s1_21 (s1_33 hΦ)
  (div_nonneg hu hvp.le) ((div_le_one hvp).2 hlt.le) hvp.le
 rw [div_mul_cancel₀ u hvp.ne'] at hsc
 exact lt_of_le_of_lt hsc (mul_lt_of_lt_one_left (hΦ.2.2.2 v hvp) ((div_lt_one hvp).2 hlt))
private theorem s1_17 {n : ℕ} {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ)
 (x : Fin n → ℝ) : {r : ℝ | 0 < r ∧ ∑ i : Fin n, Φ (|x i| / r) ≤ 1}.Nonempty := by
 by_cases hn : n = 0
 · subst hn; exact ⟨1, zero_lt_one, by simp⟩
 · have hcont : ContinuousWithinAt Φ (Set.Ici 0) 0 := hΦ.2.1 0 (Set.mem_Ici.2 le_rfl)
   rw [Metric.continuousWithinAt_iff] at hcont
   obtain ⟨δ, hδp, hδ⟩ := hcont (1 / (n : ℝ)) (by positivity)
   set M : ℝ := 1 + ∑ i : Fin n, |x i|
   have hMp : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
   set r : ℝ := M / (δ / 2)
   have hrp : 0 < r := div_pos hMp (half_pos hδp)
   refine ⟨r, hrp, ?_⟩
   have hterm : ∀ i : Fin n, Φ (|x i| / r) ≤ 1 / (n : ℝ) := by
    intro i
    have hle : |x i| / r < δ := by
     have hxi : |x i| ≤ M := by
      have : |x i| ≤ ∑ j : Fin n, |x j| :=
       single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i)
      linarith
     calc |x i| / r ≤ M / r := div_le_div_of_nonneg_right hxi hrp.le
       _ = δ / 2 := by dsimp only [r]; field_simp
       _ < δ := by linarith
    have hnn_xr : 0 ≤ |x i| / r := div_nonneg (abs_nonneg _) hrp.le
    have hd := hδ (Set.mem_Ici.2 hnn_xr)
     (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_xr]; exact hle)
    rw [Real.dist_eq, hΦ.1, sub_zero, abs_of_nonneg (hΦ.2.2.2.1 _ hnn_xr)] at hd
    exact hd.le
   calc ∑ i : Fin n, Φ (|x i| / r) ≤ ∑ _i : Fin n, (1 / (n : ℝ)) :=
         sum_le_sum (fun i _ => hterm i)
     _ = 1 := by simp [Nat.cast_ne_zero.2 hn]
private theorem s1_2 {n : ℕ} {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ)
 (x : Fin n → ℝ) :
 0 ≤ orliczNorm Φ x ∧
 (orliczNorm Φ x = 0 ↔ x = 0) ∧
 orliczNorm Φ x ≤ amemiyaNorm Φ x ∧
 amemiyaNorm Φ x ≤ 2 * orliczNorm Φ x := by
 let S := {r : ℝ | 0 < r ∧ ∑ i : Fin n, Φ (|x i| / r) ≤ 1}
 let A := {r : ℝ | ∃ k : ℝ, 0 < k ∧ r = (1 + ∑ i : Fin n, Φ (k * |x i|)) / k}
 have hSne : S.Nonempty := s1_17 hΦ x
 have hSbdd : BddBelow S := ⟨0, fun r hr => hr.1.le⟩
 have hAne : A.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
 have hAbdd : BddBelow A := by
  refine ⟨0, ?_⟩; rintro _ ⟨k, hk, rfl⟩
  have hs0 : 0 ≤ ∑ i : Fin n, Φ (k * |x i|) :=
   sum_nonneg (fun i _ => hΦ.2.2.2.1 _ (mul_nonneg hk.le (abs_nonneg _)))
  exact div_nonneg (by linarith) hk.le
 have hnn : 0 ≤ orliczNorm Φ x := le_csInf hSne (fun r hr => hr.1.le)
 have hzero : orliczNorm Φ x = 0 ↔ x = 0 := by
  constructor
  · intro h0; funext i; by_contra hne
    have hxp : 0 < |x i| := abs_pos.2 hne
    obtain ⟨U, hU⟩ := Filter.tendsto_atTop_atTop.1 (s1_7 hΦ) 2
    set U' := max U 1
    have hr0 : 0 < |x i| / U' := div_pos hxp (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    obtain ⟨r, hrS, hrlt⟩ := (csInf_lt_iff hSbdd hSne).1 (h0 ▸ hr0)
    have hge : U' ≤ |x i| / r := by
     rw [le_div_iff₀ hrS.1]
     have := (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right U 1))).1 hrlt
     linarith
    have hΦ2 : 2 ≤ Φ (|x i| / r) := hU _ ((le_max_left U 1).trans hge)
    have hsum : Φ (|x i| / r) ≤ ∑ j : Fin n, Φ (|x j| / r) :=
     single_le_sum
      (fun j _ => hΦ.2.2.2.1 (|x j| / r) (div_nonneg (abs_nonneg _) hrS.1.le)) (mem_univ i)
    linarith [hrS.2]
  · rintro rfl
    refine le_antisymm ?_ hnn
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [zero_add]; exact csInf_le hSbdd ⟨hε, by simp [hΦ.1]⟩
 have hOA : orliczNorm Φ x ≤ amemiyaNorm Φ x := by
  refine le_csInf hAne ?_
  rintro _ ⟨k, hk, rfl⟩
  set M := ∑ i : Fin n, Φ (k * |x i|)
  have hM0 : 0 ≤ M := sum_nonneg (fun i _ => hΦ.2.2.2.1 _ (by positivity))
  set r := (1 + M) / k
  have hrp : 0 < r := div_pos (by linarith) hk
  refine csInf_le hSbdd ⟨hrp, ?_⟩
  have hkr : 1 / (k * r) = 1 / (1 + M) := by dsimp only [r]; rw [mul_div_cancel₀ _ hk.ne']
  have ht0 : 0 ≤ 1 / (1 + M) := by positivity
  have ht1 : 1 / (1 + M) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  calc ∑ i : Fin n, Φ (|x i| / r)
      = ∑ i : Fin n, Φ ((1 / (1 + M)) * (k * |x i|)) := by
        refine sum_congr rfl (fun i _ => ?_); congr 1
        rw [← hkr]; field_simp
    _ ≤ ∑ i : Fin n, (1 / (1 + M)) * Φ (k * |x i|) :=
        sum_le_sum (fun i _ => s1_21 hΦ ht0 ht1 (by positivity))
    _ = M / (1 + M) := by rw [← mul_sum, one_div_mul_eq_div]
    _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
 have hA2 : amemiyaNorm Φ x ≤ 2 * orliczNorm Φ x := by
  have : (1 / 2) * amemiyaNorm Φ x ≤ orliczNorm Φ x := by
   refine le_csInf hSne (fun r hr => ?_)
   have hle : amemiyaNorm Φ x ≤ (1 + ∑ i : Fin n, Φ ((1 / r) * |x i|)) / (1 / r) :=
    csInf_le hAbdd ⟨1 / r, one_div_pos.2 hr.1, rfl⟩
   have hsimp : (1 + ∑ i : Fin n, Φ ((1 / r) * |x i|)) / (1 / r) ≤ 2 * r := by
    have h1 : ∑ i : Fin n, Φ ((1 / r) * |x i|) ≤ 1 := by
     have h1eq : ∑ i : Fin n, Φ ((1 / r) * |x i|) = ∑ i : Fin n, Φ (|x i| / r) :=
      sum_congr rfl (fun i _ => by rw [one_div_mul_eq_div])
     exact h1eq.trans_le hr.2
    rw [one_div, div_inv_eq_mul]; simp_rw [one_div] at h1; nlinarith [hr.1]
   linarith
  linarith
 exact ⟨hnn, hzero, hOA, hA2⟩
private theorem s1_32 {n : ℕ} {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ)
 {x : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hle : orliczNorm Φ x ≤ r) :
 ∑ i : Fin n, Φ (|x i| / r) ≤ 1 := by
 let S := {s : ℝ | 0 < s ∧ ∑ i : Fin n, Φ (|x i| / s) ≤ 1}
 by_contra hgt
 have hlt : 1 < ∑ i : Fin n, Φ (|x i| / r) := lt_of_not_ge hgt
 have hcont : ContinuousAt (fun s : ℝ => ∑ i : Fin n, Φ (|x i| / s)) r := by
  exact tendsto_finsetSum _ (fun i _ => by
   have hg : ContinuousAt (fun s : ℝ => |x i| / s) r :=
    continuousAt_const.div continuousAt_id hr.ne'
   by_cases hxi : x i = 0
   · simp only [hxi, abs_zero, zero_div, hΦ.1]; exact continuousAt_const
   · exact (hΦ.2.1.continuousAt (Ici_mem_nhds (div_pos (abs_pos.2 hxi) hr))).comp hg)
 obtain ⟨δ, hδp, hδ⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hlt))
 set r' := r + δ / 2
 obtain ⟨s, hsS, hslt⟩ := (csInf_lt_iff ⟨0, fun s hs => hs.1.le⟩
  (s1_17 hΦ x)).1 (lt_of_le_of_lt hle (show r < r' by dsimp only [r']; linarith))
 have hr'p : 0 < r' := by dsimp only [r']; linarith
 have hs_le : ∑ i : Fin n, Φ (|x i| / r') ≤ ∑ i : Fin n, Φ (|x i| / s) :=
  sum_le_sum (fun i _ => s1_28 hΦ (Set.mem_Ici.2 (div_nonneg (abs_nonneg _) hr'p.le))
   (Set.mem_Ici.2 (div_nonneg (abs_nonneg _) hsS.1.le))
   (div_le_div_of_nonneg_left (abs_nonneg _) hsS.1 hslt.le))
 have hr'_gt : 1 < ∑ i : Fin n, Φ (|x i| / r') :=
  hδ (by rw [Real.dist_eq]; dsimp only [r']; rw [abs_of_pos (by linarith)]; linarith)
 linarith [hsS.2]
private theorem s1_16 {n : ℕ} {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ)
 (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
 orliczNorm Φ x ≤ r ↔ ∑ i : Fin n, Φ (|x i| / r) ≤ 1 :=
 ⟨s1_32 hΦ hr, fun h => csInf_le ⟨0, fun _ hs => hs.1.le⟩ ⟨hr, h⟩⟩
private theorem s1_20 {n : ℕ} {Φ : ℝ → ℝ} (hΦ : IsGenOrliczFunction Φ)
 (c : ℝ) (x : Fin n → ℝ) : orliczNorm Φ (c • x) = |c| * orliczNorm Φ x := by
 by_cases hc : c = 0
 · subst hc; simp [(s1_2 hΦ 0).2.1.2 rfl]
 · have hcp : 0 < |c| := abs_pos.2 hc
   by_cases hx : x = 0
   · subst hx; simp [(s1_2 hΦ 0).2.1.2 rfl]
   · have hxp : 0 < orliczNorm Φ x := lt_of_le_of_ne (s1_2 hΦ x).1
      (fun h => hx ((s1_2 hΦ x).2.1.1 h.symm))
     refine le_antisymm ?_ ?_
     · rw [s1_16 hΦ _ (mul_pos hcp hxp)]
       have hsum_c : ∑ i : Fin n, Φ (|(c • x) i| / (|c| * orliczNorm Φ x)) =
        ∑ i : Fin n, Φ (|x i| / orliczNorm Φ x) :=
        sum_congr rfl (fun i _ => by
         simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_mul_left _ _ hcp.ne'])
       rw [hsum_c]; exact s1_32 hΦ hxp le_rfl
     · have hcxp : 0 < orliczNorm Φ (c • x) :=
        lt_of_le_of_ne (s1_2 hΦ _).1
         (fun h => hx ((smul_eq_zero.1
          ((s1_2 hΦ _).2.1.1 h.symm)).resolve_left hc))
       rw [← le_div_iff₀' hcp, s1_16 hΦ _ (div_pos hcxp hcp)]
       have : ∑ i : Fin n, Φ (|x i| / (orliczNorm Φ (c • x) / |c|)) =
        ∑ i : Fin n, Φ (|(c • x) i| / orliczNorm Φ (c • x)) :=
        sum_congr rfl (fun i _ => by
         simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; congr 1; field_simp)
       rw [this]; exact s1_32 hΦ hcxp le_rfl

/-- Norm axioms and sharp factor-`2` comparison between the Luxemburg and Amemiya--Orlicz norms
of any nondegenerate convex Orlicz function on `ℝ^n` (`n ≥ 1`). -/
theorem orliczNorm_isNorm_and_amemiya_bounds {n : ℕ} {Φ : ℝ → ℝ} (hn : 1 ≤ n)
    (hΦ : IsOrliczFunction Φ) :
    (∀ x : Fin n → ℝ, 0 ≤ orliczNorm Φ x ∧ (orliczNorm Φ x = 0 ↔ x = 0) ∧
      orliczNorm Φ x ≤ amemiyaNorm Φ x ∧ amemiyaNorm Φ x ≤ 2 * orliczNorm Φ x) ∧
    (∀ (c : ℝ) (x : Fin n → ℝ), orliczNorm Φ (c • x) = |c| * orliczNorm Φ x) ∧
    (∀ x y : Fin n → ℝ, orliczNorm Φ (x + y) ≤ orliczNorm Φ x + orliczNorm Φ y) := by
 have _ := hn
 have hg := s1_33 hΦ
 refine ⟨fun x => s1_2 hg x, s1_20 hg, fun x y => ?_⟩
 by_cases hx : x = 0
 · subst hx; simp [(s1_2 hg 0).2.1.2 rfl]
 · by_cases hy : y = 0
   · subst hy; simp [(s1_2 hg 0).2.1.2 rfl]
   · set a := orliczNorm Φ x
     set b := orliczNorm Φ y
     have hap : 0 < a := lt_of_le_of_ne (s1_2 hg x).1
      (fun h => hx ((s1_2 hg x).2.1.1 h.symm))
     have hbp : 0 < b := lt_of_le_of_ne (s1_2 hg y).1
      (fun h => hy ((s1_2 hg y).2.1.1 h.symm))
     have hab : 0 < a + b := add_pos hap hbp
     rw [s1_16 hg _ hab]
     calc ∑ i : Fin n, Φ (|(x + y) i| / (a + b))
         ≤ ∑ i : Fin n, Φ ((a / (a + b)) * (|x i| / a) + (b / (a + b)) * (|y i| / b)) := by
           refine sum_le_sum (fun i _ => s1_28 hg (Set.mem_Ici.2 (by positivity))
             (Set.mem_Ici.2 (by positivity)) ?_)
           have h1 : (a / (a + b)) * (|x i| / a) + (b / (a + b)) * (|y i| / b) =
               (|x i| + |y i|) / (a + b) := by field_simp
           rw [h1]; exact div_le_div_of_nonneg_right (abs_add_le (x i) (y i)) hab.le
       _ ≤ ∑ i : Fin n, ((a / (a + b)) * Φ (|x i| / a) + (b / (a + b)) * Φ (|y i| / b)) :=
           sum_le_sum (fun i _ => hΦ.2.2.1.2 (Set.mem_Ici.2 (by positivity))
             (Set.mem_Ici.2 (by positivity)) (by positivity) (by positivity) (by field_simp))
       _ = (a / (a + b)) * (∑ i : Fin n, Φ (|x i| / a)) +
             (b / (a + b)) * ∑ i : Fin n, Φ (|y i| / b) := by
           rw [sum_add_distrib, ← mul_sum, ← mul_sum]
       _ ≤ (a / (a + b)) * 1 + (b / (a + b)) * 1 :=
           add_le_add (mul_le_mul_of_nonneg_left (s1_32 hg hap le_rfl) (by positivity))
             (mul_le_mul_of_nonneg_left (s1_32 hg hbp le_rfl) (by positivity))
       _ = 1 := by field_simp
private theorem s1_39 {n : ℕ} (w : STWord n) :
 stFund w 1 = 1 ∧
 (∀ m, 1 ≤ m → m ≤ n → 0 < stFund w m) ∧
 (∀ m, 1 ≤ m → m < n →
  stFund w (m + 1) = stFund w m ∨
  stFund w (m + 1) = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * stFund w m) ∧
 (∀ m₁ m₂, 1 ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ n →
  stFund w m₁ ≤ stFund w m₂ ∧
  stFund w m₂ / (m₂ : ℝ) ≤ stFund w m₁ / (m₁ : ℝ)) := by
 have hcore : stFund w 1 = 1 ∧
  (∀ m, 1 ≤ m → m ≤ n → 0 < stFund w m) ∧
  (∀ m, 1 ≤ m → m < n →
   stFund w (m + 1) = stFund w m ∨
   stFund w (m + 1) = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * stFund w m) := by
  induction w with
  | base =>
   refine ⟨rfl, fun m _ _ => by simp [stFund], fun m hm1 hmn => by omega⟩
  | @stepT k w ih =>
   have hk1 : 1 ≤ k := s1_55 w
   refine ⟨by change stFund w (min 1 k) = 1; rw [Nat.min_eq_left hk1]; exact ih.1,
    fun m hm1 hmn => ih.2.1 (min m k) (by omega) (Nat.min_le_right _ _),
    fun m hm1 hmn => ?_⟩
   change stFund w (min (m + 1) k) = stFund w (min m k) ∨
    stFund w (min (m + 1) k) = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * stFund w (min m k)
   by_cases hmk : m < k
   · rw [Nat.min_eq_left (by omega), Nat.min_eq_left hmk.le]; exact ih.2.2 m hm1 hmk
   · have hm : m = k := by omega
     subst hm; left; simp
  | @stepS k w ih =>
   have hk1 : 1 ≤ k := s1_55 w
   refine ⟨by change (if 1 ≤ k then stFund w 1 else _) = 1; rw [if_pos hk1]; exact ih.1,
    fun m hm1 hmn => ?_, fun m hm1 hmn => ?_⟩
   · change 0 < if m ≤ k then stFund w m else (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k
     split_ifs with h
     · exact ih.2.1 m hm1 h
     · exact mul_pos (by positivity) (ih.2.1 k hk1 le_rfl)
   · by_cases hmk : m < k
     · have h1 : stFund (.stepS w) (m + 1) = stFund w (m + 1) := if_pos (by omega)
       have h2 : stFund (.stepS w) m = stFund w m := if_pos hmk.le
       rw [h1, h2]; exact ih.2.2 m hm1 hmk
     · have hm : m = k := by omega
       subst hm; right
       have h1 : stFund (.stepS w) (m + 1) = (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * stFund w m :=
        if_neg (by omega)
       have h2 : stFund (.stepS w) m = stFund w m := if_pos le_rfl
       rw [h1, h2]
 refine ⟨hcore.1, hcore.2.1, hcore.2.2, fun m₁ m₂ hm1 h12 h2n => ?_⟩
 obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
 induction d with
 | zero => simp
 | succ d ih =>
  obtain ⟨ha, hb⟩ := ih (by omega) (by omega)
  set m := m₁ + d
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hm1p : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hfm : 0 < stFund w m := hcore.2.1 m (by omega) (by omega)
  rcases hcore.2.2 m (by omega) (by omega) with heq | heq
  · refine ⟨ha.trans (by rw [show m₁ + (d + 1) = m + 1 by omega, heq]), ?_⟩
    rw [show m₁ + (d + 1) = m + 1 by omega, heq]
    exact (div_le_div_of_nonneg_left hfm.le hmp (by exact_mod_cast Nat.le_succ m)).trans hb
  · rw [show m₁ + (d + 1) = m + 1 by omega, heq]
    refine ⟨ha.trans (le_mul_of_one_le_left hfm.le
     ((one_le_div hmp).2 (by exact_mod_cast Nat.le_succ m))), ?_⟩
    have : (((m + 1 : ℕ) : ℝ) / (m : ℝ)) * stFund w m / ((m + 1 : ℕ) : ℝ) =
     stFund w m / (m : ℝ) := by field_simp
    rw [this]; exact hb
private theorem s1_18 {k : ℕ} (hk : 1 ≤ k) :
 gowersStep k 0 = 0 ∧
 (∀ s : ℝ, 0 < s → 0 < gowersStep k s) ∧
 StrictMono (gowersStep k) ∧
 (∀ s₁ s₂ : ℝ, |gowersStep k s₁ - gowersStep k s₂| ≤ |s₁ - s₂|) ∧
 ConvexOn ℝ Set.univ (gowersStep k) ∧
 (∀ s : ℝ, s ≤ 1 / (k : ℝ) → gowersStep k s = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s) ∧
 (∀ s : ℝ, 1 / (k : ℝ) ≤ s →
  gowersStep k s = s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by
 have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
 have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
 have hlt1 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) < 1 :=
  (div_lt_one hk1p).2 (by exact_mod_cast Nat.lt_succ_self k)
 have hpos_r : 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hkp hk1p
 have hdiff : ∀ s : ℝ,
  (s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s =
  (s - 1 / (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by
  intro s; push_cast; field_simp; ring
 have hlow : ∀ s : ℝ, s ≤ 1 / (k : ℝ) → gowersStep k s = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s :=
  fun s hs => max_eq_left (by
   have : (s - 1 / (k : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) hk1p.le
   linarith [hdiff s])
 have hhigh : ∀ s : ℝ, 1 / (k : ℝ) ≤ s →
  gowersStep k s = s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
  fun s hs => max_eq_right (by
   have : 0 ≤ (s - 1 / (k : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
    div_nonneg (sub_nonneg.2 hs) hk1p.le
   linarith [hdiff s])
 refine ⟨by rw [hlow 0 (by positivity), mul_zero],
  fun s hs => lt_of_lt_of_le (mul_pos hpos_r hs) (le_max_left _ _),
  fun a b hab => max_lt_max (mul_lt_mul_of_pos_left hab hpos_r) (by linarith),
  fun a b => ?_, ?_, hlow, hhigh⟩
 · have h1 : |((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * a - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * b| ≤
    |a - b| := by
    rw [← mul_sub, abs_mul, abs_of_pos hpos_r]
    exact mul_le_of_le_one_left (abs_nonneg _) hlt1.le
   have h2 : |(a - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) -
    (b - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)))| ≤ |a - b| := by
    have : (a - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) -
     (b - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) = a - b := by ring
    rw [this]
   exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)
 · have hc1 : ConvexOn ℝ Set.univ (fun s : ℝ => ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; linarith⟩
   have hc2 : ConvexOn ℝ Set.univ (fun s : ℝ => s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab => by
     simp only [smul_eq_mul]
     have : a * (x - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) +
      b * (y - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) =
      a * x + b * y - (a + b) * (1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) := by ring
     rw [this, hab, one_mul]⟩
   exact hc1.sup hc2
private theorem s1_1 {n : ℕ} (w : STWord n) :
 (∀ m, 1 ≤ m → m ≤ n → ∀ u : ℝ,
  (stFund w m / (m : ℝ)) * |u| - 1 / (m : ℝ) + 1 / (n : ℝ) ≤ gowersOrlicz w u) ∧
 (∀ u : ℝ, 0 ≤ u → u ≤ 1 / stFund w n → gowersOrlicz w u = (stFund w n / (n : ℝ)) * u) ∧
 (∀ u : ℝ, 1 ≤ u → gowersOrlicz w u = gowersOrlicz w 1 + (u - 1)) ∧
 (∀ u₁ u₂ : ℝ, |gowersOrlicz w u₁ - gowersOrlicz w u₂| ≤ |u₁ - u₂|) := by
 induction w with
 | base =>
  refine ⟨fun m hm1 hmn u => ?_, fun u hu0 _ => ?_, fun u hu1 => ?_,
   fun u₁ u₂ => abs_abs_sub_abs_le u₁ u₂⟩
  · have hm : m = 1 := by omega
    subst hm; simp [gowersOrlicz, stFund]
  · simp [gowersOrlicz, stFund, abs_of_nonneg hu0]
  · simp [gowersOrlicz, abs_of_nonneg (zero_le_one.trans hu1)]
 | @stepS k w ih =>
  have hk1 : 1 ≤ k := s1_55 w
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfk : 0 < stFund w k := (s1_39 w).2.1 k hk1 le_rfl
  refine ⟨fun m hm1 hmn u => ?_, fun u hu0 hule => ?_, ih.2.2.1, ih.2.2.2⟩
  · change (stFund (.stepS w) m / (m : ℝ)) * |u| - 1 / (m : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) ≤
     gowersOrlicz w u
    by_cases hmk : m ≤ k
    · have hsm : stFund (.stepS w) m = stFund w m := if_pos hmk
      rw [hsm]
      have h1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
       one_div_le_one_div_of_le hkp (by exact_mod_cast Nat.le_succ k)
      linarith [ih.1 m hm1 hmk u]
    · have hm : m = k + 1 := by omega
      subst hm
      have hsm : stFund (.stepS w) (k + 1) = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k :=
       if_neg (by omega)
      rw [hsm]
      have hrat : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k / ((k + 1 : ℕ) : ℝ) =
       stFund w k / (k : ℝ) := by field_simp
      rw [hrat]; linarith [ih.1 k hk1 le_rfl u]
  · have hsm : stFund (.stepS w) (k + 1) = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k :=
     if_neg (by omega)
    have hrat : stFund (.stepS w) (k + 1) / ((k + 1 : ℕ) : ℝ) = stFund w k / (k : ℝ) := by
     rw [hsm]; field_simp
    have hfk_le : stFund w k ≤ stFund (.stepS w) (k + 1) := by
     rw [hsm]
     exact le_mul_of_one_le_left hfk.le ((one_le_div hkp).2 (by exact_mod_cast Nat.le_succ k))
    have hle' : u ≤ 1 / stFund w k := hule.trans (one_div_le_one_div_of_le hfk hfk_le)
    change gowersOrlicz w u = (stFund (.stepS w) (k + 1) / ((k + 1 : ℕ) : ℝ)) * u
    rw [hrat]; exact ih.2.1 u hu0 hle'
 | @stepT k w ih =>
  have hk1 : 1 ≤ k := s1_55 w
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfk : 0 < stFund w k := (s1_39 w).2.1 k hk1 le_rfl
  have hgs := s1_18 hk1
  have htel : 1 / (k : ℝ) - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
   push_cast; field_simp; ring
  refine ⟨fun m hm1 hmn u => ?_, fun u hu0 hule => ?_, fun u hu1 => ?_,
   fun u₁ u₂ => (hgs.2.2.2.1 _ _).trans (ih.2.2.2 u₁ u₂)⟩
  · change (stFund w (min m k) / (m : ℝ)) * |u| - 1 / (m : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) ≤
     gowersStep k (gowersOrlicz w u)
    by_cases hmk : m ≤ k
    · rw [Nat.min_eq_left hmk]
      have hmx : gowersOrlicz w u - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤
       gowersStep k (gowersOrlicz w u) := le_max_right _ _
      linarith [ih.1 m hm1 hmk u, htel, hmx]
    · have hm : m = k + 1 := by omega
      subst hm; rw [Nat.min_eq_right (by omega)]
      have h1 : (stFund w k / (k : ℝ)) * |u| ≤ gowersOrlicz w u := by
       linarith [ih.1 k hk1 le_rfl u]
      calc (stFund w k / ((k + 1 : ℕ) : ℝ)) * |u| - 1 / ((k + 1 : ℕ) : ℝ) +
            1 / ((k + 1 : ℕ) : ℝ)
          = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((stFund w k / (k : ℝ)) * |u|) := by
              rw [sub_add_cancel]; field_simp
        _ ≤ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * gowersOrlicz w u :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hkp.le hk1p.le)
        _ ≤ gowersStep k (gowersOrlicz w u) := le_max_left _ _
  · have hsm : stFund (.stepT w) (k + 1) = stFund w k := by
     change stFund w (min (k + 1) k) = stFund w k; simp
    rw [hsm] at hule ⊢
    have heq := ih.2.1 u hu0 hule
    have hle_k : gowersOrlicz w u ≤ 1 / (k : ℝ) := by
     rw [heq]; calc (stFund w k / (k : ℝ)) * u
      ≤ (stFund w k / (k : ℝ)) * (1 / stFund w k) :=
       mul_le_mul_of_nonneg_left hule (by positivity)
      _ = 1 / (k : ℝ) := by field_simp
    change gowersStep k (gowersOrlicz w u) = (stFund w k / ((k + 1 : ℕ) : ℝ)) * u
    rw [hgs.2.2.2.2.2.1 _ hle_k, heq]; field_simp
  · have h1ge : 1 / (k : ℝ) ≤ gowersOrlicz w 1 := by
     have := ih.1 1 le_rfl hk1 1
     rw [(s1_39 w).1] at this; norm_num at this; rw [one_div]; exact this
    have huge : 1 / (k : ℝ) ≤ gowersOrlicz w u := by
     rw [ih.2.2.1 u hu1]; exact le_add_of_le_of_nonneg h1ge (sub_nonneg.2 hu1)
    change gowersStep k (gowersOrlicz w u) = gowersStep k (gowersOrlicz w 1) + (u - 1)
    rw [hgs.2.2.2.2.2.2 _ huge, hgs.2.2.2.2.2.2 _ h1ge, ih.2.2.1 u hu1]; ring
private noncomputable def s1_59 (k : ℕ) (s t : ℝ) : ℝ :=
 s + t - 1 / (k : ℝ) + max 0 (1 - (k : ℝ) * s) * max 0 (1 - (k : ℝ) * t) / (k : ℝ)
private theorem s1_49 {k : ℕ} (hk : 1 ≤ k) (s t : ℝ) (_hs : 0 ≤ s) (_ht : 0 ≤ t) :
 s1_59 k s t ≤ s1_59 (k + 1) (gowersStep k s) t := by
 have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
 have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
 have hgs := s1_18 hk
 by_cases hsk : s ≤ 1 / (k : ℝ)
 · have hge : gowersStep k s = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s := hgs.2.2.2.2.2.1 s hsk
   have hks : 0 ≤ 1 - (k : ℝ) * s := by
    have := (le_div_iff₀ hkp).1 hsk; linarith [mul_comm s (k : ℝ)]
   have hk1g : 1 - ((k + 1 : ℕ) : ℝ) * gowersStep k s = 1 - (k : ℝ) * s := by
    rw [hge]; field_simp
   by_cases htk1 : t ≤ 1 / ((k + 1 : ℕ) : ℝ)
   · have htk : t ≤ 1 / (k : ℝ) :=
      htk1.trans (one_div_le_one_div_of_le hkp (by exact_mod_cast Nat.le_succ k))
     have hkt : 0 ≤ 1 - (k : ℝ) * t := by
      have := (le_div_iff₀ hkp).1 htk; linarith [mul_comm t (k : ℝ)]
     have hk1t : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) * t := by
      have := (le_div_iff₀ hk1p).1 htk1; linarith [mul_comm t ((k + 1 : ℕ) : ℝ)]
     dsimp only [s1_59]
     rw [hk1g, max_eq_right hks, max_eq_right hkt, max_eq_right hk1t, hge]
     have hlhs : s + t - 1 / (k : ℝ) + (1 - (k : ℝ) * s) * (1 - (k : ℝ) * t) / (k : ℝ) =
      (k : ℝ) * s * t := by field_simp; ring
     have hrhs : ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s + t - 1 / ((k + 1 : ℕ) : ℝ) +
      (1 - (k : ℝ) * s) * (1 - ((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ) =
      (k : ℝ) * s * t := by field_simp; ring
     linarith
   · have htk1' : 1 / ((k + 1 : ℕ) : ℝ) < t := lt_of_not_ge htk1
     have hk1t_neg : 1 - ((k + 1 : ℕ) : ℝ) * t ≤ 0 := by
      have := (div_lt_iff₀ hk1p).1 htk1'; linarith [mul_comm t ((k + 1 : ℕ) : ℝ)]
     by_cases htk : t ≤ 1 / (k : ℝ)
     · have hkt : 0 ≤ 1 - (k : ℝ) * t := by
        have := (le_div_iff₀ hkp).1 htk; linarith [mul_comm t (k : ℝ)]
       dsimp only [s1_59]
       rw [hk1g, max_eq_right hks, max_eq_right hkt, max_eq_left hk1t_neg, hge]
       have hsub : (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s + t - 1 / ((k + 1 : ℕ) : ℝ) +
        (1 - (k : ℝ) * s) * 0 / ((k + 1 : ℕ) : ℝ)) -
        (s + t - 1 / (k : ℝ) + (1 - (k : ℝ) * s) * (1 - (k : ℝ) * t) / (k : ℝ)) =
        (1 - (k : ℝ) * s) * (t - 1 / ((k + 1 : ℕ) : ℝ)) := by field_simp; ring
       linarith [mul_nonneg hks (sub_nonneg.2 htk1'.le)]
     · have hkt_neg : 1 - (k : ℝ) * t ≤ 0 := by
        have := (div_lt_iff₀ hkp).1 (lt_of_not_ge htk); linarith [mul_comm t (k : ℝ)]
       dsimp only [s1_59]
       rw [hk1g, max_eq_left hkt_neg, max_eq_left hk1t_neg, hge]
       simp only [mul_zero, zero_div, add_zero]
       have hsub : (((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * s + t - 1 / ((k + 1 : ℕ) : ℝ)) -
        (s + t - 1 / (k : ℝ)) = (1 - (k : ℝ) * s) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
       linarith [div_nonneg hks (mul_pos hkp hk1p).le]
 · have hsk' : 1 / (k : ℝ) ≤ s := (lt_of_not_ge hsk).le
   have hge : gowersStep k s = s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := hgs.2.2.2.2.2.2 s hsk'
   have hks_neg : 1 - (k : ℝ) * s ≤ 0 := by
    have := (div_le_iff₀ hkp).1 hsk'; linarith [mul_comm s (k : ℝ)]
   have hk1g_neg : 1 - ((k + 1 : ℕ) : ℝ) * gowersStep k s ≤ 0 := by
    rw [hge]
    have : 1 - ((k + 1 : ℕ) : ℝ) * (s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) =
     (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (1 - (k : ℝ) * s) := by push_cast; field_simp; ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hks_neg
   dsimp only [s1_59]
   rw [max_eq_left hks_neg, max_eq_left hk1g_neg, hge]
   simp only [zero_mul, zero_div, add_zero]
   have : s - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) + t - 1 / ((k + 1 : ℕ) : ℝ) =
    s + t - 1 / (k : ℝ) := by push_cast; field_simp; ring
   linarith
private theorem s1_50 (k : ℕ) (s t : ℝ) : s1_59 k s t = s1_59 k t s := by
 dsimp only [s1_59]; ring
private theorem s1_8 {n : ℕ} (w : STWord n) (u : ℝ) :
 0 ≤ gowersOrlicz w u := by
 induction w with
 | base => exact abs_nonneg u
 | stepS _ ih => exact ih
 | @stepT k w ih =>
  have hkp : (0 : ℝ) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
  exact (mul_nonneg hkp ih).trans (le_max_left _ _)
private theorem s1_11 {n : ℕ} (w : STWord n) {u v : ℝ}
 (hu : 0 ≤ u) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
 u * v ≤ gowersOrlicz w u + gowersOrlicz w.dual v := by
 have hunit : ∀ u₀ : ℝ, 0 ≤ u₀ → u₀ ≤ 1 →
  u₀ * v ≤ gowersOrlicz w u₀ + gowersOrlicz w.dual v := by
  intro u₀ hu0 hu1
  have hpot : s1_59 1 u₀ v ≤ s1_59 n (gowersOrlicz w u₀) (gowersOrlicz w.dual v) := by
   induction w with
   | base => simp [gowersOrlicz, STWord.dual, abs_of_nonneg hu0, abs_of_nonneg hv0]
   | @stepT k w ih =>
    exact ih.trans (s1_49 (s1_55 w) _ _
     (s1_8 w u₀) (s1_8 w.dual v))
   | @stepS k w ih =>
    refine ih.trans ?_
    rw [s1_50 k, s1_50 (k + 1)]
    exact s1_49 (s1_55 w) _ _
     (s1_8 w.dual v) (s1_8 w u₀)
  have hp1 : s1_59 1 u₀ v = u₀ * v := by
   dsimp only [s1_59]; norm_num
   rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have hpn : s1_59 n (gowersOrlicz w u₀) (gowersOrlicz w.dual v) ≤
   gowersOrlicz w u₀ + gowersOrlicz w.dual v := by
   have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (s1_55 w)
   have ha : max 0 (1 - (n : ℝ) * gowersOrlicz w u₀) ≤ 1 :=
    max_le zero_le_one (by linarith [mul_nonneg hnp.le (s1_8 w u₀)])
   have hb : max 0 (1 - (n : ℝ) * gowersOrlicz w.dual v) ≤ 1 :=
    max_le zero_le_one (by linarith [mul_nonneg hnp.le (s1_8 w.dual v)])
   have hprod : max 0 (1 - (n : ℝ) * gowersOrlicz w u₀) *
    max 0 (1 - (n : ℝ) * gowersOrlicz w.dual v) ≤ 1 :=
    (mul_le_mul ha hb (le_max_left _ _) zero_le_one).trans (by norm_num)
   dsimp only [s1_59]
   have := div_le_div_of_nonneg_right hprod hnp.le
   linarith
  linarith
 by_cases hu1 : u ≤ 1
 · exact hunit u hu hu1
 · have hu1' : 1 ≤ u := (lt_of_not_ge hu1).le
   have h1 := hunit 1 zero_le_one le_rfl
   have hsl := (s1_1 w).2.2.1 u hu1'
   have hmul : (u - 1) * v ≤ u - 1 := mul_le_of_le_one_right (by linarith) hv1
   linarith
private theorem s1_13 {n : ℕ} (w : STWord n) :
 (∀ ξ : ℝ, ξ < 1 / stFund w n → gowersOrliczDeriv w ξ = stFund w n / (n : ℝ)) ∧
 (∀ m, 1 ≤ m → m < n → ∀ ξ : ℝ,
  1 / stFund w (m + 1) ≤ ξ → ξ < 1 / stFund w m →
  gowersOrliczDeriv w ξ = stFund w m / (m : ℝ)) ∧
 (∀ ξ : ℝ, 1 ≤ ξ → gowersOrliczDeriv w ξ = 1) ∧
 Monotone (gowersOrliczDeriv w) := by
 have hfp := s1_39 w
 have hn1 : 1 ≤ n := s1_55 w
 have hfn : 0 < stFund w n := hfp.2.1 n hn1 le_rfl
 have h1 : ∀ ξ : ℝ, ξ < 1 / stFund w n → gowersOrliczDeriv w ξ = stFund w n / (n : ℝ) :=
  fun ξ hξ => if_pos hξ
 have h3 : ∀ ξ : ℝ, 1 ≤ ξ → gowersOrliczDeriv w ξ = 1 := fun ξ hξ => by
  have h1n : (1 : ℝ) ≤ stFund w n := by
   have := (hfp.2.2.2 1 n le_rfl hn1 le_rfl).1; rwa [hfp.1] at this
  have hge : ¬(ξ < 1 / stFund w n) := not_lt.2 ((div_le_one_of_le₀ h1n hfn.le).trans hξ)
  rw [gowersOrliczDeriv, if_neg hge, if_pos hξ]
 have h2 : ∀ m, 1 ≤ m → m < n → ∀ ξ : ℝ,
  1 / stFund w (m + 1) ≤ ξ → ξ < 1 / stFund w m →
  gowersOrliczDeriv w ξ = stFund w m / (m : ℝ) := by
  intro m hm1 hmn ξ hlo hhi
  have hge_n : ¬(ξ < 1 / stFund w n) := not_lt.2 <|
   (one_div_le_one_div_of_le (hfp.2.1 (m + 1) (by omega) hmn)
    (hfp.2.2.2 (m + 1) n (by omega) hmn le_rfl).1).trans hlo
  have h1m : (1 : ℝ) ≤ stFund w m := by
   have := (hfp.2.2.2 1 m le_rfl hm1 hmn.le).1; rwa [hfp.1] at this
  have hlt_1 : ¬(1 ≤ ξ) := not_le.2 (hhi.trans_le
   (div_le_one_of_le₀ h1m (hfp.2.1 m hm1 hmn.le).le))
  simp only [gowersOrliczDeriv, if_neg hge_n, if_neg hlt_1]
  let S := {r : ℝ | ∃ j ∈ Finset.Icc 1 (n - 1),
   1 / stFund w (j + 1) ≤ ξ ∧ r = stFund w j / (j : ℝ)}
  have hm_mem : stFund w m / (m : ℝ) ∈ S :=
   ⟨m, Finset.mem_Icc.2 ⟨hm1, by omega⟩, hlo, rfl⟩
  have hSfin : S.Finite :=
   ((Finset.Icc 1 (n - 1)).finite_toSet.image (fun j : ℕ => stFund w j / (j : ℝ))).subset
    (by rintro _ ⟨j, hj, -, rfl⟩; exact ⟨j, hj, rfl⟩)
  refine le_antisymm (csSup_le ⟨_, hm_mem⟩ ?_) (le_csSup hSfin.bddAbove hm_mem)
  rintro _ ⟨j, hj, hjlo, rfl⟩
  rw [Finset.mem_Icc] at hj
  have hmj : m ≤ j := by
   by_contra hlt
   have hj1m : j + 1 ≤ m := by omega
   have : 1 / stFund w m ≤ 1 / stFund w (j + 1) :=
    one_div_le_one_div_of_le (hfp.2.1 (j + 1) (by omega) (by omega))
     (hfp.2.2.2 (j + 1) m (by omega) hj1m hmn.le).1
   linarith
  exact (hfp.2.2.2 m j hm1 hmj (by omega)).2
 have hval_in : ∀ ξ : ℝ, 1 / stFund w n ≤ ξ → ξ < 1 →
  ∃ m, 1 ≤ m ∧ m < n ∧ 1 / stFund w (m + 1) ≤ ξ ∧ ξ < 1 / stFund w m := by
  intro ξ hlo hhi
  let A : Finset ℕ := (Finset.Icc 1 n).filter (fun j => 1 / stFund w j ≤ ξ)
  have hAne : A.Nonempty := ⟨n, mem_filter.2 ⟨mem_Icc.2 ⟨hn1, le_rfl⟩, hlo⟩⟩
  set j₀ := A.min' hAne
  have hj₀A : j₀ ∈ A := min'_mem A hAne
  have hj₀I : 1 ≤ j₀ ∧ j₀ ≤ n := mem_Icc.1 (mem_filter.1 hj₀A).1
  have hj₀ne1 : j₀ ≠ 1 := by
   intro h; have := (mem_filter.1 hj₀A).2; rw [h, hfp.1, one_div_one] at this; linarith
  refine ⟨j₀ - 1, by omega, by omega, by simpa [show j₀ - 1 + 1 = j₀ by omega] using
   (mem_filter.1 hj₀A).2, ?_⟩
  by_contra hge
  have hmem : j₀ - 1 ∈ A :=
   mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, le_of_not_gt hge⟩
  have := min'_le A (j₀ - 1) hmem
  omega
 refine ⟨h1, h2, h3, fun ξ₁ ξ₂ h12 => ?_⟩
 by_cases c1 : ξ₁ < 1 / stFund w n
 · rw [h1 ξ₁ c1]
   by_cases c2 : ξ₂ < 1 / stFund w n
   · rw [h1 ξ₂ c2]
   · by_cases c2' : 1 ≤ ξ₂
     · rw [h3 ξ₂ c2']
       simpa [hfp.1] using (hfp.2.2.2 1 n le_rfl hn1 le_rfl).2
     · obtain ⟨m, hm1, hmn, hlo, hhi⟩ := hval_in ξ₂ (not_lt.1 c2) (not_le.1 c2')
       rw [h2 m hm1 hmn ξ₂ hlo hhi]; exact (hfp.2.2.2 m n hm1 hmn.le le_rfl).2
 · by_cases c1' : 1 ≤ ξ₁
   · rw [h3 ξ₁ c1', h3 ξ₂ (c1'.trans h12)]
   · obtain ⟨m₁, hm11, hmn1, hlo1, hhi1⟩ := hval_in ξ₁ (not_lt.1 c1) (not_le.1 c1')
     rw [h2 m₁ hm11 hmn1 ξ₁ hlo1 hhi1]
     by_cases c2' : 1 ≤ ξ₂
     · rw [h3 ξ₂ c2']
       simpa [hfp.1] using (hfp.2.2.2 1 m₁ le_rfl hm11 hmn1.le).2
     · obtain ⟨m₂, hm12, hmn2, hlo2, hhi2⟩ :=
        hval_in ξ₂ ((not_lt.1 c1).trans h12) (not_le.1 c2')
       rw [h2 m₂ hm12 hmn2 ξ₂ hlo2 hhi2]
       have hm21 : m₂ ≤ m₁ := by
        by_contra hlt
        have : 1 / stFund w (m₂ + 1) ≤ 1 / stFund w m₁ :=
         one_div_le_one_div_of_le (hfp.2.1 m₁ hm11 hmn1.le)
          (hfp.2.2.2 m₁ (m₂ + 1) hm11 (by omega) (by omega)).1
        have : m₁ + 1 ≤ m₂ := by omega
        have hle_f : 1 / stFund w m₂ ≤ 1 / stFund w (m₁ + 1) :=
         one_div_le_one_div_of_le (hfp.2.1 (m₁ + 1) (by omega) hmn1)
          (hfp.2.2.2 (m₁ + 1) m₂ (by omega) this hmn2.le).1
        linarith
       exact (hfp.2.2.2 m₂ m₁ hm12 hm21 hmn1.le).2
private theorem s1_3 {n : ℕ} (w : STWord n) (u : ℝ) :
 gowersOrlicz w u = ∫ ξ in (0 : ℝ)..|u|, gowersOrliczDeriv w ξ := by
 set x := |u|
 have hx0 : 0 ≤ x := abs_nonneg u
 have heven : gowersOrlicz w u = gowersOrlicz w x := by
  induction w with
  | base => simp [gowersOrlicz, x]
  | stepS _ ih => exact ih
  | stepT _ ih => change gowersStep _ _ = gowersStep _ _; rw [ih]
 rw [heven]
 have hx_nn : 0 ≤ x := abs_nonneg u
 clear heven; generalize x = y at hx_nn ⊢; revert y
 induction w with
 | base =>
  intro x hx0
  have hcon : ∀ ξ : ℝ, gowersOrliczDeriv .base ξ = 1 := fun ξ => by
   simp only [gowersOrliczDeriv, stFund, Nat.cast_one, div_one]
   split_ifs with h1 h2
   · rfl
   · rfl
   · exact absurd (not_lt.1 h1) h2
  simp [gowersOrlicz, abs_of_nonneg hx0, hcon]
 | @stepS k w ih =>
  intro x hx0
  have hk1 : 1 ≤ k := s1_55 w
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hfk : 0 < stFund w k := (s1_39 w).2.1 k hk1 le_rfl
  have hdeq : gowersOrliczDeriv (.stepS w) = gowersOrliczDeriv w := by
   have hd1 := s1_13 (.stepS w)
   have hd0 := s1_13 w
   have hfk1 : stFund (.stepS w) (k + 1) = (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * stFund w k :=
    if_neg (by omega)
   have hrat : stFund (.stepS w) (k + 1) / ((k + 1 : ℕ) : ℝ) = stFund w k / (k : ℝ) := by
    rw [hfk1]; field_simp
   have hfm : ∀ m, 1 ≤ m → m ≤ k → stFund (.stepS w) m = stFund w m :=
    fun m _ hm => if_pos hm
   funext ξ
   by_cases c1 : ξ < 1 / stFund (.stepS w) (k + 1)
   · have hfk_le : stFund w k ≤ stFund (.stepS w) (k + 1) := by
      rw [hfk1]
      exact le_mul_of_one_le_left hfk.le ((one_le_div hkp).2 (by exact_mod_cast Nat.le_succ k))
     have c1' : ξ < 1 / stFund w k := c1.trans_le (one_div_le_one_div_of_le hfk hfk_le)
     rw [hd1.1 ξ c1, hd0.1 ξ c1', hrat]
   · by_cases c2 : ξ < 1 / stFund w k
     · rw [hd1.2.1 k hk1 (Nat.lt_succ_self k) ξ (not_lt.1 c1) (by rwa [hfm k hk1 le_rfl]),
        hfm k hk1 le_rfl, hd0.1 ξ c2]
     · by_cases c3 : 1 ≤ ξ
       · rw [hd1.2.2.1 ξ c3, hd0.2.2.1 ξ c3]
       · let A : Finset ℕ := (Finset.Icc 1 k).filter (fun j => 1 / stFund w j ≤ ξ)
         have hAne : A.Nonempty := ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨hk1, le_rfl⟩, not_lt.1 c2⟩⟩
         set j₀ := A.min' hAne
         have hj₀ := min'_mem A hAne
         have hj₀I := mem_Icc.1 (mem_filter.1 hj₀).1
         have hj1 : j₀ ≠ 1 := fun h => by
          have : 1 / stFund w j₀ ≤ ξ := (mem_filter.1 hj₀).2
          rw [h, (s1_39 w).1, one_div_one] at this
          exact c3 this
         have hlo : 1 / stFund w j₀ ≤ ξ := (mem_filter.1 hj₀).2
         have hhi : ξ < 1 / stFund w (j₀ - 1) := by
          by_contra hge
          have := min'_le A (j₀ - 1)
           (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, le_of_not_gt hge⟩)
          omega
         have heqj : j₀ - 1 + 1 = j₀ := by omega
         have hlo' : 1 / stFund w (j₀ - 1 + 1) ≤ ξ :=
          congrArg (fun t => 1 / stFund w t ≤ ξ) heqj.symm ▸ hlo
         rw [hd0.2.1 (j₀ - 1) (by omega) (by omega) ξ hlo' hhi,
          hd1.2.1 (j₀ - 1) (by omega) (by omega) ξ
           (by rw [heqj, hfm j₀ (by omega) hj₀I.2]; exact hlo)
           (by rw [hfm (j₀ - 1) (by omega) (by omega)]; exact hhi),
          hfm (j₀ - 1) (by omega) (by omega)]
  change gowersOrlicz w x = ∫ ξ in (0 : ℝ)..x, gowersOrliczDeriv (.stepS w) ξ
  rw [hdeq]; exact ih x hx0
 | @stepT k w ih =>
  intro x hx0
  have hk1 : 1 ≤ k := s1_55 w
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfk : 0 < stFund w k := (s1_39 w).2.1 k hk1 le_rfl
  have hgs := s1_18 hk1
  have hd1 := s1_13 (.stepT w)
  have hd0 := s1_13 w
  have hfk1 : stFund (.stepT w) (k + 1) = stFund w k := by
   change stFund w (min (k + 1) k) = stFund w k; simp
  have hfm : ∀ m, 1 ≤ m → m ≤ k → stFund (.stepT w) m = stFund w m := fun m _ hm => by
   change stFund w (min m k) = stFund w m; rw [Nat.min_eq_left hm]
  set b := 1 / stFund w k
  have hbp : 0 < b := one_div_pos.2 hfk
  have hdeq_above : ∀ ξ : ℝ, b ≤ ξ → gowersOrliczDeriv (.stepT w) ξ = gowersOrliczDeriv w ξ := by
   intro ξ hξ
   by_cases c3 : 1 ≤ ξ
   · rw [hd1.2.2.1 ξ c3, hd0.2.2.1 ξ c3]
   · let A : Finset ℕ := (Finset.Icc 1 k).filter (fun j => 1 / stFund w j ≤ ξ)
     have hAne : A.Nonempty := ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨hk1, le_rfl⟩, hξ⟩⟩
     set j₀ := A.min' hAne
     have hj₀A := min'_mem A hAne
     have hj₀I := mem_Icc.1 (mem_filter.1 hj₀A).1
     have hj₀1 : j₀ ≠ 1 := fun h => by
      have : 1 / stFund w j₀ ≤ ξ := (mem_filter.1 hj₀A).2
      rw [h, (s1_39 w).1, one_div_one] at this
      exact c3 this
     have hlo : 1 / stFund w j₀ ≤ ξ := (mem_filter.1 hj₀A).2
     have hhi : ξ < 1 / stFund w (j₀ - 1) := by
      by_contra hge
      have := min'_le A (j₀ - 1)
       (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, le_of_not_gt hge⟩)
      omega
     have hm1 : 1 ≤ j₀ - 1 := by omega
     have hmk : j₀ - 1 < k := by omega
     have heq_j : j₀ - 1 + 1 = j₀ := by omega
     have hlo' : 1 / stFund w (j₀ - 1 + 1) ≤ ξ :=
      congrArg (fun t => 1 / stFund w t ≤ ξ) heq_j.symm ▸ hlo
     rw [hd0.2.1 (j₀ - 1) hm1 hmk ξ hlo' hhi,
      hd1.2.1 (j₀ - 1) hm1 (by omega) ξ
       (by rw [heq_j, hfm j₀ (by omega) hj₀I.2]; exact hlo)
       (by rw [hfm (j₀ - 1) hm1 hmk.le]; exact hhi),
      hfm (j₀ - 1) hm1 hmk.le]
  by_cases hxb : x ≤ b
  · have hxb' : x ≤ 1 / stFund (.stepT w) (k + 1) := by rw [hfk1]; exact hxb
    have hsm := (s1_1 (.stepT w)).2.1 x hx0 hxb'
    rw [hfk1] at hsm; rw [hsm]
    have hcon : Set.EqOn (gowersOrliczDeriv (.stepT w))
     (fun _ => stFund w k / ((k + 1 : ℕ) : ℝ)) (Set.Ico 0 x) :=
     fun ξ hξ => by rw [hd1.1 ξ (hfk1.symm ▸ lt_of_lt_of_le hξ.2 hxb), hfk1]
    have hint : ∫ ξ in (0 : ℝ)..x, gowersOrliczDeriv (.stepT w) ξ =
     ∫ _ξ in (0 : ℝ)..x, stFund w k / ((k + 1 : ℕ) : ℝ) := by
     rw [intervalIntegral.integral_of_le hx0, intervalIntegral.integral_of_le hx0,
      ← MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← MeasureTheory.integral_Ico_eq_integral_Ioc]
     exact MeasureTheory.setIntegral_congr_fun measurableSet_Ico (fun ξ hξ => hcon hξ)
    rw [hint]; simp; ring
  · have hbx : b ≤ x := (lt_of_not_ge hxb).le
    have hFb : gowersOrlicz w b = 1 / (k : ℝ) := by
     rw [(s1_1 w).2.1 b hbp.le le_rfl]
     dsimp only [b]; field_simp
    have hFx_ge : 1 / (k : ℝ) ≤ gowersOrlicz w x := by
     rw [← hFb, ih b hbp.le, ih x hx0]
     rw [← intervalIntegral.integral_add_adjacent_intervals
      (hd0.2.2.2.intervalIntegrable (a := 0) (b := b))
      (hd0.2.2.2.intervalIntegrable (a := b) (b := x))]
     have hpos_int : 0 ≤ ∫ ξ in b..x, gowersOrliczDeriv w ξ :=
      intervalIntegral.integral_nonneg hbx (fun ξ hξ =>
       (show 0 ≤ stFund w k / (k : ℝ) by positivity).trans <| by
        have := hd0.2.2.2 (show (0 : ℝ) ≤ ξ from hbp.le.trans hξ.1)
        rwa [hd0.1 0 hbp] at this)
     linarith
    change gowersStep k (gowersOrlicz w x) =
     ∫ ξ in (0 : ℝ)..x, gowersOrliczDeriv (.stepT w) ξ
    rw [hgs.2.2.2.2.2.2 _ hFx_ge, ih x hx0,
     ← intervalIntegral.integral_add_adjacent_intervals
      (hd0.2.2.2.intervalIntegrable (a := 0) (b := b))
      (hd0.2.2.2.intervalIntegrable (a := b) (b := x)),
     ← intervalIntegral.integral_add_adjacent_intervals
      (hd1.2.2.2.intervalIntegrable (a := 0) (b := b))
      (hd1.2.2.2.intervalIntegrable (a := b) (b := x))]
    have hib0 : ∫ ξ in (0 : ℝ)..b, gowersOrliczDeriv w ξ = 1 / (k : ℝ) := by
     rw [← ih b hbp.le, hFb]
    have hib1 : ∫ ξ in (0 : ℝ)..b, gowersOrliczDeriv (.stepT w) ξ = 1 / ((k + 1 : ℕ) : ℝ) := by
     rw [intervalIntegral.integral_of_le hbp.le, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
     have : ∫ ξ in Set.Ico 0 b, gowersOrliczDeriv (.stepT w) ξ =
      ∫ _ξ in Set.Ico 0 b, stFund w k / ((k + 1 : ℕ) : ℝ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ico
       (fun ξ hξ => by rw [hd1.1 ξ (hfk1.symm ▸ hξ.2), hfk1])
     rw [this, MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hbp.le]
     simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
     dsimp only [b]; field_simp
    have hiab : ∫ ξ in b..x, gowersOrliczDeriv (.stepT w) ξ =
     ∫ ξ in b..x, gowersOrliczDeriv w ξ :=
     intervalIntegral.integral_congr (fun ξ hξ => by
      rw [Set.uIcc_of_le hbx] at hξ; exact hdeq_above ξ hξ.1)
    rw [hib0, hib1, hiab]
    have : 1 / (k : ℝ) - 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) = 1 / ((k + 1 : ℕ) : ℝ) := by
     push_cast; field_simp; ring
    linarith

/-- Structure of the canonical Gowers--Orlicz function `gowersOrlicz w`: nondegenerate global
convexity, strict monotonicity, integral representation depending solely on `stFund w`, Fenchel
minorant lower bound, and the dual Young inequality `u v ≤ F_w(u) + F_{w.dual}(v)` for `v ≤ 1`. -/
theorem gowersOrlicz_structure_and_young {n : ℕ} (w : STWord n) :
    IsOrliczFunction (gowersOrlicz w) ∧
    (∀ u : ℝ, gowersOrlicz w (-u) = gowersOrlicz w u) ∧
    Continuous (gowersOrlicz w) ∧
    ConvexOn ℝ Set.univ (gowersOrlicz w) ∧
    StrictMonoOn (gowersOrlicz w) (Set.Ici 0) ∧
    (∀ u : ℝ, gowersOrlicz w u = ∫ ξ in (0 : ℝ)..|u|, gowersOrliczDeriv w ξ) ∧
    (∀ u : ℝ, fenchelMinorant w u ≤ gowersOrlicz w u) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ 1 →
      u * v ≤ gowersOrlicz w u + gowersOrlicz w.dual v) := by
 have hcore : gowersOrlicz w 0 = 0 ∧
  (∀ u : ℝ, gowersOrlicz w (-u) = gowersOrlicz w u) ∧
  ConvexOn ℝ Set.univ (gowersOrlicz w) ∧
  StrictMonoOn (gowersOrlicz w) (Set.Ici 0) := by
  induction w with
  | base =>
   have hcabs : ConvexOn ℝ Set.univ (fun u : ℝ => |u|) :=
    ⟨convex_univ, fun u _ v _ a b ha hb _ => (abs_add_le _ _).trans_eq
     (by simp only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
   refine ⟨abs_zero, abs_neg, hcabs, fun a ha b hb hab => ?_⟩
   rwa [show gowersOrlicz .base a = a from abs_of_nonneg ha,
    show gowersOrlicz .base b = b from abs_of_nonneg hb]
  | stepS _ ih => exact ih
  | @stepT k w ih =>
   have hgs := s1_18 (s1_55 w)
   refine ⟨by change gowersStep k (gowersOrlicz w 0) = 0; rw [ih.1, hgs.1],
    fun u => by change gowersStep k _ = gowersStep k _; rw [ih.2.1],
    ⟨convex_univ, fun x hx y hy a b ha hb hab =>
     (hgs.2.2.1.monotone (ih.2.2.1.2 hx hy ha hb hab)).trans
      (hgs.2.2.2.2.1.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)⟩,
    fun a ha b hb hab => hgs.2.2.1 (ih.2.2.2 ha hb hab)⟩
 have hcont : Continuous (gowersOrlicz w) := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε, hε, fun y hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  exact lt_of_le_of_lt ((s1_1 w).2.2.2 y x) hxy
 have hpos : ∀ u : ℝ, 0 < u → 0 < gowersOrlicz w u := fun u hu => by
  have := hcore.2.2.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hu.le) hu
  rwa [hcore.1] at this
 have horl : IsOrliczFunction (gowersOrlicz w) :=
  ⟨hcore.1, hcont.continuousOn, hcore.2.2.1.subset (Set.subset_univ _) (convex_Ici 0), hpos⟩
 have hmin : ∀ u : ℝ, fenchelMinorant w u ≤ gowersOrlicz w u := by
  intro u
  have hsm := (s1_1 w).1
  have hn1 : 1 ≤ n := s1_55 w
  have hnp : (0 : ℝ) < (1 / (n : ℝ)) := by positivity
  refine csSup_le ⟨_, Set.mem_insert _ _⟩ ?_
  rintro _ (rfl | ⟨m, hm, rfl⟩)
  · linarith [hsm n hn1 le_rfl u]
  · rw [mem_Icc] at hm
    have : (stFund w m * |u| - 1) / (m : ℝ) = (stFund w m / (m : ℝ)) * |u| - 1 / (m : ℝ) := by
     ring
    rw [this]; linarith [hsm m hm.1 hm.2 u]
 exact ⟨horl, hcore.2.1, hcont, hcore.2.2.1, hcore.2.2.2,
  s1_3 w, hmin,
  fun u v hu hv0 hv1 => s1_11 w hu hv0 hv1⟩
private theorem s1_4 {n : ℕ} (w : STWord n) {x : Fin n → ℝ}
 (hx : stNorm w x ≤ 1) : ∑ i : Fin n, gowersOrlicz w |x i| ≤ 1 := by
 induction w with
 | base =>
  simp only [Fin.sum_univ_one, gowersOrlicz, abs_abs]
  exact hx
 | @stepS k w ih =>
  obtain ⟨hk1, hsym⟩ := stNorm_isOneSymmetricNorm w
  obtain ⟨hxeq, hγ0, hsum⟩ := opS_eq_waterFill hk1 hsym x
  have hwx : stNorm w (waterFill x) ≤ 1 := hxeq ▸ hx
  have hih : ∑ i : Fin k, gowersOrlicz w |waterFill x i| ≤ 1 := ih hwx
  have horl := s1_33 (gowersOrlicz_structure_and_young w).1
  set a := descRearr x
  set γ := waterFillLevel x
  change ∑ j : Fin (k + 1), gowersOrlicz w |x j| ≤ 1
  rw [← s1_10 (gowersOrlicz w) x]
  have hw_nn : ∀ i : Fin k, |waterFill x i| = max (a i.castSucc) γ := fun i =>
   abs_of_nonneg (hγ0.trans (le_max_right _ _))
  simp_rw [hw_nn] at hih
  by_cases hγz : γ = 0
  · have han0 : a (Fin.last k) = 0 := by
     have hs := hsum; rw [← s1_30 x, Fin.sum_univ_castSucc] at hs
     have : ∑ i : Fin k, waterFill x i = ∑ i : Fin k, a i.castSucc :=
      sum_congr rfl (fun i _ => by
       change max (a i.castSucc) γ = a i.castSucc
       rw [hγz]; exact max_eq_left (s1_15 x _))
     linarith
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin k, gowersOrlicz w (a i.castSucc)) + gowersOrlicz w (a (Fin.last k)) ≤ 1
    rw [han0, horl.1, add_zero]
    have : ∑ i : Fin k, gowersOrlicz w (max (a i.castSucc) γ) =
     ∑ i : Fin k, gowersOrlicz w (a i.castSucc) :=
     sum_congr rfl (fun i _ => by rw [hγz, max_eq_left (s1_15 x _)])
    linarith
  · have hγp : 0 < γ := lt_of_le_of_ne hγ0 (Ne.symm hγz)
    have han_le : a (Fin.last k) ≤ γ := by
     rcases (s1_24 hk1 x).2.2 with ⟨hz, -⟩ | ⟨hle, -⟩
     · exact absurd hz hγz
     · exact hle
    have hterm : ∀ i : Fin k,
     gowersOrlicz w (a i.castSucc) - gowersOrlicz w (max (a i.castSucc) γ) ≤
      (gowersOrlicz w γ / γ) * (a i.castSucc - max (a i.castSucc) γ) := by
     intro i
     by_cases hai : a i.castSucc ≤ γ
     · rw [max_eq_right hai]
       have hsc := s1_21 horl
        (div_nonneg (s1_15 x _) hγp.le) ((div_le_one hγp).2 hai) hγp.le
       rw [div_mul_cancel₀ _ hγp.ne'] at hsc
       have : (gowersOrlicz w γ / γ) * (a i.castSucc - γ) =
        (a i.castSucc / γ) * gowersOrlicz w γ - gowersOrlicz w γ := by field_simp
       linarith
     · rw [max_eq_left (le_of_not_ge hai)]; simp
    have hlast : gowersOrlicz w (a (Fin.last k)) ≤
     (gowersOrlicz w γ / γ) * a (Fin.last k) := by
     have hsc := s1_21 horl
      (div_nonneg (s1_15 x _) hγp.le) ((div_le_one hγp).2 han_le) hγp.le
     rw [div_mul_cancel₀ _ hγp.ne'] at hsc
     linarith [show (gowersOrlicz w γ / γ) * a (Fin.last k) =
      (a (Fin.last k) / γ) * gowersOrlicz w γ by ring]
    have hbal : (∑ i : Fin k, (a i.castSucc - max (a i.castSucc) γ)) + a (Fin.last k) = 0 := by
     have hs := hsum; rw [← s1_30 x, Fin.sum_univ_castSucc] at hs
     rw [sum_sub_distrib]; dsimp only [waterFill] at hs; linarith
    have hsum_t := sum_le_sum (s := univ) (fun i _ => hterm i)
    rw [sum_sub_distrib, ← mul_sum] at hsum_t
    rw [Fin.sum_univ_castSucc]
    have : (gowersOrlicz w γ / γ) * (∑ i : Fin k, (a i.castSucc - max (a i.castSucc) γ)) +
     (gowersOrlicz w γ / γ) * a (Fin.last k) = 0 := by rw [← mul_add, hbal, mul_zero]
    linarith
 | @stepT k w ih =>
  obtain ⟨hk1, hsym⟩ := stNorm_isOneSymmetricNorm w
  have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hx' : stNorm w (fun i : Fin k => descRearr x i.castSucc) ≤ 1 := by
   rwa [← s1_19 hsym]
  have hih : ∑ i : Fin k, gowersOrlicz w (descRearr x i.castSucc) ≤ 1 := by
   simpa [abs_of_nonneg (s1_15 x _)] using ih hx'
  have hmono := s1_28 (s1_33 (gowersOrlicz_structure_and_young w).1)
  set α : ℝ := gowersOrlicz w (descRearr x (Fin.last k))
  have hα0 : 0 ≤ α := s1_8 w _
  have hα_le : ∀ i : Fin k, α ≤ gowersOrlicz w (descRearr x i.castSucc) := fun i =>
   hmono (Set.mem_Ici.2 (s1_15 x _)) (Set.mem_Ici.2 (s1_15 x _))
    (s1_25 x (Fin.le_last _))
  have hα_bound : α ≤ 1 / (k : ℝ) := by
   rw [le_div_iff₀ hkp]
   calc α * (k : ℝ) = ∑ _i : Fin k, α := by simp [mul_comm]
     _ ≤ ∑ i : Fin k, gowersOrlicz w (descRearr x i.castSucc) :=
         sum_le_sum (fun i _ => hα_le i)
     _ ≤ 1 := hih
  have hgs := s1_18 hk1
  have hlast : gowersStep k α = ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * α :=
   hgs.2.2.2.2.2.1 α hα_bound
  have hstep : ∀ i : Fin k,
   gowersStep k (gowersOrlicz w (descRearr x i.castSucc)) ≤
    gowersOrlicz w (descRearr x i.castSucc) - α / ((k + 1 : ℕ) : ℝ) := by
   intro i
   set si := gowersOrlicz w (descRearr x i.castSucc)
   refine max_le ?_ ?_
   · have : si - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * si = si / ((k + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
     have := div_le_div_of_nonneg_right (hα_le i) hk1p.le
     linarith
   · have : α / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      have := div_le_div_of_nonneg_right hα_bound hk1p.le
      rwa [div_div] at this
     linarith
  change ∑ j : Fin (k + 1), gowersStep k (gowersOrlicz w |x j|) ≤ 1
  rw [← s1_10 (fun t => gowersStep k (gowersOrlicz w t)) x,
   Fin.sum_univ_castSucc]
  calc (∑ i : Fin k, gowersStep k (gowersOrlicz w (descRearr x i.castSucc))) + gowersStep k α
      ≤ (∑ i : Fin k, (gowersOrlicz w (descRearr x i.castSucc) - α / ((k + 1 : ℕ) : ℝ))) +
          ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * α :=
        add_le_add (sum_le_sum fun i _ => hstep i) hlast.le
    _ = ∑ i : Fin k, gowersOrlicz w (descRearr x i.castSucc) := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 := hih
private theorem s1_5 {n : ℕ} (w : STWord n) (x : Fin n → ℝ) :
 stNorm w x ≤ 1 + ∑ i : Fin n, gowersOrlicz w |x i| := by
 have hsym := (stNorm_isOneSymmetricNorm w).2
 have hsym_d := (stNorm_isOneSymmetricNorm w.dual).2
 rw [← s1_58 hsym, (stNorm_dual_and_fundamental w).1]
 refine csSup_le (s1_56 hsym_d x) ?_
 rintro _ ⟨y, hy, rfl⟩
 have hymod : ∑ i : Fin n, gowersOrlicz w.dual |y i| ≤ 1 := s1_4 w.dual hy
 have hy1 : ∀ i : Fin n, |y i| ≤ 1 := fun i => (s1_40 hsym_d y i).trans hy
 calc ∑ i : Fin n, y i * x i
     ≤ ∑ i : Fin n, |x i| * |y i| :=
       sum_le_sum (fun i _ => by rw [mul_comm, ← abs_mul]; exact le_abs_self _)
   _ ≤ ∑ i : Fin n, (gowersOrlicz w |x i| + gowersOrlicz w.dual |y i|) :=
       sum_le_sum (fun i _ => s1_11 w (abs_nonneg _) (abs_nonneg _) (hy1 i))
   _ = (∑ i : Fin n, gowersOrlicz w |x i|) + ∑ i : Fin n, gowersOrlicz w.dual |y i| :=
       sum_add_distrib
   _ ≤ 1 + ∑ i : Fin n, gowersOrlicz w |x i| := by linarith

/-- Discrete Luxemburg--Gowers--Amemiya sandwich: every discrete Gowers ST-space norm sits
directly between the Luxemburg norm and the Amemiya--Orlicz norm of its canonical convex Orlicz
function `gowersOrlicz w`, with universal ratio at most `2`. -/
theorem stSpace_luxemburg_amemiya_sandwich {n : ℕ} (w : STWord n) (x : Fin n → ℝ) :
    orliczNorm (gowersOrlicz w) x ≤ stNorm w x ∧
    stNorm w x ≤ amemiyaNorm (gowersOrlicz w) x ∧
    amemiyaNorm (gowersOrlicz w) x ≤ 2 * orliczNorm (gowersOrlicz w) x := by
 have horl := (gowersOrlicz_structure_and_young w).1
 have hg := s1_33 horl
 have hsym := (stNorm_isOneSymmetricNorm w).2
 refine ⟨?_, ?_, (s1_2 hg x).2.2.2⟩
 · by_cases hx : x = 0
   · subst hx; rw [s1_54 hsym, (s1_2 hg 0).2.1.2 rfl]
   · have hxp : 0 < stNorm w x :=
      lt_of_le_of_ne (hsym.1 x) (fun h => hx ((hsym.2.1 x).1 h.symm))
     rw [s1_16 hg x hxp]
     have h1 : stNorm w ((1 / stNorm w x) • x) ≤ 1 := by
      rw [hsym.2.2.1, abs_of_pos (one_div_pos.2 hxp), one_div_mul_cancel hxp.ne']
     have hmod := s1_4 w h1
     have heq : ∑ i : Fin n, gowersOrlicz w (|((1 / stNorm w x) • x) i|) =
      ∑ i : Fin n, gowersOrlicz w (|x i| / stNorm w x) :=
      sum_congr rfl (fun i _ => by
       congr 1; rw [Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div, abs_div, abs_of_pos hxp])
     rwa [heq] at hmod
 · refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
   rintro _ ⟨k, hk, rfl⟩
   rw [le_div_iff₀ hk, mul_comm]
   have := s1_5 w (k • x)
   rw [hsym.2.2.1, abs_of_pos hk] at this
   simpa [abs_mul, abs_of_pos hk] using this

/-- Sharp universal factor-`2` Orlicz renorming theorem for all discrete Gowers ST-spaces. -/
theorem mathoverflow_279708_sharp_two (n : ℕ) (ν : (Fin n → ℝ) → ℝ) (h : IsSTSpace n ν) :
    ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
      ∀ x : Fin n → ℝ, orliczNorm Φ x ≤ ν x ∧ ν x ≤ 2 * orliczNorm Φ x := by
 obtain ⟨w, rfl⟩ := (isSTSpace_iff_stWord n ν).1 h
 refine ⟨gowersOrlicz w, (gowersOrlicz_structure_and_young w).1, fun x => ?_⟩
 obtain ⟨h1, h2, h3⟩ := stSpace_luxemburg_amemiya_sandwich w x
 exact ⟨h1, h2.trans h3⟩

/-- Affirmative resolution of MathOverflow 279708 and Gowers (1999, Section 7(A), p. 107):
all discrete ST-spaces are uniform small-constant renormings of Orlicz spaces. -/
theorem mathoverflow_279708 :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
        ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
          ∀ x : Fin n → ℝ,
            orliczNorm Φ x ≤ ν x ∧ ν x ≤ C * orliczNorm Φ x :=
 ⟨2, by norm_num, mathoverflow_279708_sharp_two⟩
private theorem s1_45 (b : ℕ) {n : ℕ} (w : STWord n) (m : ℕ) (hm : 1 ≤ m) :
 stFund (iterT b w) m = stFund w (min m n) := by
 induction b generalizing m with
 | zero =>
  by_cases hmn : m ≤ n
  · rw [Nat.min_eq_left hmn]; rfl
  · have hcap : ∀ {k : ℕ} (v : STWord k) (r : ℕ), k ≤ r → stFund v r = stFund v k := by
     intro k v; induction v with
     | base => intro r _; rfl
     | @stepT j u _ =>
      intro r hr; change stFund u (min r j) = stFund u (min (j + 1) j)
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
     | @stepS j u _ =>
      intro r hr; change (if r ≤ j then _ else _) = (if j + 1 ≤ j then _ else _)
      rw [if_neg (by omega), if_neg (by omega)]
    rw [Nat.min_eq_right (by omega)]; exact hcap w m (by omega)
 | succ b ih =>
  change stFund (iterT b w) (min m (n + b)) = stFund w (min m n)
  by_cases h : m ≤ n + b
  · rw [Nat.min_eq_left h, ih m hm]
  · rw [Nat.min_eq_right (by omega), ih (n + b) (by linarith [s1_55 w]),
     Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
private theorem s1_43 (a : ℕ) {n : ℕ} (w : STWord n) (m : ℕ) (hm1 : 1 ≤ m)
 (hmn : m ≤ n + a) :
 stFund (iterS a w) m =
  if m ≤ n then stFund w m else ((m : ℝ) / (n : ℝ)) * stFund w n := by
 induction a generalizing m with
 | zero => rw [if_pos (show m ≤ n by omega)]; rfl
 | succ a ih =>
  have hn1 : 1 ≤ n := s1_55 w
  have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hnap : (0 : ℝ) < ((n + a : ℕ) : ℝ) := by positivity
  change (if m ≤ n + a then stFund (iterS a w) m
   else (((n + a + 1 : ℕ) : ℝ) / ((n + a : ℕ) : ℝ)) * stFund (iterS a w) (n + a)) = _
  by_cases hma : m ≤ n + a
  · rw [if_pos hma, ih m hm1 hma]
  · have hm : m = n + a + 1 := by omega
    rw [if_neg hma, ih (n + a) (by omega) le_rfl, if_neg (show ¬(m ≤ n) by omega), hm]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [if_neg (by omega)]; field_simp
private theorem s1_42 (a : ℕ) {n : ℕ} (w : STWord n) :
 (iterS a w).dual = iterT a w.dual := by
 induction a with
 | zero => rfl
 | succ a ih => change STWord.stepT (iterS a w).dual = STWord.stepT (iterT a w.dual); rw [ih]
private theorem s1_44 (b : ℕ) {n : ℕ} (w : STWord n) :
 (iterT b w).dual = iterS b w.dual := by
 induction a : b with
 | zero => rfl
 | succ k _ =>
  have : ∀ c : ℕ, (iterT c w).dual = iterS c w.dual := by
   intro c; induction c with
   | zero => rfl
   | succ c ih => change STWord.stepS (iterT c w).dual = STWord.stepS (iterS c w.dual); rw [ih]
  exact this (k + 1)
private theorem s1_9 {m : ℕ} (hm : 2 ≤ m) {ψ : ℝ → ℝ}
 (hconv : ConvexOn ℝ (Set.Icc 0 1) ψ)
 (h1 : ψ (1 / (m : ℝ)) ≤ 1 / (m : ℝ) ^ 3)
 (h2 : ψ 1 ≤ 1 / (m : ℝ))
 {C : ℝ} (hC1 : 1 ≤ C) (hCm : C < (m : ℝ))
 (h3 : 1 / (m : ℝ) ^ 2 ≤ ψ (C / (m : ℝ))) :
 2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ C := by
 have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
 have hm1p : (0 : ℝ) < (m : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith
 set θ : ℝ := (C - 1) / ((m : ℝ) - 1)
 have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hC1) hm1p.le
 have hθ1 : 0 ≤ 1 - θ := by
  have : 1 - θ = ((m : ℝ) - C) / ((m : ℝ) - 1) := by dsimp only [θ]; field_simp; ring
  rw [this]; exact div_nonneg (by linarith) hm1p.le
 have hcomb : (1 - θ) * (1 / (m : ℝ)) + θ * 1 = C / (m : ℝ) := by
  dsimp only [θ]; field_simp; ring
 have hle : ψ (C / (m : ℝ)) ≤ (1 - θ) * ψ (1 / (m : ℝ)) + θ * ψ 1 := by
  have h0 := hconv.2
   (Set.mem_Icc.2 ⟨div_nonneg zero_le_one hmp.le,
    div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ m by omega)) hmp.le⟩)
   (Set.mem_Icc.2 ⟨zero_le_one, le_rfl⟩) hθ1 hθ0 (by ring)
  simpa only [smul_eq_mul, hcomb] using h0
 have hstep : 1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 3 + θ * (1 / (m : ℝ)) := by
  calc 1 / (m : ℝ) ^ 2 ≤ ψ (C / (m : ℝ)) := h3
    _ ≤ (1 - θ) * ψ (1 / (m : ℝ)) + θ * ψ 1 := hle
    _ ≤ (1 - θ) * (1 / (m : ℝ) ^ 3) + θ * (1 / (m : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hθ1) (mul_le_mul_of_nonneg_left h2 hθ0)
    _ ≤ 1 * (1 / (m : ℝ) ^ 3) + θ * (1 / (m : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) le_rfl
    _ = 1 / (m : ℝ) ^ 3 + θ * (1 / (m : ℝ)) := by ring
 have hmul : ((m : ℝ) - 1) / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) ^ 2 + (C - 1) := by
  have := mul_le_mul_of_nonneg_left hstep (mul_pos hmp hm1p).le
  have hl : (m : ℝ) * ((m : ℝ) - 1) * (1 / (m : ℝ) ^ 2) = ((m : ℝ) - 1) / (m : ℝ) := by
   field_simp
  have hr : (m : ℝ) * ((m : ℝ) - 1) * (1 / (m : ℝ) ^ 3 + θ * (1 / (m : ℝ))) =
   ((m : ℝ) - 1) / (m : ℝ) ^ 2 + (C - 1) := by dsimp only [θ]; field_simp
  linarith
 have hid : 1 + ((m : ℝ) - 1) / (m : ℝ) - ((m : ℝ) - 1) / (m : ℝ) ^ 2 =
  2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 := by field_simp; ring
 linarith

/-- Simultaneous asymptotic factor-`2` lower bound on the interleaved three-block ST-spaces
`interleavedWord m` (`m ≥ 2`) against every (even degenerate) convex Orlicz function, for both
the Luxemburg norm and the Amemiya--Orlicz norm simultaneously. -/
theorem stSpace_simultaneous_constant_two_sharp (m : ℕ) (hm : 2 ≤ m)
    (Φ : ℝ → ℝ) (hΦ : IsGenOrliczFunction Φ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((∀ x, a * orliczNorm Φ x ≤ stNorm (interleavedWord m) x ∧
        stNorm (interleavedWord m) x ≤ b * orliczNorm Φ x) →
      2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ b / a) ∧
    ((∀ x, a * amemiyaNorm Φ x ≤ stNorm (interleavedWord m) x ∧
        stNorm (interleavedWord m) x ≤ b * amemiyaNorm Φ x) →
      2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ b / a) := by
 set N := 1 + (m - 1) + (m ^ 2 - m) + (m ^ 3 - m ^ 2)
 have hm2 : m ≤ m ^ 2 := by nlinarith
 have hm3 : m ^ 2 ≤ m ^ 3 := by nlinarith
 have hN1 : 1 + (m - 1) = m := by omega
 have hN2 : 1 + (m - 1) + (m ^ 2 - m) = m ^ 2 := by omega
 have hN3 : N = m ^ 3 := by dsimp only [N]; omega
 have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
 have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
 have hgoal_lt_m : 2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ (m : ℝ) := by
  have h1 : 1 / (m : ℝ) ^ 2 ≤ 2 / (m : ℝ) := by
   rw [div_le_div_iff₀ (by positivity) hmp]; nlinarith
  linarith
 let ind : ℕ → Fin N → ℝ := fun k i => if i.1 < k then 1 else 0
 have hcard_ind : ∀ k : ℕ, k ≤ N → ∀ c : ℝ,
  ∑ i : Fin N, c * (if i.1 < k then (1 : ℝ) else 0) = (k : ℝ) * c := by
  intro k hk c
  have hbij : (univ.filter (fun i : Fin N => i.1 < k)).card = k := by
   have hcb : (univ.filter (fun i : Fin N => i.1 < k)).card = (range k).card :=
    Finset.card_bij (fun i _ => i.1) (fun i hi => mem_range.2 (mem_filter.1 hi).2)
     (fun _ _ _ _ h => Fin.ext h)
     (fun r hr => ⟨⟨r, lt_of_lt_of_le (mem_range.1 hr) hk⟩,
      mem_filter.2 ⟨mem_univ _, mem_range.1 hr⟩, rfl⟩)
   exact hcb.trans (card_range k)
  simp [mul_ite, sum_ite, hbij, mul_comm]
 set w := interleavedWord m
 have hfw_1 : stFund w 1 = 1 := (s1_39 w).1
 have hfw_m : stFund w m = (m : ℝ) := by
  dsimp only [w, interleavedWord]
  rw [s1_43 _ _ m (by omega) (by omega), if_pos (by omega),
   s1_45 _ _ m (by omega), Nat.min_eq_left (by omega),
   s1_43 _ _ m (by omega) (by omega), if_neg (by omega)]
  simp [stFund]
 have hfw_m2 : stFund w (m ^ 2) = (m : ℝ) := by
  dsimp only [w, interleavedWord]
  rw [s1_43 _ _ (m ^ 2) (by nlinarith) (by omega), if_pos (by omega),
   s1_45 _ _ (m ^ 2) (by nlinarith), Nat.min_eq_right (by omega),
   s1_43 _ _ (1 + (m - 1)) (by omega) le_rfl, if_neg (by omega), hN1]
  simp [stFund]
 have hfd_m : stFund w.dual m = 1 := by
  have := ((stNorm_dual_and_fundamental w).2 m (by omega) (by omega)).2
  rw [hfw_m] at this; exact mul_left_cancel₀ hmp.ne' (by linarith)
 have hfd_m2 : stFund w.dual (m ^ 2) = (m : ℝ) := by
  have := ((stNorm_dual_and_fundamental w).2 (m ^ 2) (by nlinarith) (by omega)).2
  rw [hfw_m2] at this; push_cast at this
  exact mul_left_cancel₀ hmp.ne' (by nlinarith)
 have hfd_m3 : stFund w.dual (m ^ 3) = (m : ℝ) := by
  dsimp only [w, interleavedWord]
  have hm_lt_m2 : m < m ^ 2 := by nlinarith
  rw [s1_42, s1_44, s1_42,
   s1_45 _ _ (m ^ 3) (by nlinarith), Nat.min_eq_right (by omega),
   s1_43 _ _ (1 + (m - 1) + (m ^ 2 - m)) (by omega) le_rfl, if_neg (by omega),
   s1_45 _ _ (1 + (m - 1)) (by omega), Nat.min_eq_right (by omega), hN2, hN1]
  change (((m ^ 2 : ℕ) : ℝ) / ((m : ℕ) : ℝ)) * 1 = (m : ℝ)
  push_cast; field_simp
 set C := b / a
 have hCp : 0 < C := div_pos hb ha
 have hsym := (stNorm_isOneSymmetricNorm w).2
 have hsym_d := (stNorm_isOneSymmetricNorm w.dual).2
 constructor
 · intro h
   have hC1 : 1 ≤ C := by
    have he := h (ind 1)
    have hn1 : stNorm w (ind 1) = 1 := by
     rw [((stNorm_dual_and_fundamental w).2 1 le_rfl (by omega)).1, hfw_1]
    have ho : 0 < orliczNorm Φ (ind 1) :=
     pos_of_mul_pos_right (by linarith [he.2, hn1]) hb.le
    rw [le_div_iff₀ ha]; nlinarith [he.1, he.2]
   by_cases hCm : (m : ℝ) ≤ C
   · exact hgoal_lt_m.trans hCm
   · let Ψ : ℝ → ℝ := fun u => Φ (a * u)
     have hΨ : IsGenOrliczFunction Ψ :=
      ⟨by simp [Ψ, hΦ.1],
       hΦ.2.1.comp (continuousOn_const.mul continuousOn_id) (fun u hu => mul_nonneg ha.le hu),
       ⟨convex_Ici 0, fun x hx y hy p q hp hq hpq => by
        have hc := hΦ.2.2.1.2 (Set.mem_Ici.2 (mul_nonneg ha.le hx))
         (Set.mem_Ici.2 (mul_nonneg ha.le hy)) hp hq hpq
        have hlin : a * (p * x + q * y) = p * (a * x) + q * (a * y) := by ring
        simpa only [Ψ, smul_eq_mul, hlin] using hc⟩,
       fun u hu => hΦ.2.2.2.1 _ (mul_nonneg ha.le hu),
       let ⟨u₀, hu₀, hpu₀⟩ := hΦ.2.2.2.2
       ⟨u₀ / a, div_pos hu₀ ha, by dsimp only [Ψ]; rwa [mul_div_cancel₀ _ ha.ne']⟩⟩
     have hΨnorm : ∀ x : Fin N → ℝ, orliczNorm Ψ x = a * orliczNorm Φ x := by
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [(s1_2 hΨ 0).2.1.2 rfl,
         (s1_2 hΦ 0).2.1.2 rfl, mul_zero]
      · have hset : {r : ℝ | 0 < r ∧ ∑ i : Fin N, Ψ (|x i| / r) ≤ 1} =
         (fun s => a * s) '' {s : ℝ | 0 < s ∧ ∑ i : Fin N, Φ (|x i| / s) ≤ 1} := by
         ext r; constructor
         · rintro ⟨hr, hsum⟩
           refine ⟨r / a, ⟨div_pos hr ha, ?_⟩, mul_div_cancel₀ r ha.ne'⟩
           have heq : ∑ i : Fin N, Φ (|x i| / (r / a)) = ∑ i : Fin N, Ψ (|x i| / r) :=
            sum_congr rfl (fun i _ => by dsimp only [Ψ]; congr 1; field_simp)
           exact heq.trans_le hsum
         · rintro ⟨s, ⟨hs, hsum⟩, rfl⟩
           refine ⟨mul_pos ha hs, ?_⟩
           have heq : ∑ i : Fin N, Ψ (|x i| / (a * s)) = ∑ i : Fin N, Φ (|x i| / s) :=
            sum_congr rfl (fun i _ => by dsimp only [Ψ]; congr 1; field_simp)
           exact heq.trans_le hsum
        change sInf {r : ℝ | 0 < r ∧ ∑ i : Fin N, Ψ (|x i| / r) ≤ 1} = a * orliczNorm Φ x
        rw [hset]
        refine le_antisymm ?_ ?_
        · refine le_of_forall_pos_le_add (fun ε hε => ?_)
          obtain ⟨s, hs, hslt⟩ := (csInf_lt_iff ⟨0, fun s hs => hs.1.le⟩
           (s1_17 hΦ x)).1
           (show orliczNorm Φ x < orliczNorm Φ x + ε / a by linarith [div_pos hε ha])
          calc sInf ((fun s => a * s) '' _) ≤ a * s :=
                csInf_le ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact mul_nonneg ha.le ht.1.le⟩
                  ⟨s, hs, rfl⟩
            _ ≤ a * orliczNorm Φ x + ε := by
                have := mul_lt_mul_of_pos_left hslt ha
                rw [mul_add, mul_div_cancel₀ _ ha.ne'] at this; linarith
        · refine le_csInf ((s1_17 hΦ x).image _) ?_
          rintro _ ⟨s, hs, rfl⟩
          exact mul_le_mul_of_nonneg_left
           (csInf_le ⟨0, fun t ht => ht.1.le⟩ hs) ha.le
     have hΨb : ∀ x : Fin N → ℝ, orliczNorm Ψ x ≤ stNorm w x ∧ stNorm w x ≤ C * orliczNorm Ψ x :=
      fun x => by
       rw [hΨnorm x]; refine ⟨(h x).1, ?_⟩
       have hca : C * (a * orliczNorm Φ x) = b * orliczNorm Φ x := by dsimp only [C]; field_simp
       rw [hca]; exact (h x).2
     have hsum_ind : ∀ (k : ℕ) (hk : k ≤ N) (t : ℝ) (ht : 0 ≤ t),
      ∑ i : Fin N, Ψ (|(t • ind k) i|) = (k : ℝ) * Ψ t := by
      intro k hk t ht
      have : ∑ i : Fin N, Ψ (|(t • ind k) i|) =
       ∑ i : Fin N, Ψ t * (if i.1 < k then (1 : ℝ) else 0) :=
       sum_congr rfl (fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul, ind]
        split_ifs <;> simp [abs_of_nonneg ht, hΨ.1])
      rw [this, hcard_ind k hk (Ψ t)]
     have h1 : Ψ (1 / (m : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
      have hst : stNorm w ((1 / (m : ℝ)) • ind (m ^ 2)) = 1 := by
       rw [hsym.2.2.1, ((stNorm_dual_and_fundamental w).2 (m ^ 2) (by nlinarith) (by omega)).1,
        hfw_m2, abs_of_pos (one_div_pos.2 hmp), one_div_mul_cancel hmp.ne']
      have hmod := s1_32 hΨ zero_lt_one ((hΨb _).1.trans hst.le)
      simp only [div_one] at hmod
      rw [hsum_ind (m ^ 2) (by omega) (1 / (m : ℝ)) (by positivity)] at hmod
      push_cast at hmod; rw [le_div_iff₀ (by positivity)]; linarith
     have h2 : Ψ 1 ≤ 1 := by
      have hst : stNorm w (ind 1) = 1 := by
       rw [((stNorm_dual_and_fundamental w).2 1 le_rfl (by omega)).1, hfw_1]
      have hmod := s1_32 hΨ zero_lt_one ((hΨb _).1.trans hst.le)
      simp only [div_one] at hmod
      have := hsum_ind 1 (by omega) 1 zero_le_one
      simp only [one_smul, Nat.cast_one, one_mul] at this
      linarith
     have h3 : 1 / (m : ℝ) ≤ Ψ (C / (m : ℝ)) := by
      have hst : stNorm w ((C / (m : ℝ)) • ind m) = C := by
       rw [hsym.2.2.1, ((stNorm_dual_and_fundamental w).2 m (by omega) (by omega)).1,
        hfw_m, abs_of_pos (div_pos hCp hmp), div_mul_cancel₀ C hmp.ne']
      have horl1 : 1 ≤ orliczNorm Ψ ((C / (m : ℝ)) • ind m) := by
       have := (hΨb ((C / (m : ℝ)) • ind m)).2; rw [hst] at this
       exact (le_mul_iff_one_le_right hCp).1 this
      have hforall : ∀ r : ℝ, 0 < r → r < 1 → 1 / (m : ℝ) < Ψ (C / ((m : ℝ) * r)) := by
       intro r hr0 hr1
       have hnot : ¬(∑ i : Fin N, Ψ (|((C / (m : ℝ)) • ind m) i| / r) ≤ 1) := fun hle =>
        not_lt_of_ge ((s1_16 hΨ _ hr0).2 hle) (lt_of_lt_of_le hr1 horl1)
       have hgt : 1 < (m : ℝ) * Ψ (C / ((m : ℝ) * r)) := by
        have heq : ∑ i : Fin N, Ψ (|((C / (m : ℝ)) • ind m) i| / r) =
         ∑ i : Fin N, Ψ (|((C / ((m : ℝ) * r)) • ind m) i|) :=
         sum_congr rfl (fun i _ => by
          simp only [Pi.smul_apply, smul_eq_mul, ind]
          split_ifs <;> simp [abs_of_pos (div_pos hCp hmp),
           abs_of_pos (div_pos hCp (mul_pos hmp hr0)), div_div])
        rw [heq, hsum_ind m (by omega) _ (by positivity)] at hnot
        exact lt_of_not_ge hnot
       rwa [div_lt_iff₀ hmp, mul_comm]
      by_contra hlt
      have hlt' : Ψ (C / (m : ℝ)) < 1 / (m : ℝ) := lt_of_not_ge hlt
      have hca : ContinuousAt (fun r : ℝ => Ψ (C / ((m : ℝ) * r))) 1 := by
       have hg1 : ContinuousAt (fun r : ℝ => C / ((m : ℝ) * r)) 1 :=
        continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by simp [hmp.ne'])
       have hpos1 : 0 < C / ((m : ℝ) * (1 : ℝ)) := by simp [div_pos hCp hmp]
       exact ContinuousAt.comp (g := Ψ) (f := fun r : ℝ => C / ((m : ℝ) * r))
        (hΨ.2.1.continuousAt (Ici_mem_nhds hpos1)) hg1
      have hlt1 : (fun r : ℝ => Ψ (C / ((m : ℝ) * r))) 1 < 1 / (m : ℝ) := by
       simpa only [mul_one] using hlt'
      obtain ⟨δ, hδp, hδ⟩ := Metric.eventually_nhds_iff.1
       (hca.eventually (gt_mem_nhds hlt1))
      set r := max (1 / 2) (1 - δ / 2)
      have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
      have hdist : dist r 1 < δ := by
       rw [Real.dist_eq, abs_of_neg (by linarith)]
       have : 1 - δ / 2 ≤ r := le_max_right _ _; linarith
      exact not_lt_of_ge (hδ hdist).le (hforall r hr0 hr1)
     refine s1_9 hm
      (((hΨ.2.2.1.subset (fun u hu => hu.1) (convex_Icc 0 1)).smul
       (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)))
      (by simp only [smul_eq_mul]
          calc (1 / (m : ℝ)) * Ψ (1 / (m : ℝ)) ≤ (1 / (m : ℝ)) * (1 / (m : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left h1 (one_div_nonneg.2 hmp.le)
            _ = 1 / (m : ℝ) ^ 3 := by ring)
      (by simp only [smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left h2 (one_div_pos.2 hmp).le])
      hC1 (lt_of_not_ge hCm)
      (by simp only [smul_eq_mul]
          calc 1 / (m : ℝ) ^ 2 = (1 / (m : ℝ)) * (1 / (m : ℝ)) := by ring
            _ ≤ (1 / (m : ℝ)) * Ψ (C / (m : ℝ)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity))
 · intro h
   have hC1 : 1 ≤ C := by
    have he := h (ind 1)
    have hn1 : stNorm w (ind 1) = 1 := by
     rw [((stNorm_dual_and_fundamental w).2 1 le_rfl (by omega)).1, hfw_1]
    have ha_pos : 0 < amemiyaNorm Φ (ind 1) :=
     pos_of_mul_pos_right (by linarith [he.2, hn1]) hb.le
    rw [le_div_iff₀ ha]; nlinarith [he.1, he.2]
   by_cases hCm : (m : ℝ) ≤ C
   · exact hgoal_lt_m.trans hCm
   · let Ψ : ℝ → ℝ := fun u => Φ (b * u)
     have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hΦ.1]
     have hΨam : ∀ x : Fin N → ℝ, b * amemiyaNorm Φ x = amemiyaNorm Ψ x := by
      intro x
      have hset : {r : ℝ | ∃ k : ℝ, 0 < k ∧ r = (1 + ∑ i : Fin N, Ψ (k * |x i|)) / k} =
       (fun s => b * s) ''
        {s : ℝ | ∃ k : ℝ, 0 < k ∧ s = (1 + ∑ i : Fin N, Φ (k * |x i|)) / k} := by
       ext r; constructor
       · rintro ⟨k, hk, rfl⟩
         refine ⟨(1 + ∑ i : Fin N, Φ ((b * k) * |x i|)) / (b * k),
          ⟨b * k, mul_pos hb hk, rfl⟩, ?_⟩
         dsimp only [Ψ]
         have hs1 : ∑ i : Fin N, Φ ((b * k) * |x i|) = ∑ i : Fin N, Φ (b * (k * |x i|)) :=
          sum_congr rfl (fun i _ => by congr 1; ring)
         rw [hs1]; field_simp
       · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
         refine ⟨k / b, div_pos hk hb, ?_⟩
         dsimp only [Ψ]
         have hs1 : ∑ i : Fin N, Φ (k * |x i|) = ∑ i : Fin N, Φ (b * (k / b * |x i|)) :=
          sum_congr rfl (fun i _ => by congr 1; field_simp)
         rw [hs1]; field_simp
      have hAbdd : BddBelow
       {s : ℝ | ∃ k : ℝ, 0 < k ∧ s = (1 + ∑ i : Fin N, Φ (k * |x i|)) / k} :=
       ⟨0, by
        rintro _ ⟨k, hk, rfl⟩
        have hs0 : 0 ≤ ∑ i : Fin N, Φ (k * |x i|) :=
         sum_nonneg (fun i _ => hΦ.2.2.2.1 _ (mul_nonneg hk.le (abs_nonneg _)))
        exact div_nonneg (by linarith) hk.le⟩
      have hAne : {s : ℝ | ∃ k : ℝ, 0 < k ∧
       s = (1 + ∑ i : Fin N, Φ (k * |x i|)) / k}.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
      change b * amemiyaNorm Φ x =
       sInf {r : ℝ | ∃ k : ℝ, 0 < k ∧ r = (1 + ∑ i : Fin N, Ψ (k * |x i|)) / k}
      rw [hset]
      refine le_antisymm ?_ ?_
      · refine le_csInf (hAne.image _) ?_
        rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le hAbdd hs) hb.le
      · refine le_of_forall_pos_le_add (fun ε hε => ?_)
        obtain ⟨s, hs, hslt⟩ := (csInf_lt_iff hAbdd hAne).1
         (show amemiyaNorm Φ x < amemiyaNorm Φ x + ε / b by linarith [div_pos hε hb])
        have h1 : sInf ((fun s => b * s) '' _) ≤ b * s :=
         csInf_le (by obtain ⟨B, hB⟩ := hAbdd; exact ⟨b * B, by
          rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (hB ht) hb.le⟩)
          ⟨s, hs, rfl⟩
        have h2 := mul_lt_mul_of_pos_left hslt hb
        rw [mul_add, mul_div_cancel₀ _ hb.ne'] at h2; linarith
     have hΨb : ∀ x : Fin N → ℝ,
      amemiyaNorm Ψ x ≤ C * stNorm w x ∧ stNorm w x ≤ amemiyaNorm Ψ x := fun x => by
      rw [← hΨam x]; refine ⟨?_, (h x).2⟩
      dsimp only [C]; rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      linarith [mul_le_mul_of_nonneg_left (h x).1 hb.le]
     let ψ : ℝ → ℝ := fun v => sSup {r : ℝ | ∃ u : ℝ, 0 ≤ u ∧ r = u * v - Ψ u}
     have hψ_ne : ∀ v : ℝ, {r : ℝ | ∃ u : ℝ, 0 ≤ u ∧ r = u * v - Ψ u}.Nonempty :=
      fun v => ⟨0, 0, le_rfl, by simp [hΨ0]⟩
     have hψ_upper : ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ v : ℝ, 0 ≤ v →
      stNorm w.dual (v • ind k) ≤ 1 →
      ∀ u : ℝ, 0 ≤ u → u * v - Ψ u ≤ 1 / (k : ℝ) := by
      intro k hk1 hkN v hv hyn u hu
      have hdot : (k : ℝ) * (u * v) ≤ stNorm w (u • ind k) := by
       have := s1_41 hsym (u • ind k) (v • ind k)
       rw [(stNorm_dual_and_fundamental w).1] at this
       have h1 : stNorm w (u • ind k) * stNorm w.dual (v • ind k) ≤ stNorm w (u • ind k) :=
        mul_le_of_le_one_right (hsym.1 _) hyn
       have h2 : ∑ i : Fin N, (u • ind k) i * (v • ind k) i = (k : ℝ) * (u * v) := by
        have : ∑ i : Fin N, (u • ind k) i * (v • ind k) i =
         ∑ i : Fin N, (u * v) * (if i.1 < k then (1 : ℝ) else 0) :=
         sum_congr rfl (fun i _ => by
          simp only [Pi.smul_apply, smul_eq_mul, ind]; split_ifs <;> ring)
        rw [this, hcard_ind k hkN (u * v)]
       linarith
      have ham : stNorm w (u • ind k) ≤ 1 + (k : ℝ) * Ψ u := by
       have h1 : amemiyaNorm Ψ (u • ind k) ≤
        (1 + ∑ i : Fin N, Ψ (1 * |(u • ind k) i|)) / 1 :=
        csInf_le ⟨0, by
         rintro _ ⟨t, ht, rfl⟩
         have hs0 : 0 ≤ ∑ i : Fin N, Ψ (t * |(u • ind k) i|) := sum_nonneg (fun i _ =>
          hΦ.2.2.2.1 _ (mul_nonneg hb.le (mul_nonneg ht.le (abs_nonneg _))))
         exact div_nonneg (by linarith) ht.le⟩ ⟨1, zero_lt_one, rfl⟩
       have h2 : ∑ i : Fin N, Ψ (1 * |(u • ind k) i|) = (k : ℝ) * Ψ u := by
        have : ∑ i : Fin N, Ψ (1 * |(u • ind k) i|) =
         ∑ i : Fin N, Ψ u * (if i.1 < k then (1 : ℝ) else 0) :=
         sum_congr rfl (fun i _ => by
          simp only [one_mul, Pi.smul_apply, smul_eq_mul, ind]
          split_ifs <;> simp [abs_of_nonneg hu, hΨ0])
        rw [this, hcard_ind k hkN (Ψ u)]
       rw [h2, div_one] at h1; exact (hΨb _).2.trans h1
      have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      rw [le_div_iff₀ hkp]; linarith
     have h1_u : ∀ u : ℝ, 0 ≤ u → u * 1 - Ψ u ≤ 1 / (m : ℝ) :=
      hψ_upper m (by omega) (by omega) 1 zero_le_one (by
       rw [one_smul, ((stNorm_dual_and_fundamental w.dual).2 m (by omega) (by omega)).1,
        hfd_m])
     have hψ_bdd : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      BddAbove {r : ℝ | ∃ u : ℝ, 0 ≤ u ∧ r = u * v - Ψ u} := by
      intro v hv; refine ⟨1 / (m : ℝ), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      have : u * v ≤ u * 1 := mul_le_mul_of_nonneg_left hv.2 hu
      linarith [h1_u u hu]
     have hψ_conv : ConvexOn ℝ (Set.Icc 0 1) ψ := by
      refine ⟨convex_Icc 0 1, fun v₁ hv₁ v₂ hv₂ p q hp hq hpq => ?_⟩
      refine csSup_le (hψ_ne _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have : u * (p * v₁ + q * v₂) - Ψ u = p * (u * v₁ - Ψ u) + q * (u * v₂ - Ψ u) := by
       calc u * (p * v₁ + q * v₂) - Ψ u = u * (p * v₁ + q * v₂) - (p + q) * Ψ u := by
             rw [hpq, one_mul]
         _ = p * (u * v₁ - Ψ u) + q * (u * v₂ - Ψ u) := by ring
      simp only [smul_eq_mul, this]
      exact add_le_add
       (mul_le_mul_of_nonneg_left (le_csSup (hψ_bdd v₁ hv₁) ⟨u, hu, rfl⟩) hp)
       (mul_le_mul_of_nonneg_left (le_csSup (hψ_bdd v₂ hv₂) ⟨u, hu, rfl⟩) hq)
     have hψ1 : ψ (1 / (m : ℝ)) ≤ 1 / (m : ℝ) ^ 3 := by
      refine csSup_le (hψ_ne _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have := hψ_upper (m ^ 3) (by nlinarith) (by omega) (1 / (m : ℝ)) (by positivity)
       (by rw [hsym_d.2.2.1,
           ((stNorm_dual_and_fundamental w.dual).2 (m ^ 3) (by nlinarith) (by omega)).1,
           hfd_m3, abs_of_pos (one_div_pos.2 hmp), one_div_mul_cancel hmp.ne']) u hu
      push_cast at this; exact this
     have hψ2 : ψ 1 ≤ 1 / (m : ℝ) :=
      csSup_le (hψ_ne _) (by rintro _ ⟨u, hu, rfl⟩; exact h1_u u hu)
     refine le_of_forall_pos_le_add (fun ε hε => ?_)
     set C' := min ((C + (m : ℝ)) / 2) (C + ε)
     have hCC' : C < C' := lt_min (by linarith [lt_of_not_ge hCm]) (by linarith)
     have hC'm : C' < (m : ℝ) := lt_of_le_of_lt (min_le_left _ _) (by linarith [lt_of_not_ge hCm])
     have hC'le : C' ≤ C + ε := min_le_right _ _
     suffices 2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ C' by linarith
     refine s1_9 hm hψ_conv hψ1 hψ2 (hC1.trans hCC'.le) hC'm ?_
     set y₀ := (C' / (m : ℝ)) • ind (m ^ 2)
     have hyn : stNorm w.dual y₀ = C' := by
      rw [hsym_d.2.2.1,
       ((stNorm_dual_and_fundamental w.dual).2 (m ^ 2) (by nlinarith) (by omega)).1,
       hfd_m2, abs_of_pos (div_pos (hCp.trans hCC') hmp), div_mul_cancel₀ _ hmp.ne']
     rw [← (stNorm_dual_and_fundamental w).1] at hyn
     obtain ⟨_, ⟨x, hx1, rfl⟩, hgt⟩ :=
      (lt_csSup_iff (s1_48 hsym y₀) (s1_56 hsym y₀)).1 (hyn ▸ hCC')
     have ham_le : amemiyaNorm Ψ x ≤ C := (hΨb x).1.trans (mul_le_of_le_one_right hCp.le hx1)
     have hAbx : BddBelow
      {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = (1 + ∑ i : Fin N, Ψ (t * |x i|)) / t} :=
      ⟨0, by
       rintro _ ⟨t, ht, rfl⟩
       have hs0 : 0 ≤ ∑ i : Fin N, Ψ (t * |x i|) := sum_nonneg (fun i _ =>
        hΦ.2.2.2.1 _ (mul_nonneg hb.le (mul_nonneg ht.le (abs_nonneg _))))
       exact div_nonneg (by linarith) ht.le⟩
     have hAnx : {r : ℝ | ∃ t : ℝ, 0 < t ∧
      r = (1 + ∑ i : Fin N, Ψ (t * |x i|)) / t}.Nonempty :=
      ⟨(1 + ∑ i : Fin N, Ψ (1 * |x i|)) / 1, 1, zero_lt_one, rfl⟩
     obtain ⟨_, ⟨k, hk, rfl⟩, hklt⟩ :=
      (csInf_lt_iff hAbx hAnx).1 (lt_of_le_of_lt ham_le hgt)
     rw [div_lt_iff₀ hk] at hklt
     have hC'mp : 0 ≤ C' / (m : ℝ) := div_nonneg (hCp.trans hCC').le hmp.le
     have hdot_le : k * ∑ i : Fin N, x i * y₀ i ≤
      ∑ i ∈ univ.filter (fun i : Fin N => i.1 < m ^ 2), (k * |x i|) * (C' / (m : ℝ)) := by
      rw [mul_sum, sum_filter]; refine sum_le_sum (fun i _ => ?_)
      simp only [y₀, Pi.smul_apply, smul_eq_mul, ind]
      split_ifs
      · rw [mul_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le) hC'mp
      · simp
     have hsub_Ψ : ∑ i ∈ univ.filter (fun i : Fin N => i.1 < m ^ 2), Ψ (k * |x i|) ≤
      ∑ i : Fin N, Ψ (k * |x i|) :=
      sum_le_univ_sum_of_nonneg (fun i =>
       hΦ.2.2.2.1 _ (mul_nonneg hb.le (mul_nonneg hk.le (abs_nonneg _))))
     have hsum_gt : 1 < ∑ i ∈ univ.filter (fun i : Fin N => i.1 < m ^ 2),
      ((k * |x i|) * (C' / (m : ℝ)) - Ψ (k * |x i|)) := by
      rw [sum_sub_distrib]; exact lt_sub_iff_add_lt.2
       ((add_le_add le_rfl hsub_Ψ).trans_lt
        (hklt.trans_le (by rw [mul_comm]; exact hdot_le)))
     have hC'm_mem : C' / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hC'mp, (div_le_one hmp).2 hC'm.le⟩
     have hsum_le : ∑ i ∈ univ.filter (fun i : Fin N => i.1 < m ^ 2),
      ((k * |x i|) * (C' / (m : ℝ)) - Ψ (k * |x i|)) ≤
      ((m : ℝ) ^ 2) * ψ (C' / (m : ℝ)) := by
      have hstep1 : ∑ i ∈ univ.filter (fun i : Fin N => i.1 < m ^ 2),
       ((k * |x i|) * (C' / (m : ℝ)) - Ψ (k * |x i|)) ≤
       ∑ _i ∈ univ.filter (fun i : Fin N => i.1 < m ^ 2), ψ (C' / (m : ℝ)) :=
       sum_le_sum (fun i _ => le_csSup (hψ_bdd _ hC'm_mem)
        ⟨k * |x i|, mul_nonneg hk.le (abs_nonneg _), rfl⟩)
      have hce := hcard_ind (m ^ 2) (by omega) (ψ (C' / (m : ℝ)))
      simp only [mul_ite, mul_one, mul_zero, sum_ite, not_lt, sum_const_zero, add_zero,
       sum_const, nsmul_eq_mul, Nat.cast_pow] at hce
      refine hstep1.trans ?_; rw [sum_const, nsmul_eq_mul]; exact hce.le
     exact (div_le_iff₀' (sq_pos_of_pos hmp)).2 (hsum_gt.le.trans hsum_le)

/-- Exact universal minimax Orlicz renorming constant `C^* = 2` for Gowers ST-spaces, for both
Luxemburg and Amemiya--Orlicz norms. -/
theorem stSpace_minimax_orlicz_constant_eq_two :
    sInf {C : ℝ | 1 ≤ C ∧
      ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
        ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
          ∀ x : Fin n → ℝ, orliczNorm Φ x ≤ ν x ∧ ν x ≤ C * orliczNorm Φ x} = 2 ∧
    sInf {C : ℝ | 1 ≤ C ∧
      ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
        ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
          ∀ x : Fin n → ℝ, amemiyaNorm Φ x ≤ C * ν x ∧ ν x ≤ amemiyaNorm Φ x} = 2 := by
 have hst : ∀ m : ℕ, IsSTSpace _ (stNorm (interleavedWord m)) :=
  fun m => (isSTSpace_iff_stWord _ _).2 ⟨interleavedWord m, rfl⟩
 have hlow : ∀ C : ℝ, (∀ m : ℕ, 2 ≤ m → 2 - 2 / (m : ℝ) + 1 / (m : ℝ) ^ 2 ≤ C) → 2 ≤ C := by
  intro C hC; by_contra hlt
  set ε := 2 - C
  have hε : 0 < ε := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (2 / ε))
  have hm2 : 2 ≤ m := by
   have : (2 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
   exact_mod_cast this.le
  have hme : 2 / (m : ℝ) < ε := by
   have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
   rw [div_lt_iff₀ hmp]
   have := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_max_right 2 (2 / ε)) hm) hε
   rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
  have := hC m hm2
  have hpos : (0 : ℝ) < 1 / (m : ℝ) ^ 2 := by positivity
  linarith
 constructor
 · let S₁ := {C : ℝ | 1 ≤ C ∧ ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
    ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
     ∀ x : Fin n → ℝ, orliczNorm Φ x ≤ ν x ∧ ν x ≤ C * orliczNorm Φ x}
   have h2S : (2 : ℝ) ∈ S₁ := ⟨by norm_num, mathoverflow_279708_sharp_two⟩
   have hge : ∀ C ∈ S₁, 2 ≤ C := fun C hC => hlow C fun m hm => by
    obtain ⟨Φ, hΦ, hb⟩ := hC.2 _ _ (hst m)
    have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC.1
    simpa using (stSpace_simultaneous_constant_two_sharp m hm Φ (s1_33 hΦ)
     1 C zero_lt_one hCp).1 (fun x => by simpa using hb x)
   exact le_antisymm (csInf_le ⟨2, hge⟩ h2S) (le_csInf ⟨2, h2S⟩ hge)
 · let S₂ := {C : ℝ | 1 ≤ C ∧ ∀ (n : ℕ) (ν : (Fin n → ℝ) → ℝ), IsSTSpace n ν →
    ∃ Φ : ℝ → ℝ, IsOrliczFunction Φ ∧
     ∀ x : Fin n → ℝ, amemiyaNorm Φ x ≤ C * ν x ∧ ν x ≤ amemiyaNorm Φ x}
   have h2S : (2 : ℝ) ∈ S₂ := ⟨by norm_num, fun n ν h => by
    obtain ⟨w, rfl⟩ := (isSTSpace_iff_stWord n ν).1 h
    refine ⟨gowersOrlicz w, (gowersOrlicz_structure_and_young w).1, fun x => ?_⟩
    obtain ⟨h1, h2, h3⟩ := stSpace_luxemburg_amemiya_sandwich w x
    exact ⟨h3.trans (mul_le_mul_of_nonneg_left h1 zero_le_two), h2⟩⟩
   have hge : ∀ C ∈ S₂, 2 ≤ C := fun C hC => hlow C fun m hm => by
    obtain ⟨Φ, hΦ, hb⟩ := hC.2 _ _ (hst m)
    have hCp : 0 < C := lt_of_lt_of_le zero_lt_one hC.1
    have hres := (stSpace_simultaneous_constant_two_sharp m hm Φ (s1_33 hΦ)
     (1 / C) 1 (one_div_pos.2 hCp) zero_lt_one).2
     (fun x => ⟨by rw [one_div_mul_eq_div, div_le_iff₀ hCp, mul_comm]; exact (hb x).1,
      by simpa using (hb x).2⟩)
    simpa [one_div_one_div] using hres
   exact le_antisymm (csInf_le ⟨2, hge⟩ h2S) (le_csInf ⟨2, h2S⟩ hge)
private theorem s1_29 {Φ : ℝ → ℝ} (hΦ : IsOrliczFunction Φ) {y : ℝ} (hy : 0 ≤ y) :
 0 ≤ orliczInv Φ y ∧ Φ (orliczInv Φ y) = y ∧
 ∀ u : ℝ, 0 ≤ u → (orliczInv Φ y ≤ u ↔ y ≤ Φ u) := by
 have hg := s1_33 hΦ
 have hsm := s1_14 hΦ
 let S := {u : ℝ | 0 ≤ u ∧ y ≤ Φ u}
 obtain ⟨U, hU⟩ := Filter.tendsto_atTop_atTop.1 (s1_7 hg) y
 have hSne : S.Nonempty := ⟨max U 0, le_max_right _ _, hU _ (le_max_left _ _)⟩
 have hSbdd : BddBelow S := ⟨0, fun u hu => hu.1⟩
 have hScl : IsClosed S := by
  have : S = {u : ℝ | u ∈ Set.Ici 0 ∧ Φ u ∈ Set.Ici y} := rfl
  exact hΦ.2.1.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
 have hmem : orliczInv Φ y ∈ S := hScl.csInf_mem hSne hSbdd
 have heq : Φ (orliczInv Φ y) = y := by
  refine le_antisymm ?_ hmem.2
  by_contra hgt
  have hlt : y < Φ (orliczInv Φ y) := lt_of_not_ge hgt
  have hpos : 0 < orliczInv Φ y := lt_of_le_of_ne hmem.1 (fun h => by
   rw [← h, hΦ.1] at hlt; linarith)
  have hca := hΦ.2.1.continuousAt (Ici_mem_nhds hpos)
  obtain ⟨δ, hδp, hδ⟩ := Metric.eventually_nhds_iff.1 (hca.eventually (lt_mem_nhds hlt))
  set u' := max 0 (orliczInv Φ y - δ / 2)
  have hu'lt : u' < orliczInv Φ y := max_lt hpos (by linarith)
  have hu'S : u' ∈ S := ⟨le_max_left _ _, (hδ (by
   rw [Real.dist_eq, abs_of_neg (by linarith)]
   have : orliczInv Φ y - δ / 2 ≤ u' := le_max_right _ _; linarith)).le⟩
  exact not_lt_of_ge (csInf_le hSbdd hu'S) hu'lt
 refine ⟨hmem.1, heq, fun u hu => ⟨fun h => heq ▸ hsm.monotoneOn hmem.1 hu h,
  fun h => csInf_le hSbdd ⟨hu, h⟩⟩⟩
private theorem s1_12 (k : ℕ) {Φ : ℝ → ℝ} (hΦ : IsOrliczFunction Φ)
 (hΦ1 : Φ 1 = 1) :
 ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 →
  1 ≤ stFund (greedyOrliczWord Φ k) m * orliczInv Φ (1 / (m : ℝ)) ∧
  stFund (greedyOrliczWord Φ k) m * orliczInv Φ (1 / (m : ℝ)) ≤ 2 := by
 have hg := s1_33 hΦ
 have hu_step : ∀ j : ℕ, 1 ≤ j →
  ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) * orliczInv Φ (1 / (j : ℝ)) ≤
   orliczInv Φ (1 / ((j + 1 : ℕ) : ℝ)) ∧
  orliczInv Φ (1 / ((j + 1 : ℕ) : ℝ)) ≤ orliczInv Φ (1 / (j : ℝ)) := by
  intro j hj
  have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (by omega)
  have hj1p : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨huj0, hΦj, hiffj⟩ := s1_29 hΦ (one_div_pos.2 hjp).le
  obtain ⟨huj10, hΦj1, hiffj1⟩ := s1_29 hΦ (one_div_pos.2 hj1p).le
  refine ⟨?_, (hiffj1 _ huj0).2 ?_⟩
  · by_contra hlt
    have hsc := s1_21 hg (show 0 ≤ (j : ℝ) / ((j + 1 : ℕ) : ℝ) by positivity)
     ((div_le_one hj1p).2 (by exact_mod_cast Nat.le_succ j)) huj0
    have hst := s1_14 hΦ (Set.mem_Ici.2 huj10)
     (Set.mem_Ici.2 (by positivity)) (lt_of_not_ge hlt)
    rw [hΦj1] at hst; rw [hΦj] at hsc
    have : ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) * (1 / (j : ℝ)) = 1 / ((j + 1 : ℕ) : ℝ) := by
     field_simp
    linarith
  · rw [hΦj]; exact one_div_le_one_div_of_le hjp (by exact_mod_cast Nat.le_succ j)
 induction k with
 | zero =>
  intro m hm1 hmn
  have hm : m = 1 := by omega
  subst hm
  obtain ⟨hu0, hΦu, -⟩ := s1_29 hΦ zero_le_one
  have hu1 : orliczInv Φ 1 = 1 :=
   (s1_14 hΦ).injOn (Set.mem_Ici.2 hu0) (Set.mem_Ici.2 zero_le_one)
    (hΦu.trans hΦ1.symm)
  simp [greedyOrliczWord, stFund, hu1]
 | succ k ih =>
  intro m hm1 hmn
  set w := greedyOrliczWord Φ k
  set u_next := orliczInv Φ (1 / ((k + 2 : ℕ) : ℝ))
  have hkp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  dsimp only [greedyOrliczWord]
  split_ifs with hcond
  · by_cases hmk : m ≤ k + 1
    · have hsm : stFund (.stepS w) m = stFund w m := if_pos hmk
      rw [hsm]; exact ih m hm1 hmk
    · have hm : m = k + 2 := by omega
      subst hm
      have hsm : stFund (.stepS w) (k + 2) =
       (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * stFund w (k + 1) := if_neg (by omega)
      rw [hsm]
      obtain ⟨hlo, -⟩ := ih (k + 1) (by omega) le_rfl
      obtain ⟨hst1, -⟩ := hu_step (k + 1) (by omega)
      have hfw0 : 0 ≤ stFund w (k + 1) :=
       ((s1_39 w).2.1 (k + 1) (by omega) le_rfl).le
      refine ⟨?_, ?_⟩
      · calc (1 : ℝ) ≤ stFund w (k + 1) * orliczInv Φ (1 / ((k + 1 : ℕ) : ℝ)) := hlo
         _ = (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * stFund w (k + 1) *
          ((((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) *
           orliczInv Φ (1 / ((k + 1 : ℕ) : ℝ))) := by field_simp
         _ ≤ (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * stFund w (k + 1) * u_next :=
          mul_le_mul_of_nonneg_left hst1 (by positivity)
      · calc (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * stFund w (k + 1) * u_next
         = (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (stFund w (k + 1) * u_next) := by ring
         _ ≤ (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hcond.le (by positivity)
         _ ≤ 2 := by
          rw [mul_one, div_le_iff₀ hkp]; push_cast; linarith
  · by_cases hmk : m ≤ k + 1
    · have hsm : stFund (.stepT w) m = stFund w m := by
       change stFund w (min m (k + 1)) = stFund w m; rw [Nat.min_eq_left hmk]
      rw [hsm]; exact ih m hm1 hmk
    · have hm : m = k + 2 := by omega
      subst hm
      have hsm : stFund (.stepT w) (k + 2) = stFund w (k + 1) := by
       change stFund w (min (k + 2) (k + 1)) = stFund w (k + 1); simp
      rw [hsm]
      have hfw0 : 0 ≤ stFund w (k + 1) :=
       ((s1_39 w).2.1 (k + 1) (by omega) le_rfl).le
      exact ⟨not_lt.1 hcond, (mul_le_mul_of_nonneg_left (hu_step (k + 1) (by omega)).2 hfw0).trans
       (ih (k + 1) (by omega) le_rfl).2⟩

/-- Discrete converse: every normalized finite-dimensional Orlicz space `(ℝ^{k+1}, ‖·‖_Φ^{Lux})`
(`Φ(1) = 1`) is uniformly constant-equivalent to the greedy discrete ST-space
`greedyOrliczWord Φ k`. -/
theorem discrete_orlicz_to_stSpace_renorming (k : ℕ) (Φ : ℝ → ℝ)
    (hΦ : IsOrliczFunction Φ) (hΦ1 : Φ 1 = 1) (x : Fin (k + 1) → ℝ) :
    (1 / 2) * orliczNorm Φ x ≤ stNorm (greedyOrliczWord Φ k) x ∧
    stNorm (greedyOrliczWord Φ k) x ≤ 8 * orliczNorm Φ x := by
 let n := k + 1
 set w := greedyOrliczWord Φ k
 have hg := s1_33 hΦ
 have hFw := (gowersOrlicz_structure_and_young w).1
 have hgF := s1_33 hFw
 have hsym := (stNorm_isOneSymmetricNorm w).2
 have hfb := s1_12 k hΦ hΦ1
 have hfp := s1_39 w
 have hu1 : orliczInv Φ 1 = 1 :=
  (s1_14 hΦ).injOn
   (Set.mem_Ici.2 (s1_29 hΦ zero_le_one).1) (Set.mem_Ici.2 zero_le_one)
   ((s1_29 hΦ zero_le_one).2.1.trans hΦ1.symm)
 by_cases hx : x = 0
 · rw [hx, s1_54 hsym, (s1_2 hg 0).2.1.2 rfl]; norm_num
 · constructor
   · refine le_trans ?_ (stSpace_luxemburg_amemiya_sandwich w x).1
     set r := orliczNorm (gowersOrlicz w) x
     have hrp : 0 < r := lt_of_le_of_ne (s1_2 hgF x).1
      (fun h => hx ((s1_2 hgF x).2.1.1 h.symm))
     have hmodF : ∑ i : Fin n, gowersOrlicz w (|x i| / r) ≤ 1 := s1_32 hgF hrp le_rfl
     change (1 / 2 : ℝ) * orliczNorm Φ x ≤ orliczNorm (gowersOrlicz w) x
     suffices hle2 : orliczNorm Φ x ≤ 2 * r by dsimp only [r] at hle2; linarith
     rw [s1_16 hg x (mul_pos zero_lt_two hrp)]
     suffices hpt : ∀ i : Fin n, Φ (|x i| / (2 * r)) ≤ gowersOrlicz w (|x i| / r) from
      (sum_le_sum fun i _ => hpt i).trans hmodF
     intro i
     set z := |x i| / r
     have hz0 : 0 ≤ z := by positivity
     have heq_z : |x i| / (2 * r) = z / 2 := by ring
     rw [heq_z]
     have hFz1 : gowersOrlicz w z ≤ 1 :=
      (single_le_sum (fun j _ => s1_8 w (|x j| / r)) (mem_univ i)).trans hmodF
     have hz_le2 : z / 2 ≤ 1 := by
      have := (s1_1 w).1 1 le_rfl (by omega) z
      rw [hfp.1, abs_of_nonneg hz0] at this; norm_num at this
      have hnp : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
      linarith
     have hsm := (s1_1 w).1
     by_cases hzn : z / 2 ≤ orliczInv Φ (1 / (n : ℝ))
     · obtain ⟨hun0, hΦun, -⟩ := s1_29 hΦ (show 0 ≤ 1 / (n : ℝ) by positivity)
       have hunp : 0 < orliczInv Φ (1 / (n : ℝ)) := lt_of_le_of_ne hun0
        (fun h => by rw [← h, hΦ.1] at hΦun; linarith [show (0 : ℝ) < 1 / (n : ℝ) by positivity])
       have hsc := s1_21 hg (div_nonneg (by positivity) hunp.le)
        ((div_le_one hunp).2 hzn) hunp.le
       rw [div_mul_cancel₀ _ hunp.ne', hΦun] at hsc
       have h1 : 1 / orliczInv Φ (1 / (n : ℝ)) ≤ stFund w n :=
        (div_le_iff₀ hunp).2 (by linarith [(hfb n (by omega) le_rfl).1])
       calc Φ (z / 2) ≤ (z / 2 / orliczInv Φ (1 / (n : ℝ))) * (1 / (n : ℝ)) := hsc
         _ = (1 / orliczInv Φ (1 / (n : ℝ))) * (z / (2 * (n : ℝ))) := by ring
         _ ≤ stFund w n * (z / (2 * (n : ℝ))) :=
             mul_le_mul_of_nonneg_right h1 (by positivity)
         _ ≤ (stFund w n / (n : ℝ)) * z := by
             have : (stFund w n / (n : ℝ)) * z - stFund w n * (z / (2 * (n : ℝ))) =
                 (stFund w n * z) / (2 * (n : ℝ)) := by ring
             have hfn0 : 0 ≤ stFund w n := (hfp.2.1 n (by omega) le_rfl).le
             linarith [show (0 : ℝ) ≤ (stFund w n * z) / (2 * (n : ℝ)) by positivity]
         _ ≤ gowersOrlicz w z := by
             have := hsm n (by omega) le_rfl z; rw [abs_of_nonneg hz0] at this; linarith
     · let A : Finset ℕ := (Finset.Icc 1 n).filter (fun j => orliczInv Φ (1 / (j : ℝ)) < z / 2)
       have hAne : A.Nonempty := ⟨n, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, lt_of_not_ge hzn⟩⟩
       set j := A.min' hAne
       have hjA := min'_mem A hAne
       have hjI := mem_Icc.1 (mem_filter.1 hjA).1
       have hjne1 : j ≠ 1 := fun h => by
        have : orliczInv Φ (1 / (j : ℝ)) < z / 2 := (mem_filter.1 hjA).2
        rw [h, Nat.cast_one, one_div_one, hu1] at this; linarith
       set m := j - 1
       have hm1 : 1 ≤ m := by omega
       have hmj : m + 1 = j := by omega
       have hlo : orliczInv Φ (1 / ((m + 1 : ℕ) : ℝ)) < z / 2 := by
        simpa [hmj] using (mem_filter.1 hjA).2
       have hhi : z / 2 ≤ orliczInv Φ (1 / (m : ℝ)) := by
        by_contra hgt
        have := min'_le A m (mem_filter.2 ⟨mem_Icc.2 ⟨hm1, by omega⟩, lt_of_not_ge hgt⟩)
        omega
       set uj := orliczInv Φ (1 / ((m + 1 : ℕ) : ℝ))
       set um := orliczInv Φ (1 / (m : ℝ))
       have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
       have hm1p : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
       obtain ⟨huj0, hΦuj, -⟩ := s1_29 hΦ (one_div_pos.2 hm1p).le
       obtain ⟨hum0, hΦum, -⟩ := s1_29 hΦ (one_div_pos.2 hmp).le
       have hujp : 0 < uj := lt_of_le_of_ne huj0 (fun h => by
        have hΦuj' : Φ uj = 1 / ((m + 1 : ℕ) : ℝ) := hΦuj
        rw [← h, hΦ.1] at hΦuj'; linarith [one_div_pos.2 hm1p])
       have huj_lt_um : uj < um := lt_of_lt_of_le hlo hhi
       have hratio : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * um ≤ uj := by
        by_contra hlt
        have hsc := s1_21 hg (t := (m : ℝ) / ((m + 1 : ℕ) : ℝ))
         (div_nonneg hmp.le hm1p.le)
         ((div_le_one hm1p).2 (by exact_mod_cast Nat.le_succ m)) hum0
        have hst := s1_14 hΦ (Set.mem_Ici.2 huj0)
         (Set.mem_Ici.2 (by positivity)) (lt_of_not_ge hlt)
        have hΦuj' : Φ uj = 1 / ((m + 1 : ℕ) : ℝ) := hΦuj
        have hΦum' : Φ um = 1 / (m : ℝ) := hΦum
        rw [hΦuj'] at hst; rw [hΦum'] at hsc
        have : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * (1 / (m : ℝ)) = 1 / ((m + 1 : ℕ) : ℝ) := by
         field_simp
        linarith
       set t := (z / 2 - uj) / (um - uj)
       have hden : 0 < um - uj := sub_pos.2 huj_lt_um
       have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
       have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (um - z / 2) / (um - uj) := by dsimp only [t]; field_simp; ring
        rw [this]; exact div_nonneg (by linarith) hden.le
       have hcomb : (1 - t) * uj + t * um = z / 2 := by dsimp only [t]; field_simp; ring
       have hΦ_le : Φ (z / 2) ≤ ((m : ℝ) + t) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        have hc := hΦ.2.2.1.2 (Set.mem_Ici.2 huj0) (Set.mem_Ici.2 hum0) ht1 ht0 (by ring)
        simp only [smul_eq_mul, hΦuj, hΦum] at hc
        change Φ ((1 - t) * uj + t * um) ≤ _ at hc; rw [hcomb] at hc
        exact hc.trans_eq (by push_cast; field_simp; ring)
       have hn0 : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
       rcases hfp.2.2.1 m hm1 (by omega) with hT | hS
       · have hfm_uj : 1 ≤ stFund w m * uj := by
          rw [← hT]; exact (hfb (m + 1) (by omega) (by omega)).1
         have hfm_z : 2 ≤ stFund w m * z := by nlinarith [hfp.2.1 m hm1 (by omega)]
         have h1 := hsm m hm1 (by omega) z
         rw [abs_of_nonneg hz0] at h1
         have h2 : 1 / (m : ℝ) ≤ (stFund w m / (m : ℝ)) * z - 1 / (m : ℝ) := by
          have : (stFund w m / (m : ℝ)) * z - 1 / (m : ℝ) =
           (stFund w m * z - 1) / (m : ℝ) := by field_simp
          rw [this]; exact div_le_div_of_nonneg_right (by linarith) hmp.le
         have h3 : ((m : ℝ) + t) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 1 / (m : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hmp hm1p) hmp]; push_cast; nlinarith
         exact hΦ_le.trans (h3.trans (h2.trans (by linarith)))
       · have h1 := hsm (m + 1) (by omega) (by omega) z
         rw [abs_of_nonneg hz0, hS] at h1
         have hrat : ((m + 1 : ℕ) : ℝ) / (m : ℝ) * stFund w m / ((m + 1 : ℕ) : ℝ) * z =
          (stFund w m * z) / (m : ℝ) := by field_simp
         rw [hrat] at h1
         have hz_lb : 2 * (((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ)) * um ≤ z := by
          have h1' := mul_le_mul_of_nonneg_left hratio ht1
          have : (1 - t) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ) * um) + t * um =
           ((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ) * um := by push_cast; field_simp; ring
          linarith
         have hfm_z : 2 * (((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ)) ≤ stFund w m * z := by
          have hfm_um : 1 ≤ stFund w m * um := (hfb m hm1 (by omega)).1
          have hfm0 : 0 ≤ stFund w m := (hfp.2.1 m hm1 (by omega)).le
          have hcoef0 : 0 ≤ 2 * (((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ)) := by positivity
          calc 2 * (((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ))
              ≤ 2 * (((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ)) * (stFund w m * um) :=
                le_mul_of_one_le_right hcoef0 hfm_um
            _ = stFund w m * (2 * (((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ)) * um) := by ring
            _ ≤ stFund w m * z := mul_le_mul_of_nonneg_left hz_lb hfm0
         have h2 : ((m : ℝ) + 2 * t) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
          stFund w m * z / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          have := div_le_div_of_nonneg_right hfm_z hmp.le
          have heq : 2 * (((m : ℝ) + t) / ((m + 1 : ℕ) : ℝ)) / (m : ℝ) -
           1 / ((m + 1 : ℕ) : ℝ) =
           ((m : ℝ) + 2 * t) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
           push_cast; field_simp; ring
          linarith
         have h3 : ((m : ℝ) + t) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
          ((m : ℝ) + 2 * t) / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hmp hm1p).le
         exact hΦ_le.trans (h3.trans (h2.trans (by linarith)))
   · set r := orliczNorm Φ x
     have hrp : 0 < r := lt_of_le_of_ne (s1_2 hg x).1
      (fun h => hx ((s1_2 hg x).2.1.1 h.symm))
     have hmod : ∑ i : Fin n, Φ (|x i| / r) ≤ 1 := s1_32 hg hrp le_rfl
     have hF_slope : ∀ (m : ℕ), 1 ≤ m → m ≤ n → ∀ u : ℝ, 0 ≤ u → u ≤ 1 / stFund w m →
      gowersOrlicz w u ≤ (stFund w m / (m : ℝ)) * u := by
      intro m hm1 hmn u hu0 hum
      rw [s1_3 w u, abs_of_nonneg hu0]
      have hd := s1_13 w
      have hbound : ∀ ξ ∈ Set.Ico (0 : ℝ) u,
       gowersOrliczDeriv w ξ ≤ stFund w m / (m : ℝ) := by
       intro ξ hξ
       have hlt : ξ < 1 / stFund w m := lt_of_lt_of_le hξ.2 hum
       by_cases c1 : ξ < 1 / stFund w n
       · rw [hd.1 ξ c1]; exact (hfp.2.2.2 m n hm1 hmn le_rfl).2
       · have hlt1 : ¬(1 ≤ ξ) := not_le.2 <| hlt.trans_le <| by
          have := one_div_le_one_div_of_le zero_lt_one
           (by simpa [hfp.1] using (hfp.2.2.2 1 m le_rfl hm1 hmn).1)
          simpa using this
         rw [gowersOrliczDeriv, if_neg c1, if_neg hlt1]
         let A : Finset ℕ := (Finset.Icc 1 n).filter (fun j => 1 / stFund w j ≤ ξ)
         have hAne : A.Nonempty := ⟨n, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, not_lt.1 c1⟩⟩
         have hneS : {s : ℝ | ∃ j ∈ Finset.Icc 1 (n - 1),
          1 / stFund w (j + 1) ≤ ξ ∧ s = stFund w j / (j : ℝ)}.Nonempty := by
          set j₀ := A.min' hAne
          have hj₀ := min'_mem A hAne
          have hj₀I := mem_Icc.1 (mem_filter.1 hj₀).1
          have hj1 : j₀ ≠ 1 := fun h => by
           have : 1 / stFund w j₀ ≤ ξ := (mem_filter.1 hj₀).2
           rw [h, hfp.1, one_div_one] at this; exact hlt1 this
          have hlo0 : 1 / stFund w j₀ ≤ ξ := (mem_filter.1 hj₀).2
          have heqj0 : j₀ - 1 + 1 = j₀ := by omega
          exact ⟨_, j₀ - 1, mem_Icc.2 ⟨by omega, by omega⟩,
           congrArg (fun t => 1 / stFund w t ≤ ξ) heqj0.symm ▸ hlo0, rfl⟩
         refine csSup_le hneS ?_
         rintro _ ⟨j, hj, hjlo, rfl⟩
         rw [mem_Icc] at hj
         have hmj : m ≤ j := by
          by_contra hjm
          have : 1 / stFund w m ≤ 1 / stFund w (j + 1) :=
           one_div_le_one_div_of_le (hfp.2.1 (j + 1) (by omega) (by omega))
            (hfp.2.2.2 (j + 1) m (by omega) (by omega) hmn).1
          linarith
         exact (hfp.2.2.2 m j hm1 hmj (by omega)).2
      rw [intervalIntegral.integral_of_le hu0, ← MeasureTheory.integral_Ico_eq_integral_Ioc]
      have hint_Ico : MeasureTheory.IntegrableOn (gowersOrliczDeriv w) (Set.Ico 0 u) :=
       (hd.2.2.2.intervalIntegrable (a := -1) (b := u)).1.mono_set
        (fun ξ hξ => ⟨by linarith [hξ.1], hξ.2.le⟩)
      calc ∫ ξ in Set.Ico 0 u, gowersOrliczDeriv w ξ
          ≤ ∫ _ξ in Set.Ico 0 u, stFund w m / (m : ℝ) :=
            MeasureTheory.setIntegral_mono_on hint_Ico
              (MeasureTheory.integrableOn_const (hs := measure_Ico_lt_top.ne))
              measurableSet_Ico hbound
        _ = (stFund w m / (m : ℝ)) * u := by
            rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
                ← intervalIntegral.integral_of_le hu0]
            simp; ring
     have hpt : ∀ i : Fin n,
      gowersOrlicz w (|x i| / (2 * r)) ≤ 1 / (n : ℝ) + 2 * Φ (|x i| / r) := by
      intro i
      set z := |x i| / r
      have hz0 : 0 ≤ z := by positivity
      have hΦz1 : Φ z ≤ 1 :=
       (single_le_sum (fun j _ =>
        hg.2.2.2.1 (|x j| / r) (div_nonneg (abs_nonneg _) hrp.le)) (mem_univ i)).trans hmod
      have hz1 : z ≤ 1 := by
       by_contra hgt
       have := s1_14 hΦ (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hz0)
        (lt_of_not_ge hgt)
       linarith
      have hΦz0 : 0 ≤ Φ z := hg.2.2.2.1 z hz0
      have heq : |x i| / (2 * r) = z / 2 := by ring
      rw [heq]
      by_cases hzn : z ≤ orliczInv Φ (1 / (n : ℝ))
      · have hle : z / 2 ≤ 1 / stFund w n := by
         have hfn : 0 < stFund w n := hfp.2.1 n (by omega) le_rfl
         rw [le_div_iff₀ hfn]
         have := (hfb n (by omega) le_rfl).2
         have := mul_le_mul_of_nonneg_right hzn hfn.le
         linarith [mul_comm z (stFund w n)]
        have hs := hF_slope n (by omega) le_rfl (z / 2) (by positivity) hle
        have h1 : (stFund w n / (n : ℝ)) * (z / 2) ≤ 1 / (n : ℝ) := by
         have hfn_nn : 0 ≤ stFund w n / (n : ℝ) :=
          div_nonneg (hfp.2.1 n (by omega) le_rfl).le (Nat.cast_nonneg n)
         calc (stFund w n / (n : ℝ)) * (z / 2)
             ≤ (stFund w n / (n : ℝ)) * (1 / stFund w n) :=
               mul_le_mul_of_nonneg_left hle hfn_nn
           _ = 1 / (n : ℝ) := by
               have hfn := (hfp.2.1 n (by omega) le_rfl).ne'; field_simp
        linarith
      · let A : Finset ℕ := (Finset.Icc 1 n).filter (fun j => orliczInv Φ (1 / (j : ℝ)) < z)
        have hAne : A.Nonempty :=
         ⟨n, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, le_rfl⟩, lt_of_not_ge hzn⟩⟩
        set j := A.min' hAne
        have hjA := min'_mem A hAne
        have hjI := mem_Icc.1 (mem_filter.1 hjA).1
        have hjne1 : j ≠ 1 := fun h => by
         have : orliczInv Φ (1 / (j : ℝ)) < z := (mem_filter.1 hjA).2
         rw [h, Nat.cast_one, one_div_one, hu1] at this; linarith
        set m := j - 1
        have hm1 : 1 ≤ m := by omega
        have hmj : m + 1 = j := by omega
        have hlo0 : orliczInv Φ (1 / (j : ℝ)) < z := (mem_filter.1 hjA).2
        have hlo : orliczInv Φ (1 / ((m + 1 : ℕ) : ℝ)) < z :=
         congrArg (fun t : ℕ => orliczInv Φ (1 / (t : ℝ)) < z) hmj.symm ▸ hlo0
        have hhi : z ≤ orliczInv Φ (1 / (m : ℝ)) := by
         by_contra hgt
         have := min'_le A m (mem_filter.2 ⟨mem_Icc.2 ⟨hm1, by omega⟩, lt_of_not_ge hgt⟩)
         omega
        have hΦ_gt : 1 / ((m + 1 : ℕ) : ℝ) ≤ Φ z := by
         obtain ⟨hu0, hΦu, -⟩ := s1_29 hΦ
          (show 0 ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity)
         exact hΦu ▸ (s1_28 hg (Set.mem_Ici.2 hu0) (Set.mem_Ici.2 hz0) hlo.le)
        have hle : z / 2 ≤ 1 / stFund w m := by
         have hfm : 0 < stFund w m := hfp.2.1 m hm1 (by omega)
         rw [le_div_iff₀ hfm]
         have := (hfb m hm1 (by omega)).2
         have := mul_le_mul_of_nonneg_right hhi hfm.le
         linarith [mul_comm z (stFund w m)]
        have hs := hF_slope m hm1 (by omega) (z / 2) (by positivity) hle
        have h1 : (stFund w m / (m : ℝ)) * (z / 2) ≤ 1 / (m : ℝ) := by
         have hfm_nn : 0 ≤ stFund w m / (m : ℝ) :=
          div_nonneg (hfp.2.1 m hm1 (by omega)).le (Nat.cast_nonneg m)
         calc (stFund w m / (m : ℝ)) * (z / 2)
             ≤ (stFund w m / (m : ℝ)) * (1 / stFund w m) :=
               mul_le_mul_of_nonneg_left hle hfm_nn
           _ = 1 / (m : ℝ) := by
               have hfm := (hfp.2.1 m hm1 (by omega)).ne'; field_simp
        have h2 : 1 / (m : ℝ) ≤ 2 * (1 / ((m + 1 : ℕ) : ℝ)) := by
         have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
         have hm1p : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
         rw [mul_one_div, div_le_div_iff₀ hmp hm1p]; push_cast
         have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
         linarith
        have hnp : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        linarith
     have hsumF : ∑ i : Fin n, gowersOrlicz w (|x i| / (2 * r)) ≤ 3 := by
      calc ∑ i : Fin n, gowersOrlicz w (|x i| / (2 * r))
          ≤ ∑ i : Fin n, (1 / (n : ℝ) + 2 * Φ (|x i| / r)) := sum_le_sum (fun i _ => hpt i)
        _ = 1 + 2 * ∑ i : Fin n, Φ (|x i| / r) := by
            rw [sum_add_distrib, ← mul_sum]; simp [show (n : ℝ) ≠ 0 by positivity]
        _ ≤ 3 := by linarith
     have hbound := s1_5 w ((1 / (2 * r)) • x)
     rw [hsym.2.2.1, abs_of_pos (show 0 < 1 / (2 * r) by positivity), one_div_mul_eq_div,
      div_le_iff₀ (by positivity)] at hbound
     have hsimp : ∑ i : Fin n, gowersOrlicz w (|((1 / (2 * r)) • x) i|) =
      ∑ i : Fin n, gowersOrlicz w (|x i| / (2 * r)) :=
      sum_congr rfl (fun i _ => by
       congr 1; rw [Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div, abs_div,
        abs_of_pos (mul_pos zero_lt_two hrp)])
     rw [hsimp] at hbound
     have hle8 : stNorm w x ≤ (1 + 3) * (2 * r) :=
      hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (mul_pos zero_lt_two hrp).le)
     dsimp only [r] at hle8; linarith
private theorem s1_23 {n : ℕ} (w : STWord n) (op : STOp) (x : Fin n → ℝ) :
 (match op with
  | .T => stNorm (.stepT w) (Fin.snoc x 0)
  | .S => stNorm (.stepS w) (Fin.snoc x 0)) = stNorm w x := by
 obtain ⟨hn1, hsym⟩ := stNorm_isOneSymmetricNorm w
 have hd_eq : (fun i : Fin n => descRearr (Fin.snoc x 0) i.castSucc) = descRearr x ∧
  descRearr (Fin.snoc x 0) (Fin.last n) = 0 := by
  have hpl : (List.ofFn (descRearr (Fin.snoc x 0))).Perm
   (List.ofFn ((Fin.snoc (descRearr x) (0 : ℝ) : Fin (n + 1) → ℝ))) := by
   obtain ⟨σ1, hσ1⟩ := s1_27 (Fin.snoc x 0)
   obtain ⟨σ0, hσ0⟩ := s1_27 x
   let σ0' : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.lastCases (Fin.last n) (fun i => (σ0 i).castSucc)
      invFun := Fin.lastCases (Fin.last n) (fun i => (σ0.symm i).castSucc)
      left_inv := Fin.lastCases (by simp) (fun i => by simp)
      right_inv := Fin.lastCases (by simp) (fun i => by simp) }
   let τ : Equiv.Perm (Fin (n + 1)) := σ1.trans σ0'.symm
   have hcomp : ∀ j : Fin (n + 1),
    descRearr ((Fin.snoc x (0 : ℝ) : Fin (n + 1) → ℝ)) j =
     (Fin.snoc (descRearr x) (0 : ℝ) : Fin (n + 1) → ℝ) (τ j) := by
    intro j; rw [hσ1 j]
    have hτ : τ j = σ0'.symm (σ1 j) := rfl
    rw [hτ]
    refine Fin.lastCases ?_ (fun i => ?_) (σ1 j)
    · simp [σ0']
    · simp only [σ0', Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, Fin.snoc_castSucc]
      rw [hσ0, σ0.apply_symm_apply]
   have hcnt : ∀ (a : ℝ) (m : ℕ) (f : Fin m → ℝ),
    (List.ofFn f).count a = (univ.filter (fun i => f i = a)).card := by
    intro a m; induction m with
    | zero => intro f; simp
    | succ m ih =>
     intro f
     rw [List.ofFn_succ, List.count_cons, ih (fun i => f i.succ),
      Fin.card_filter_univ_succ']
     by_cases h0 : f 0 = a <;> simp [h0, Nat.add_comm]
   rw [List.perm_iff_count]; intro a; rw [hcnt, hcnt]
   refine Finset.card_bij (fun j _ => τ j)
    (fun j hj => mem_filter.2 ⟨mem_univ _, (hcomp j).symm.trans (mem_filter.1 hj).2⟩)
    (fun _ _ _ _ h => τ.injective h)
    (fun j hj => ⟨τ.symm j, mem_filter.2 ⟨mem_univ _, by
     simpa [hcomp (τ.symm j)] using (mem_filter.1 hj).2⟩, τ.apply_symm_apply j⟩)
  have hanti_r : Antitone ((Fin.snoc (descRearr x) (0 : ℝ) : Fin (n + 1) → ℝ)) := by
   refine Fin.lastCases ?_ (fun i' => ?_)
   · refine Fin.lastCases (fun _ => by simp) (fun j' h => ?_)
     exact absurd (Fin.le_def.1 h)
      (by have := j'.2; simp only [Fin.val_last, Fin.val_castSucc]; omega)
   · refine Fin.lastCases (fun _ => by simp [s1_15 x i']) (fun j' h => ?_)
     simpa using s1_25 x (Fin.castSucc_le_castSucc_iff.1 h)
  have hleq : List.ofFn (descRearr ((Fin.snoc x (0 : ℝ) : Fin (n + 1) → ℝ))) =
   List.ofFn ((Fin.snoc (descRearr x) (0 : ℝ) : Fin (n + 1) → ℝ)) :=
   hpl.eq_of_pairwise (fun a b _ _ h1 h2 => le_antisymm h2 h1)
    (List.pairwise_iff_getElem.2 fun i j _ _ hij => by
     simp only [List.getElem_ofFn]; exact s1_25 _ (Fin.mk_le_mk.2 hij.le))
    (List.pairwise_iff_getElem.2 fun i j _ _ hij => by
     simp only [List.getElem_ofFn]; exact hanti_r (Fin.mk_le_mk.2 hij.le))
  have hpt : ∀ j : Fin (n + 1),
   descRearr ((Fin.snoc x (0 : ℝ) : Fin (n + 1) → ℝ)) j =
    (Fin.snoc (descRearr x) (0 : ℝ) : Fin (n + 1) → ℝ) j := fun j => by
   have h1 : (List.ofFn (descRearr ((Fin.snoc x (0 : ℝ) : Fin (n + 1) → ℝ))))[j.1]? =
    some (descRearr ((Fin.snoc x (0 : ℝ) : Fin (n + 1) → ℝ)) j) := by
    simp only [List.getElem?_ofFn, j.2, ↓reduceDIte]
   have h2 : (List.ofFn ((Fin.snoc (descRearr x) (0 : ℝ) : Fin (n + 1) → ℝ)))[j.1]? =
    some ((Fin.snoc (descRearr x) (0 : ℝ) : Fin (n + 1) → ℝ) j) := by
    simp only [List.getElem?_ofFn, j.2, ↓reduceDIte]
   exact Option.some.inj (h1.symm.trans ((congrArg (fun l : List ℝ => l[j.1]?) hleq).trans h2))
  exact ⟨funext fun i => by simp [hpt], by simp [hpt]⟩
 cases op with
 | T =>
  change opT (stNorm w) (Fin.snoc x 0) = stNorm w x
  rw [s1_19 hsym, hd_eq.1, s1_26 hsym]
 | S =>
  change opS (stNorm w) (Fin.snoc x 0) = stNorm w x
  rw [(opS_eq_waterFill hn1 hsym _).1]
  have hγ0 : waterFillLevel (Fin.snoc x 0) = 0 := by
   refine le_antisymm ?_ (opS_eq_waterFill hn1 hsym _).2.1
   refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, ?_⟩
   rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, abs_zero, add_zero]
   have : ∑ i : Fin n, max (descRearr (Fin.snoc x 0) i.castSucc) 0 =
    ∑ i : Fin n, descRearr x i :=
    sum_congr rfl (fun i _ => by
     rw [congrFun hd_eq.1 i, max_eq_left (s1_15 x i)])
   rw [this, s1_30]
  have hwf : waterFill (Fin.snoc x 0) = descRearr x := by
   funext i; simp [waterFill, hγ0, congrFun hd_eq.1 i, max_eq_left (s1_15 x i)]
  rw [hwf, s1_26 hsym]

/-- Infinite-dimensional Gowers sequence spaces `ℓ_U` (`U : ℕ → STOp`): monotone convergence and
nondegeneracy criterion for `seqGowersOrlicz U`, coincidence of `ℓ_U` and `ℓ_{F_U}`, and sharp
factor-`2` Luxemburg--Gowers--Amemiya sandwich. -/
theorem stSeqSpace_luxemburg_amemiya_sandwich (U : ℕ → STOp) :
    IsGenOrliczFunction (seqGowersOrlicz U) ∧
    (∀ u : ℝ, Filter.Tendsto (fun k : ℕ => gowersOrlicz (prefixSTWord U k) u)
      Filter.atTop (nhds (seqGowersOrlicz U u))) ∧
    (IsOrliczFunction (seqGowersOrlicz U) ↔
      ¬ BddAbove (Set.range fun k : ℕ => stFund (prefixSTWord U k) (k + 1))) ∧
    (∀ x : ℕ → ℝ, MemSTSeqSpace U x ↔ MemOrliczSeqSpace (seqGowersOrlicz U) x) ∧
    (∀ x : ℕ → ℝ, MemSTSeqSpace U x →
      seqOrliczNorm (seqGowersOrlicz U) x ≤ stSeqNorm U x ∧
      stSeqNorm U x ≤ seqAmemiyaNorm (seqGowersOrlicz U) x ∧
      seqAmemiyaNorm (seqGowersOrlicz U) x ≤ 2 * seqOrliczNorm (seqGowersOrlicz U) x) := by
 let F : ℕ → ℝ → ℝ := fun k => gowersOrlicz (prefixSTWord U k)
 set Finf := seqGowersOrlicz U
 have hanti : ∀ u : ℝ, Antitone (fun k => F k u) := fun u =>
  antitone_nat_of_succ_le fun k => by
   dsimp only [F, prefixSTWord]
   cases U k with
   | S => exact le_rfl
   | T =>
    change gowersStep (k + 1) (F k u) ≤ F k u
    refine max_le ?_ (by linarith [show (0 : ℝ) <
     1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) by positivity])
    exact mul_le_of_le_one_left (s1_8 _ _)
     ((div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_succ (k + 1)))
 have hbdd : ∀ u : ℝ, BddBelow (Set.range fun k => F k u) :=
  fun u => ⟨0, by rintro _ ⟨k, rfl⟩; exact s1_8 _ _⟩
 have htend : ∀ u : ℝ, Tendsto (fun k => F k u) atTop (nhds (Finf u)) :=
  fun u => tendsto_atTop_ciInf (hanti u) (hbdd u)
 have hF0 : Finf 0 = 0 := tendsto_nhds_unique (htend 0)
  (by simp [F, (gowersOrlicz_structure_and_young _).1.1])
 have hFnn : ∀ u : ℝ, 0 ≤ Finf u := fun u => le_csInf ⟨_, 0, rfl⟩
  (by rintro _ ⟨k, rfl⟩; exact s1_8 _ _)
 have hFlip : ∀ u v : ℝ, |Finf u - Finf v| ≤ |u - v| := fun u v =>
  le_of_tendsto ((htend u).sub (htend v)).abs
   (Eventually.of_forall fun k =>
    (s1_1 (prefixSTWord U k)).2.2.2 u v)
 have hFcont : Continuous Finf := Metric.continuous_iff.2 fun x ε hε =>
  ⟨ε, hε, fun y hxy => lt_of_le_of_lt (hFlip y x) hxy⟩
 have hFconv : ConvexOn ℝ (Set.Ici 0) Finf := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (htend (a • x + b • y))
   (((htend x).const_mul a).add ((htend y).const_mul b))
   (Eventually.of_forall fun k =>
    (gowersOrlicz_structure_and_young (prefixSTWord U k)).2.2.2.1.2
     (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
 have hF2 : 1 ≤ Finf 2 := ge_of_tendsto (htend 2) (Eventually.of_forall fun k => by
  have h2k := (s1_1 (prefixSTWord U k)).1 1 le_rfl (by omega) 2
  rw [(s1_39 (prefixSTWord U k)).1] at h2k
  have hkp : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
  have h21 : (1 : ℝ) / (1 : ℕ) * |(2 : ℝ)| - 1 / (1 : ℕ) = 1 := by norm_num
  linarith)
 have hgen : IsGenOrliczFunction Finf :=
  ⟨hF0, hFcont.continuousOn, hFconv, fun u _ => hFnn u, ⟨2, zero_lt_two, by linarith⟩⟩
 let L : ℕ → ℝ := fun k => stFund (prefixSTWord U k) (k + 1)
 have hL_eq : ∀ k m : ℕ, 1 ≤ m → m ≤ k + 1 → stFund (prefixSTWord U k) m = L (m - 1) := by
  intro k; induction k with
  | zero => intro m hm1 hmn; obtain rfl : m = 1 := by { omega }; rfl
  | succ k ih =>
   intro m hm1 hmn
   by_cases hmk : m ≤ k + 1
   · dsimp only [prefixSTWord]
     cases U k with
     | T =>
      change stFund (prefixSTWord U k) (min m (k + 1)) = L (m - 1)
      rw [Nat.min_eq_left hmk]; exact ih m hm1 hmk
     | S =>
      change (if m ≤ k + 1 then stFund (prefixSTWord U k) m else _) = L (m - 1)
      rw [if_pos hmk]; exact ih m hm1 hmk
   · obtain rfl : m = k + 2 := by { omega }; rfl
 have hL_mono : Monotone L := monotone_nat_of_le_succ fun k => by
  have := ((s1_39 (prefixSTWord U (k + 1))).2.2.2 (k + 1) (k + 2)
   (by omega) (by omega) le_rfl).1
  rwa [hL_eq (k + 1) (k + 1) (by omega) (by omega), show k + 1 - 1 = k by omega] at this
 have hL_pos : ∀ k, 0 < L k := fun k =>
  (s1_39 (prefixSTWord U k)).2.1 (k + 1) (by omega) le_rfl
 have hnondeg : IsOrliczFunction Finf ↔ ¬ BddAbove (Set.range L) := by
  constructor
  · intro horl ⟨M, hM⟩
    have hMp : 0 < M := lt_of_lt_of_le (hL_pos 0) (hM ⟨0, rfl⟩)
    set u₀ := 1 / M
    have hu₀p : 0 < u₀ := one_div_pos.2 hMp
    have hle_k : ∀ k : ℕ, F k u₀ ≤ 1 / ((k + 1 : ℕ) : ℝ) := fun k => by
     have hu_le : u₀ ≤ 1 / L k := one_div_le_one_div_of_le (hL_pos k) (hM ⟨k, rfl⟩)
     dsimp only [F]
     rw [(s1_1 (prefixSTWord U k)).2.1 u₀ hu₀p.le hu_le]
     calc (L k / ((k + 1 : ℕ) : ℝ)) * u₀
         ≤ (L k / ((k + 1 : ℕ) : ℝ)) * (1 / L k) :=
           mul_le_mul_of_nonneg_left hu_le (div_nonneg (hL_pos k).le (by positivity))
       _ = 1 / ((k + 1 : ℕ) : ℝ) := by have := (hL_pos k).ne'; field_simp
    have hFinf0 : Finf u₀ ≤ 0 := by
     refine le_of_forall_pos_le_add (fun ε hε => ?_)
     rw [zero_add]; obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
     have h1 : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_right hk hε
      rw [one_div_mul_cancel hε.ne'] at this
      push_cast; linarith
     exact (csInf_le (hbdd u₀) ⟨k, rfl⟩).trans ((hle_k k).trans h1)
    linarith [horl.2.2.2 u₀ hu₀p]
  · intro hnbdd
    refine ⟨hF0, hFcont.continuousOn, hFconv, fun u hu => ?_⟩
    have : ∃ m : ℕ, 2 / u < L m := by
     by_contra hall
     exact hnbdd ⟨2 / u, by rintro _ ⟨m, rfl⟩; exact not_lt.1 fun h => hall ⟨m, h⟩⟩
    obtain ⟨m, hm⟩ := this
    have hpos_m : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Finf u := by
     refine le_csInf ⟨_, 0, rfl⟩ ?_
     rintro _ ⟨k, rfl⟩
     have hle_km : F (max k m) u ≤ F k u := hanti u (le_max_left k m)
     refine le_trans ?_ hle_km
     have hsm := (s1_1 (prefixSTWord U (max k m))).1
      (m + 1) (by omega) (by omega) u
     rw [hL_eq (max k m) (m + 1) (by omega) (by omega), show m + 1 - 1 = m by omega,
      abs_of_pos hu] at hsm
     have h2 : 2 < L m * u := (div_lt_iff₀ hu).1 hm
     have h3 : 1 / ((m + 1 : ℕ) : ℝ) ≤
      (L m / ((m + 1 : ℕ) : ℝ)) * u - 1 / ((m + 1 : ℕ) : ℝ) := by
      have : (L m / ((m + 1 : ℕ) : ℝ)) * u - 1 / ((m + 1 : ℕ) : ℝ) =
       (L m * u - 1) / ((m + 1 : ℕ) : ℝ) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
     have h4 : (0 : ℝ) < 1 / ((max k m + 1 : ℕ) : ℝ) := by positivity
     linarith
    exact lt_of_lt_of_le (by positivity) hpos_m
 let pnorm : ℕ → (ℕ → ℝ) → ℝ :=
  fun k x => stNorm (prefixSTWord U k) (fun i : Fin (k + 1) => x i.1)
 have hpnorm_pad : ∀ (k d : ℕ) (z : Fin (k + 1) → ℝ),
  stNorm (prefixSTWord U (k + d))
   (fun i : Fin (k + d + 1) => if h : i.1 < k + 1 then z ⟨i.1, h⟩ else 0) =
  stNorm (prefixSTWord U k) z := by
  intro k d; induction d with
  | zero =>
   intro z; congr 1; funext i; exact dif_pos i.2
  | succ d ih =>
   intro z
   let z' : Fin (k + d + 1) → ℝ := fun i => if h : i.1 < k + 1 then z ⟨i.1, h⟩ else 0
   have hsnoc : (fun i : Fin (k + (d + 1) + 1) =>
    if h : i.1 < k + 1 then z ⟨i.1, h⟩ else 0) = Fin.snoc z' 0 := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [show ¬(k + (d + 1) < k + 1) by omega]
    · simp [z']
   have hpad := s1_23 (prefixSTWord U (k + d)) (U (k + d)) z'
   rw [hsnoc]
   dsimp only [prefixSTWord]
   cases hU : U (k + d) <;> simp only [hU] at hpad <;> exact hpad.trans (ih z)
 have hpnorm_mono : ∀ (x : ℕ → ℝ), Monotone (fun k => pnorm k x) := fun x =>
  monotone_nat_of_le_succ fun k => by
   have hpad := hpnorm_pad k 1 (fun i : Fin (k + 1) => x i.1)
   dsimp only [pnorm]; rw [← hpad]
   refine s1_52 (stNorm_isOneSymmetricNorm _).2 (fun i => ?_)
   split_ifs <;> simp
 have hpnorm_nn : ∀ k x, 0 ≤ pnorm k x := fun k x => (stNorm_isOneSymmetricNorm _).2.1 _
 have hlow_seq : ∀ (x : ℕ → ℝ) (r : ℝ), 0 < r → (∀ k, pnorm k x ≤ r) →
  ∀ N, ∑ i ∈ Finset.range N, Finf (|x i| / r) ≤ 1 := by
  intro x r hr hle N
  have h1 : stNorm (prefixSTWord U N) ((1 / r) • fun i : Fin (N + 1) => x i.1) ≤ 1 := by
   rw [(stNorm_isOneSymmetricNorm _).2.2.2.1, abs_of_pos (one_div_pos.2 hr),
    one_div_mul_eq_div, div_le_one hr]
   exact hle N
  have hmod := s1_4 (prefixSTWord U N) h1
  calc ∑ i ∈ Finset.range N, Finf (|x i| / r)
      ≤ ∑ i ∈ Finset.range N, F N (|x i| / r) :=
        sum_le_sum (fun i _ => csInf_le (hbdd _) ⟨N, rfl⟩)
    _ ≤ ∑ i : Fin (N + 1), F N (|x i.1| / r) := by
        rw [Fin.sum_univ_castSucc]
        have : ∑ i : Fin N, F N (|x i.1| / r) = ∑ i ∈ Finset.range N, F N (|x i| / r) :=
          Fin.sum_univ_eq_sum_range (fun i => F N (|x i| / r)) N
        simpa [this] using s1_8 (prefixSTWord U N) (|x N| / r)
    _ ≤ 1 := by
        have heq : ∑ i : Fin (N + 1), F N (|x i.1| / r) =
            ∑ i : Fin (N + 1), gowersOrlicz (prefixSTWord U N)
              (|((1 / r) • fun j : Fin (N + 1) => x j.1) i|) :=
          sum_congr rfl (fun i _ => by
            dsimp only [F]; congr 1
            rw [Pi.smul_apply, smul_eq_mul, one_div_mul_eq_div, abs_div, abs_of_pos hr])
        exact heq.trans_le hmod
 have hhigh_seq : ∀ (x : ℕ → ℝ) (t M : ℝ), 0 < t → 0 ≤ M →
  (∀ N, ∑ i ∈ Finset.range N, Finf (t * |x i|) ≤ M) →
  ∀ k, pnorm k x ≤ (1 + M) / t := by
  intro x t M ht _ hsum k
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have htend_sum : Tendsto (fun d : ℕ => ∑ i : Fin (k + 1), F (k + d) (t * |x i.1|))
   atTop (nhds (∑ i : Fin (k + 1), Finf (t * |x i.1|))) :=
   tendsto_finsetSum _ (fun i _ =>
    (htend _).comp ((tendsto_add_atTop_nat k).congr fun d => Nat.add_comm d k))
  have hlim_le : ∑ i : Fin (k + 1), Finf (t * |x i.1|) ≤ M := by
   rw [Fin.sum_univ_eq_sum_range (fun i => Finf (t * |x i|)) (k + 1)]; exact hsum (k + 1)
  obtain ⟨d, hd⟩ := (htend_sum.eventually
   (gt_mem_nhds (show (∑ i : Fin (k + 1), Finf (t * |x i.1|)) < M + t * ε by
    linarith [mul_pos ht hε]))).exists
  let z : Fin (k + d + 1) → ℝ := fun i => if i.1 < k + 1 then t * x i.1 else 0
  have hpk : t * pnorm k x = stNorm (prefixSTWord U (k + d)) z := by
   have hp := hpnorm_pad k d (fun i : Fin (k + 1) => t * x i.1)
   have hsc := (stNorm_isOneSymmetricNorm (prefixSTWord U k)).2.2.2.1 t
    (fun i : Fin (k + 1) => x i.1)
   rw [abs_of_pos ht] at hsc
   exact hsc.symm.trans (hp.symm.trans (by congr 1))
  have hst := s1_5 (prefixSTWord U (k + d)) z
  have hmod_eq : ∑ i : Fin (k + d + 1), F (k + d) |z i| =
   ∑ i : Fin (k + 1), F (k + d) (t * |x i.1|) := by
   rw [← sum_filter_add_sum_filter_not univ (fun i : Fin (k + d + 1) => i.1 < k + 1)]
   have h0 : ∑ i ∈ univ.filter (fun i : Fin (k + d + 1) => ¬(i.1 < k + 1)),
    F (k + d) |z i| = 0 := sum_eq_zero (fun i hi => by
    have hzi : z i = 0 := if_neg (mem_filter.1 hi).2
    rw [hzi, abs_zero]; exact (gowersOrlicz_structure_and_young _).1.1)
   rw [h0, add_zero]
   refine Finset.sum_bij (fun i hi => (⟨i.1, (mem_filter.1 hi).2⟩ : Fin (k + 1)))
    (fun _ _ => mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (congrArg (fun a : Fin (k + 1) => a.1) h))
    (fun j _ => ⟨⟨j.1, by omega⟩, mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)
    (fun i hi => by
     have hzi : z i = t * x i.1 := if_pos (mem_filter.1 hi).2
     rw [hzi, abs_mul, abs_of_pos ht])
  rw [← hpk] at hst
  have : t * pnorm k x ≤ 1 + M + t * ε := by
   have : ∑ i : Fin (k + d + 1), gowersOrlicz (prefixSTWord U (k + d)) |z i| =
    ∑ i : Fin (k + 1), F (k + d) (t * |x i.1|) := hmod_eq
   linarith
  calc pnorm k x ≤ (1 + M + t * ε) / t := (le_div_iff₀ ht).2 (by linarith)
    _ = (1 + M) / t + ε := by field_simp
 have hmem_iff : ∀ x : ℕ → ℝ, MemSTSeqSpace U x ↔ MemOrliczSeqSpace Finf x := by
  intro x; constructor
  · rintro ⟨B, hB⟩
    set r := max B 1
    have hrp : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact ⟨r, hrp, hlow_seq x r hrp (fun k => (hB ⟨k, rfl⟩).trans (le_max_left _ _))⟩
  · rintro ⟨r, hr, hsum⟩
    refine ⟨2 * r, ?_⟩; rintro _ ⟨k, rfl⟩
    have := hhigh_seq x (1 / r) 1 (one_div_pos.2 hr) zero_le_one
     (fun N => by simp_rw [one_div_mul_eq_div]; exact hsum N) k
    rw [one_div, div_inv_eq_mul] at this; linarith
 refine ⟨hgen, htend, hnondeg, hmem_iff, fun x hx => ?_⟩
 let S := {r : ℝ | 0 < r ∧ ∀ N, ∑ i ∈ Finset.range N, Finf (|x i| / r) ≤ 1}
 let A := {r : ℝ | ∃ t : ℝ, 0 < t ∧ 0 ≤ t * r - 1 ∧
  ∀ N, ∑ i ∈ Finset.range N, Finf (t * |x i|) ≤ t * r - 1}
 have hSne : S.Nonempty := (hmem_iff x).1 hx
 have hSbdd : BddBelow S := ⟨0, fun r hr => hr.1.le⟩
 have hAne : A.Nonempty := by
  obtain ⟨r, hr, hs⟩ := hSne
  exact ⟨2 * r, 1 / r, one_div_pos.2 hr,
   by rw [one_div_mul_eq_div, mul_div_cancel_right₀ _ hr.ne']; norm_num,
   fun N => by
    rw [one_div_mul_eq_div, mul_div_cancel_right₀ _ hr.ne']
    simp_rw [one_div_mul_eq_div]; exact (hs N).trans_eq (by norm_num)⟩
 have hAbdd : BddBelow A := ⟨0, by
  rintro r ⟨t, ht, htr, -⟩
  have : 1 ≤ t * r := by linarith
  exact le_of_lt (pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one this) ht.le)⟩
 have h1 : seqOrliczNorm Finf x ≤ stSeqNorm U x := by
  have hnn : 0 ≤ stSeqNorm U x := (hpnorm_nn 0 x).trans (le_csSup hx ⟨0, rfl⟩)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  refine csInf_le hSbdd ⟨by linarith, hlow_seq x _ (by linarith)
   (fun k => (le_csSup hx ⟨k, rfl⟩).trans (lt_add_of_pos_right (stSeqNorm U x) hε).le)⟩
 have h2 : stSeqNorm U x ≤ seqAmemiyaNorm Finf x := by
  refine le_csInf hAne ?_
  rintro r ⟨t, ht, htr, hs⟩
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨k, rfl⟩
  have := hhigh_seq x t (t * r - 1) ht htr hs k
  have hsimp : (1 + (t * r - 1)) / t = r := by field_simp; ring
  rwa [hsimp] at this
 have h3 : seqAmemiyaNorm Finf x ≤ 2 * seqOrliczNorm Finf x := by
  have : (1 / 2) * seqAmemiyaNorm Finf x ≤ seqOrliczNorm Finf x := by
   refine le_csInf hSne (fun r hr => ?_)
   have hA : 2 * r ∈ A := ⟨1 / r, one_div_pos.2 hr.1,
    by rw [one_div_mul_eq_div, mul_div_cancel_right₀ _ hr.1.ne']; norm_num,
    fun N => by
     rw [one_div_mul_eq_div, mul_div_cancel_right₀ _ hr.1.ne']
     simp_rw [one_div_mul_eq_div]; exact (hr.2 N).trans_eq (by norm_num)⟩
   have hleA : seqAmemiyaNorm Finf x ≤ 2 * r := csInf_le hAbdd hA
   linarith
  linarith
 exact ⟨h1, h2, h3⟩

end

/-! ### Section 3: Continuous Function ST-Spaces, Gowers Limit Spaces, and Bijective Converse -/
noncomputable section
open Set Filter intervalIntegral
open Or (inl inr)
open MeasureTheory (volume measure_mono_null measure_singleton ae_restrict_iff'
  setIntegral_nonneg_of_ae_restrict measure_biUnion_finset)
open Finset (sum_sub_distrib sum_add_distrib sum_eq_zero sum_eq_single sum_mul)
open FuncSTOp (factor dual)
private abbrev s2_dg:=le_refl (0:ℝ)
private abbrev s2_e:=ℝ->ℝ
private abbrev s2_U:=s2_e->ℝ
private abbrev s2_a:=@le_rfl
private abbrev s2_b:=IsStepFuncOn
private abbrev s2_c:=funcRearr
private abbrev s2_d:=funcHorizon
private abbrev s2_f:=@if_pos
private abbrev s2_g:=funcSTGrowthAux
private abbrev s2_h:=@le_of_not_gt
private abbrev s2_i:=@mul_le_mul_of_nonneg_left
private abbrev s2_j:=@mul_pos
private abbrev s2_m:=@le_antisymm
private abbrev s2_o:=@congrArg.{1,1}
private abbrev s2_t:=@if_neg
private abbrev s2_z:=@abs_nonneg
private abbrev s2_A:=@mul_assoc
private abbrev s2_B:=funcSTNormAux
private abbrev s2_D:=@mul_comm
private abbrev s2_H:=@abs_of_nonneg
private abbrev s2_I:=funcOpT
private abbrev s2_L:=@abs_of_pos
private abbrev s2_N:=@le_csInf
private abbrev s2_O:=@div_pos
private abbrev s2_Q:=@le_of_not_ge
private abbrev s2_W:=@eq_or_lt_of_le
private abbrev s2_Y:=(@min_eq_left ℝ _)
private abbrev s2_Z:=funcOpS
private abbrev s2_4:=@div_mul_eq_mul_div
private abbrev s2_5:=funcDualNorm
private abbrev s2_6:=@sub_pos
private abbrev s2_7 {n} (i : Fin n):=i.castSucc_lt_succ
private abbrev s2_9:=growthCross
private abbrev s2_aa:=@sub_nonneg
private abbrev s2_ae:=funcWaterFillLevel
private abbrev s2_af:=@div_le_iff₀
private abbrev s2_ag:=(@min_eq_right ℝ _)
private abbrev s2_al:=funcGowersOrliczAux
private abbrev s2_am:=@lt_of_not_ge
private abbrev s2_an:=(@zero_lt_one ℝ _ _ _ _)
private abbrev s2_ap:=funcSTNorm
private abbrev s2_au:=@Fin.castSucc
private abbrev s2_av:=Real.dist_eq
private abbrev s2_aw:=funcSTGrowth
private abbrev s2_ay:=(@zero_le_one ℝ _ _ _ _)
private abbrev s2_aD:=@mul_div_cancel₀
private abbrev s2_aE:=@div_mul_cancel₀
private abbrev s2_aF:=IsGrowthFunction
private abbrev s2_aH:=growthOrlicz
private abbrev s2_aJ:=dualGrowth
private abbrev s2_aK:=@descRearr
private abbrev s2_aP:=@mul_le_mul_of_nonneg_right
private abbrev s2_aQ:=(@indicator_of_mem ℝ ℝ _)
private abbrev s2_aS:=halfLineCross
private abbrev s2_aT:=@integral_sub
private abbrev s2_aU:=@MonotoneOn
private abbrev s2_aW:=@half_pos
private abbrev s2_aZ:=@integral_const_mul
private abbrev s2_a0:=@embedStepVec
private abbrev s2_a6:=@Fin.last
private abbrev s2_ba:=@mul_nonneg
private abbrev s2_bb:=@div_le_div_of_nonneg_right
private abbrev s2_bd:=@div_le_iff₀'
private abbrev s2_bf:=(@max_eq_left ℝ _)
private abbrev s2_bk:=@List.forall_mem_cons
private abbrev s2_bp:=@one_lt_div
private abbrev s2_bq:=FuncSTSpec
private abbrev s2_bt:=@intervalIntegrable_const
private abbrev s2_bu:=(@indicator_of_notMem ℝ ℝ _)
private abbrev s2_bw:=IsOrliczFunction
private abbrev s2_bz:=@le_div_iff₀
private abbrev s2_bA:=@mul_left_comm
private abbrev s2_bE:=@half_lt_self
private abbrev s2_bH:=@div_nonneg
private abbrev s2_bK:=@Equiv.sum_comp
private abbrev s2_bL:=@integral_congr
private abbrev s2_bM:=@le_div_iff₀'
private abbrev s2_bN:=@lt_div_iff₀
private abbrev s2_bR:=@one_div_le_one_div_of_le
private abbrev s2_bS:=@lt_mul_of_one_lt_left
private abbrev s2_bT:=@mul_div_mul_left
private abbrev s2_bU:=IsHalfLineGrowth
private abbrev s2_b6:=@Fin.succ_le_castSucc_iff
private abbrev s2_b7:=@le_of_forall_pos_le_add
private abbrev s2_b8:=@le_mul_of_one_le_left
private abbrev s2_b9:=@le_of_mul_le_mul_left
private abbrev s2_ca:=@Finset.mem_filter
private abbrev s2_cb:=@Finset.sum_le_sum
private abbrev s2_cc:=@Finset.mem_image
private abbrev s2_cv:=@div_mul_div_cancel₀
private abbrev s2_cx:=@integral_mul_const
private abbrev s2_cy:=@inv_mul_le_iff₀'
private abbrev s2_cz:=@div_div_eq_mul_div
private abbrev s2_cA:=@Nat.lt_succ_of_le
private abbrev s2_cB:=@inv_mul_le_iff₀
private abbrev s2_cW:=@List.pairwise_iff_getElem
private abbrev s2_cX:=@div_le_div_of_nonneg_left
private abbrev s2_cY:=@inv_le_iff_one_le_mul₀'
private abbrev s2_cZ:=@Metric.continuousOn_iff
private abbrev s2_c0:=@mul_lt_mul_of_pos_right
private abbrev s2_c1:=@mul_div_cancel_left₀
private abbrev s2_c2:=@List.forall_mem_append
private theorem s2_T {a : ℝ}:0<a->0<1/a:=one_div_pos.mpr
private theorem s2_aB {a : ℝ}:0<a->0<a⁻¹:=inv_pos.mpr
private abbrev s2_M {a b : ℝ}:=min_le_right a b
private abbrev s2_ac {a b : ℝ}:=min_le_left a b
private abbrev s2_aM {a b : ℝ}:=le_max_right a b
private abbrev s2_aN {a b : ℝ}:=le_max_left a b
private theorem s2_F:∀{α} {p:α->Prop} {a l},(∀x∈a::l,p x)->p a∧∀x∈l,p x:=s2_bk.mp
private abbrev s2_cs:=@Metric.tendsto_nhdsWithin_nhds
private abbrev s2_ct:=@tendsto_atTop_atTop
private abbrev s2_aX:=halfLineGrowthOrlicz
private abbrev s2_aj:=limitGowersNorm
private theorem s2_ak:∀{α}{s:Finset α}{a b:α->ℝ},(∀i,a i=b i)->∑ i∈s,a i=∑ i∈s,b i:=fun h=>
 Finset.sum_congr rfl fun i _=>h i
private abbrev s2_u (l : List FuncSTOp):=∀ x∈l,x.Valid
private abbrev s2_G (s : ℝ) : s2_e:=indicator (Ico 0 s) fun _=>1
private abbrev s2_a7 (f) (u):=∀ s,0≤s->s<u->s2_c f s=s2_c f 0
private abbrev s2_b5 (g : s2_e):=Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds 0)
private abbrev s2_0 (f : s2_e) (a b):=IntervalIntegrable f volume a b
private abbrev s2_V {m} (p : Fin (m + 1) -> ℝ) (j : Fin m):=p j.succ - p (s2_au j)
private abbrev s2_l (u) (f : s2_e) (s):=if 0≤s∧s<u then f s else 0
private abbrev s2_K (t a) (f):=s2_l t fun s=>max (s2_c f s) (s2_ae t a f)
private theorem s2_aY:∀{S}{x:ℝ},(∀y∈S,0≤y)->x∈S->sInf S≤x:=fun h m=>csInf_le ⟨0,h⟩ m
private theorem s2_ad:∀{P:ℝ->Prop}{x:ℝ},0<x∧P x->sInf {y | 0<y∧P y}≤x:=fun m=>s2_aY (fun _ h=>
 h.1.le) m
private theorem s2_p:∀{a:ℝ},1<a->0<a:=fun h=>s2_an.trans h
private theorem s2_x:∀{t a:ℝ},0<t->1<a->t≤a*t:=fun b c=>s2_b8 b.le c.le
private theorem s2_bi {t s : ℝ} (h : ¬(0 ≤ s ∧ s < t)):s<0∨t≤s:=if n:s<0 then inl n else inr
 (s2_h fun k=>h ⟨s2_h n,k⟩)
private structure s2_S (t : ℝ) (m : ℕ) (p : Fin (m + 1) -> ℝ) (v : Fin m -> ℝ) (f : s2_e) : Prop
  where
 a:0<t
 b:∀s,s<0∨t≤s->f s=0
 c:p 0=0
 d:p (s2_a6 m)=t
 e:StrictMono p
 k:∀(j:Fin m) s,p j.castSucc≤s->s<p j.succ->f s=v j
private theorem s2_cS {m k : ℕ} (a : k < m) (w : Fin m -> ℝ):(∑ j : Fin m,if j.1<k+1 then w j else
 0)=(∑ j:Fin m,if j.1<k then w j else 0)+w ⟨k,a⟩:=by
 rw[show w ⟨k,a⟩=∑ j,if j=⟨k,a⟩then w j else 0 by simp,<-sum_add_distrib];refine s2_ak fun j=>?_;
  by_cases e:j=⟨k,a⟩; · simp[e]
 simp[e,show j.1≠k from fun h=>e (Fin.ext h),le_iff_lt_or_eq]
private theorem s2_da:∀(S:Finset ℝ){t:ℝ},0<t->(0:ℝ)∈S->t∈S->(∀x∈S,0≤x∧x≤t)->∃(m:ℕ) (p:Fin (m+1)->
 ℝ),p 0=0∧p (s2_a6 m)=t∧ StrictMono p∧(∀i,p i∈S)∧∀(j:Fin m),∀c∈S,¬(p j.castSucc<c∧c<p j.succ):=by
 intro S t r o f q;let d:S.card-1+1=(S.sort (· ≤ ·)).length:=by
  have:=Finset.card_pair r.ne▸Finset.card_le_card (Finset.insert_subset o
   (Finset.singleton_subset_iff.mpr f));rw[Finset.length_sort];omega
 let p (i:Fin (S.card-1+1)):=(S.sort (· ≤ ·))[i.1]'(d▸i.2);let g:StrictMono p:=fun i j h=>
  lt_of_le_of_ne (s2_cW.mp (S.pairwise_sort _) _ _ (d▸i.2) (d▸j.2) h) (s2_cW.mp (S.sort_nodup _) _ _
  (d▸i.2) (d▸j.2) h);let l i:p i∈S:=(S.mem_sort _).mp (List.getElem_mem _);have n x (hx:x∈S):∃i,p
  i=x:=let⟨k,s,e⟩:=List.getElem_of_mem ((S.mem_sort _).mpr hx);⟨⟨k,d.symm▸s⟩,e⟩
 exact⟨_,p,let⟨i,e⟩:=n 0 o;s2_m (e▸g.monotone i.zero_le) (q _ (l 0)).1,
  let⟨i,e⟩:=n t f;s2_m (q _ (l _)).2 (e▸g.monotone i.le_last),g,l,
  fun j c u ⟨a,b⟩=>let⟨k,e⟩:=n c u;by
   have:j.1<k.1:=g.lt_iff_lt.mp (e▸a);have:k.1<j.1+1:=g.lt_iff_lt.mp (e▸b);omega⟩
private theorem s2_cI {n} (f : Fin n -> ℝ) (e : Equiv.Perm (Fin n)):(List.ofFn fun i=>f (e
 i)).Perm (List.ofFn f):=List.perm_iff_count.mpr fun v=>by
 have a(l:List ℝ):l.count v=(l.map fun z=>if z=v then 1 else 0).sum:=by
  induction l with | nil=>rfl | cons _ _ h=>simp[List.count_cons,h,Nat.add_comm]
 simpa[a,List.map_ofFn,List.sum_ofFn]using Equiv.sum_comp e fun i=>if f i=v then(1:ℕ)else 0
private theorem s2_cw {n} (x : Fin n -> ℝ):(∀i,0≤s2_aK x i)∧Antitone (s2_aK x)∧∃e :
 Equiv.Perm (Fin n),∀i,s2_aK x i= |x (e i)|:=by
 have g {m}:∀(l:List ℝ) (w:Fin m->ℝ),l.Perm (List.ofFn w)->∃e:Equiv.Perm (Fin m),∀i,l.getD i.1
  0=w (e i):=by
  induction m with
  | zero=>exact fun _ _ _=>⟨.refl _,fun i=>i.elim0⟩
  | succ _ o=>
   rintro(_ | ⟨a,l⟩) w h; · simpa using h.length_eq
   obtain⟨k,rfl⟩:=List.mem_ofFn.mp (h.subset List.mem_cons_self);let q:=Equiv.swap (0:Fin _) k;let⟨
    e,b⟩:=o l (fun j=>w (q j.succ)) (List.Perm.cons_inv ((h.trans (s2_cI w q).symm).trans (by
    simp[List.ofFn_succ,q])));exact⟨Equiv.trans ⟨Fin.cases 0 (Fin.succ∘e),Fin.cases 0
     (Fin.succ∘e.symm),Fin.cases rfl fun _=>by simp,Fin.cases rfl fun _=>by simp⟩ q,Fin.cases (by
     simp[q]) fun j=>by simpa using b j⟩
 set l:=(List.ofFn fun i=>|x i|).mergeSort (· ≥ ·);let c:l.length=n:=by simp[l]
 let⟨e,b⟩:=g l _ (List.mergeSort_perm _ _);exact⟨fun i=>(s2_z (x (e i))).trans_eq (b i).symm,fun i
  j h=>(s2_W (Fin.le_def.mp h)).elim (fun q=>by rw[Fin.ext q]) fun q=>by
  let d:i.1<l.length:=c.symm▸i.2;let f:j.1<l.length:=c.symm▸j.2;simpa[descRearr,l,
   List.getD_eq_getElem?_getD,d,f]using s2_cW.mp (List.pairwise_mergeSort' (· ≥ ·) (List.ofFn fun
   k=>|x k|)) i.1 j.1 d f q,e,b⟩
private theorem s2_X:∀{t m p v f},s2_S t m p v f->∀(i:Fin (m+1)),0≤p i∧p i≤t:=fun a i=>⟨
 a.c▸a.e.monotone i.zero_le,a.d▸a.e.monotone i.le_last⟩
private theorem s2_ci:∀{t m p v f},s2_S t m p v f->∀(k:Fin (m+1)),p k=∑ j : Fin m,if
 j.1<k.1 then s2_V p j else 0:=by
 intro _ _ _ _ _ b k;obtain⟨k,a⟩:=k;induction k with
 | zero=>simpa using b.c
 | succ k d=>rw[s2_cS (Nat.lt_of_succ_lt_succ a),<-d (Nat.lt_of_succ_lt a)];simp[s2_V]
private theorem s2_as:∀{t m p v f},s2_S t m p v f->∀{s:ℝ},0≤s->s<t->∃j : Fin m,p
 j.castSucc≤s∧s<p j.succ:=by
 intro _ m p _ _ e s g i;have l(k:ℕ):∀(a:k≤m),s<p ⟨k,s2_cA a⟩->∃j:Fin m,p j.castSucc≤s∧s<p
  j.succ:=by
  induction k with
  | zero=>exact fun _ h=>absurd (e.c▸h) g.not_gt
  | succ k n=>exact fun a h=>let b:k<m:=a;if c:p ⟨k,s2_cA b.le⟩≤s then⟨⟨k,b⟩,c,h⟩else n b.le (s2_am
    c)
 exact l m s2_a (e.d.symm▸i)
private theorem s2_cn:∀{t}{f:s2_e}(S:Finset ℝ),0<t->(∀s,s<0∨t≤s->f s=0)->(0:ℝ)∈S->t∈S->(∀x∈S,0≤x∧
 x≤t)->(∀a∈S,∀b∈S,a<b ->(∀c∈S,¬(a<c∧c<b)) ->∀s,a≤s->s<b->f s=f a)->s2_b t f:=fun{_}{f} S e i k d l
 n=>
  let⟨m,p,o,q,g,h,r⟩:=s2_da S e k d l;⟨e,i,m,p,fun j=>f (p (s2_au j)),o,q,g,fun j=>n _ (h _) _ (h _)
  (g (s2_7 j)) (r j)⟩
private theorem s2_b3:∀{t m}{p:Fin (m+1)->ℝ}{v f},s2_S t m p v f->∀{a b:ℝ},0≤a->a<b->b≤t->
 (∀i,¬(a<p i∧p i<b))->∀{s:ℝ},a≤s->s<b->f s=f a:=fun{_}{_}{_}{_}{_} c {a}{_} g l n o {s} q r=>
 let⟨j,d,e⟩:=s2_as c g (l.trans_le n);(c.k j s (d.trans q) (r.trans_le (s2_h fun h=>o j.succ
  ⟨e,h⟩))).trans (c.k j a d e).symm
private theorem s2_cO {t f g} (y : s2_b t f) (z : s2_b t g):∃(m:ℕ) (p:Fin (m+1)->ℝ) (e
 k:Fin m->ℝ),s2_S t m p e f∧s2_S t m p k g:=by
 let⟨a,l,A,n,e,o,q,B,C⟩:=y;let F:s2_S t A n e f:=⟨a,l,o,q,B,C⟩;let⟨_,r,D,s,k,E,H,I,J⟩:=z;have
  G:s2_S t D s k g:=⟨a,r,E,H,I,J⟩;let S:=Finset.univ.image n∪Finset.univ.image s;have b x
  (hx:x∈S):0≤x∧x≤t:=by
  rcases Finset.mem_union.mp hx with h|h<;>obtain⟨i,_,rfl⟩:=s2_cc.mp h;exacts[s2_X F i,s2_X G i]
 let⟨m,p,u,v,c,d,w⟩:=s2_da S a (by simp[S,<-o]) (by simp[S,<-q]) b;exact⟨m,p,fun j=>f (p (s2_au
  j)),fun j=>g (p (s2_au j)),
  ⟨a,l,u,v,c,fun j _=>s2_b3 F (b _ (d _)).1 (c (s2_7 j)) (b _ (d _)).2 fun i=>w j _ (by simp[S])⟩,⟨
   a,r,u,v,c,fun j _=>s2_b3 G (b _ (d _)).1 (c (s2_7 j)) (b _ (d _)).2 fun i=>w j _ (by simp[S])⟩⟩
private theorem s2_bO:∀{t a b},0<t->0≤a->a≤b->b≤t->∀(c:ℝ),s2_b t (indicator (Ico a b) fun
 _=>c):=fun{t}{a}{b} d e g f _=>s2_cn {0,a,b,t} d (fun _ h=>s2_bu (fun x=>h.elim (e.trans
  x.1).not_gt (x.2.trans_le f).not_ge) _) (by simp) (by simp) (by
  simp only[Finset.mem_insert,Finset.mem_singleton];rintro _ (rfl|rfl|rfl|rfl)
  exacts[⟨s2_a,d.le⟩,⟨e,g.trans f⟩,⟨e.trans g,f⟩,⟨d.le,s2_a⟩]) fun x _ y _ _ i s j m=>if h:x∈Ico a
   b then by
   rw[s2_aQ h,s2_aQ (s:=Ico a b) ⟨h.1.trans j,m.trans_le (s2_h fun k=>i b (by simp) ⟨h.2,k⟩)⟩]else
    by rw[s2_bu h,s2_bu fun k=>h ⟨s2_h fun l=>i a (by simp) ⟨l,k.1.trans_lt m⟩,j.trans_lt k.2⟩]
private theorem s2_aO:∀{t r},0<t->0≤r->r≤t->s2_b t (s2_G r):=fun a b c=>s2_bO a s2_a b c 1
private theorem s2_bm {t} (a : 0 < t):s2_b t fun _=>0:=by simpa using s2_bO a s2_a s2_a a.le 0
private theorem s2_cg:∀{t f},s2_b t f->∀(G:s2_e),G 0=0->s2_b t fun s=>G (f s):=fun c G
 d=>let⟨e,g,m,p,v,i,k,l,n⟩:=c;⟨e,fun s h=>d▸s2_o G (g s h),m,p,fun j=>G (v j),i,k,l,fun j s a b=>
  s2_o G (n j s a b)⟩
private theorem s2_at {t f} (a : s2_b t f) (c : ℝ):s2_b t fun s=>c*f s:=s2_cg a (c* ·)
 (mul_zero c)
private theorem s2_ax:∀{t f g},s2_b t f->s2_b t g->s2_b t (f+g):=fun i l=>
 let⟨m,p,n,o,F,G⟩:=s2_cO i l;⟨F.a,fun s h=>by
  simp[F.b s h,G.b s h],m,p,n+o,F.c,F.d,F.e,fun j s a b=>by simp[F.k j s a b,G.k j s a b]⟩
private theorem s2_R:∀{t f g},s2_b t f->s2_b t g->s2_b t fun s=>f s*g s:=fun i l=>
 let⟨m,p,n,o,F,G⟩:=s2_cO i l;⟨F.a,fun s h=>by
  simp[F.b s h],m,p,n*o,F.c,F.d,F.e,fun j s a b=>by simp[F.k j s a b,G.k j s a b]⟩
private theorem s2_ar:∀{t u f},s2_b t f->0<u->u≤t->s2_b u (s2_l u f):=by
 intro _ u _ n e o;let⟨q,r,_,p,_,j,v,l,w⟩:=n;let S:=insert 0 (insert u ((Finset.univ.image
  p).filter (· ≤u)));have c x (hx:x∈S):0≤x∧x≤u:=by
  simp only[S,Finset.mem_insert,s2_ca,s2_cc,Finset.mem_univ,true_and]at hx;rcases hx with rfl |
   rfl | ⟨⟨i,rfl⟩,h⟩;exacts[⟨s2_a,e.le⟩,⟨e.le,s2_a⟩,⟨j▸l.monotone i.zero_le,h⟩]
 exact s2_cn S e (fun _ h=>s2_t fun k=>h.elim k.1.not_gt k.2.not_ge) (by simp[S]) (by simp[S]) c fun
  a g b d m z s x y=>(s2_f ⟨(c a g).1.trans x,y.trans_le (c b d).2⟩).trans ((s2_b3 ⟨q,r,j,v,l,w⟩ (c
  a g).1 m ((c b d).2.trans o) (fun i h=>z _ (by simp[S,h.2.le.trans (c b d).2]) h) x y).trans (s2_f
  ⟨(c a g).1,m.trans_le (c b d).2⟩).symm)
private theorem s2_a1 {u t f} (q : s2_b u f) (c : u ≤ t):s2_b t f:=by
 let⟨g,d,m,p,v,j,l,r,w⟩:=q;let F:s2_S u m p v f:=⟨g,d,j,l,r,w⟩;have n x (hx:x∈insert t
  (Finset.univ.image p)):0≤x∧x≤t:=(Finset.mem_insert.mp hx).elim (fun h=>h.symm▸⟨g.le.trans c,s2_a⟩)
  fun k=>let⟨i,_,e⟩:=s2_cc.mp k;e▸⟨(s2_X F i).1,(s2_X F i).2.trans c⟩
 exact s2_cn _ (g.trans_le c) (fun s h=>d s (h.imp_right c.trans)) (by simp[<-j])
  (by simp) n fun a z b _ A o s x y=>if au:a<u then s2_b3 F (n a z).1 A (s2_h fun
  h=>o u (by simp[<-l]) ⟨au,h⟩) (fun i=>o _ (by simp)) x y else(d s (inr ((s2_h au).trans
  x))).trans (d a (inr (s2_h au))).symm
private theorem s2_dd:∀{a b}{f g:s2_e},a≤b->(∀s,a≤s->s<b->f s=g s)->∀ᵐ s ∂volume,s∈uIoc a b->f s=g
 s:=fun{_}{b}{_}{_} c h=>measure_mono_null (fun s d=>mem_singleton_iff.mpr (by_contra fun ne=>
  d fun m=>h s (uIoc_of_le c▸m).1.le (lt_of_le_of_ne (uIoc_of_le c▸m).2 ne))) (measure_singleton b)
private theorem s2_r:∀{a b}{f g:s2_e},a≤b->(∀s,a≤s->s<b->f s=g s)->∫ s in a..b,f s=∫ s in a..b,g
 s:=fun c h=>integral_congr_ae (s2_dd c h)
private theorem s2_ab:∀{a b c:ℝ}{g:s2_e},a≤b->(∀s,a≤s->s<b->g s=c)->s2_0 g a b∧∫ s in a..b,g s=
 (b-a)*c:=fun d e=>⟨intervalIntegrable_const.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
  (s2_dd d fun s x y=>(e s x y).symm)),by rw[s2_r d e,integral_const,smul_eq_mul]⟩
private theorem s2_J:∀{a b c d f},s2_0 f a d->a≤b->b≤c->c≤d->s2_0 f b c:=fun h e g i=>
 h.mono_set fun _ x=>by
  rw[uIcc_of_le g]at x;rw[uIcc_of_le (e.trans (g.trans i))];exact⟨e.trans x.1,x.2.trans i⟩
private theorem s2_C:∀{a b c f},s2_0 f a c->a≤b->b≤c->∫ s in a..c,f s=(∫ s in a..b,f s)+∫ s
 in b..c,f s:=fun d e g=>(integral_add_adjacent_intervals (s2_J d s2_a e g) (s2_J d e g s2_a)).symm
private theorem s2_cL:∀{t m}(p:Fin (m+1)->ℝ),p 0=0->p (s2_a6 m)=t->StrictMono p->∀{w},s2_0
 w 0 t->∀(k:ℕ)(d:k≤m),(∑ j:Fin m,if j.1<k then ∫ s in p j.castSucc..p j.succ,w s else 0)=∫ s in
  0..p ⟨k,s2_cA d⟩,w s:=by
 intro _ m p b e a _ f k d;induction k with
 | zero=>simp[show p 0=0 from b]
 | succ k g=>let c:=Nat.lt_of_succ_le d;let j:Fin m:=⟨k,c⟩;exact(s2_cS c _).trans ((s2_o (· +_) (g
   c.le)).trans (s2_C (s2_J f s2_a (b▸a.monotone j.succ.zero_le) (e▸a.monotone j.succ.le_last))
   (b▸a.monotone j.castSucc.zero_le) (a (s2_7 j)).le).symm)
private theorem s2_bY:∀{t m}(p:Fin (m+1)->ℝ),p 0=0->p (s2_a6 m)=t->StrictMono p->∀{w},s2_0 w
 0 t->∫ s in 0..t,w s=∑ j:Fin m,∫ s in p j.castSucc..p j.succ,w s:=fun{_}{m} p b a c {_}
  d=>(a▸(s2_cL p
 b a c d m s2_a).symm).trans (s2_ak fun j=>s2_f j.2)
private theorem s2_bF:∀{t m p v f},s2_S t m p v f->∀(G:s2_e),s2_0 (fun s=>G (f s)) 0 t∧
 ∫ s in 0..t,G (f s)=∑ j:Fin m,s2_V p j*G (v j):=by
 intro _ m p _ f g G;let i(j:Fin m):=s2_ab (g.e (s2_7 j)).le fun s a b=>s2_o G (g.k j s a b);have
  n (k:ℕ):∀h:k≤m,s2_0 (fun s=>G (f s)) 0 (p ⟨k,s2_cA h⟩):=by
  induction k with
  | zero=>intro;simp[g.c]
  | succ k o=>exact fun h=>(o (Nat.le_of_succ_le h)).trans (i ⟨k,h⟩).1
 let l:=g.d▸n m s2_a;exact⟨l,(s2_bY p g.c g.d g.e l).trans (s2_ak fun j=>(i j).2)⟩
private theorem s2_q {t f} (g : s2_b t f) (G : s2_e):s2_0 (fun s=>G (f s)) 0 t:=
 let⟨a,b,_,_,_,c,d,e,k⟩:=g;(s2_bF ⟨a,b,c,d,e,k⟩ G).1
private theorem s2_s {t f} (a : s2_b t f):s2_0 f 0 t:=s2_q a id
private theorem s2_y:∀{t a b f},s2_b t f->0≤a->a≤b->b≤t->s2_0 f a b:=fun c d e g=>s2_J (s2_s
 c) d e g
private theorem s2_1:∀{a b f g},a≤b->s2_0 f a b->s2_0 g a b->(∀s,a<s->s<b->f s≤g s)->∫ s in
 a..b,f s≤∫ s in a..b,g s:=by
 intro a b f g c d e h;let p:0≤∫ s in a..b,(g s-f s):=by
  rw[integral_of_le c];exact setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff'
   measurableSet_Ioc).mpr (measure_mono_null (fun s i=>mem_singleton_iff.mpr (by_contra fun ne=>i
   fun m=>s2_aa.mpr (h s m.1 (lt_of_le_of_ne m.2 ne)))) (measure_singleton b)))
 rwa[s2_aT e d,s2_aa]at p
private theorem s2_P:∀{a b}(c:ℝ){f},a≤b->s2_0 f a b->((∀s,a<s->s<b->c≤f s)->(b-a)*c≤∫ s in
 a..b,f s)∧((∀s,a<s->s<b->f s≤c)->∫ s in a..b,f s≤(b-a)*c):=fun{_}{_} _ {_} d e=>⟨fun h=>by
  simpa using s2_1 d s2_bt e h,fun h=>by simpa using s2_1 d e s2_bt h⟩
private theorem s2_aq:∀{a b f},a≤b->s2_0 f a b->(∀s,a≤s->s<b->0≤f s)->0≤∫ s in a..b,f s:=by
 intro _ _ _ c d h;simpa using(s2_P 0 c d).1 fun s x=>h s x.le
private theorem s2_bI:∀{u t f},s2_0 f 0 t->0≤u->u≤t->(∀s,u≤s->s<t->f s=0)->∫ s in 0..t,f s=
 ∫ s in 0..u,f s:=by
 intro _ _ _ b c a h;rw[s2_C b c a,(s2_ab a h).2,mul_zero,add_zero]
private theorem s2_c6:∀{t r f},s2_b t f->0≤r->r≤t->∫ s in 0..t,f s*s2_G r s=∫ s in 0..r,f
 s:=fun{_}{r}{_} d c e=>(s2_bI (s2_s (s2_R d (s2_aO d.1 c e))) c e fun _ a _=>by
 simp[s2_bu (s:=Ico 0 r) fun k=>a.not_gt k.2]).trans
 (s2_r c fun _ a b=>by simp[s2_aQ (s:=Ico 0 r) ⟨a,b⟩])
private theorem s2_cM:∀{t r},0<t->0≤r->r≤t->∫ s in 0..t,s2_G r s=r:=by
 intro _ r e c d;rw[s2_bI (s2_s (s2_aO e c d)) c d fun _ a _=>s2_bu (fun k=>a.not_gt k.2) _,(s2_ab c
  fun _ a b=>s2_aQ (s:=Ico 0 r) ⟨a,b⟩ _).2,mul_one,sub_zero]
private theorem s2_cU {r s}:|s2_G r s| =s2_G r s:=s2_H (indicator_nonneg (fun _ _=>s2_ay) s)
private theorem s2_b1 {t} {m : ℕ} {p : Fin (m + 1) -> ℝ} {v f} (c : s2_S t m p v f) {y : ℝ}
 (g : 0 ≤ y) : (volume {x | y< |f x|}).toReal=∑ j:Fin m,if y< |v j| then s2_V p j else 0:=by
 let eq:{x | y< |f x|}= ⋃ j∈Finset.univ.filter fun j:Fin m=>y< |v j|,Ico (p (s2_au j)) (p j.succ):=
  ext fun x=>⟨fun(d:y< |f x|)=>
   let⟨j,a,b⟩:=s2_as c (s2_h fun h=>(g.trans_lt d).ne' (by simp[c.b x (inl h)])) (s2_am fun h=>
    (g.trans_lt d).ne' (by simp[c.b x (inr h)]));mem_iUnion₂.mpr ⟨j,s2_ca.mpr ⟨Finset.mem_univ _,
    c.k j x a b▸d⟩,a,b⟩,
   fun h=>let⟨j,o,a,b⟩:=mem_iUnion₂.mp h;show y< |f x| by rw[c.k j x a b];exact(s2_ca.mp o).2⟩
 let n(i j:Fin m)(l:i<j):Disjoint (Ico (p (s2_au i)) (p i.succ)) (Ico (p (s2_au j)) (p j.succ)):=
  disjoint_left.mpr fun _ a b=>(a.2.trans_le (c.e.monotone (s2_b6.mpr l))).not_ge b.1;rw[eq,
  measure_biUnion_finset (fun i _ j _ ne=>(lt_or_gt_of_ne ne).elim (n i j) fun l=>(n j i l).symm)
  fun _ _=>measurableSet_Ico];simp only[Real.volume_Ico];rw[ENNReal.toReal_sum fun _ _=>
  ENNReal.ofReal_ne_top,<-Finset.sum_filter];exact s2_ak fun j=>ENNReal.toReal_ofReal (s2_6.mpr (c.e
  (s2_7 j))).le
private theorem s2_cJ:∀{t m q u}{f g:s2_e},s2_S t m q u g->Antitone u->(∀i,0≤u i)->(∀y,0≤y->
 (volume {x | y< |f x|}).toReal=∑ i,if y<u i then s2_V q i else 0)->∀(s:ℝ),s2_c f s=g s:=by
 intro t m q u f _ Q n o p s;have v {y}(l:0≤y) (k:Fin (m+1)) (h:∀r:Fin m,y<u r->r.1<k.1):(volume
  {x | y< |f x|}).toReal≤q k:=by
  rw[p y l,s2_ci Q k];exact s2_cb fun r _=>by
   split_ifs with a b b;exacts[s2_a,(b (h r a)).elim,(s2_6.mpr (Q.e (s2_7 r))).le,s2_a]
 by_cases j:0≤s∧s<t
 · let⟨i,a,b⟩:=s2_as Q j.1 j.2;simp only[funcRearr,s2_t j.1.not_gt,Q.k i s a b];have w:u i∈{y | 0≤
    y∧(volume {x | y< |f x|}).toReal≤s}:=⟨o i,(v (o i) i.castSucc fun r h=>s2_am fun k=>h.not_ge (n
    (Fin.le_def.mpr k))).trans a⟩;refine s2_m (s2_aY (fun _ h=>h.1) w) (s2_N ⟨_,w⟩ fun y l=>s2_h fun
    lt=>b.not_ge (le_trans ?_ l.2))
   rw[s2_ci Q i.succ,p y l.1];exact s2_cb fun r _=>by
    split_ifs with c d d;exacts[s2_a,(d (lt.trans_le (n (Fin.le_def.mpr (Nat.le_of_lt_succ
     c))))).elim,(s2_6.mpr (Q.e (s2_7 r))).le,s2_a]
 · rw[Q.b s (s2_bi j)];refine(s2_bi j).elim (fun h=>s2_f h) fun z=>?_
   let A:(0:ℝ)∈{y | 0≤y∧(volume {x | y< |f x|}).toReal≤s}:=⟨s2_a,(v s2_a (s2_a6 m) fun r _=>
    r.2).trans (Q.d.symm▸z)⟩;unfold s2_c funcRearr;rw[s2_t (Q.a.le.trans z).not_gt];exact s2_m
    (s2_aY (fun _ h=>h.1) A) (s2_N ⟨0,A⟩ fun _ h=>h.1)
private theorem s2_bl:∀{t m p v f},s2_S t m p v f->∃(e:Equiv.Perm (Fin m)) (q:Fin (m+
 1)->ℝ),Antitone (fun i=>|v (e i)|)∧(∀i,s2_V q i=s2_V p (e i))∧s2_S t m q (fun i=>|v (e i)|)
  (s2_c f):=by
 intro t m p v _ g;let⟨_,B,e,w⟩:=s2_cw v;let x:Antitone fun i=>|v (e i)|:=fun i j h=>by
  dsimp only[];rw[<-w i,<-w j];exact B h
 let q (k:Fin (m+1)):=∑ i,if i.1<k.1 then s2_V p (e i)else 0;have u i:s2_V q i=s2_V p (e i):=by
  dsimp[s2_V,q,Fin.val_succ,Fin.val_castSucc];rw[s2_cS i.2,add_sub_cancel_left]
 let r:StrictMono q:=Fin.strictMono_iff_lt_succ.mpr fun j=>s2_6.mp ((u j).symm▸s2_6.mpr (g.e (e
  j).castSucc_lt_succ):0<s2_V q j);let z:q (s2_a6 m)=t:=by
  simpa[q,Fin.is_lt,s2_bK e,<-g.d]using(s2_ci g (s2_a6 m)).symm
 (have A:q 0=0:=by simp[q]);have Q:s2_S t m q (fun i=>|v (e i)|) (fun s=>∑ i,if q i.castSucc≤s∧s<q
  i.succ then |v (e i)| else 0):=⟨g.a,fun s o=>sum_eq_zero fun i _=>s2_t fun c=>o.elim
   ((A▸r.monotone i.castSucc.zero_le).trans c.1).not_gt (c.2.trans_le (z▸r.monotone
   i.succ.le_last)).not_ge,A,z,r,
  fun i s a b=>(sum_eq_single i (fun k _ n=>s2_t fun c=>(ne_iff_lt_or_gt.mp n).elim (fun l=>
   c.2.not_ge ((r.monotone (s2_b6.mpr l)).trans a)) fun l=>b.not_ge ((r.monotone (s2_b6.mpr
   l)).trans c.1)) (by simp)).trans (s2_f ⟨a,b⟩)⟩
 exact⟨e,q,x,u,(funext (s2_cJ Q x (fun _=>s2_z _) fun y C=>(s2_b1 g C).trans ((s2_bK e _).symm.trans
  (by simp_rw[u])))).symm▸Q⟩
private theorem s2_k {t f} (g : s2_b t f):s2_b t (s2_c f):=let⟨a,b,m,_,_,c,d,e,k⟩:=g;
 let⟨_,q,_,_,h⟩:=s2_bl ⟨a,b,c,d,e,k⟩;⟨h.a,h.b,m,q,_,h.c,h.d,h.e,h.k⟩
private theorem s2_n (f : s2_e) (s : ℝ):0≤s2_c f s:=by
  unfold s2_c funcRearr;split_ifs;exacts[s2_a,Real.sInf_nonneg fun _ h=>h.1]
private theorem s2_ch:∀{t f},s2_b t f->∀{s},s<0∨t≤s->s2_c f s=0:=fun{_}{_} a {s} b=>(s2_k
 a).2.1 s b
private theorem s2_v {t f} (g : s2_b t f):AntitoneOn (s2_c f) (Ici 0):=fun a (n:0≤a) b
 (hb:0≤b) ab=>if bt:b<t then by
 let⟨x,y,_,_,_,c,d,e,k⟩:=g;rcases s2_bl ⟨x,y,c,d,e,k⟩with⟨_,_,o,-,h⟩
 let⟨i,l,p⟩:=s2_as h n (ab.trans_lt bt);let⟨j,q,m⟩:=s2_as h hb bt;rw[h.k i a l p,h.k j b q m];
  exact o (Nat.le_of_lt_succ (h.e.lt_iff_lt.mp ((l.trans ab).trans_lt m)))
 else(s2_ch g (inr (s2_h bt))).symm▸s2_n f a
private theorem s2_cj {t f} (l : s2_b t f) (G : s2_e):∫ s in 0..t,G (s2_c f s)=∫ s in
 0..t,G |f s|:=by
 let⟨a,b,_,p,v,c,d,e,k⟩:=l;rcases s2_bl ⟨a,b,c,d,e,k⟩with⟨g,_,-,m,h⟩
 rw[(s2_bF h G).2,(s2_bF ⟨a,b,c,d,e,k⟩ fun x=>G |x|).2,<-s2_bK g fun j=>s2_V p j*G |v j|];exact
  s2_ak fun i=>by rw[m i]
private theorem s2_aL:∀{t f},s2_b t f->∫ s in 0..t,s2_c f s=∫ s in 0..t,|f s|:=fun a=>
 s2_cj a fun x=>x
private theorem s2_bv:∀{t f},s2_b t f->(∀s,0≤s->s<t->0≤f s)->AntitoneOn f (Ico 0 t)->
 ∀(s:ℝ),s2_c f s=f s:=by
 intro t f g d h s;let⟨k,l,m,p,v,n,o,b,e⟩:=g;let F:s2_S t m p v f:=⟨k,l,n,o,b,e⟩;have a (i:Fin
  m):p i.castSucc∈Ico 0 t:=⟨(s2_X F (s2_au i)).1,(b (s2_7 i)).trans_le (s2_X F i.succ).2⟩;have c
  (i:Fin m):=e i _ s2_a (b (s2_7 i));exact s2_cJ F (fun i j q=>c i▸c j▸h (a i) (a j) (b.monotone q))
  (fun i=>c i▸d _ (a i).1 (a i).2)
  (fun y r=>(s2_b1 F r).trans (s2_ak fun i=>by rw[s2_H (c i▸d _ (a i).1 (a i).2)])) s
private theorem s2_ce {t f} (c : s2_b t f):s2_c (s2_c f)=s2_c f:=funext (s2_bv (s2_k c)
 (fun s _ _=>s2_n f s) fun _ a _ b=>s2_v c a.1 b.1)
private theorem s2_a8:∀{t r c:ℝ},0<t->0≤r->r≤t->0≤c->s2_c (indicator (Ico 0 r) fun _=>c)=indicator
 (Ico 0 r) fun _=>c:=fun{_}{r}{c} f g i a=>funext (s2_bv (s2_bO f s2_a g i c) (fun _ _ _=>
  indicator_nonneg (fun _ _=>a) _) fun _ d b _ e=>if h:b<r then by
  simp[s2_aQ (s:=Ico 0 r) ⟨d.1,e.trans_lt h⟩,s2_aQ (s:=Ico 0 r) ⟨d.1.trans e,h⟩]else by
   rw[s2_bu (s:=Ico 0 r) (fun k=>h k.2)];exact indicator_nonneg (fun _ _=>a) _)
private theorem s2_cC:∀{t:ℝ},0<t->s2_c (fun _=>(0:ℝ))=fun _=>0:=fun a=>by
  simpa using s2_a8 a s2_a a.le s2_dg
private theorem s2_bc:∀{t u f},s2_b t f->0<u->u≤t->s2_c (s2_l u (s2_c f))=s2_l u (s2_c
 f):=fun{_}{_}{f} c d e=>funext (s2_bv (s2_ar (s2_k c) d e) (fun s a b=>by
  dsimp[s2_l];rw[s2_f ⟨a,b⟩];exact s2_n f s) fun _ a _ b g=>by
   dsimp[s2_l];rw[s2_f (mem_Ico.mp b),s2_f (mem_Ico.mp a)];exact s2_v c a.1 b.1 g)
private theorem s2_bB {t f} (l : s2_b t f) (s : ℝ):|f s| ≤s2_c f 0:=if hs:0≤s∧s<t then by
 let⟨d,m,_,_,_,n,o,p,h⟩:=l;rcases s2_as ⟨d,m,n,o,p,h⟩ hs.1 hs.2 with⟨j,a,b⟩
 rcases s2_bl ⟨d,m,n,o,p,h⟩with⟨g,_,r,-,Q⟩;let⟨i,q,u⟩:=s2_as Q s2_a d
 rw[h j s a b,Q.k i 0 q u,<-g.apply_symm_apply j];exact r (Fin.le_def.mpr (Nat.eq_zero_of_not_pos
  (fun k=>q.not_gt (Q.c▸Q.e (Fin.mk_lt_mk.mpr k)))▸Nat.zero_le _))else by
  rw[l.2.1 s (s2_bi hs),abs_zero];exact s2_n f 0
private theorem s2_cD:∀{t f},s2_b t f->(s2_c f 0=0↔∀s,f s=0):=fun a=>⟨fun h s=>abs_eq_zero.mp
 (s2_m (h▸s2_bB a s) (s2_z _)),fun h=>by simp[funext h,s2_cC a.1]⟩
private theorem s2_bV {t f} (l : s2_b t f) (c : ℝ):s2_c (fun s=>c*f s)=fun s=> |c| *s2_c
 f s:=by
 let⟨a,b,_,p,v,d,e,m,k⟩:=l;rcases s2_bl ⟨a,b,d,e,m,k⟩with⟨g,q,n,o,Q⟩
 exact funext (s2_cJ ⟨a,fun s h=>by
  simp[Q.b s h],Q.c,Q.d,Q.e,fun j s x y=>s2_o (|c| * ·) (Q.k j s x y)⟩ (fun _ _ h=>s2_i (n h) (s2_z
   c)) (fun _=>s2_ba (s2_z c) (s2_z _)) fun y r=>(s2_b1 (v:=fun j=>c*v j) ⟨a,fun s h=>by
   simp[b s h],d,e,m,fun j s x y=>s2_o (c* ·) (k j s x y)⟩ r).trans ((s2_bK g _).symm.trans (s2_ak
    fun i=>by rw[abs_mul,o i])))
private theorem s2_aR {t f} (i : s2_b t f):∃d,0<d∧d<t∧s2_a7 f d:=by
 let⟨g,k,m,p,v,l,n,o,e⟩:=s2_k i;let F:s2_S t m p v _:=⟨g,k,l,n,o,e⟩;let⟨j,h,c⟩:=s2_as F s2_a g;
  exact⟨p j.succ/2,s2_aW c,(s2_bE c).trans_le (s2_X F j.succ).2,
  fun s a b=>(e j s (h.trans a) (b.trans (s2_bE c))).trans (e j 0 h c).symm⟩
private theorem s2_cR:∀{m} (d b:Fin m->ℝ),Antitone b->(∀i,0≤b i)->(∀k : Fin m,0≤∑ i,if i≤k
 then d i else 0)->0≤∑ i,d i*b i
 | 0,_,_,_,_,_=>by simp
 | m+1,d,b,a,e,c=>by
  rw[show ∑ i:Fin (m+1),d i*b i=(∑ i:Fin m,d i.castSucc*(b i.castSucc-b (s2_a6 m)))+ (∑ i,if i≤
   s2_a6 m then d i else 0)*b (s2_a6 m)by
   simp only[Fin.le_last,↓reduceIte,mul_sub];rw[sum_sub_distrib,<-sum_mul,Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc];ring]
  exact add_nonneg (s2_cR _ _ (fun _ _ h=>sub_le_sub_right (a (Fin.castSucc_le_castSucc_iff.mpr h))
   _) (fun i=>s2_aa.mpr (a i.castSucc.le_last)) fun k=>by
   simpa[Fin.sum_univ_castSucc,(Fin.castSucc_lt_last k).not_ge]using c (s2_au k)) (s2_ba (c _) (e
    _))
private theorem s2_bj {t f g} (n : s2_b t f) (w : s2_b t g):∫ s in 0..t,f s*g s≤∫ s in
 0..t,s2_c f s*s2_c g s:=by
 let⟨m,p,l,C,F,G⟩:=s2_cO n w;let⟨e,q,D,A,Q⟩:=s2_bl G;let z:=s2_k n;refine((s2_1 F.a.le (s2_s
  (s2_R n w)) (s2_q (s2_R n w) abs) fun _ _ _=>le_abs_self _).trans_eq ((s2_bF (v:=l*C) ⟨F.a,fun s
  h=>by simp[F.b s h],F.c,F.d,F.e,fun j s a b=>by simp[F.k j s a b,G.k j s a b]⟩ abs).2.trans
  ((s2_bK e _).symm.trans (s2_ak fun i=>by rw[Pi.mul_apply,<-A i,abs_mul,<-s2_A])))).trans ?_
 rw[s2_bY q Q.c Q.d Q.e (s2_s (s2_R z (s2_k w))),s2_ak fun i=>(s2_r (Q.e (s2_7 i)).le fun s a b=>
  s2_o _ (Q.k i s a b)).trans (s2_cx _ _)];refine s2_aa.mp ?_;rw[<-sum_sub_distrib];refine
  le_of_le_of_eq (s2_cR (fun i=>(∫ s in q i.castSucc..q i.succ,s2_c f s)-s2_V q i* |l (e i)|) _ D
  (fun _=>s2_z _) fun k=>?_) (s2_ak fun _=>sub_mul _ _ _)
 let u(i:Fin m):i.1<k.1+1↔i≤k:=Nat.lt_succ_iff.trans Fin.le_def.symm
 let⟨o,B⟩:=s2_X Q k.succ;set r:=q k.succ;set y:=s2_c f r;let H x:=max (x-y) 0;have E:∑ i,(if i≤k
  then s2_V p (e i)else 0)=r:=(s2_ak fun i=>if_congr (u i).symm (A i).symm rfl).trans (s2_ci Q
  k.succ).symm
 let I:(∑ i,if i≤k then s2_V p (e i)* |l (e i)| else 0)≤r*y+∑ j,s2_V p j*H |l j|:=by
  rw[<-E,sum_mul,<-s2_bK e fun j=>s2_V p j*H |l j|,<-sum_add_distrib];exact s2_cb fun i _=>by
   split_ifs<;>nlinarith[F.e (e i).castSucc_lt_succ,le_max_left (|l (e i)| - y) 0,le_max_right (|l
    (e i)| - y) 0]
 let J:∑ j,s2_V p j*H |l j| =(∫ s in 0..r,s2_c f s)-r*y:=by
  rw[<-(s2_bF F fun x=>H |x|).2,<-s2_cj n H,s2_bI (s2_q z H) o B fun s a _=>max_eq_right
   (sub_nonpos.mpr (s2_v n o (o.trans a) a)),s2_r o fun s a b=>s2_bf (s2_aa.mpr (s2_v n a o b.le)),
   s2_aT (s2_y z s2_a o B) s2_bt,integral_const,smul_eq_mul,sub_zero]
 rw[s2_ak fun i=>show _=(if i≤k then _ else 0)-if i≤k then _ else 0 by split_ifs<;>[rfl;norm_num],
  sum_sub_distrib,s2_ak fun i=>if_congr (u i).symm rfl rfl,s2_cL q Q.c Q.d Q.e (s2_s z) (k.1+1)
  k.2,s2_ak fun i=>if_congr .rfl (by rw[A i]) rfl];change 0≤(∫ s in 0..r,s2_c f s)-_;linarith
private theorem s2_bC {t f g} (P : s2_b t f) (I : s2_b t g):∃h,s2_b t h∧s2_c h=s2_c f∧∫
 s in 0..t,h s*g s=∫ s in 0..t,s2_c f s*s2_c g s:=by
 let B:=s2_k P;let⟨J,Z,nf,R,vf,f0,fl,fm,fv⟩:=B;let⟨_,go,m,p,C,L,M,w,T⟩:=I;let G:s2_S t m p C g:=
  ⟨J,go,L,M,w,T⟩;let⟨e,q,_,U,Q⟩:=s2_bl G;let d(i:Fin m):=q i.castSucc-p (e i).castSucc;let D
  (i:Fin m):ℝ:=if 0≤C (e i)then 1 else -1;let h s:=∑ i,if p (e i).castSucc≤s∧s<p (e i).succ then D
  i*s2_c f (s+d i)else 0;have E i s (a:p (e i).castSucc≤s) (b:s<p (e i).succ):h s=D i*s2_c f (s+d
  i):=(sum_eq_single i (fun k _ ne=>s2_t fun c=>(lt_or_gt_of_ne (e.injective.ne ne)).elim (fun l=>
  (c.2.trans_le (w.monotone (s2_b6.mpr l))).not_ge a) fun l=>(b.trans_le (w.monotone (s2_b6.mpr
  l))).not_ge c.1) (by simp)).trans (s2_f ⟨a,b⟩);let S:=Finset.univ.image p∪(Finset.univ.biUnion fun
  i=>Finset.univ.image (R · - d i)).filter fun x=>0≤x∧x≤t;let A x (hx:x∈S):0≤x∧x≤t:=
  (Finset.mem_union.mp hx).elim (fun k=>let⟨j,_,r⟩:=s2_cc.mp k;r▸s2_X G j) fun k=>(s2_ca.mp k).2
 let F:s2_b t h:=s2_cn S J
  (fun s o=>sum_eq_zero fun _ _=>s2_t fun c=>o.elim ((s2_X G _).1.trans c.1).not_gt (c.2.trans_le
   (s2_X G _).2).not_ge) (by simp[S,<-L]) (by simp[S,<-M]) A fun a V b W ab X s as sy=>by
   let⟨j,N,O⟩:=s2_as G (A a V).1 (ab.trans_le (A b W).2);set i:=e.symm j;rw[<-e.apply_symm_apply
    j]at N O;let m:b≤p (e i).succ:=s2_h fun k=>X _ (by simp[S]) ⟨O,k⟩;rw[E i s (N.trans as)
    (sy.trans_le m),E i a N O];exact s2_o _ (s2_b3 ⟨J,Z,f0,fl,fm,fv⟩ (a:=a+d i) (b:=b+d i) (by
    linarith[(s2_X Q (s2_au i)).1]) (by linarith) (by linarith[U i,(s2_X Q i.succ).2]) (fun k c=>X
     (R k-d i) (by
     simp only[S,Finset.mem_union,s2_ca,Finset.mem_biUnion,s2_cc,Finset.mem_univ,true_and];exact
      inr ⟨⟨i,k,rfl⟩,by linarith[c.1,(A a V).1],by linarith[c.2,(A b W).2]⟩) ⟨by
      linarith[c.1],by linarith[c.2]⟩) (by linarith) (by linarith))
 have eq(K:ℝ->s2_e) (i1:s2_0 (fun s=>K (h s) (g s)) 0 t) (i2:s2_0 (fun s=>K (s2_c f s) (s2_c g s))
  0 t) (hk:∀i s,p (e i).castSucc≤s->s<p (e i).succ->K (h s) (g s)=K (s2_c f (s+d i)) |C (e i)|):∫ s
  in 0..t,K (h s) (g s)=∫ s in 0..t,K (s2_c f s) (s2_c g s):=by
  rw[s2_bY p L M w i1,s2_bY q Q.c Q.d Q.e i2,<-s2_bK e];refine s2_ak fun i=>(s2_r (w (e
   i).castSucc_lt_succ).le (hk i)).trans ?_
  rw[integral_comp_add_right fun u=>K (s2_c f u) |C (e i)|,add_sub_cancel,show p (e i).succ+d i=q
   i.succ by linarith[U i]];exact s2_r (Q.e (s2_7 i)).le fun s a b=>by rw[Q.k i s a b]
 have Y {u}(hu:s2_b t u){y}(H:0≤y):(volume {x | y< |u x|}).toReal=∫ x in 0..t,if y< |u x|
  then(1:ℝ)else 0:=
  let⟨a,b,_,_,_,c,l,o,z⟩:=hu;((s2_b1 ⟨a,b,c,l,o,z⟩ H).trans (by simp[mul_ite])).trans (s2_bF ⟨a,b,c,
   l,o,z⟩ fun v=>if y< |v| then 1 else 0).2.symm
 let K y (v:ℝ):=if y< |v| then(1:ℝ)else 0;exact⟨h,F,(s2_ce P).symm▸funext fun s=>by
  change (if s<0 then 0 else _)=if s<0 then 0 else _;split_ifs; · rfl
  exact s2_o sInf (ext fun y=>and_congr_right fun H=>by
   rw[Y F H,Y B H,eq (fun v _=>K y v) (s2_q F (K y)) (s2_q B (K y)) fun i u a b=>by
    have:|D i| =1:=by dsimp[D];split_ifs<;>norm_num
    dsimp[K];rw[E i u a b,abs_mul,this,one_mul]]),eq (· * ·) (s2_s (s2_R F I)) (s2_s (s2_R B (s2_k
     I))) fun i u a b=>by
  rw[E i u a b,T _ u a b,mul_right_comm,s2_D _ (s2_c f _)];change _*((if _ then _ else _)*_)=_;
   split_ifs with n<;>[simp[s2_H n];simp[abs_of_neg (s2_am n)]]⟩
private theorem s2_cE:∀{a b c f},a≤b->b≤c->s2_0 f a c->AntitoneOn f (Ico a c)->(b-a)/(c-a)*∫ s
 in a..c,f s≤∫ s in a..b,f s:=fun{_}{b}{_}{f} d h i k=>(s2_W d).elim (fun e=>by simp[e]) fun
  j=>(s2_W h).elim (fun e=>by subst e;rw[div_self (s2_6.mpr j).ne',one_mul]) fun g=>by
 rw[s2_4,s2_af (by linarith),s2_C i d h];nlinarith[(s2_P (f b) d (s2_J i s2_a d h)).1 fun _ x y=>k ⟨
  x.le,y.trans g⟩ ⟨d,g⟩ y.le,(s2_P (f b) h (s2_J i d h s2_a)).2 fun _ x y=>k ⟨d,g⟩ ⟨d.trans x.le,y⟩
   x.le]
private structure s2_E (t : ℝ) (N : s2_U) : Prop where
 a:0<t
 b:∀f,s2_b t f->0≤N f
 c:∀f,s2_b t f->(N f=0↔∀s,f s=0)
 d:∀c f,s2_b t f->N (fun s=>c*f s)= |c| *N f
 e:∀f g,s2_b t f->s2_b t g->N (f+g)≤N f+N g
 k:∀f g,s2_b t f->s2_b t g->(∀r,0≤r->r≤t->∫ s in 0..r,s2_c f s≤∫ s in 0..r,s2_c g s)->N f≤N g
private theorem s2_bh:∀{t N},s2_E t N->∀{f g},s2_b t f->s2_b t g->s2_c f=s2_c g->N f=N
 g:=fun{_}{_} a {f}{g} b c h=>s2_m (a.k f g b c fun _ _ _=>by rw[h]) (a.k g f c b fun _ _ _=>by
  rw[h])
private theorem s2_bZ:∀{t N},s2_E t N->∀{f g},s2_b t f->s2_b t g->(∀s,0≤s->s<t->s2_c f
 s≤s2_c g s)->N f≤N g:=fun{_}{_} j {f}{g} e i h=>j.k f g e i fun _ c d=>s2_1 c (s2_y (s2_k
  e) s2_a c d) (s2_y (s2_k i) s2_a c d) fun s a b=>h s a.le (b.trans_le d)
private theorem s2_ck {t N} (i : s2_E t N) {g} (m : s2_b t g):(0:ℝ)∈{r | ∃f,s2_b
 t f∧N f≤1∧r=∫ s in 0..t,f s*g s}∧ BddAbove {r | ∃f,s2_b t f∧N f≤1∧r=∫ s in 0..t,f s*g s}:=by
 let h:=i.a;let u:=s2_aO h h.le s2_a;let q:0<N (s2_G t):=(i.b _ u).lt_of_ne' fun e=>by
  simpa[h]using(i.c _ u).mp e 0
 refine⟨⟨_,s2_bm h,((i.c _ (s2_bm h)).mpr fun _=>rfl).trans_le s2_ay,by simp⟩,s2_c g 0*(t/N (s2_G
  t)),fun _ ⟨f,j,v,e⟩=>e▸ ?_⟩
 let l:=s2_k j;set I:=∫ s in 0..t,s2_c f s;let n:=s2_bH (s2_aq h.le (s2_s l) fun s _ _=>s2_n f s)
  h.le;let w:I/t*N (s2_G t)≤1:=(s2_H n▸(i.d _ _ u).symm).trans_le ((i.k _ f (s2_at u _) j fun r o
  p=>by
  rw[s2_bV u,s2_H n,s2_a8 h h.le s2_a s2_ay,(s2_ab o fun _ a b=>by
   rw[s2_aQ (s:=Ico 0 t) ⟨a,b.trans_le p⟩,mul_one]).2,sub_zero,mul_div_assoc']
  simpa[s2_4]using s2_cE o p (s2_s l) fun _ a _ b=>s2_v j a.1 b.1).trans v)
 exact(s2_bj j m).trans (((s2_1 h.le (s2_s (s2_R l (s2_k m))) ((s2_s l).mul_const _) fun s a _=>s2_i
  (s2_v m s2_dg a.le a.le) (s2_n f s)).trans_eq (s2_cx _ _)).trans (s2_D I _▸s2_i ((s2_bz
  q).mpr (by rwa[s2_4,s2_af h,one_mul]at w)) (s2_n g 0)))
private theorem s2_aI:∀{t B N},s2_E t N->∀{g},s2_b t g->(∀f,s2_b t f->N f≤1->∫ s in 0..t,
 f s*g s≤B)->s2_5 t N g≤B:=fun{_}{_}{_} a {_} b h=>csSup_le ⟨0,(s2_ck a b).1⟩ fun _ ⟨f,c,d,
  e⟩=>e▸h f c d
private theorem s2_a2:∀{t N},s2_E t N->∀{f g},s2_b t f->s2_b t g->N f≤1->∫ s in 0..t,f
 s*g s≤s2_5 t N g:=fun{_}{_} a {f}{_} b c d=>le_csSup (s2_ck a c).2 ⟨f,b,d,rfl⟩
private theorem s2_c5:∀{t d N},s2_E t N->0<d->d≤t->∀{g},s2_b t g->s2_a7 g d->d*s2_c g
 0≤N (s2_G d)*s2_5 t N g:=by
 intro _ d N h i k _ l o;let u:=s2_aO h.a i.le k;let j:0<N (s2_G d):=(h.b _ u).lt_of_ne' fun e=>by
  simpa[i]using(h.c _ u).mp e 0
 let⟨f,n,p,q⟩:=s2_bC (s2_at u (N (s2_G d))⁻¹) l;let m:=s2_a2 h n l (by
  rw[s2_bh h n (s2_at u _) p,h.d _ _ u,s2_L (s2_aB j),inv_mul_cancel₀ j.ne']);rw[q,s2_bV u,s2_L
   (s2_aB j),s2_a8 h.a i.le k s2_ay]at m;simp_rw[s2_A,s2_aZ,s2_D (s2_G d _) _,s2_c6 (s2_k l) i.le k,
   (s2_ab i.le o).2,sub_zero]at m;exact(s2_cB j).mp m
private theorem s2_c7 {t N} (l : s2_E t N):s2_E t (s2_5 t N):=by
 let x:=l.a;let B g (e:s2_b t g):0≤s2_5 t N g:=le_csSup (s2_ck l e).2 (s2_ck l e).1;have J a
  (u:s2_e)(K:a≠0)(hu:s2_b t u):s2_5 t N (fun s=>a*u s)≤ |a| *s2_5 t N u:=s2_aI l (s2_at hu a) fun
  f o r=>let z:=abs_ne_zero.mpr K;(s2_bL fun _ _=>by rw[<-s2_A,<-s2_A,s2_aD _ z];ring).symm.trans_le
  ((s2_aZ |a| _).trans_le (s2_i (s2_a2 l (s2_at o (a/ |a|)) hu (by
   rwa[l.d _ _ o,abs_div,abs_abs,div_self z,one_mul])) (s2_z a)))
 refine⟨x,B,fun g e=>⟨fun O=>(s2_cD e).mp (s2_m (s2_h fun P=>
  let⟨d,L,Q,R⟩:=s2_aR e;(s2_j L P).not_ge (by simpa[O]using s2_c5 l L Q.le e R)) (s2_n g 0)),
  fun z=>s2_m (s2_aI l e fun _ _ _=>by simp[z]) (B g e)⟩,fun c g e=>if cn:c=0 then by
   subst cn;simpa using s2_m (s2_aI l (s2_bm x) fun _ _ _=>by simp) (B _ (s2_bm x))else s2_m (J c g
    cn e) (by
    simpa[inv_mul_cancel_left₀ cn,<-s2_A,mul_inv_cancel₀ (abs_ne_zero.mpr cn)]using s2_i (J c⁻¹ _
     (inv_ne_zero cn) (s2_at e c)) (s2_z c)),fun f g o e=>s2_aI l (s2_ax o e) fun h n r=>by
  simp_rw[Pi.add_apply,mul_add,integral_add (s2_s (s2_R n o)) (s2_s (s2_R n e))];exact add_le_add
   (s2_a2 l n o r) (s2_a2 l n e r),fun f g o e S=>s2_aI l o fun h n r=>?_⟩
 let⟨k,M,T,U⟩:=s2_bC n e;let⟨_,V,m,p,v,C,D,q,E⟩:=s2_k n;let H:s2_S t m p v _:=⟨x,V,C,D,q,E⟩;have
  y:=s2_k o;let A:=s2_k e;have w u (hu:s2_b t u):∫ s in 0..t,s2_c h s*u s=∑ i:Fin m,(∫ s in p
  i.castSucc..p i.succ,u s)*v i:=(s2_bY p C D q (s2_s (s2_R (s2_k n) hu))).trans (s2_ak fun i=>(s2_r
  (q (s2_7 i)).le fun s a b=>by rw[E i s a b,s2_D]).trans (s2_cx _ _))
 let F(i:Fin m):=(E i _ s2_a (q (s2_7 i))).symm
 refine(s2_bj n o).trans ((s2_aa.mp ?_).trans (U▸s2_a2 l M e (s2_bh l M n T▸r)))
 rw[w _ A,w _ y,<-sum_sub_distrib];simp only[<-sub_mul];refine s2_cR _ v (fun i j W=>F i▸F j▸s2_v n
  (s2_X H _).1 (s2_X H _).1 (q.monotone W)) (fun i=>F i▸s2_n h _) fun j=>?_
 let⟨G,I⟩:=s2_X H j.succ;exact(s2_aa.mpr (S _ G I)).trans_eq (by
  rw[<-s2_aT (s2_y A s2_a G I) (s2_y y s2_a G I),<-show p ⟨j.1+1,_⟩=p j.succ from rfl,<-s2_cL p C D
   q ((s2_s A).sub (s2_s y)) (j.1+1) j.2];exact s2_ak fun i=>if_congr (Nat.lt_succ_iff.trans
   Fin.le_def.symm) (s2_aT (s2_y A (s2_X H _).1 (q (s2_7 i)).le (s2_X H _).2) (s2_y y (s2_X H _).1
   (q (s2_7 i)).le (s2_X H _).2)) rfl)
private theorem s2_a9:∀{t a f},0<t->1<a->s2_b (a*t) f->0≤s2_ae t a f∧ s2_c f t≤s2_ae t a f∧ ∫
 s in 0..t,max (s2_c f s) (s2_ae t a f)=∫ s in 0..(a*t),|f s|:=fun{t}{a}{f} b m k=>by
 let d:=s2_x b m;let i:=s2_k k;let p c:=∫ s in 0..t,max (s2_c f s) c;set I:=∫ s in 0..(a*t),|f
  s|;let g c:=s2_J (s2_q i (max · c)) s2_a b.le d;let o:Continuous p:=Metric.continuous_iff.mpr
  fun x e C=>⟨e/(t+1),s2_O C (by linarith),fun y D=>by
  rw[s2_av,s2_bN (by linarith)]at D;rw[s2_av,<-s2_aT (g y) (g x)];nlinarith[s2_z (y-x),
   (abs_integral_le_integral_abs b.le).trans ((s2_P |y-x| b.le ((g y).sub (g x)).abs).2 fun s _ _=>
    by simpa[max_comm (s2_c f s)]using abs_max_sub_max_le_abs y x _)]⟩
 let r:I=(∫ s in 0..t,s2_c f s)+∫ s in t..(a*t),s2_c f s:=(s2_aL k).symm.trans (s2_C (s2_s i) b.le
  d);let u c (hc:c≤s2_c f t):p c=∫ s in 0..t,s2_c f s:=s2_r b.le fun s x y=>s2_bf (hc.trans (s2_v k
  x b.le y.le));rcases intermediate_value_Icc (s2_bH (s2_aq (b.trans_le d).le (s2_q k abs) fun _ _
  _=>s2_z _) b.le) o.continuousOn
  ⟨by change p 0≤I;rw[u 0 (s2_n f t),r];linarith[s2_aq d (s2_y i b.le d s2_a) fun s _ _=>s2_n f s],
   by simpa[s2_aD I b.ne']using(s2_P (I/t) b.le (g (I/t))).1 fun _ _ _=>s2_aM⟩with⟨c,⟨e,_⟩,hc⟩
 rcases(isClosed_Ici.inter (isClosed_le continuous_const o)).csInf_mem ⟨c,e,hc.ge⟩ ⟨0,fun _ h=>
  h.1⟩with⟨v,E⟩
 let w:p (s2_ae t a f)=I:=s2_m (hc▸integral_mono_on b.le (g _) (g c) fun _ _=>max_le_max_left _
  (s2_aY (fun _ h=>h.1) ⟨e,hc.ge⟩)) E;refine⟨v,s2_h fun lt=>?_,w⟩;let z:=s2_s i
 let⟨F,G,_,q,_,H,J,K,n⟩:=i;rcases s2_as ⟨F,G,H,J,K,n⟩ b.le (s2_bS b m)with⟨j,A,B⟩
 let l:=lt_min B (s2_bS b m);linarith[w,r,u _ lt.le,s2_C (s2_J z b.le d s2_a) l.le s2_M,s2_j
  (s2_6.mpr l) (v.trans_lt lt),
  (s2_ab l.le fun s x y=>(n j s (A.trans x) (y.trans_le s2_ac)).trans (n j t A B).symm).2,s2_aq
   s2_M (s2_J z (b.le.trans l.le) s2_M s2_a) fun s _ _=>s2_n f s]
private theorem s2_ao:∀{t a f},0<t->1<a->s2_b (a*t) f->s2_b t (s2_K t a f):=fun{t}{_}{_} b g
 h=>let⟨_,_,m,p,v,c,d,e,k⟩:=s2_ar (s2_k h) b (s2_x b g);⟨b,fun _ o=>s2_t fun r=>o.elim
  r.1.not_gt r.2.not_ge,m,p,fun j=>max (v j) _,c,d,e,fun j s x y=>by
 let z:0≤s∧s<t:=⟨(c▸e.monotone j.castSucc.zero_le).trans x,y.trans_le (d▸e.monotone
  j.succ.le_last)⟩;dsimp[s2_K,s2_l]at k ⊢;rw[s2_f z,<-k j s x y,s2_f z]⟩
private theorem s2_bn:∀{t a f},0<t->1<a->s2_b (a*t) f->s2_c (s2_K t a f)=s2_K t a
 f:=fun{_}{_}{f} c d b=>funext (s2_bv (s2_ao c d b) (fun s x y=>by
  dsimp[s2_K,s2_l];rw[s2_f ⟨x,y⟩];exact(s2_n f s).trans s2_aN) fun _ x _ y e=>by
   dsimp[s2_K,s2_l];rw[s2_f (mem_Ico.mp y),s2_f (mem_Ico.mp x)];exact max_le_max_right _ (s2_v b x.1
    y.1 e))
private theorem s2_co {t a N} (h : s2_E t N) (e : 1 < a) {f} (b : s2_b t f):s2_I t
 N f=N f∧s2_Z t a N f=N f:=by
 let d:=h.a;let i:=s2_a1 b (s2_x d e);have j(g:s2_e) (hg:∀s,0≤s->s<t->g s=s2_c f s):N (s2_l t
  g)=N f:=(s2_o N (funext fun s=>if c:0≤s∧s<t then(s2_f c).trans (hg s c.1 c.2)else(s2_t c).trans
  (s2_ch b (s2_bi c)).symm)).trans (s2_bh h (s2_k b) b (s2_ce b));let l:s2_ae t a f=0:=s2_m (s2_aY
  (fun _ k=>k.1) ⟨s2_a,by
  rw[s2_bI (s2_q i abs) d.le (s2_x d e) fun s x _=>by
   simp[b.2.1 s (inr x)],<-s2_aL b,s2_bL fun s _=>s2_bf (s2_n f s)]⟩) (s2_a9 d e i).1
 exact⟨j _ fun _ _ _=>rfl,j _ fun s _ _=>by simp[l,s2_n f s]⟩
private def s2_a4 (u c : ℝ) : List FuncSTOp->s2_U
 | [],g=>c⁻¹*s2_c g 0
 | .T b::l,g=>s2_Z (s2_d u l) b (s2_a4 u c l) g
 | .S _::l,g=>s2_I (s2_d u l) (s2_a4 u c l) g
private theorem s2_bs {o : FuncSTOp} (h : o.Valid):1<o.factor:=by cases o<;>exact h
private theorem s2_bP (u):∀l,s2_d u (l.map dual)=s2_d u l
 | []=>rfl | o::l=>by cases o<;>simp[dual,s2_d,funcHorizon,factor,s2_bP u l]
private theorem s2_cF:∀{l},s2_u l->s2_u (l.map dual):=fun a _ h=>
 let⟨o,b,e⟩:=List.mem_map.mp h;by subst e;have:=a _ b;cases o<;>exact this
private theorem s2_w {u} (c : 0 < u):∀{l},s2_u l->u≤s2_d u l∧0<s2_d u l
 | [],_=>⟨s2_a,c⟩
 | _::_,d=>let⟨a,b⟩:=s2_w c (s2_F d).2;let f:=s2_bs (d _ List.mem_cons_self);⟨a.trans (s2_x b f),
   s2_j (s2_p f) b⟩
private theorem s2_8:∀{u c},0<u->0<c->∀{l},s2_u l-> s2_E (s2_d u l) (s2_B u c l)∧s2_E (s2_d u l)
 (s2_a4 u c l)∧(∀g,s2_b (s2_d u l) g->s2_5 (s2_d u l) (s2_B u c l) g=s2_a4 u c l g)∧∀f,s2_b (s2_d u
 l) f->s2_5 (s2_d u l) (s2_a4 u c l) f=s2_B u c l f:=fun{u}{c} I O=>by
 let cg {t}{N M:s2_U}(h:s2_E t N) (e:∀f,s2_b t f->N f=M f):s2_E t M:=⟨h.a,fun f x=>e f x▸h.b f
  x,fun f x=>e f x▸h.c f x,fun a f x=>e _ (s2_at x a)▸e f x▸h.d a f x,
  fun f g x y=>e _ (s2_ax x y)▸e f x▸e g y▸h.e f g x y,fun f g x y s=>e f x▸e g y▸h.k f g x y s⟩
 intro l;induction l with
 | nil=>
  intro _;let L1:s2_E u (s2_B u c []):=⟨I,fun f i=>s2_ba O.le (s2_aq I.le (s2_q i abs) fun _ _ _=>
   s2_z _),
   fun f i=>⟨fun h=>(s2_cD i).mp (s2_m (s2_h fun p=>by
    let⟨d,T,Z,fc⟩:=s2_aR i;let H:=s2_k i;nlinarith[(s2_aL i).trans ((mul_eq_zero.mp
     h).resolve_left O.ne'),s2_C (s2_s H) T.le Z.le,(s2_ab T.le fc).2,
     s2_aq Z.le (s2_y H T.le Z.le s2_a) fun s _ _=>s2_n f s]) (s2_n f 0)),fun z=>by
      simp[funcSTNormAux,z]⟩,fun a f _=>by simp_rw[funcSTNormAux,abs_mul,s2_aZ];ring,fun f g i B=>by
    unfold s2_B funcSTNormAux;rw[<-mul_add,<-integral_add (s2_q i abs) (s2_q B abs)];exact s2_i
     (s2_1 I.le (s2_q (s2_ax i B) abs) ((s2_q i abs).add (s2_q B abs)) fun _ _ _=>abs_add_le _ _)
     O.le,fun f g i B h=>s2_i ((s2_aL i).symm.trans_le ((h u I.le s2_a).trans_eq (s2_aL B))) O.le⟩
  let pb {f g}(i:s2_b u f)(B:s2_b u g):∫ s in 0..u,f s*g s≤s2_c g 0*∫ s in 0..u,|f s|:=(s2_1
   I.le (s2_s (s2_R i B)) ((s2_q i abs).const_mul _) fun s _ _=>(le_abs_self _).trans (by
   rw[abs_mul,s2_D];exact s2_aP (s2_bB B s) (s2_z _))).trans_eq (s2_aZ _ _);have d1 g (B:s2_b u
    g):s2_5 u (s2_B u c []) g=s2_a4 u c [] g:=s2_m (s2_aI L1 B fun f i V=>(pb i B).trans (by
    dsimp[s2_a4];rw[s2_D c⁻¹];exact s2_i (by simpa using(le_inv_mul_iff₀ O).mpr V) (s2_n g 0)))
   (let⟨d,T,Z,gc⟩:=s2_aR B;(s2_cy O).mpr (s2_b9 (by
    simpa[funcSTNormAux,s2_cU,s2_cM I T.le Z.le,s2_A,s2_D,s2_bA]using s2_c5 L1 T Z.le B gc) T))
  let Li:=cg (s2_c7 L1) d1;refine⟨L1,Li,d1,fun f i=>s2_m
   (s2_aI Li i fun g B g1=>((s2_bL fun _ _=>s2_D _ _).trans_le (pb i B)).trans (s2_aP (by
    simpa using(s2_cy O).mp g1) (s2_aq I.le (s2_q i abs) fun _ _ _=>s2_z _))) ?_⟩
  let Z:=s2_bO I s2_a I.le s2_a c;let⟨g,B,gr,ge⟩:=s2_bC Z i;let W:=s2_a8 I I.le s2_a O.le;
   exact((s2_aL i▸(s2_aZ c _).symm).trans ((s2_r I.le fun _ x y=>by simp[W,s2_aQ (s:=Ico 0 u) ⟨x,
   y⟩]).trans ge.symm)).trans_le
   (s2_a2 Li B i ((s2_bh Li B Z gr).trans_le (by simp[s2_a4,W,I,O.ne'])))
 | cons o l ih=>
  intro hv;let⟨ho,w⟩:=s2_F hv;let⟨r1,r2,d1,d2⟩:=ih w;set t:=s2_d u l;have d {a}{P Q:s2_U}(ha:1<
   a) (p:s2_E t P)(q:s2_E t Q) (e1:∀g,s2_b t g->s2_5 t P g=Q g) (e2:∀f,s2_b t f->s2_5 t Q f=P
   f):s2_E (a*t) (s2_I t P)∧s2_E (a*t) (s2_Z t a Q)∧(∀g,s2_b (a*t) g->s2_5 (a*t) (s2_I t P) g=s2_Z
   t a Q g)∧∀f,s2_b (a*t) f->s2_5 (a*t) (s2_Z t a Q) f=s2_I t P f:=by
   let D:=p.a;let n:=s2_x D ha;let J:=D.trans_le n;let F {f}(i:s2_b (a*t) f):=s2_ar (s2_k i) D
    n;have W {f}(i:s2_b (a*t) f){r}(C:0≤r)(U:r≤t):∫ s in 0..r,s2_c (s2_l t (s2_c f)) s=∫ s in
    0..r,s2_c f s:=(s2_bc i D n).symm▸s2_r C fun _ x y=>s2_f ⟨x,y.trans_le U⟩;have oT:s2_E (a*t)
    (s2_I t P):=⟨J,fun _ i=>p.b _ (F i),
    fun f i=>⟨fun h=>(s2_cD i).mp (by simpa[D]using(p.c _ (F i)).mp h 0),fun z=>(p.c _ (F i)).mpr
     fun _=>by simp[funext z,s2_cC J]⟩,fun c f i=>(s2_o P (funext fun s=>by
     dsimp[s2_l];simp only[s2_bV i];split_ifs<;>ring)).trans ((p.d _ _ (F i)).trans (by
     rw[abs_abs];rfl)),fun f g i B=>(p.k _ _ (F (s2_ax i B)) (s2_ax (F i) (F B)) fun r C U=>by
     let K:=U.trans n;let sm:=s2_ax (F i) (F B);rw[W (s2_ax i B) C U,funext (s2_bv sm (fun s x y=>
      by simp only[Pi.add_apply,s2_l,s2_f (⟨x,y⟩:0≤s∧s<t)];exact add_nonneg (s2_n f s) (s2_n g s))
      fun _ x _ y xy=>by
      simp only[Pi.add_apply,s2_l,s2_f (mem_Ico.mp x),s2_f (mem_Ico.mp y)];exact add_le_add (s2_v i
       x.1 y.1 xy) (s2_v B x.1 y.1 xy)),
      s2_r C fun s x y=>show(s2_l t _+s2_l t _) s=s2_c f s+s2_c g s by
       simp only[Pi.add_apply,s2_l,s2_f (⟨x,y.trans_le U⟩:0≤s∧s<t)]]
     let⟨h,hs,hr,O⟩:=s2_bC (s2_aO J C K) (s2_ax i B);have im {z}(hz:s2_b (a*t) z):∫ s in 0..r,
      s2_c z s=∫ s in 0..(a*t),s2_c h s*s2_c z s:=by
      rw[hr,s2_a8 J C K s2_ay,<-s2_c6 (s2_k hz) C K];exact s2_bL fun _ _=>s2_D _ _
     rw[im (s2_ax i B),hr,<-O,show(∫ s in 0..(a*t),h s*(f+g) s)=_ from s2_bL fun s _=>mul_add (h s)
      (f s) (g s),integral_add (s2_s (s2_R hs i)) (s2_s (s2_R hs B)),integral_add (s2_y (s2_k i)
      s2_a C K) (s2_y (s2_k B) s2_a C K),im i,im B];exact add_le_add (s2_bj hs i) (s2_bj hs
      B)).trans (p.e _ _ (F i) (F B)),fun f g i B h=>p.k _ _ (F i) (F B) fun r C U=>by
      rw[W i C U,W B C U];exact h r C (U.trans n)⟩
   have wp {f g}(i:s2_b (a*t) f) (B:s2_b (a*t) g):∫ s in 0..(a*t),s2_c g s*s2_c f s≤∫ s in 0..t,
    s2_l t (s2_c g) s*s2_K t a f s:=by
    let H:=s2_k i;let U:=s2_R (s2_k B) H;let wi:=s2_s (s2_R (F B) (s2_ao D ha i));let mi:=s2_J
     (s2_q H (max · (s2_ae t a f))) s2_a D.le n;let T:=(s2_aZ (s2_c g t) _).symm.trans_le (s2_1
     D.le ((mi.sub (s2_y H s2_a D.le n)).const_mul _) (wi.sub (s2_y U s2_a D.le n)) fun s x y=>by
     simp only[s2_K,s2_l,s2_f (⟨x.le,y⟩:0≤s∧s<t)];linarith[s2_aP (s2_v B x.le D.le y.le) (s2_aa.mpr
      (le_max_left (s2_c f s) (s2_ae t a f)))])
    rw[s2_aT mi (s2_y H s2_a D.le n),s2_aT wi (s2_y U s2_a D.le n),(s2_a9 D ha i).2.2,<-s2_aL i,
     s2_C (s2_s H) D.le n]at T;linarith[s2_C (s2_s U) D.le n,(s2_1 n (s2_y U D.le n s2_a) ((s2_y H
     D.le n s2_a).const_mul _) fun s x _=>s2_aP (s2_v B D.le (D.le.trans x.le) x.le) (s2_n f
     s)).trans_eq (s2_aZ _ _)]
   have el {M R:s2_U}(m:s2_E (a*t) M) (r:s2_E t R) (me:∀z,s2_b t z->M z=R z){f h}(i:s2_b (a*t)
    f) (G:s2_b t h)(V:R h≤1):∫ s in 0..t,s2_c h s*s2_c f s≤s2_5 (a*t) M f:=by
    let L:=s2_k G;let O:=s2_a1 L n;let⟨k,M,kr,ke⟩:=s2_bC O i;rw[<-s2_bI (s2_s (s2_R O (s2_k
     i))) D.le n fun _ x _=>by simp[s2_ch G (inr x)],<-s2_ce G,<-ke]
    exact s2_a2 m M i ((s2_bh m M O kr).trans_le (((me _ L).trans (s2_bh r L G (s2_ce
     G))).trans_le V))
   have f1 f (i:s2_b (a*t) f):s2_5 (a*t) (s2_I t P) f=s2_Z t a Q f:=by
    let I:=s2_ao D ha i;let H:=s2_k i;unfold s2_Z funcOpS;rw[<-e1 _ I];refine s2_m (s2_aI oT i
     fun g B g1=>(s2_bj B i).trans ((wp i B).trans (s2_a2 p (F B) I g1)))
     (s2_aI p I fun h G V=>(s2_bj G I).trans ?_)
    set v:=s2_ae t a f;let⟨_,ft,we⟩:=s2_a9 D ha i;let L:=s2_k G;let S:={s | s=0∨0≤s∧s≤t∧v<s2_c f
     s};have u s (h:s∈S):=h.elim (· ▸D.le) fun k=>k.2.1;let bS:BddAbove S:=⟨t,u⟩
    set r:=sSup S;let C:0≤r:=
     le_csSup bS (inl rfl);let Z s (x:0≤s)(y:s<r):v≤s2_c f s:=
     let⟨z,h,l⟩:=exists_lt_of_lt_csSup (⟨(0:ℝ),inl rfl⟩:S.Nonempty) y;h.elim (by
     rintro rfl;linarith) fun k=>k.2.2.le.trans (s2_v i x k.1 l.le)
    let lo s (rs:r≤s):s2_c f s≤v:=if d:s<t then s2_h fun l=>by
     let⟨a1,a2,_,sp,_,a3,a4,a5,Q⟩:=H;rcases s2_as ⟨a1,a2,a3,a4,a5,Q⟩ (C.trans rs) (d.trans_le
      n)with⟨j,j1,j2⟩
     set m:=min t (sp j.succ);have h:s<m:=lt_min d j2;have P:s<(s+m)/2:=by linarith
     have wm:(s+m)/2<m:=by linarith
     exact(le_csSup bS (inr ⟨(C.trans rs).trans P.le,(wm.trans_le s2_ac).le,by
      rwa[Q j _ (j1.trans P.le) (wm.trans_le s2_M),<-Q j s j1 j2]⟩)).not_gt
      (rs.trans_lt P)else(s2_v i D.le (C.trans rs) (s2_h d)).trans ft
    let j:=s2_bn D ha i;rcases s2_W (csSup_le (⟨(0:ℝ),inl rfl⟩:S.Nonempty) u)with m|E
    · exact(s2_r D.le fun s x y=>by
       rw[j];dsimp[s2_K,s2_l];rw[s2_f ⟨x,y⟩,s2_bf (Z s x (lt_of_lt_of_eq y m.symm))]).trans_le
        (el oT p (fun _ z=>(s2_co p ha z).1) i G V)
    · let X:=s2_6.mpr E;set A:=(∫ s in r..t,s2_c h s)/(t-r);let K:=E.le.trans n;have e:(t-r)*v=∫
       s in r..(a*t),s2_c f s:=by
       linarith[we,s2_aL i,s2_C (s2_J (s2_q H (max · v)) s2_a D.le n) C E.le,s2_C (s2_s H) C K,s2_r
        C fun s x y=>s2_bf (Z s x y),(s2_ab E.le fun s x _=>max_eq_right (lo s x)).2]
      let g s:=if 0≤s∧s<r then s2_c h s else if r≤s∧s<a*t then A else 0;let Y:s2_b (a*t) g:=
       Eq.subst (motive:=s2_b _) (funext fun s=>by
       by_cases c:0≤s∧s<r; · simp[g,s2_l,indicator,c,c.2.not_ge]
       simp[g,s2_l,indicator,c]) (s2_ax (if rp:0<r then s2_a1 (s2_ar (s2_a1 L n) rp K)
        K else(show _=s2_l r (s2_c h)from funext
        fun x=>(s2_t fun k:0≤x∧x<r=>rp (k.1.trans_lt k.2)).symm)▸s2_bm J) (s2_bO J C K s2_a A))
      (have b s (x:r≤s)(y:s<a*t):g s=A:=by simp[g,x.not_gt,x,y]);let gr:s2_c g=g:=funext (s2_bv Y
       (fun s x y=>by
       dsimp[g];split_ifs;exacts[s2_n h s,s2_bH (s2_aq E.le (s2_y L C E.le s2_a) fun u _ _=>s2_n h
       u) X.le,s2_a]) fun z x y w zy=>by
       simp only[mem_Ico]at x w;by_cases a:z<r
       · rw[show g z=_ from s2_f ⟨x.1,a⟩];exact if yr:y<r then by
          rw[show g y=_ from s2_f ⟨w.1,yr⟩];exact s2_v G x.1 w.1 zy
          else(b y (s2_h yr) w.2).symm▸(s2_bd X).mpr ((s2_P _
           E.le (s2_y
          L C E.le s2_a)).2 fun _ k _=>s2_v G x.1 (C.trans k.le) (a.trans k).le)
       · rw[b z (s2_h a) x.2,b y ((s2_h a).trans zy) w.2])
      let⟨k,M,kr,ke⟩:=s2_bC Y i;refine(le_of_eq ?_).trans (s2_a2 oT M i ((s2_bh oT M Y
       kr).trans_le ((p.k _ h (F Y) G fun y y0 yt=>by
       rw[W Y y0 yt,gr];refine(le_or_gt y r).elim (fun yr=>(s2_r y0 fun _ x z=>s2_f ⟨x,z.trans_le
        yr⟩).le) fun ry=>?_
       rw[s2_C (s2_y Y s2_a y0 (yt.trans n)) C ry.le,s2_C (s2_y L s2_a y0 yt) C ry.le,s2_r C fun _ x
        z=>s2_f ⟨x,z⟩,(s2_ab ry.le fun s x z=>b s x (z.trans_le (yt.trans n))).2,
        mul_div_left_comm];linarith[s2_cE ry.le yt (s2_y L C E.le s2_a) fun _ x _ z=>s2_v G (C.trans
        x.1) (C.trans z.1)]).trans V)))
      rw[j,s2_C (s2_s (s2_R L I)) C E.le,ke,gr,s2_C (s2_s (s2_R Y H)) C K,s2_r C fun s x
       y=>show _=g s*s2_c f s by
       dsimp[s2_K,s2_l];rw[s2_f ⟨x,y.trans E⟩,show g s=_ from s2_f ⟨x,y⟩,s2_bf (Z s x y)],
       s2_r E.le fun s x y=>show _=s2_c h s*v by
        dsimp[s2_K,s2_l];rw[s2_f ⟨C.trans x,y⟩,max_eq_right (lo s x)],
       s2_r K fun s x y=>s2_o (·*s2_c f s) (b s x y),s2_cx,s2_aZ,<-e,<-s2_A,s2_aE _
        X.ne']
   let s:=cg (s2_c7 oT) f1;refine⟨oT,s,f1,fun f i=>?_⟩
   unfold s2_I funcOpT;rw[<-e2 _ (F i)];exact s2_m (s2_aI s i fun g B g1=>(s2_bj B i).trans ((show
    _≤∫ s in 0..t,s2_K t a g s*s2_l t (s2_c f) s by
    simp_rw[s2_D (s2_c g _),s2_D (s2_K t a g _)];exact wp B i).trans (s2_a2 q (s2_ao D ha B) (F i)
     g1))) (s2_aI q (F i) fun h G V=>(s2_bj G (F i)).trans ((s2_r D.le fun _ x y=>by
     rw[s2_bc i D n];exact s2_o (_* ·) (s2_f ⟨x,y⟩)).trans_le (el s q (fun _ z=>(s2_co q ha z).2) i
      G V)))
  cases o;exacts[let⟨a,b,e,k⟩:=d ho r2 r1 d2 d1;⟨b,a,k,e⟩,d ho r1 r2 d1 d2]
private theorem s2_cP:∀{F},s2_bw F->∀{a b:ℝ},0≤a->a≤b->b*F a≤a*F b:=fun{_} e {a}{b} c d=>if
 bp:0<b then(s2_bM bp).mp (by
 let h:=e.2.2.1.2 s2_dg bp.le (s2_aa.mpr ((div_le_one bp).mpr d)) (s2_bH c bp.le)
  (sub_add_cancel 1 _);simpa[smul_eq_mul,e.1,s2_aE a bp.ne',s2_4]using h)else by
  rw[s2_m (d.trans (s2_h bp)) c,s2_m (s2_h bp) (c.trans d)]
private theorem s2_bg {F} (a : s2_bw F) {u : ℝ} (b : 0 ≤ u):0≤F u:=(s2_W b).elim (fun e=>
 e▸a.1.ge) fun p=>(a.2.2.2 u p).le
private theorem s2_cp:∀{t k:ℝ}{F f},s2_bw F->s2_b t f->0<k->funcAmemiyaNorm t F f≤(1+∫ s in
 0..t,F (k* |f s|))/k:=fun{_}{k}{F}{_} c a d=>s2_aY (fun _ ⟨m,b,q⟩=>q▸s2_bH (add_nonneg
  s2_ay (s2_aq a.1.le (s2_q a fun v=>F (m* |v|)) fun _ _ _=>s2_bg c (s2_ba b.le (s2_z _)))) b.le) ⟨
  k,d,rfl⟩
private theorem s2_cf {t F f} (a : s2_bw F) (b : s2_b t f):{r | 0<r∧∫ s in 0..t,F (|f s|
 /r)≤1}.Nonempty∧ funcAmemiyaNorm t F f≤2*funcOrliczNorm t F f∧((∀s,f s=0)->funcOrliczNorm t F f=
  0):=by
 let c:=b.1;let⟨d,j,l⟩:=(s2_cZ.mp a.2.1) 0 s2_dg (1/t) (s2_T c);set R:=(s2_c f 0+1)/d;
  let g:0<R:=s2_O (by linarith[s2_n f 0]) j;let ne:{r | 0<r∧∫ s in 0..t,F (|f s| /r)≤1}.Nonempty:=
  ⟨R,g,((s2_P (1/t) c.le (s2_q b fun v=>F (|v| /R))).2 fun s _ _=>by
  let n:=s2_bH (s2_z (f s)) g.le;simpa[s2_av,a.1,s2_H (s2_bg a n)]using(l _ n (by
   rw[s2_av,sub_zero,s2_H n,div_lt_iff₀ g];linarith[s2_bB b s,s2_aE (s2_c f 0+1)
    j.ne'])).le).trans_eq (by simp[c.ne'])⟩
 exact⟨ne,s2_b7 fun e i=>
  let⟨r,⟨k,m⟩,o⟩:=exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ (s2_aW i));(s2_cp a b (s2_aB
   k)).trans (by
   rw[div_inv_eq_mul,s2_D,mul_add,mul_one];simp only[<-div_eq_inv_mul];unfold funcOrliczNorm;
    linarith[s2_i m k.le]),
  fun z=>s2_m (s2_b7 fun e i=>(zero_add e).symm▸s2_ad ⟨i,by simp[z,a.1]⟩) (s2_N ne fun _ h=>h.1.le)⟩
private theorem s2_az:∀{u c s}(o:FuncSTOp)(l:List FuncSTOp),s≤s2_d u l->s2_g u c (o::l) s=s2_g u c l
 s:=fun o _ a=>by cases o<;>simp[funcSTGrowthAux,a]
private theorem s2_b2:∀{u c a}(l:List FuncSTOp),0<u->s2_u l->1<a->s2_g u c (.S a::l) (a*s2_d u
 l)=a*s2_g u c l (s2_d u l):=fun _ d e f=>by
 let b:=(s2_w d e).2;simp[funcSTGrowthAux,(s2_bS b f).not_ge,mul_div_cancel_right₀ _ b.ne']
private theorem s2_aV {u c} (j : 0 < u) (k : 0 < c):∀{l},s2_u l-> s2_aF (s2_d u l) (s2_g u c
 l)∧s2_b5 (s2_g u c l)
 | [],_=>⟨⟨j,fun x y f d(n:y≤u)=>by
  simp only[funcSTGrowthAux,s2_Y (d.trans n),s2_Y n];exact⟨s2_j k f,s2_i d k.le,by field_simp;rfl⟩⟩,
   tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul (continuous_id.min
   continuous_const)).tendsto' 0 0 (by simp[j.le]))⟩
 | o::l,B=>by
  let⟨q,w⟩:=s2_F B;let⟨⟨e,h⟩,z⟩:=s2_aV j k w;set t:=s2_d u l;let r:=z.congr'
   (eventually_nhdsWithin_iff.mpr ((eventually_lt_nhds e).mono fun _ C _=>(s2_az o l C.le).symm))
  cases o with
  | T b=>
   refine⟨⟨s2_j (s2_p q) e,fun x y f d _=>?_⟩,r⟩
   let⟨p,m,s⟩:=h _ _ (lt_min f e) (min_le_min_right t d) s2_M;exact⟨p,m,s.trans (s2_aP (if g:x≤t
    then(s2_Y g).symm▸s2_bb s2_ac f.le else by
    let v:=s2_Q g;rw[s2_ag v,s2_ag (v.trans d),div_self e.ne'];exact(one_le_div f).mpr d) p.le)⟩
  | S a=>
   let b:=(h t t e s2_a s2_a).1;refine⟨⟨s2_j (s2_p q) e,fun x y f d(A:y≤a*t)=>?_⟩,r⟩
   dsimp[s2_g,funcSTGrowthAux];rw[s2_Y (d.trans A),s2_Y A];split_ifs with g i i
   exacts[h x y f d i,let⟨p,m,s⟩:=h x t f g s2_a;⟨p,m.trans (s2_b8 b.le ((one_le_div e).mpr (s2_Q
    i))),by simpa[<-s2_A,s2_cv e.ne']using s2_i s (s2_O (f.trans_le d) e).le⟩,(g (d.trans i)).elim,⟨
    s2_j (s2_O f e) b,s2_aP (s2_bb d e.le) b.le,by field_simp;rfl⟩]
private theorem s2_aC:∀{t s g},s2_aF t g->0<s->s≤t->0<g s:=fun{_}{s}{_} h a b=>(h.2 s s a
 s2_a b).1
private theorem s2_c9 {t g} (h : s2_aF t g):s2_aF t (s2_aJ g):=⟨h.1,fun x y a c d=>
 let⟨b,m,s⟩:=h.2 x y a c d;⟨s2_O a b,(div_le_div_iff₀ b (b.trans_le m)).mpr (by
  rw[s2_4,s2_bz a]at s;linarith),
 by dsimp[s2_aJ,dualGrowth];rw[s2_cv a.ne'];exact s2_cX (a.trans_le c).le b m⟩⟩
private theorem s2_cd:∀{t x y g},s2_aF t g->0<x->x≤y->y≤t->g y/y≤g x/x:=by
 intro _ x y _ h a b c;rw[s2_af (a.trans_le b),s2_4,s2_D,<-s2_4];exact(h.2 x y a b c).2.2
private theorem s2_ai:∀{f:s2_e},s2_aU f (Ici 0)->∀{a b},0≤a->a≤b->s2_0 f a b:=fun{_} c {_}{_} d e=>
 (c.mono fun _ x=>d.trans (uIcc_of_le e▸x).1).intervalIntegrable
private theorem s2_db:∀{S}{f:s2_e},(∀x∈S,∃d>0,∃L>0,∀a∈S,∀b∈S,|a-x|<d->|b-x|<d->a≤b->|f b-f
 a|≤(b-a)*L)->ContinuousOn f S:=fun{_}{f} h=>s2_cZ.mpr fun x c e p=>
  let⟨d,q,L,i,j⟩:=h x c;⟨min d (e/L),lt_min q (s2_O p i),fun y l g=>by
 rw[s2_av]at g ⊢;let m:=g.trans_le s2_ac;let n:=(s2_bN i).mp (g.trans_le s2_M);have o:|x-x|<d:=by
  simp[q]
 exact(le_total x y).elim (fun k=>(j x c y l o m k).trans_lt (by rwa[s2_H (s2_aa.mpr k)]at n)) fun
  k=>(abs_sub_comm (f x) (f y)▸j y l x c m o k).trans_lt (by
  rwa[abs_sub_comm,s2_H (s2_aa.mpr k)]at n)⟩
private theorem s2_c3:∀{f F:s2_e},0≤f 0->(∀w,0<w->0<f w)->s2_aU f (Ici 0)->(∀u,F u=∫ w in
 0..|u|,f w)->s2_bw F:=by
 intro f F r m g k;have i a b (c:0≤a)(d:a≤b):(b-a)*f a≤F b-F a∧F b-F a≤(b-a)*f b:=by
  let s:F b-F a=∫ w in a..b,f w:=by
   rw[k b,k a,s2_H (c.trans d),s2_H c,s2_C (s2_ai g s2_a (c.trans d)) c d,add_sub_cancel_left]
  exact s▸⟨(s2_P _ d (s2_ai g c d)).1 fun _ x _=>g c (c.trans x.le) x.le,(s2_P _ d (s2_ai g c d)).2
   fun _ x y=>g (c.trans x.le) (c.trans d) y.le⟩
 have n x y a b (x0:0≤x)(xy:x≤y)(c:0≤a)(j:0≤b) (d:a+b=1):F (a*x+b*y)≤a*F x+b*F y:=by
  set z:=a*x+b*y;let o:x≤z:=by nlinarith
  (have e:a*((z-x)*f z)=b*((y-z)*f z):=by linear_combination f z*z*d);nlinarith[(i x z x0 o).2,(i z
   y (x0.trans o) (by nlinarith)).1,show(a+b)*F z=F z by rw[d,one_mul]]
 exact⟨by
  simp[k],s2_db fun x(p:0≤x)=>⟨1,s2_an,f (x+1),m _ (by linarith),fun a(c:0≤a) b (j:0≤b) _ db d=>
   (s2_H ((s2_ba (s2_aa.mpr d) (r.trans (g s2_dg c c))).trans (i a b c d).1)).trans_le ((i
   a b c d).2.trans (s2_i (g j (by linarith:(0:ℝ)≤x+1) (by linarith[(abs_lt.mp db).2])) (s2_aa.mpr
   d)))⟩,⟨convex_Ici 0,fun x p y t a b c j d=>(le_total x y).elim (n x y a b p · c j d) fun h=>by
   dsimp[smul_eq_mul];rw[add_comm (a*x),add_comm (a*F x)];exact n y x b a t h j c (add_comm a b▸d)⟩,
    fun u q=>by
    let l:=s2_aW q;nlinarith[show F 0=0 by simp[k],(i _ u l.le (half_le_self q.le)).1,(i 0 _ s2_a
     l.le).1,s2_j l (m _ l)]⟩
private def s2_3 (t) (g : s2_e) (w):=if w<1/g t then g t/t else 1/(w*s2_9
  t g w)
private theorem s2_aG:∀{t g},s2_aF t g->s2_b5 g->(∀w,1/g t≤w->0<s2_9 t g w∧s2_9 t g w≤t∧w*g
 (s2_9 t g w)=1)∧(∀w,0<s2_3 t g w)∧s2_aU (s2_3 t g) (Ici 0)∧(∀u,s2_aH t g u=∫ w in 0..|u|,s2_3 t g
 w)∧s2_bw (s2_aH t g):=fun{t}{g} e N=>by
 let k:=e.1;let Z:=(s2_aC e k s2_a);let f:=s2_T Z;let O:ContinuousOn g (Ioc 0 t):=s2_db fun x
  ⟨A,_⟩=>⟨x/2,s2_aW A,g t/(x/2),s2_O Z (s2_aW A),
  fun a ⟨c,_⟩ b ⟨_,G⟩ P _ j=>let⟨_,m,s⟩:=e.2 a b c j G;(s2_H (s2_aa.mpr m)).trans_le ((show g b-g a≤
   (b-a)*(g a/a)by rw[mul_div_left_comm,sub_div,div_self c.ne'];linarith).trans (s2_i (div_le_div₀
   Z.le (e.2 a t c (j.trans G) s2_a).2.1 (s2_aW A) (by
    let h:=(abs_lt.mp P).1;exact((add_lt_add_iff_right (x/2)).mp ((add_halves x).trans_lt
     (neg_lt_sub_iff_lt_add'.mp h))).le)) (s2_aa.mpr j)))⟩
 have n w (hw:1/g t≤w):0<s2_9 t g w∧s2_9 t g w≤t∧w*g (s2_9 t g w)=1:=by
  let Q:=f.trans_le hw;let B:=(s2_af Z).mp hw;let⟨d,H,R⟩:=(s2_cs.mp N) (1/(2*w)) (s2_T (by
   linarith));set a:=min (d/2) t;let c:=lt_min (s2_aW H) k;have C s (m:0<s)(o:s≤a):w*g s<1:=by
   let l:=R m (by simpa[s2_av,s2_L m]using o.trans_lt (s2_ac.trans_lt (s2_bE H)));rw[s2_av,
    sub_zero,s2_L (e.2 s s m s2_a (o.trans s2_M)).1,lt_div_iff₀' (s2_j two_pos Q)]at l;linarith
  set r:=s2_9 t g w;let I:a≤r:=s2_N ⟨t,k,s2_a,B⟩ fun s ⟨x,_,z⟩=>s2_h fun l=>(C s x l.le).not_ge z;
   let p:r≤t:=s2_ad ⟨k,s2_a,B⟩;let J:ContinuousOn (fun s=>w*g s) (Icc a t):=
   (continuousOn_const.mul O).mono fun _ h=>⟨c.trans_le h.1,h.2⟩;let S:1≤w*g r:=((show r=sInf (Icc
   a t∩(fun s=>w*g s) ⁻¹' Ici 1)from s2_o sInf (ext fun s=>⟨fun⟨x,y,z⟩=>⟨⟨s2_h fun l=>(C s x
   l.le).not_ge z,y⟩,z⟩,fun⟨⟨x,y⟩,z⟩=>⟨c.trans_le x,y,z⟩⟩))▸(J.preimage_isClosed_of_isClosed
   isClosed_Icc isClosed_Ici).csInf_mem ⟨t,⟨s2_M,s2_a⟩,B⟩ ⟨a,fun _ h=>h.1.1⟩).2;refine⟨c.trans_le I,
   p,s2_m (s2_h fun lt=>?_) S⟩
  rcases intermediate_value_Icc I (J.mono fun _ h=>⟨h.1,h.2.trans p⟩) ⟨(C a c s2_a).le,lt.le⟩with⟨s,
   ⟨T,K⟩,L⟩
  exact lt.ne' (s2_m K (s2_ad ⟨c.trans_le T,K.trans p,L.ge⟩)▸L)
 have D w:0<s2_3 t g w:=by
  rw[s2_3];split_ifs with h;exacts[s2_O Z k,s2_T (s2_j (f.trans_le (s2_h h)) (n w (s2_h h)).1)]
 let E:s2_aU (s2_3 t g) (Ici 0):=fun a _ b _ j=>by
  let U w (hw:1/g t≤w):g t/t≤1/(w*s2_9 t g w):=
   let⟨V,p,W⟩:=n w hw;by simpa[<-W,s2_bT _ _ (f.trans_le hw).ne']using s2_cd e V p s2_a
  dsimp[s2_3];split_ifs with F v v;exacts[s2_a,U b (s2_h v),(F (j.trans_lt v)).elim,by
   let⟨o,i,M⟩:=n a (s2_h F);let⟨X,_,Y⟩:=n b (s2_h v);let q:=s2_cd e X (s2_ad ⟨o,i,M▸s2_aP j (e.2
    _ t o i s2_a).1.le⟩) i;rwa[<-s2_bT (g (s2_9 t g b)) _ (f.trans_le (s2_h v)).ne',Y,<-s2_bT (g _)
     _
    (f.trans_le (s2_h F)).ne',M]at q]
 have ge u:s2_aH t g u=∫ w in 0..|u|,s2_3 t g w:=by
  unfold s2_aH growthOrlicz;split_ifs with h; · simp[(s2_ab (g:=s2_3 t g) (s2_z u) fun _ _ l=>s2_f
   (l.trans_le h)).2,s2_D]
  rw[s2_C (s2_ai E s2_a (s2_z u)) f.le (s2_Q h),(s2_ab (g:=s2_3 t g) f.le fun _ _ l=>s2_f l).2,(s2_r
   (s2_Q h) fun _ a _=>(s2_t a.not_gt:s2_3 t g _=_)).symm];dsimp[s2_3,s2_9];
    rw[sub_zero,s2_cv Z.ne']
 exact⟨n,D,E,ge,s2_c3 (D 0).le (fun w _=>D w) E ge⟩
private theorem s2_bx {u c} (f : 0 < u) (j : 0 < c):∀{l},s2_u l->∀x,s2_al u c l x=s2_aH
 (s2_d u l) (s2_g u c l) x
 | [],_,x=>by
  let D:=s2_j j f;have:=j.ne';have:=f.ne';simp only[funcGowersOrliczAux,growthOrlicz,funcHorizon,
   funcSTGrowthAux,min_self];split_ifs with h; · field_simp
  rw[(s2_ab (c:=c) (s2_Q h) fun w a _=>by
   let y:=(s2_T D).trans_le a;let A:=s2_j j y
   let M:=(s2_cY A).mpr (by simpa[s2_bA,s2_A]using(s2_af D).mp a)
   let m:(c*w)⁻¹∈{s | 0<s∧s≤u∧1≤w*(c*min s u)}:=⟨s2_aB A,M,by
    rw[s2_Y M,<-s2_A,s2_D w c,mul_inv_cancel₀ A.ne']⟩
   dsimp[s2_g,funcSTGrowthAux];rw[show growthCross u (fun x=>c*min x u) w=(c*w)⁻¹ from s2_m (s2_ad
    m) (s2_N ⟨_,m⟩
    fun s ⟨_,X,e⟩=>(s2_cY A).mpr (by dsimp at e;rw[s2_Y X]at e;linarith))]
   have:=y.ne';field_simp).2];field_simp;ring
 | o::l,N,x=>by
  let⟨k,w⟩:=s2_F N;set t:=s2_d u l;set g:=s2_g u c l;let i:=(s2_w f w).2;let E:=s2_x i (s2_bs k);
   let⟨F,Y⟩:=s2_aV f j w;let⟨_,Z,m,z,_⟩:=s2_aG F Y;let e:=(s2_aC F i s2_a);have O y (hy:1/g t≤
   y):s2_9 (s2_d u (o::l)) (s2_g u c (o::l)) y=s2_9 t g y:=
   let P:=(s2_af e).mp hy;s2_m (s2_N ⟨t,i,s2_a,P⟩ fun _ ⟨a,b,d⟩=>s2_ad ⟨a,b.trans E,by
    rwa[s2_az o l b]⟩)
    (s2_N ⟨t,i,E,by rwa[s2_az o l s2_a]⟩ fun s ⟨a,_,d⟩=>if n:s≤t then s2_ad ⟨a,n,by
     rwa[s2_az o l n]at d⟩else(s2_ad (P:=fun s=>s≤t∧1≤y*g s) ⟨i,s2_a,P⟩).trans (s2_Q n))
  cases o with
  | S a=>
   let⟨G,H⟩:=s2_aV f j N;let⟨J,_,_,K,_⟩:=s2_aG G H;let q:=s2_b2 (c:=c) l f w k;refine(s2_bx f j w
    x).trans ((z x).trans ((s2_r (s2_z x) fun y _ _=>?_).trans (K x).symm))
   dsimp[s2_3,s2_d,funcHorizon,factor];rw[q];by_cases B:y<1/g t
   · rw[s2_f B];split_ifs with Q; · exact(s2_bT _ _ (s2_p k).ne').symm
     let⟨L,n,p⟩:=J y (q.symm▸s2_h Q);let R:=(s2_T (s2_j (s2_p k) e)).trans_le (s2_h Q);let b:=p
     unfold s2_g funcSTGrowthAux at p;rw[s2_t fun le=>((s2_bN e).mp B).not_ge ((by
      rwa[s2_az (.S a) l le]at b:y*g _=1)▸s2_i (F.2 _ t L le s2_a).2.1 R.le)]at p;dsimp[s2_d,
       funcHorizon,factor]at L n p ⊢;rw[s2_Y n]at p;rw[eq_div_iff (s2_j R L).ne',s2_4,div_eq_iff
       i.ne'];rw[s2_4,mul_div_assoc',div_eq_iff i.ne']at p;linear_combination p
   · let U:=s2_h B;rw[s2_t B,s2_t ((s2_bR e (s2_x e k)).trans U).not_gt,<-O y U];rfl
  | T b=>
   let V:=(s2_6.mpr ((div_lt_one (s2_p k)).mpr k)).le;have W v:v/b-(v-1/t*(1-1/b))=(1-1/b)*
    (1/t-v):=by ring
   simp only[funcGowersOrliczAux,contGowersStep,s2_bx f j w x];unfold s2_aH growthOrlicz;rw[show
    s2_g u c (.T b::l) (s2_d u (.T b::l))=g t by simp[funcSTGrowthAux,funcHorizon,t,g,s2_ag E]]
   change max _ _=if _ then g t/(b*t)* |x| else 1/(b*t)+_;split_ifs with h
   · rw[s2_bf (by
      linarith[W (g t/t* |x|),s2_ba V (s2_aa.mpr ((s2_4 _ _ _).trans_le (s2_bb ((s2_bM e).mp h)
       i.le)))])];ring
   · let C:=s2_Q h;set I:=∫ y in (1/g t)..|x|,1/(y*s2_9 t g y);rw[max_eq_right (by
      linarith[W (1/t+I),s2_ba V ((s2_aq C (s2_ai m (s2_T e).le C) fun y _ _=>(Z y).le).trans_eq
       (s2_r C fun _ a _=>s2_t a.not_gt))]),s2_r C fun y a _=>s2_o
       (fun r=>1/(y*r)) (O y a),one_div_mul_eq_div];ring
private theorem s2_bW:∀{u c},0<u->0<c->∀{l},s2_u l->s2_bw (s2_al u c l):=fun{_}{_} a b {_} d=>
 let e:=s2_aV a b d;(funext (s2_bx a b d)).symm▸(s2_aG e.1 e.2).2.2.2.2
private theorem s2_cQ {u c} (hu : 0 < u):∀{l},s2_u l->s2_g u c l u=c*u
 | [],_=>by simp[funcSTGrowthAux]
 | o::l,a=>(s2_az o l (s2_w hu (s2_F a).2).1).trans (s2_cQ hu (s2_F a).2)
private theorem s2_bG {u c : ℝ} (d : 0 < u) (f : 0 < c):∀{l},s2_u l->∀s,u≤s->s≤s2_d u l->s2_g u
 (c*u)⁻¹ (l.map dual) s=s2_aJ (s2_g u c l) s
 | [],_,s,a,b=>by obtain rfl:=s2_m b a;simp[funcSTGrowthAux,s2_aJ,dualGrowth];field_simp
 | o::l,i,s,a,b=>by
  let w:=(s2_F i).2;let⟨h,g⟩:=s2_w d w;have:=(s2_aC (s2_aV d f w).1 g s2_a).ne';have:=g.ne';cases
   o<;>simp only[List.map,dual,s2_g,funcSTGrowthAux,s2_bP,s2_d,funcHorizon,factor,s2_aJ,
   dualGrowth]at b ⊢<;>split_ifs with e
  exacts[by
   simp only[s2_Y e,s2_bG d f w s a e,s2_aJ,dualGrowth],by
    simp only[s2_ag (s2_Q e),s2_Y b,s2_bG d f w _ h s2_a,s2_aJ,dualGrowth]
    have:=(d.trans_le a).ne';field_simp,by
     simp only[s2_Y e,s2_bG d f w s a e,s2_aJ,dualGrowth],by
      simp only[s2_Y b,s2_ag (s2_Q e),s2_bG d f w _ h s2_a,s2_aJ,dualGrowth]
      have:=(d.trans_le a).ne';field_simp]
private theorem s2_cG:∀{p q:s2_e}{u z},s2_aU p (Ici 0)->s2_aU q (Ici 0)->(∀x,0<x->0≤p x)->(∀y,0<
 y->0≤q y)->0<u->0<z->((∀x y,0<x->x<u->0<y->y<z->p x<y->x≤q y)->u*z≤(∫ x in 0..u,p x)+∫ y in
  0..z,q y)∧(q z≤u->(∀ x,0<x->x<u->p x≤z)->(∀ x y,0<x->x<u->0<y->y<z->y<p x->q y≤x)->(∫ x in 0..u,
  p x)+∫ y in 0..z,q y≤u*z):=by
 intro p q u z mp o r v s i;have K {p q:s2_e}{u z}(mp:s2_aU p (Ici 0)) (o:s2_aU q (Ici 0)) (r:∀x,
  0<x->x<u->0≤p x) (v:∀y,0<y->y<z->0≤q y)(s:0<u)(i:0<z) (h:∀x y,0<x->x<u->0<y->y<z->p x<y->x≤q
  y):u*z≤(∫ x in 0..u,p x)+∫ y in 0..z,q y:=s2_b7 fun e P=>by
  let n:=Nat.ceil (u*z/e)+1;let F:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.succ_pos _);set d:=u/n;have
   w:=s2_O s F;let a(k:ℕ):=(k:ℝ)*d;let b(k:ℕ):=if k=0 then 0 else if n≤k then z else min z (p (a
   k));let m k:0≤a k:=s2_ba k.cast_nonneg w.le;let C:a n=u:=s2_aD u F.ne';let L:b n=z:=by simp[b]
  let D {k}(c:k≠0)(l:k<n):0<a k∧a k<u:=⟨s2_j (Nat.cast_pos.mpr (Nat.pos_of_ne_zero c)) w,C▸s2_c0
   (Nat.cast_lt.mpr l) w⟩;have M k:a (k+1)-a k=d:=by simp[a,add_mul]
  (have E k:a k≤a (k+1):=by linarith[M k]);have j k:0≤b k∧b k≤z:=by
   dsimp[b];split_ifs with c l;exacts[⟨s2_a,i.le⟩,⟨i.le,s2_a⟩,let q:=D c (s2_am l);⟨le_min i.le
    (r _ q.1 q.2),s2_ac⟩]
  let G {k}(l:k<n):b k≤b (k+1):=if c:k=0 then c▸(j 1).1 else by
   simp only[b,c,l.not_ge,k.succ_ne_zero,↓reduceIte];split_ifs<;>[exact s2_ac;exact min_le_min_left
    z (mp (m k) (m _) (E k))]
  let Y:=(s2_cb (s:=Finset.range n) fun k Q=>by
   let g:=Finset.mem_range.mp Q;let R:a (k+1)≤u:=C▸s2_aP (Nat.cast_le.mpr g) w.le;exact add_le_add
    ((M k)▸(s2_P (b k) (E k) (s2_ai mp (m k) (E k))).1 fun x H S=>if c:k=0 then by
    simpa[b,c]using r x ((m k).trans_lt H) (S.trans_le R)else(by simp[b,c,g.not_ge]:b k≤_).trans (mp
     (m k) ((m k).trans H.le) H.le))
    ((s2_P (a k) (G g) (s2_ai o (j k).1 (G g))).1 fun y I J=>if c:k=0 then by
     simpa[a,c]using v y ((j k).1.trans_lt I) (J.trans_le (j _).2)else h _ y (D c g).1 (D c g).2 ((j
      k).1.trans_lt I) (J.trans_le (j _).2) ((min_lt_iff.mp (by simpa[b,c,g.not_ge]using
      I)).resolve_left (J.trans_le (j _).2).not_gt))).trans_eq
   (by rw[sum_add_distrib,sum_integral_adjacent_intervals fun k _=>s2_ai mp (m k) (E k),
    sum_integral_adjacent_intervals fun k g=>s2_ai o (j k).1 (G g),C,L,show a 0=0 by simp[a],
    show b 0=0 from rfl])
  let T:=(s2_ak fun k=>by dsimp[a];push_cast;ring:∑ k∈Finset.range n,(d*b k+(b (k+1)-b k)*a k)=
   _).trans (Finset.sum_range_sub (fun k=>(a k-d)*b k) n)
  rw[show b 0=0 from rfl,mul_zero,sub_zero,C,L,sub_mul]at T;linarith[show d*z≤e by
   rw[s2_4,s2_af F,<-s2_bd P];exact(Nat.le_ceil _).trans (by dsimp[n];exact_mod_cast (Nat.ceil
    _).le_succ)]
 refine⟨K mp o (fun x h _=>r x h) (fun y h _=>v y h) s i,fun U V h=>?_⟩
 let t(f:s2_e) A B x:=B-if x<A then f (A-x)else 0;have N(f:s2_e){A} B (hA:0<A) (mf:s2_aU f (Ici
  0)) (f0:∀x,0<x->0≤f x):s2_aU (t f A B) (Ici 0)∧∫ x in 0..A,t f A B x=A*B - ∫ x in 0..A,f x:=⟨fun
  _ _ _ _ O=>sub_le_sub_left (by
  split_ifs with c d d;exacts[mf (s2_6.mpr c).le (s2_6.mpr d).le (sub_le_sub_left O _),(d
   (O.trans_lt c)).elim,f0 _ (s2_6.mpr d),s2_a]) B,
  (s2_r hA.le fun _ _ x=>s2_o (B - ·) (s2_f x)).trans (by
   simp[s2_aT s2_bt (by simpa using((s2_ai mf s2_a hA.le).comp_sub_left (c:=A)).symm),
    integral_comp_sub_left f A])⟩
 let⟨W,Z⟩:=N p z s mp r;let⟨X,q2⟩:=N q u i o v;linarith[K W X (fun _ a b=>by
  simp[t,b,V _ (s2_6.mpr b) (sub_lt_self u a)])
  (fun _ a b=>by simp[t,b,(o (s2_6.mpr b).le i.le (sub_le_self z a.le)).trans U]) s i fun _ _ a b c
   d l=>by
   simp only[t,s2_f b,s2_f d]at l ⊢;linarith[h _ _ (s2_6.mpr b) (sub_lt_self u a) (s2_6.mpr d)
    (sub_lt_self z c) (by linarith)]]
private theorem s2_cK {u c : ℝ} (r : 0 < u) (E : 0 < c):∀{l},s2_u l->(∀f,s2_b (s2_d u l) f->s2_B
 u c l f≤1->∫ s in 0..s2_d u l,s2_al u c l |f s| ≤1)∧∀g,s2_b (s2_d u l) g->s2_a4 u c l g≤1->s2_c
  g 0≤c∧ ∫ s in 0..s2_d u l,s2_al u (c*u)⁻¹ (l.map dual) |g s| ≤1
 | [],_=>⟨fun _ _ h=>by
   simpa[funcSTNormAux,funcHorizon,funcGowersOrliczAux,s2_aZ]using h,fun g n h=>by
  (have S:s2_c g 0≤c:=by simpa using(s2_cy E).mp h);refine⟨S,?_⟩;simp only[List.map_nil,
   funcGowersOrliczAux,funcHorizon,abs_abs,s2_aZ]
  exact(s2_cy (s2_j E r)).mpr (by
   rw[one_mul,s2_D c u];simpa using(s2_P c r.le (s2_q n abs)).2 fun s _ _=>(s2_bB n s).trans S)⟩
 | o::l,hv=>by
  let⟨A,w⟩:=s2_F hv;let⟨T,K⟩:=s2_cK r E w;let B:=s2_bP u l
  let S d k (N:s2_U):=∀f,s2_b (s2_d u k) f->N f≤1->∫ s in 0..s2_d u k,s2_al u d k |f s| ≤1
  have U{a d}{k}{N:s2_U}(b:1<a)(hd:0<d)(vk:s2_u k)(L:S d k N) f (hf:s2_b (a*s2_d u k) f)
   (m:s2_Z (s2_d u k) a N f≤1):∫ s in 0..(a*s2_d u k),s2_al u d k |f s| ≤1:=by
   set t:=s2_d u k;set F:=s2_al u d k;let i:=(s2_w r vk).2;let C:=s2_bW r hd vk;let j:=s2_x i b
   let q:=s2_k hf;let M:=s2_cg q F C.1;let⟨V,W,X⟩:=s2_a9 i b hf;set v:=s2_ae t a f
   refine((s2_cj hf F).symm.trans_le ?_).trans ((s2_r i.le fun s x y=>s2_o F (show max _ v=_ by
    dsimp[s2_K,s2_l];rw[s2_f ⟨x,y⟩,s2_H (V.trans s2_aM)])).trans_le (L _ (s2_ao i b hf) m))
   rw[s2_C (s2_s M) i.le j];rcases s2_W V with e|c
   · rw[<-e,(s2_ab j fun s x _=>(s2_o F (s2_m ((s2_v hf i.le (i.le.trans x) x).trans (e▸W)) (s2_n f
      s))).trans C.1).2,mul_zero,add_zero,s2_bL fun s _=>s2_o F (s2_bf (s2_n f s)).symm]
   · let Y:=s2_J (s2_q q (max · v)) s2_a i.le j;let H:=s2_J (s2_q q fun x=>F (max x v)) s2_a i.le
      j;let Z:=s2_y q s2_a i.le j;let F0:=s2_y M s2_a i.le j;let l:=s2_1 i.le ((Y.sub
      Z).const_mul (F v)) ((H.sub F0).const_mul v) fun s _ _=>
      if h:v≤s2_c f s then by
       simp[s2_bf h]else by
        simp only[max_eq_right (s2_Q h),mul_sub];linarith[s2_cP C (s2_n f s) (s2_Q h)]
     let g:=s2_1 j ((s2_y M i.le j s2_a).const_mul v) ((s2_y q i.le j s2_a).const_mul (F v))
      fun s x _=>s2_D (F v) _▸s2_cP C (s2_n f s) ((s2_v hf i.le (i.le.trans x.le) x.le).trans W)
     rw[<-s2_aL hf,s2_C (s2_s q) i.le j]at X;simp only[s2_aZ,s2_aT Y Z,s2_aT H F0,X]at l g;exact
      s2_b9 (by linarith) c
  have sT{b d}{k}{N:s2_U}(h:1<b)(hd:0<d)(vk:s2_u k)(L:S d k N) f (hf:s2_b (b*s2_d u k) f)
   (m:s2_I (s2_d u k) N f≤1):∫ s in 0..(b*s2_d u k),contGowersStep (s2_d u k) b (s2_al u d k |f s|)≤
   1:=by
   set t:=s2_d u k;set F:=s2_al u d k;let i:=(s2_w r vk).2;let C:=s2_bW r hd vk;have O {x y}
    (g:0≤x)(e:x≤y):F x≤F y:=if p:0<y then s2_b9 ((s2_cP C g e).trans (s2_aP e (C.2.2.2 y
    p).le)) p else by rw[s2_m (e.trans (s2_h p)) g,s2_m (s2_h p) (g.trans e)]
   let I:=s2_x i h;let q:=s2_k hf;let P:=s2_p h;let Q:=(s2_6.mpr ((div_lt_one P).mpr h)).le;
    set a:=F (s2_c f t);let H:=s2_J (s2_q q F) s2_a i.le I;let G v:=contGowersStep t b (F v);have J
    v:v/b=v-(1-1/b)*v:=by ring
   let l:=(s2_r i.le fun s x y=>s2_o F (by rw[s2_l,s2_f ⟨x,y⟩,s2_H (s2_n f s)])).trans_le
    (L _ (s2_ar q i I) m);let ma:=s2_i ((s2_bM
    i).mpr ((sub_zero t▸(s2_P a i.le H).1 fun s x y=>O (s2_n f t) (s2_v hf x.le i.le y.le)).trans
     l)) Q;let R:=s2_cg q G (by
     dsimp[G,contGowersStep];rw[show F 0=0 from C.1,zero_div,zero_sub]
     exact s2_bf (neg_nonpos.mpr (s2_ba (s2_T i).le Q)))
   let j:=(s2_1 i.le (s2_y R s2_a i.le I) (H.sub (s2_bt (c:=(1-1/b)*a))) fun s x y=>max_le (by
      linarith[J (F (s2_c f s)),s2_i (O (s2_n f t) (s2_v hf x.le i.le y.le)) Q]) (by
       linarith)).trans_eq
    (by rw[s2_aT H s2_bt,integral_const,smul_eq_mul,sub_zero])
   rw[<-s2_cj hf G,s2_C (s2_s R) i.le I];have:=P.ne';let aa:(b*t-t)*(a/b)=t*((1-1/b)*a):=by
    field_simp
   linarith[j,(s2_P (a/b) I (s2_y R i.le I s2_a)).2 fun s x _=>
    let n:=O (s2_n f s) (s2_v hf i.le (i.le.trans x.le) x.le);max_le (s2_bb n P.le) (by
     linarith[J a])]
  let q:S (c*u)⁻¹ (l.map dual) _:=fun f x h=>B.symm▸(K f (B▸x) h).2;let D:=(s2_w r w).2
  let i:=s2_aB (s2_j E r);let v:=s2_cF w;cases o;exacts[⟨U A E w T,fun g n m=>⟨by
   simpa[s2_bc n D (s2_x D A),s2_l,D]using(K _ (s2_ar (s2_k n) D (s2_x D A)) m).1,by
   dsimp[s2_al,funcGowersOrliczAux,s2_d,funcHorizon,dual]at m ⊢;simp only[<-B]
   exact sT A i v q g (B.symm▸n) (B.symm▸m)⟩⟩,⟨sT A E w T,fun g n m=>⟨s2_aN.trans (by
   simpa[s2_bn D A n,s2_K,s2_l,D]using(K _ (s2_ao D A n) m).1),by
   dsimp[s2_al,funcGowersOrliczAux,s2_d,funcHorizon,dual]at m ⊢;simp only[<-B]
   exact U A i v q g (B.symm▸n) (B.symm▸m)⟩⟩]
private theorem s2_be {u c : ℝ} (g : 0 < u) (k : 0 < c):∀{l},s2_u l->∀s,0<s->s≤s2_d u l->s2_B u
 c l (s2_G s)=s2_g u c l s
 | [],_,s,f,(z:s≤u)=>by simp[funcSTNormAux,funcSTGrowthAux,s2_Y z,s2_cU,s2_cM g f.le z]
 | .T b::l,n,s,f,j=>by
  let⟨B,w⟩:=s2_F n;let e:=(s2_w g w).2;simp only[s2_B,funcSTNormAux,funcOpT,s2_g,funcSTGrowthAux,
   s2_a8
   (s2_j (s2_p B) e) f.le j s2_ay,
   ];rw[show(fun x=>if 0≤x∧x<funcHorizon u l then s2_G s x else 0)=s2_G (min s (s2_d u
    l))from funext fun x=>by
    by_cases p:0≤x<;>by_cases q:x<s2_d u l<;>by_cases r:x<s<;>simp[s2_G,p,q,r]]
  exact s2_be g k w _ (lt_min f e) s2_M
 | .S a::l,n,s,f,(j:s≤a*_)=>by
  let⟨o,w⟩:=s2_F n;set t:=s2_d u l;let e:=(s2_w g w).2;let i:=s2_j (s2_p o) e;simp only[
   funcSTNormAux,funcSTGrowthAux];split_ifs with h
  · exact((s2_co (s2_8 g k w).1 o (s2_aO e f.le h)).2).trans (s2_be g k w s f h)
  · let A x (v:0≤x)(y:x<t):s2_c (s2_G s) x=1:=s2_a8 i f.le j s2_ay▸s2_aQ (s:=Ico 0 s) ⟨v,y.trans
     (s2_am h)⟩ _;let eq:=(s2_ab e.le fun x v y=>s2_o (max · (s2_ae t a (s2_G s))) (A x v y)).2;rw[
     sub_zero,(s2_a9 e o (s2_aO i f.le j)).2.2]at eq;simp_rw[s2_cU]at eq;rw[s2_cM i f.le j]at eq;
      rw[s2_Y j];change _=s/t*
     s2_g u c l t;rw[<-s2_be g k w t e s2_a,<-s2_L (s2_O f e),<-(s2_8 g k w).1.d _ _ (s2_aO e e.le
     s2_a)];exact s2_o (s2_B u c l) (funext fun x=>if m:0≤x∧x<t then by
     dsimp[s2_Z,funcOpS,s2_G];dsimp[s2_c]at A;rw[s2_f m,A x m.1 m.2,s2_aQ m,mul_one,show max 1 _=s/t
      from(eq_div_iff e.ne').mpr (s2_D t _▸eq.symm)]else by
      dsimp[s2_Z,funcOpS,s2_G];rw[s2_t m,s2_bu m,mul_zero])
private theorem s2_a5:∀{n:ℕ},0<n->∀(x:Fin n->ℝ),s2_S n n (fun i:Fin (n+1)=>(i.1:ℝ)) x (s2_a0 x)∧
 (∀G:s2_e,∫ s in 0..(n:ℝ),G (s2_a0 x s)=∑ i,G (x i))∧ s2_c (s2_a0 x)=s2_a0 (s2_aK x):=fun{n} f x=>by
 let P(y:Fin n->ℝ):s2_S n n (fun i=>(i.1:ℝ)) y (s2_a0 y):=⟨Nat.cast_pos.mpr f,fun s h=>sum_eq_zero
  fun i _=>s2_t fun k=>
  h.elim (i.1.cast_nonneg.trans k.1).not_gt (fun z=>((Nat.cast_le.mpr i.2).trans z).not_gt k.2),
   Nat.cast_zero,by
   simp[Fin.last],fun _ _ h=>Nat.cast_lt.mpr h,fun j s a b=>(sum_eq_single j (fun i _ ne=>s2_t fun
    k=>ne (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (k.1.trans_lt (by
     simpa using b)))) (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (a.trans_lt k.2))))))
    (by simp)).trans (s2_f ⟨a,by simpa using b⟩)⟩
 let⟨_,l,e,m⟩:=s2_cw x;let⟨g,q,o,p,Q⟩:=s2_bl (P x);let d:∀i:Fin (n+1),q i=i.1:=fun⟨k,h⟩=>by
  induction k with
  | zero=>simpa using Q.c
  | succ k r=>
    simpa[s2_V,r (Nat.lt_of_succ_lt h),sub_eq_iff_eq_add']using p ⟨k,Nat.lt_of_succ_lt_succ h⟩
 let t:(fun i=>|x (g i)|)=s2_aK x:=List.ofFn_injective (((s2_cI (|x ·|) g).trans ((s2_cI (|x ·|)
  e).symm.trans (by rw[funext m]))).eq_of_pairwise (fun _ _ _ _=>ge_antisymm)
  (List.pairwise_ofFn.mpr fun _ _ h=>o h.le) (List.pairwise_ofFn.mpr fun _ _ h=>l h.le));exact⟨P x,
  fun G=>(s2_bF (P x) G).2.trans (by simp[s2_V]),
  funext fun s=>if hs:0≤s∧s<n then let⟨j,a,b⟩:=s2_as (P (s2_aK x)) hs.1 hs.2;by
   rw[Q.k j s (by rwa[d]) (by rwa[d]),(P (s2_aK x)).k j s a b];exact congrFun t j else by
    rw[Q.b s (s2_bi hs),(P (s2_aK x)).b s (s2_bi hs)]⟩
end

/-- Continuous function ST-spaces on `[0, t)` (Gowers, Section 4, p. 94): Orlicz regularity of
`funcGowersOrlicz sp`, fundamental function identity, sharp factor-`2` Luxemburg--Gowers--Amemiya
sandwich on step functions, and isometric embedding `I_n` of every discrete ST-space. -/
theorem funcSTSpace_embedding_and_sandwich :
    (∀ (sp : FuncSTSpec), sp.Valid →
      IsOrliczFunction (funcGowersOrlicz sp) ∧
      (∀ s : ℝ, 0 < s → s ≤ funcHorizon sp.u sp.ops →
        funcSTNorm sp (Set.indicator (Set.Ico 0 s) (fun _ => (1 : ℝ))) = funcSTGrowth sp s) ∧
      (∀ f : ℝ → ℝ, IsStepFuncOn (funcHorizon sp.u sp.ops) f →
        funcOrliczNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f ≤ funcSTNorm sp f ∧
        funcSTNorm sp f ≤ funcAmemiyaNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f ∧
        funcAmemiyaNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f ≤
          2 * funcOrliczNorm (funcHorizon sp.u sp.ops) (funcGowersOrlicz sp) f)) ∧
    (∀ {n : ℕ} (w : STWord n),
      (wordToFuncSpec w).Valid ∧ funcHorizon 1 (wordToFuncOps w) = (n : ℝ) ∧
      funcGowersOrlicz (wordToFuncSpec w) = gowersOrlicz w ∧
      ∀ x : Fin n → ℝ, funcSTNorm (wordToFuncSpec w) (embedStepVec x) = stNorm w x) := by
 refine⟨fun p ⟨m,A,B⟩=>?_,fun w=>?_⟩
 · let H:=s2_bW m A B;let⟨J,rd,_,i⟩:=s2_8 m A B;let⟨m1,m2⟩:=s2_cK m A B;refine⟨H,s2_be m A B,fun
    f D=>?_⟩
   let⟨_,am,fz⟩:=s2_cf H D;dsimp[s2_ap,funcSTNorm,funcGowersOrlicz]at*;refine⟨if z:s2_B p.u p.c
    p.ops f=0 then by simp only[s2_B]at z;rw[z,fz ((J.c f D).mp z)]
    else let t:=(J.b f D).lt_of_ne' z;s2_ad ⟨t,(s2_bL fun _ _=>s2_o (s2_al
     p.u p.c p.ops) (by rw[abs_mul,s2_L (s2_aB t),div_eq_inv_mul])).le.trans (m1 _ (s2_at D _) (by
     rw[J.d _ f D,s2_L (s2_aB t),inv_mul_cancel₀ t.ne']))⟩,s2_N ⟨_,1,s2_an,rfl⟩ fun _ ⟨k,Q,r⟩=>r▸
      ?_,am⟩
   dsimp[s2_B]at i;rw[<-i f D];refine s2_aI rd D fun g E F=>?_;let⟨gc,gm⟩:=m2 g E F
   let S:=s2_aB (s2_j A m);let K:=s2_cF B;let T:=s2_bP p.u p.ops;let hD:=s2_bW m S K;let⟨F,
    z1⟩:=s2_aV m A B;let⟨d,Z⟩:=s2_aV m S K;let⟨uT,hT⟩:=s2_w m B;let⟨P,W,h,Y,_⟩:=s2_aG F z1
   let⟨t,G,I,O,_⟩:=s2_aG (T▸d) Z;have r {w z}(C:0≤w)(hz:0≤z)(zc:z≤p.c):w*z≤s2_al p.u p.c
    p.ops w+s2_al p.u (p.c*p.u)⁻¹ (p.ops.map .dual) z:=(s2_W C).elim (fun e=>by
    simpa[<-e,H.1]using s2_bg hD hz) fun wp=>(s2_W hz).elim (fun e=>by
    simpa only[<-e,hD.1,mul_zero,add_zero]using s2_bg H C) fun zp=>by
    rw[s2_bx m A B,s2_bx m S K,T,Y,O,s2_L wp,s2_L zp];refine(s2_cG h I (fun x _=>(W x).le) (fun
     y _=>(G y).le) wp zp).1 fun x y U _ yp yz py=>s2_h fun V=>py.not_ge ?_
    let c:1/s2_g p.u (p.c*p.u)⁻¹ (p.ops.map .dual) (s2_d p.u p.ops)<y:=lt_of_le_of_lt (by
     rw[s2_bG m A B _ uT s2_a,s2_aJ,dualGrowth,one_div_div];exact(s2_f (s2_T (s2_aC F hT
      s2_a)):s2_3 _ _ 0=_)▸h s2_dg U.le U.le) py;let⟨L,M,N⟩:=t y c.le;let o:=s2_h
      fun l=>(yz.trans_le zc).not_ge (by
      let q:=s2_i ((T▸d:s2_aF _ _).2 _ p.u L l.le uT).2.1 yp.le;rw[s2_cQ m K,N,mul_inv_rev,
       mul_right_comm,inv_mul_cancel₀ m.ne',one_mul,le_mul_inv_iff₀ A]at q;linarith);let⟨X,l,_⟩:=
       F.2 _ _ L M s2_a;let b:=(div_eq_one_iff_eq X.ne').mp (by
       rw[s2_bG m A B _ o M,s2_aJ,dualGrowth,mul_div_assoc']at N;exact N);rw[s2_3,s2_t
        c.not_gt,b]at V;let a:=(s2_bR X l).trans_lt V;let⟨j,_,e⟩:=P x a.le;rw[s2_3,s2_t
        a.not_gt,<-e,s2_bT _ _ U.ne',(eq_div_iff L.ne').mpr b];exact s2_cd F j (s2_ad ⟨L,M,
        ((div_lt_iff₀ X).mp V).le⟩) M
   let F1:=s2_q D fun v=>s2_al p.u p.c p.ops (k* |v|);let F2:=s2_q E fun v=>s2_al p.u (p.c*p.u)⁻¹
    (p.ops.map .dual) |v|;rw[s2_bM Q,<-s2_aZ];linarith[
    intervalIntegral.integral_add F1 F2,
    s2_1 J.a.le ((s2_s (s2_R E D)).const_mul k) (F1.add F2) fun s _ _=>((le_abs_self _).trans (by
     rw[abs_mul,abs_mul,s2_L Q,s2_D |g s|,s2_A])).trans (r (s2_ba Q.le (s2_z _)) (s2_z _) ((s2_bB E
      s).trans gc))]
 · suffices ∀{n:ℕ}(w:STWord n),let o:=wordToFuncOps w;s2_u o∧s2_d 1 o=n∧s2_al 1 1 o=gowersOrlicz w∧
    ∀x:Fin n->ℝ,s2_B 1 1 o (s2_a0 x)=stNorm w x from let⟨a,b⟩:=this w;⟨⟨s2_an,s2_an,a⟩,b⟩
   have Y {n}(o:0<n) (x:Fin (n+1)->ℝ) s (a:0≤s) (b:s<(n:ℝ)):s2_a0 (s2_aK x) s=s2_a0 (fun i:Fin n=>
    s2_aK x (s2_au i)) s:=
    let P:=(s2_a5 o fun i:Fin n=>s2_aK x (s2_au i)).1;let⟨j,K,J⟩:=s2_as P a b;((s2_a5 n.succ_pos
     (s2_aK x)).1.k j.castSucc s K J).trans (P.k j s K J).symm
   intro n w;induction w with
   | base=>exact⟨List.forall_mem_nil _,Nat.cast_one.symm,funext fun u=>one_mul |u|,fun x=>by
     simpa[wordToFuncOps,funcSTNormAux,funcHorizon,stNorm]using(s2_a5 Nat.one_pos x).2.1 abs⟩
   | @stepT n w Z=>
    let⟨o,hN⟩:=stNorm_isOneSymmetricNorm w;let⟨O,C,H,G⟩:=Z;let t:(0:ℝ)<n:=Nat.cast_pos.mpr o;
     refine⟨s2_bk.mpr ⟨(s2_bp t).mpr (by exact_mod_cast n.lt_succ_self),O⟩,by
     simp[wordToFuncOps,funcHorizon,FuncSTOp.factor,C,t.ne'],
     funext fun u=>by
      simp only[wordToFuncOps,funcGowersOrliczAux,C,H,gowersOrlicz,contGowersStep,gowersStep];
       have:=t.ne';have:=n.cast_add_one_ne_zero (R:=ℝ);push_cast;exact congrArg₂ max (by field_simp)
       (by field_simp;ring),fun x=>?_⟩
    let sp u (p:Equiv.Perm (Fin n)):stNorm w (fun i=>|u (p i)|)=stNorm w u:=(s2_o (stNorm w)
     (funext fun i=>show _=(if 0≤u (p i)then 1 else -1)*_ by
     split_ifs with h<;>[simp[s2_H h];simp[abs_of_neg (s2_am h)]])).trans (hN.2.2.2.2.2 u _ p fun
      _=>by split_ifs<;>norm_num)
    have mk (j:Fin (n+1)) (f:Fin n->Fin (n+1)) (inj:Function.Injective f)(ne:∀i,f i≠j):∃p :
     Equiv.Perm (Fin n),∀i,j.succAbove (p i)=f i:=by
     let v i:=Fin.val_ne_of_ne (ne i);let g(i:Fin n):Fin n:=if h:(f i).1<j.1 then⟨(f i).1,by omega⟩
      else⟨(f i).1-1,by have:=v i;omega⟩;let E i:j.succAbove (g i)=f i:=Fin.ext (by
       have:=v i;dsimp[g,Fin.succAbove];split_ifs with c d d<;>simp only[
        Fin.lt_def,Fin.val_castSucc,Fin.val_succ]at c d ⊢<;>omega)
     exact⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨fun _ _ k=>inj (by
      rw[<-E,k,E]),rfl⟩),E⟩
    let l(u:Fin n->ℝ):s2_b n (s2_a0 u):=let P:=(s2_a5 o u).1;⟨P.a,P.b,n,_,u,P.c,P.d,P.e,P.k⟩
    let⟨F,D,e,A⟩:=s2_cw x;let y(i:Fin n):=s2_aK x (s2_au i);have B:opT (stNorm w) x=stNorm w
     y:=s2_m (csSup_le ⟨_,0,rfl⟩ fun _ ⟨j,r⟩=>r▸by
     let⟨p,b⟩:=mk j (fun i=>e ((e.symm j).succAbove i)) (e.injective.comp
      Fin.succAbove_right_injective) (fun i k=>Fin.succAbove_ne _ i (e.symm_apply_eq.mpr
      k.symm).symm);rw[<-sp _ p,<-G,<-G];refine s2_bZ (C▸(s2_8 s2_an s2_an O).1:s2_E n _) (l _) (l
      _) fun s a _=>?_
     have le i: |x (j.succAbove (p i))| ≤ |y i|:=by
      rw[b,<-A,s2_H (F _)];exact D (by
       dsimp[Fin.succAbove];split_ifs<;>[exact s2_a;exact(s2_7 i).le])
     simp only[funcRearr,s2_t a.not_gt];exact csInf_le_csInf ⟨0,fun _ k=>k.1⟩ ⟨s2_c (s2_a0 y) 0,s2_n
      _ 0,by
      rw[(Set.ext fun z=>by simp[(s2_bB (l y) z).not_gt]:{z | _< |s2_a0 y z|}=∅)];simp[a]⟩
       fun z ⟨q,m⟩=>⟨q,by
       rw[s2_b1 (s2_a5 o _).1 q]at m ⊢;exact(s2_cb fun i _=>by
        split_ifs with c d d;exacts[s2_a,(d ((abs_abs (x _)▸c).trans_le (le i))).elim,(s2_6.mpr
         ((s2_a5 o y).1.e (s2_7 i))).le,s2_a]).trans m⟩) (by
      let⟨p,b⟩:=mk (e (s2_a6 n)) (e∘s2_au) (e.injective.comp (Fin.castSucc_injective n)) fun i
       k=>Fin.castSucc_ne_last i (e.injective k)
      exact(s2_o (stNorm w) (funext fun i=>(A _).trans (s2_o (|x ·|) (b i).symm))).trans_le ((sp _
       p).trans_le (le_csSup ((Set.finite_range fun k:Fin (n+1)=>stNorm w (x∘k.succAbove)).subset
       fun a (h:∃k,a=stNorm w (x∘k.succAbove))=>let⟨k,r⟩:=h;⟨k,r.symm⟩).bddAbove
       ⟨e (s2_a6 n),rfl⟩)))
    simp only[wordToFuncOps,funcSTNormAux,C,stNorm,B,<-G,funcOpT,(s2_a5 n.succ_pos x).2.2];exact
     s2_o _ (funext fun s=>if hs:0≤s∧s<n then(s2_f hs).trans (Y o x s hs.1 hs.2)else(s2_t hs).trans
     ((s2_a5 o y).1.b s (s2_bi hs)).symm)
   | @stepS n w Z=>
    let⟨o,hN⟩:=stNorm_isOneSymmetricNorm w;let⟨O,C,H,G⟩:=Z;let t:(0:ℝ)<n:=Nat.cast_pos.mpr o;
     refine⟨s2_bk.mpr ⟨(s2_bp t).mpr (by exact_mod_cast n.lt_succ_self),O⟩,by
     simp[wordToFuncOps,funcHorizon,FuncSTOp.factor,C,t.ne'],funext fun u=>by
      simpa[wordToFuncOps,funcGowersOrliczAux,gowersOrlicz]using congrFun H u,fun x=>?_⟩
    simp only[wordToFuncOps,funcSTNormAux,C,stNorm,(opS_eq_waterFill o hN x).1,<-G,funcOpS];let⟨P,
     I,_⟩:=s2_a5 o fun i:Fin n=>s2_aK x (s2_au i);let W:=(s2_a5 o (waterFill x)).1;let⟨_,Ix,Rx⟩:=
     s2_a5 n.succ_pos x;simp only[Rx,show s2_ae n (((n+1:ℕ):ℝ)/n) (s2_a0 x)=waterFillLevel x by
     simp only[funcWaterFillLevel,waterFillLevel,s2_aE _ t.ne',Rx,Ix abs];exact s2_o sInf (Set.ext
      fun c=>and_congr_right fun _=>by
      rw[s2_r t.le fun s a b=>s2_o (max · c) (Y o x s a b),I (max · c)])]
    exact s2_o _ (funext fun s=>if hs:0≤s∧s<n then let⟨j,a,b⟩:=s2_as W hs.1 hs.2;by
     rw[s2_f hs,Y o x s hs.1 hs.2,P.k j s a b,W.k j s a b,waterFill]else(s2_t hs).trans (W.b s
      (s2_bi hs)).symm)
section
open Set intervalIntegral
open FuncSTOp (factor)
private def s2_aA : FuncSTOp->ℝ->FuncSTOp | .S _,r=> .S r | .T _,r=> .T r
private theorem s2_de {t N} (b : s2_E t N) {g} (e : s2_b t g) (i : s2_a7 g t):N g=
 s2_c g 0*N (s2_G t):=by
 let c:=s2_aO b.a b.a.le s2_a;let f:=s2_H (s2_n g 0);exact(s2_bh b e (s2_at c _) (funext fun s=>by
  rw[s2_bV c,f,s2_a8 b.a b.a.le s2_a s2_ay];by_cases h:0≤s∧s<t<;>[simp[s2_aQ (s:=Ico 0 t) h,i s h.1
   h.2];simp[s2_bu (s:=Ico 0 t) h,s2_ch e (s2_bi h)]])).trans (f▸b.d _ _ c)
private theorem s2_bQ (u : ℝ):∀a b,s2_d u (a++b)=s2_d (s2_d u b) a
 | [],_=>rfl
 | _::a,b=>s2_o (_* ·) (s2_bQ u a b)
private theorem s2_cl:∀{t a b}(N:s2_U),0<t->1<a->1<b->∀{f:s2_e},s2_b (a*(b*t)) f->s2_I (b*t)
 (s2_I t N) f=s2_I t N f:=fun{t}{_}{b} N c e d {f} g=>s2_o N (funext fun s=>by
 change (if 0≤s∧s<t then s2_c (s2_l (b*t) (s2_c f)) s else 0)=_;rw[s2_bc g (s2_j (s2_p d) c) (s2_x
  (s2_j (s2_p d) c) e)];by_cases h:0≤s∧s<t<;>simp[s2_l,h,fun x:s<t=>x.trans_le (s2_x c d)])
private theorem s2_cm:∀{t a b}(N:s2_U),0<t->1<a->1<b->∀{f:s2_e},s2_b (a*(b*t)) f->s2_Z (b*t) a
 (s2_Z t b N) f=s2_Z t (a*b) N f:=by
 intro t a b N d i g f j;let k:=s2_j (s2_p g) d;let o:=one_lt_mul_of_lt_of_le i g.le;have e:s2_b
  (a*b*t) f:=(s2_A a b t).symm▸j;let⟨A,_,B⟩:=s2_a9 k i j;let p:=s2_bn k i j;set r:=s2_c f;have
  eq:∫ s in 0..t,max (r s) (max (s2_ae (b*t) a f) (s2_ae t b (s2_K (b*t) a f)))=∫ s in 0..t,max (r
  s) (s2_ae t (a*b) f):=(s2_r d.le fun s x y=>by
  rw[<-max_assoc,p];dsimp[s2_K,s2_l];rw[s2_f ⟨x,y.trans_le (s2_x d g)⟩]).trans
  ((s2_a9 d g (s2_ao k i j)).2.2.trans ((s2_r k.le fun _ x y=>by
   dsimp[s2_K,s2_l];rw[s2_f ⟨x,y⟩,s2_H (A.trans s2_aM)]).trans (B.trans (s2_A a b t▸(s2_a9 d o
    e).2.2.symm))))
 have q u v (uv:u≤v) (he:∫ s in 0..t,max (r s) u=∫ s in 0..t,max (r s) v) s (s0:0≤s)(st:s<t):max (r
  s) u=max (r s) v:=s2_m (max_le_max_left _ uv) (s2_h fun lt=>by
  let m c:=s2_J (s2_q (s2_k e) (max · c)) s2_a d.le (s2_x d o);let n:=(m v).sub (m u);have C:max
   (r s) v=v:=max_eq_right (s2_h fun l=>lt.not_ge (by simp[s2_bf l.le,uv.trans l.le]));nlinarith[
   s2_aT (m v) (m u),s2_C n s0 st.le,s2_aq s0 (s2_J n s2_a s0 st.le) fun _ _ _=>s2_aa.mpr
    (max_le_max_left _ uv),
   (s2_P (v-max (r s) u) st.le (s2_J n s0 st.le s2_a)).1 fun z w _=>by
    have:=s2_v e s0 (s0.trans w.le) w.le;exact sub_le_sub s2_aM (max_le_max_right u this)])
 exact s2_o N (funext fun s=>if h:0≤s∧s<t then by
  change (if _ then _ else _)=(if _ then _ else _);rw[s2_f h,s2_f h];simp only[s2_c,s2_K,s2_ae]at p;
   rw[p];dsimp[s2_K,s2_l];rw[s2_f ⟨h.1,
   h.2.trans_le (s2_x d g)⟩,max_assoc];exact(le_total _ _).elim (q _ _ · eq s h.1 h.2) fun l=>(q _ _
   l eq.symm s h.1 h.2).symm
 else by simp[h])
private theorem s2_br:∀{t a}{N M:s2_U},0<t->1<a->(∀g,s2_b t g->N g≤M g)->∀{f},s2_b (a*t) f->
 s2_I t N f≤s2_I t M f∧s2_Z t a N f≤s2_Z t a M f:=fun{_}{_}{_}{_} b c h {_} d=>⟨h _ (s2_ar (s2_k
  d) b (s2_x b c)),h _ (s2_ao b c d)⟩
private theorem s2_cr:∀{t a b N},s2_E t N->1<a->1<b->∀{f:s2_e},s2_b (a*(b*t)) f->s2_Z (b*t)
 a (s2_I t N) f≤s2_I (a*t) (s2_Z t a N) f:=by
 intro t a b _ v g w f i;let d:=v.a;let m:=s2_j (s2_p w) d;let c:=s2_j (s2_p g) d;let q:=s2_k i;
  let j:=s2_x d g;let l:=s2_x d w;let e:=s2_i l (s2_p g).le;let o:=s2_ar q c e;set k:=s2_ae t a
  (s2_l (a*t) (s2_c f));let p:=s2_bc i c e;let⟨r,C,D⟩:=s2_a9 d g o;let H:s2_c f (a*t)≤k:=(s2_v i
  d.le c.le j).trans (by simpa[p,s2_l,d.le,s2_bS d g]using C);let n:=s2_s q;let u:=s2_q q (max ·
  k);let z:∫ s in 0..t,max (s2_c f s) k=∫ s in 0..(a*t),s2_c f s:=(s2_r d.le fun _ x y=>by
  rw[p];exact s2_o (max · k) (s2_f ⟨x,y.trans_le j⟩)).symm.trans
  (D.trans ((s2_aL o).symm.trans (s2_r c.le fun _ x y=>by rw[p];exact s2_f ⟨x,y⟩)))
 let A:=s2_J u s2_a d.le (j.trans e);let B:=s2_J n s2_a d.le (j.trans e);let E:=(s2_P (k-s2_c f
  (a*t)) d.le (A.sub B)).2 fun s x y=>by
  rw[<-max_sub_sub_right,sub_self];exact max_le (by linarith[s2_v i x.le c.le (y.le.trans j)])
   (sub_le_sub_left (s2_v i x.le c.le (y.le.trans j)) k)
 rw[s2_aT A B,z,s2_C (s2_J n s2_a c.le e) d.le j,add_sub_cancel_left]at E;let F:a*s2_c f (a*t)≤k:=
  s2_b9 (by
  nlinarith[(s2_P (s2_c f (a*t)) j (s2_J n d.le j e)).1 fun s x y=>s2_v i (d.le.trans x.le) c.le
   y.le]) d;let G:s2_ae (b*t) a f≤k:=s2_aY (fun _ h=>h.1) ⟨r,by
  rw[<-s2_aL i,s2_C n c.le e,s2_C (s2_J u s2_a m.le (s2_x m g)) d.le l,z];nlinarith[(s2_P (s2_c f
   (a*t)) e (s2_J n c.le e s2_a)).2 fun s x _=>s2_v i c.le (c.le.trans x.le) x.le,(s2_P k l (s2_J u
   d.le l (s2_x m g))).1 fun _ _ _=>s2_aM,s2_i F (s2_aa.mpr l)]⟩
 exact s2_bZ v (s2_ar (s2_k (s2_ao m g i)) d l) (s2_ao d g o) fun _ x y=>by
  rw[s2_bc (s2_ao m g i) d l,s2_bn d g o,s2_bn m g i];dsimp[s2_K,s2_l];rw[s2_f ⟨x,y⟩,s2_f ⟨x,
   y.trans_le l⟩,s2_f ⟨x,y⟩];rw[congrFun p _,s2_l,s2_f ⟨x,y.trans_le j⟩];exact max_le_max_left _ G
private theorem s2_by {u c} (b : 0 < u) (e : 0 < c):∀{l},s2_u l->∀{s},0<s->0<s2_g u c l s
 | [],_,_,d=>s2_j e (lt_min d b)
 | .T _::_,f,_,d=>s2_by b e (s2_F f).2 (lt_min d (s2_w b (s2_F f).2).2)
 | .S a::_,f,s,d=>by
  let⟨h,w⟩:=s2_F f;let g:=(s2_w b w).2;unfold s2_g funcSTGrowthAux;split_ifs;exacts[s2_by b e w d,
   s2_j (s2_O (lt_min d (s2_j (s2_p h) g)) g) (s2_by b e w g)]
private theorem s2_cu:∀{u c a},0<u->∀(o:FuncSTOp)(l:List FuncSTOp),s2_u l->1<a->a≤o.factor->∃m,
 s2_u m∧s2_d u m=s2_d u (o::l)/a∧ s2_d u (s2_aA o a::m)=s2_d u (o::l)∧(∀s,s2_g u c (s2_aA o a::m)
  s=s2_g u c (o::l) s)∧∀ f,s2_b (s2_d u (o::l)) f->s2_B u c (s2_aA o a::m) f=s2_B u c (o::l) f:=by
 intro u _ a t o l k j v;let n:=s2_p j;rcases s2_W v with rfl|lt
 · let p:s2_aA o o.factor=o:=by cases o<;>rfl
   exact⟨l,k,(s2_c1 _ n.ne').symm,by rw[p],fun _=>by rw[p],fun _ _=>by rw[p]⟩
 · let d:=(s2_bp n).mpr lt;let e:=s2_aD o.factor n.ne';let g:=(s2_w t k).2;refine⟨s2_aA o
    (o.factor/a)::l,s2_bk.mpr ⟨by cases o<;>exact d,k⟩,by
    cases o<;>exact(mul_div_right_comm _ _ _).symm,by
     cases o<;>(dsimp[s2_aA,s2_d,funcHorizon,factor]at e ⊢;rw[<-s2_A,e]),fun s=>?_,fun f w=>?_⟩
   · cases o with
     | T b=>dsimp[s2_aA,s2_g,funcSTGrowthAux,s2_d,funcHorizon,factor]at d ⊢;rw[min_assoc,s2_ag (s2_x
       g d)]
     | S b=>
      dsimp[s2_aA,s2_g,funcSTGrowthAux,s2_d,funcHorizon,factor]at lt d e ⊢;let q:=s2_bS g d;
       rw[<-s2_A,e];by_cases i:s≤b/a*s2_d u l
      · by_cases r:s≤s2_d u l<;>[simp only[s2_f i,s2_f r];simp only[s2_f i,s2_t r,s2_Y i,s2_Y
         (i.trans (e▸s2_A a (b/a) _▸s2_x (g.trans q) j))]]
      · simp only[s2_t i,s2_t q.not_ge,s2_t fun h:s≤_=>i (h.trans q.le),min_self];rw[<-s2_A,s2_cv
         (s2_j (s2_p d) g).ne']
   · cases o<;>dsimp[s2_aA,s2_B,funcSTNormAux,s2_d,funcHorizon]at d e w ⊢
     exacts[(s2_cm _ g j d (by rwa[<-s2_A,e])).trans (s2_o (s2_Z _ · _ f) e),s2_cl _ g j d (by
      rwa[<-s2_A,e])]
private theorem s2_cq {u c : ℝ} (e : 0 < u) (p : 0 < c):∀l {a},s2_u l->1<a->∃d,0<d∧∃m,s2_u m∧
 s2_d u m=s2_d u l∧(∀s,u≤s->s≤s2_d u l->min (s2_g u c l s) (s2_g u c l (s2_d u l)/a)≤s2_g u d m
  s)∧∀ f,s2_b (a*s2_d u l) f->s2_Z (s2_d u l) a (s2_B u d m) f≤s2_I (s2_d u l) (s2_B u c l) f
 | [],a,_,h=>by
  let A:=s2_p h;let G:=s2_x e h;refine⟨c/a,s2_O p A,[],List.forall_mem_nil _,rfl,fun s x y=>?_,
   fun f i=>?_⟩
  · rw[s2_m y x];exact s2_M.trans_eq (by simp[funcSTGrowthAux,funcHorizon,s2_4])
  · dsimp[s2_Z,funcOpS,s2_I,funcOpT,s2_B,funcSTNormAux,s2_d,funcHorizon]at i ⊢;let I:=s2_k i;rw[
     s2_r e.le fun s x y=>show |_| =max (s2_c f s) _ by rw[s2_f ⟨x,y⟩,s2_H ((s2_n f s).trans
     s2_aN)],
    (s2_a9 e h i).2.2,<-s2_aL (i:s2_b (a*u) f),s2_C (s2_s I) e.le G,
    s2_r e.le fun s x y=>show |_| =s2_c f s by rw[s2_f ⟨x,y⟩,s2_H (s2_n f s)],s2_4,s2_af A,
     mul_right_comm,s2_A]
    exact s2_i (by
     nlinarith[(s2_P (s2_c f u) e.le (s2_y I s2_a e.le G)).1 fun s x y=>s2_v i x.le e.le y.le,
    (s2_P (s2_c f u) G (s2_y I e.le G s2_a)).2 fun s x _=>s2_v i e.le (e.le.trans x.le) x.le]) p.le
 | o::l,a,U,h=>by
  let⟨k,w⟩:=s2_F U;let⟨L,v⟩:=s2_w e w;set t:=s2_d u l;let A:=s2_p h;have M {q b d}{m}(r:1<q)
   (hb:1<b)(z:0<d)(j:s2_u m) (n:s2_d u m=t) (C:∀g,s2_b (q*t) g->s2_Z t q (s2_B u d m) g≤s2_I t
   (s2_B u c l) g){g}(D:s2_b (q*(b*t)) g):s2_Z (b*t) q (s2_I (s2_d u m) (s2_B u d m)) g≤s2_I t
   (s2_B u c l) g:=by
   let N:s2_b (b*(q*t)) g:=s2_bA q b t▸D;rw[n];exact(s2_cr (n▸(s2_8 e z j).1) r hb D).trans
    (((s2_br (s2_j (s2_p r) v) hb C N).1).trans_eq (s2_cl _ v hb r N))
  cases o with
  | T b=>
   let⟨d,z,m,j,n,J,C⟩:=s2_cq e p l w h;exact⟨d,z,.T b::m,s2_bk.mpr ⟨k,j⟩,s2_o (b* ·) n,
    fun s x _=>by
     change min _ (s2_g u c l (min (b*t) t)/a)≤s2_g u d m (min s (s2_d u m));rw[n,s2_ag (s2_x v k)];
      exact J _
      (le_min x L) s2_M,fun f i=>(M h k z j n C i).trans_eq (s2_cl _ v h k i).symm⟩
  | S b=>
   let H:=s2_p k;by_cases O:a≤b
   · let⟨m,j,_,V,P,W⟩:=s2_cu (c:=c) e (.S b) l w h O;let B:a*s2_d u m=b*t:=V;refine⟨c,p,.T a::m,
      s2_bk.mpr ⟨h,j⟩,B,fun s _ _=>?_,fun f i=>by
      change s2_Z (b*t) a (s2_I _ _) f≤s2_I (b*t) _ f;rw[<-B];exact(s2_cr (s2_8 e p j).1 h h
       (B.symm▸i)).trans ((s2_br (s2_j A (s2_w e j).2) h (fun g D=>(W g (B▸D:s2_b (b*t) g)).le)
       (B.symm▸i)).1)⟩
     rw[<-P s,show s2_d u (.S b::l)=_ from B.symm,<-P];dsimp[s2_aA];rw[s2_b2 m e j h,s2_c1 _ A.ne']
     change min (if s≤s2_d u m then _ else _) _≤_;split_ifs with E<;>dsimp[s2_g,funcSTGrowthAux]
     exacts[(s2_Y E).symm▸s2_ac,(s2_ag (s2_Q E)).symm▸s2_M]
   · let r:=(s2_bp H).mpr (s2_am O);let F:=s2_aE a H.ne';let⟨d,z,m,j,n,J,C⟩:=s2_cq e p l w r;
      refine⟨d,z,.T b::m,s2_bk.mpr ⟨k,j⟩,s2_o (b* ·) n,fun s x _=>?_,fun f i=>?_⟩
     · change min _ (s2_g u c (.S b::l) (b*t)/a)≤s2_g u d m (min s (s2_d u m));rw[n,s2_b2 l e w k,
       show b*s2_g
        u c l t/a=s2_g u c l t/(a/b)by rw[s2_cz,s2_D]];refine le_trans ?_ (J (min s t)
        (le_min x L) s2_M);by_cases E:s≤t; · rw[s2_Y E,s2_az (.S b) l E]
       rw[s2_ag (s2_Q E)];exact le_min (s2_M.trans (div_le_self (s2_by e p w v).le r.le)) s2_M
     · dsimp[s2_B,funcSTNormAux,s2_d,funcHorizon,factor]at i ⊢;let K:s2_b (b*(a*t)) f:=s2_bA a b
        t▸i
       (have Q:a/b*(b*t)=a*t:=by rw[<-s2_A,F]);let R:=s2_cm (s2_I (s2_d u m) (s2_B u d m)) (s2_j H
        v) k r (Q.symm▸K);rw[Q,s2_aD _ H.ne']at R;rw[<-R];exact((s2_br (s2_j A v) k (fun g D=>M r k
         z j n C (by rwa[<-s2_A,F])) K).2).trans (s2_cr (s2_8 e p w).1 k h K)
end

/-- Gowers's pointwise comparison theorem (Corollary 11, Section 4, p. 99): pointwise dominance
`λ_1(s) ≤ a λ_2(s)` between continuous ST-growth functions implies norm dominance `‖f‖_1 ≤ a ‖f‖_2`
on step functions whose decreasing rearrangement is constant below `max(u_1, u_2)`. -/
theorem funcSTNorm_growth_comparison (sp₁ sp₂ : FuncSTSpec) (a : ℝ) (f : ℝ → ℝ)
    (h₁ : sp₁.Valid) (h₂ : sp₂.Valid)
    (ht : funcHorizon sp₁.u sp₁.ops = funcHorizon sp₂.u sp₂.ops) (ha : 0 < a)
    (hf : IsStepFuncOn (funcHorizon sp₁.u sp₁.ops) f)
    (hconst : ∀ s : ℝ, 0 ≤ s → s < max sp₁.u sp₂.u → funcRearr f s = funcRearr f 0)
    (hdom : ∀ s : ℝ, max sp₁.u sp₂.u ≤ s → s ≤ funcHorizon sp₁.u sp₁.ops →
      funcSTGrowth sp₁ s ≤ a * funcSTGrowth sp₂ s) :
    funcSTNorm sp₁ f ≤ a * funcSTNorm sp₂ f := by
 set I:=sp₁.u;set e:=sp₂.u;set k1:=sp₁.c;let⟨V,aa,v1⟩:=h₁;let⟨B,ae,v2⟩:=h₂;set v:=max I e;have
  vp:0<v:=V.trans_le s2_aN;have ts {t r}{N:s2_U}(hN:s2_E t N)(C:1<r) (o:FuncSTOp){g}(i:s2_b
  (r*t) g):s2_I t N g≤(match o with | .S _=>s2_Z t r N g | .T _=>s2_I t N g):=by
  cases o;exacts[s2_bZ hN (s2_ar (s2_k i) hN.a (s2_x hN.a C)) (s2_ao hN.a C i) fun _ x y=>by
   rw[s2_bc i hN.a (s2_x hN.a C),s2_bn hN.a C i];dsimp[s2_K,s2_l];rw[s2_f ⟨x,y⟩,s2_f ⟨x,y⟩];exact
    s2_aN,s2_a]
 (have dv(b r t:ℝ):t/(r/b)=b*t/r:=by rw[s2_cz,s2_D]);have fh(o:FuncSTOp) r l:s2_d e
  l/(r/o.factor)=s2_d e (o::l)/r:=dv o.factor r _;have cT {c}(W:0<c)(l:List FuncSTOp):∀{r},s2_u
  l->1<r->e≤s2_d e l/r->∃m,s2_u m∧s2_d e m=s2_d e l/r∧(∀s≤s2_d e l/r,s2_g e c m s=s2_g e c l s)∧∀
  g,s2_b (s2_d e l) g->s2_I (s2_d e l/r) (s2_B e c m) g≤s2_B e c l g:=by
  induction l with
  | nil=>exact fun _ C h=>absurd h (div_lt_self B C).not_ge
  | cons o l iT=>
   intro r hv C h;let⟨ho,w⟩:=s2_F hv;let j:=s2_bs ho;let X:=s2_p j;by_cases rl:r≤o.factor
   · let⟨m,F,K,L,Y,nk⟩:=s2_cu (c:=c) B o l w C rl;exact⟨m,F,K,fun s a=>(s2_az (s2_aA o r) m
      (K.symm▸a)).symm.trans (Y s),fun g i=>by
      let g0:s2_b (r*s2_d e m) g:=by
       cases o<;>(dsimp[s2_aA,s2_d,funcHorizon,FuncSTOp.factor]at L;rwa[L])
      rw[<-K,<-nk g i];cases o;exacts[ts (s2_8 B W F).1 C (.S 0) g0,s2_a]⟩
   · let G:=(s2_bp X).mpr (s2_am rl);let Q:=s2_p G;let A:=(s2_w B w).2;let n:=fh o r l;let⟨m,F,
      K,gm,nm⟩:=iT w G (n.symm▸h);refine⟨m,F,K.trans n,fun s a=>(gm s (n.symm▸a)).trans (s2_az o l
      (a.trans (n▸div_le_self A.le G.le))).symm,fun g i=>?_⟩
     rw[<-n,<-s2_cl _ (s2_O A Q) j G (by rwa[s2_aD _ Q.ne']),s2_aD _ Q.ne'];cases o;exacts[((s2_br A
      j nm i).1).trans (ts (s2_8 B W w).1 j (.S 0) i),((s2_br A j nm i).1)]
 have cS(l:List FuncSTOp):∀{c r},0<c->s2_u l->1<r->e≤s2_d e l/r->∃d,0<d∧∃m,s2_u m∧s2_d e m=s2_d e
  l/r∧(∀s,e≤s->s≤s2_d e l/r->min (s2_g e c l s) (s2_g e c l (s2_d e l)/r)≤s2_g e d m s)∧∀g,s2_b
  (s2_d e l) g->s2_Z (s2_d e l/r) r (s2_B e d m) g≤s2_B e c l g:=by
  induction l with
  | nil=>exact fun _ _ C h=>absurd h (div_lt_self B C).not_ge
  | cons o l iS=>
   intro c r W hv C h;let⟨ho,w⟩:=s2_F hv;set t:=s2_d e l;let A:=(s2_w B w).2;have j:=s2_bs ho;have
    I:=s2_p C;have X:=s2_p j;by_cases rl:r≤o.factor
   · let⟨k,E,H,L,Y,nk⟩:=s2_cu (c:=c) B o l w C rl;cases o with
     | S _=>exact⟨c,W,k,E,H,fun s _ y=>by
       rw[<-Y s,<-Y,<-L];exact s2_ac.trans_eq (s2_az (.S r) k (H.symm▸y)),fun g i=>H▸(nk g i).le⟩
     | T _=>
      let⟨d,dp,m,F,D,b,en⟩:=s2_cq B W k E C;exact⟨d,dp,m,F,D.trans H,fun s x y=>by
       let u:s≤s2_d e k:=H.symm▸y;rw[<-Y s,<-Y,<-L];dsimp[s2_aA,s2_g,funcSTGrowthAux,s2_d,
        funcHorizon,FuncSTOp.factor];rw[s2_Y u,s2_ag (s2_x (s2_w B E).2 C)];exact b s x u,
       fun g i=>H▸(en g (by dsimp[s2_aA,s2_d,funcHorizon,FuncSTOp.factor]at L;rwa[L])).trans_eq (nk
        g i)⟩
   · have G:=(s2_bp X).mpr (s2_am rl);have Q:=s2_p G;have n:=fh o r l;have N:s2_d e (o::l)/r≤t:=
      n▸div_le_self A.le G.le;let⟨M,q,k,E,R,p,J⟩:=iS W w G (n.symm▸h);cases o with
     | S b=>
      dsimp[FuncSTOp.factor]at*;refine⟨M,q,k,E,R.trans n,fun s x y=>?_,fun g i=>?_⟩
      · change min _ (s2_g e c (.S b::l) (b*t)/r)≤_;rw[s2_az _ l (y.trans N),s2_b2 l B w j,(dv b r
         _).symm];exact p s x (n.symm▸y)
      · have a:=s2_cm (s2_B e M k) (s2_O A Q) j G (by
         dsimp[s2_d,funcHorizon,FuncSTOp.factor]at i ⊢;rwa[s2_aD _ Q.ne'])
        rw[s2_aD r X.ne',s2_aD _ Q.ne']at a;rw[<-n,<-a];exact(s2_br A j J i).2
     | T b=>
      dsimp[FuncSTOp.factor]at*;let⟨d,dp,m,F,V,Z,P⟩:=s2_cq B q k E j;
       let v:=n.symm▸h;have
       f:=B.trans_le v;let h:s2_g e c (.T b::l) (s2_d e (.T b::l))=s2_g e c l t:=by
       dsimp[s2_g,funcSTGrowthAux,s2_d,funcHorizon,FuncSTOp.factor];exact s2_o _ (s2_ag (s2_x A j))
      refine⟨d,dp,m,F,V.trans (R.trans n),fun s x y=>h▸(le_min ?_ ?_).trans (Z s x (R▸n.symm▸y)),
       fun g i=>?_⟩
      · refine(le_min (s2_az (.T b) l (y.trans N)▸s2_ac) (s2_M.trans ?_)).trans (p s x
         (n.symm▸y))
        exact s2_cX (s2_by B W w A).le Q (div_le_self I.le j.le)
      · rw[R];refine s2_M.trans ((s2_bz X).mpr ((le_min ?_ (by rw[s2_cz,s2_4])).trans (p _ v
         s2_a)))
        let O:=((s2_aV B W w).1.2 _ t f (div_le_self A.le G.le) s2_a).2.2;rw[div_div_cancel₀
         A.ne',s2_4,s2_bz X]at O;rwa[s2_4,s2_af I,s2_D _ r]
      · let K:r/b*s2_d e k=t:=by rw[R,s2_aD _ Q.ne']
        (have g0:s2_b (r/b*(b*s2_d e k)) g:=by rwa[s2_bA,K]);let a:=s2_cm (s2_B e d m) f G j
         (R▸g0);rw[s2_aE r X.ne']at a;rw[<-n,<-a,<-R];exact((s2_br (s2_j X (R▸f)) G P
         g0).2).trans ((s2_cr (s2_8 B q E).1 G j g0).trans (by
         dsimp[s2_d,funcHorizon]at i;exact K.symm▸(s2_br A j (fun z U=>R▸J z U) i).1))
 let P l1:=∀{c2 M}{g:s2_e},0<c2->s2_u l1->s2_u M->s2_d I l1=s2_d e M->
  (∀s,v≤s->s≤s2_d I l1->s2_g I k1 l1 s≤a*s2_g e c2 M s)->s2_b (s2_d I l1) g->s2_a7 g v->s2_B I k1
   l1 g≤a*s2_B e c2 M g
 let bs {l1}(U:s2_d I l1=v):P l1:=fun{c2 M g} q O J D Z i gc=>by
  rw[s2_de (s2_8 V aa O).1 i (U.symm▸gc),s2_de (s2_8 B q J).1 (D▸i) (D▸U.symm▸gc),U,D.symm.trans U,
   s2_be V aa O v vp U.ge,s2_be B q J v vp (D.symm.trans U).ge,s2_bA];exact s2_i (Z v s2_a U.ge)
   (s2_n g 0)
 let st(o:FuncSTOp){k}(E:v≤s2_d I k)(ih:P k):P (o::k):=by
  intro c2 M g q O J D Z i gc
  let⟨ho,wk⟩:=s2_F O;let j:=s2_bs ho;set t:=s2_d I k;let A:=(s2_w V wk).2;let f:=s2_x A j;have
   n:s2_d e M/o.factor=t:=D▸s2_c1 _ (s2_p j).ne';let h:=n.symm▸s2_aM.trans E;cases o with
  | T b=>
   let⟨m,F,K,gm,nm⟩:=cT q M J j h;exact(ih q wk F (n.symm.trans K.symm) (fun s x y=>(s2_az
    (.T b) k y).symm.trans_le ((Z s x (y.trans f)).trans_eq (by rw[gm s (n.symm▸y)]))) (s2_ar (s2_k
    i) A f) fun s x y=>by
    rw[s2_bc i A f];dsimp[s2_l];rw[s2_f ⟨x,(y.trans_le E)⟩,s2_f ⟨s2_a,A⟩];exact gc s x y).trans
     (s2_i (by have:=nm g (D▸i);rwa[n]at this) ha.le)
  | S b=>
   let⟨d,dp,m,F,K,gm,nm⟩:=cS M q J j h;exact(ih dp wk F (n.symm.trans K.symm) (fun s x y=>
    (le_min ((s2_az (.S b) k y).symm.trans_le (Z s x (y.trans f))) (((s2_aV V aa wk).1.2 s t
    (vp.trans_le x) y s2_a).2.1.trans ((mul_div_assoc a _ b).symm▸(s2_bM (s2_p j)).mpr (D▸(s2_b2
    (c:=k1) k V wk j).symm.trans_le (Z (b*t) (E.trans f) s2_a))))).trans ((mul_min_of_nonneg _ _
    ha.le).symm.trans_le (s2_i (gm s (s2_aM.trans x) (n.symm▸y)) ha.le))) (s2_ao A j i) fun s x
    y=>by rw[s2_bn A j i];dsimp[s2_K,s2_l];rw[s2_f ⟨x,(y.trans_le E)⟩,s2_f ⟨s2_a,A⟩,gc s x y]).trans
    (s2_i (by have:=nm g (D▸i);rwa[n]at this) ha.le)
 have go(l1:List FuncSTOp):P l1:=by
  induction l1 with
  | nil=>exact fun q O J D=>bs (s2_m s2_aN (max_le s2_a ((s2_w B J).1.trans_eq D.symm))) q O J D
  | cons o k ih=>
   refine if E:v≤s2_d I k then st o E ih else show P (o::k)from fun{c2 M g} q O J D Z i gc=>?_
   rcases s2_W (max_le (s2_w V O).1 (D.symm▸(s2_w B J).1):v≤s2_d I (o::k))with U|lt
   · exact bs U.symm q O J D Z i gc
   let⟨ho,wk⟩:=s2_F O;set r:=s2_d I (o::k)/v;let C:=(s2_bp vp).mpr lt;let⟨m,F,K,L,Y,nk⟩:=s2_cu
    (c:=k1) V o k wk C ((s2_af vp).mpr (s2_i (s2_Q E) (s2_p (s2_bs ho)).le));let hv:=K.trans
    (div_div_cancel₀ (vp.trans lt).ne');exact(nk g i).symm.trans_le (st (s2_aA o r) hv.ge (bs hv) q
    (s2_bk.mpr ⟨by cases o<;>exact C,F⟩) J (L.trans D) (fun s x y=>(Y s).trans_le (Z s x (L▸y)))
    (L.symm▸i) gc)
 exact go sp₁.ops ae v1 v2 ht hdom hf hconst
section
open intervalIntegral
private theorem s2_bD:∀{a b:ℝ},0≤b->(∀r,1<r->a≤r*b)->a≤b:=fun{a}{b} d h=>s2_b7 fun e f=>
 (s2_W d).elim (fun z=>by linarith[show a≤0 by simpa[<-z]using h 2 one_lt_two]) fun c=>by
  simpa[add_mul,s2_aE _ c.ne']using h (1+e/b) (by linarith[s2_O f c])
private theorem s2_cH {u c : ℝ} {a} (f : 0 < u) (n : 0 < c) (g : s2_u a):∀b,s2_u
 b->(∀s,s2_d u a≤s->s2_g u c (b++a) s=s2_g (s2_d u a) (s2_g u c a (s2_d u a)/s2_d u a) b s)∧∀s≤
  s2_d u a,s2_g u c (b++a) s=s2_g u c a s
 | [],_=>⟨fun s l=>by
  have p {k}(w:s2_u k)(h:s2_d u k≤s):s2_g u c k s=s2_g u c k (s2_d u k):=by
   induction k with
   | nil=>simp[funcSTGrowthAux,funcHorizon,show u≤s from h]
   | cons o k t=>
    let⟨q,v⟩:=s2_F w;let d:=s2_bS (s2_w f v).2 (s2_bs q)
    cases o<;>dsimp[s2_g,funcSTGrowthAux,s2_d,funcHorizon,FuncSTOp.factor]at d h ⊢
    · simp[s2_ag h,d.not_ge,(d.trans_le h).not_ge]
    simp[s2_ag d.le,s2_ag (d.le.trans h)]
  simp[funcSTGrowthAux,s2_ag l,s2_aE _ (s2_w f g).2.ne',p g l],fun _ _=>rfl⟩
 | o::b,m=>by
  let⟨i,r⟩:=s2_cH f n g b (s2_F m).2;let j:=(s2_w (s2_w f g).2 (s2_F m).2).1;exact⟨fun s e=>by
   cases o<;>simp only[List.cons_append,funcSTGrowthAux,s2_bQ];exacts[by
    split_ifs<;>[exact i s e;exact s2_o _ (i _ j)],i _ (le_min e j)],
   fun s e=>(s2_az o _ ((s2_bQ u b a).symm▸e.trans j)).trans (r s e)⟩
private theorem s2_bJ:∀{t u r g},s2_aF t g->0<u->u<t->1<r->∃l,s2_u l∧s2_d u l=t∧s2_g u (g
 u/u) l t=g t∧∀s,u≤s->s≤t->g s≤s2_g u (g u/u) l s∧s2_g u (g u/u) l s≤r*g s:=by
 intro t u r g f c D i;have E {a b}(ha:0<a)(ab:a<b)(bt:b≤t)(hb:b/a≤r):∃l,s2_u l∧s2_d a l=b∧s2_g
  a (g a/a) l b=g b∧∀s,a≤s->s≤b->g s≤s2_g a (g a/a) l s∧s2_g a (g a/a) l s≤r*g s:=by
  let⟨d,m,F⟩:=f.2 a b ha ab.le bt;set q:=b/a;set k:=g b/g a;let w:=(s2_bp ha).mpr ab;let o:=s2_aE
   b ha.ne';let z:=s2_aE (g b) d.ne';suffices ∃l,s2_u l∧s2_d a l=b∧∀s,a≤s->s≤b->s2_g a (g a/a) l
   s=min (s/a*g a) (g b)from
   let⟨l,v,h,e⟩:=this;⟨l,v,h,(e b ab.le s2_a).trans (s2_ag F),fun s x y=>e s x y▸
    ⟨le_min (f.2 a s ha x (y.trans bt)).2.2 (f.2 s b (ha.trans_le x) y bt).2.1,s2_ac.trans
     (mul_le_mul ((s2_bb y ha.le).trans hb) (f.2 a s ha x (y.trans bt)).2.1 d.le (s2_p i).le)⟩⟩
  rcases s2_W ((one_le_div d).mpr m)with M|j
  · exact⟨[.T q],List.forall_mem_singleton.mpr w,o,fun s x _=>by
     simp[funcSTGrowthAux,funcHorizon,s2_ag x,s2_aE _ ha.ne',show g b=g a by rw[<-z,<-M,one_mul],
      s2_b8 d.le ((one_le_div ha).mpr x)]⟩
  have G s (x:a≤s)(r:ℝ)(i:1<r)(sy:s≤r*a):s2_g a (g a/a) [.S r] s=s/a*g a:=by
   dsimp[s2_g,funcSTGrowthAux,s2_d,funcHorizon];rw[s2_Y sy,min_self,s2_aE _ ha.ne'];by_cases l:s≤
    a<;>[simp[s2_m l x,ha.ne'];simp[l]]
  exact(s2_W ((s2_af d).mpr F)).elim (fun e=>⟨[.S q],List.forall_mem_singleton.mpr w,o,fun s x y=>(G
   s x q w (o.symm▸y)).trans (s2_Y ((z▸e▸s2_aP (s2_bb y ha.le) d.le:_≤g b))).symm⟩) fun N=>⟨[.T
   (q/k),.S k],s2_bk.mpr ⟨(s2_bp (s2_p j)).mpr N,List.forall_mem_singleton.mpr j⟩,by
   dsimp[s2_d,funcHorizon,FuncSTOp.factor];rw[<-s2_A,s2_aE _ (s2_p j).ne',o],fun s x _=>(G _ (le_min
    x (s2_x ha j)) k j s2_M).trans (by
    rw[<-min_div_div_right ha.le,min_mul_of_nonneg _ _ d.le,mul_div_cancel_right₀ _ ha.ne',z])⟩
 have O(k:ℕ):∀T,u<T->T≤t->T≤u*r^(k+1)->∃l,s2_u l∧s2_d u l=T∧s2_g u (g u/u) l T=g T∧∀s,u≤s->s≤T->
  g s≤s2_g u (g u/u) l s∧s2_g u (g u/u) l s≤r*g s:=by
  induction k with
  | zero=>exact fun T A n B=>E c A n ((s2_bd c).mpr (by simpa using B))
  | succ k H=>
   refine fun T A n B=>(le_or_gt T (u*r^(k+1))).elim (H T A n) fun gt=>?_
   set v:=u*r^(k+1);let C:=lt_mul_of_one_lt_right c (one_lt_pow₀ i k.succ_ne_zero);let⟨l,I,J,P,
    Q⟩:=H v C (gt.le.trans n) s2_a;let⟨m,K,R,U,V⟩:=E (c.trans C) gt n ((s2_bd (c.trans C)).mpr (by
    simpa[v,pow_succ,<-s2_A]using B));let⟨p,L⟩:=s2_cH c (s2_O (s2_aC f c D.le) c) I m K
   rw[J]at p L;rw[P]at p;exact⟨m++l,s2_c2.mpr ⟨K,I⟩,by rw[s2_bQ,J,R],(p T gt.le).trans U,
    fun s x y=>if sv:s≤v then L s sv▸Q s x sv else p s (s2_Q sv)▸V s (s2_Q sv) y⟩
 let⟨k,W⟩:=pow_unbounded_of_one_lt (t/u) i;exact O k t D s2_a (((div_lt_iff₀' c).mp W).le.trans
  (s2_i (pow_le_pow_right₀ i.le k.le_succ) c.le))
private abbrev s2_cV (t : ℝ) (g f : s2_e):={r | ∃ p : s2_bq,p.Valid∧s2_d p.u p.ops=t∧(∀ s,p.u≤s->s≤
  t->g s≤s2_aw p s)∧s2_a7 f p.u∧r=s2_ap p f}
private theorem s2_cT {t g f} (a : s2_b t f):∀r∈s2_cV t g f,0≤r:=fun _ ⟨_,h,e,_,_,k⟩=>
 k▸(s2_8 h.1 h.2.1 h.2.2).1.b f (e.symm▸a)
private theorem s2_b4:∀{t u g l},s2_aF t g->0<u->u<t->s2_u l->FuncSTSpec.Valid ⟨u,g u/u,
 l⟩:=fun b a c d=>⟨a,s2_O (s2_aC b a c.le) a,d⟩
private theorem s2_bo:∀{t r}{g f:s2_e}{p:s2_bq},s2_b t f->p.Valid->s2_d p.u p.ops=t->1≤r->s2_a7 f
 p.u->(∀s,p.u≤s->s≤t->g s≤s2_aw p s∧s2_aw p s≤r*g s)->s2_aj t g f≤s2_ap p f∧s2_ap p f≤r*s2_aj t g
  f:=by
 intro t r g f p h i c n j l;let d:=s2_an.trans_le n;let m:s2_ap p f∈s2_cV t g f:=⟨p,i,c,fun s a
  b=>(l s a b).1,j,rfl⟩;exact⟨s2_aY (s2_cT h) m,
  (s2_bd d).mp (s2_N ⟨_,m⟩ fun _ ⟨q,o,e,v,w,k⟩=>k▸(s2_bd d).mpr (funcSTNorm_growth_comparison p q r
   f i o (c.trans e.symm) d (by dsimp[s2_d]at c;exact c.symm▸h) (fun s a b=>(lt_max_iff.mp b).elim
    (j s a) (w s a)) fun s a
   b=>(l s (s2_aN.trans a) (c▸b)).2.trans (s2_i (v s (s2_aM.trans a) (c▸b)) d.le)))⟩
private theorem s2_a3 {t g f} (n : s2_aF t g) (e : s2_b t f):(s2_cV t g f).Nonempty∧ 0≤
 s2_aj t g f∧(s2_aj t g f=0->∀s,f s=0):=by
 let⟨d,j,o,k⟩:=s2_aR e;let⟨l,p,h,_,m⟩:=s2_bJ n j o one_lt_two;let i:=s2_b4 n j o p;let q:=(s2_8
  j i.2.1 p).1;let w:(s2_cV t g f).Nonempty:=⟨_,_,i,h,fun s a b=>(m s a b).1,k,rfl⟩
 refine⟨w,s2_N w (s2_cT e),fun z=>(q.c f (h.symm▸e)).mp (s2_m ((s2_bo e
   i h one_lt_two.le k m).2.trans (by simp[z])) (q.b f (h.symm▸e)))⟩
private theorem s2_b0 {u c r : ℝ} (a : 0 < u) (i : 0 < c) (j : 0 < r):∀{l},s2_u l->(∀s,s2_g u
 (r*c) l s=r*s2_g u c l s)∧∀f,s2_b (s2_d u l) f->s2_B u (r*c) l f=r*s2_B u c l f
 | [],_=>⟨fun _=>s2_A _ _ _,fun _ _=>s2_A _ _ _⟩
 | .T _::l,d=>let⟨e,w⟩:=s2_F d;let⟨b,g⟩:=s2_b0 a i j w;⟨fun _=>b _,fun _ h=>g _ (s2_ar (s2_k h)
   (s2_w a w).2 (s2_x (s2_w a w).2 e))⟩
 | .S _::l,d=>let⟨e,w⟩:=s2_F d;let⟨b,g⟩:=s2_b0 a i j w;⟨fun s=>by
   dsimp[s2_g,funcSTGrowthAux];split_ifs;exacts[b s,by simp only[s2_g]at b;rw[b];ring],fun _ h=>g _
    (s2_ao (s2_w a w).2
    e h)⟩
private theorem s2_c4:∀{t u r a b},s2_aF t a->s2_aF t b->s2_b5 a->s2_b5 b->0<u->u≤t->0<r->(∀
 s,u≤s->s≤t->a s≤r*b s)->∀{x},|x| <1/(r*b u)->s2_aH t a x≤s2_aH t b (r*x):=by
 intro t u r a b f o J K L v d le x M;let e s:=r*b s;let z:=(s2_aC o o.1 s2_a);let g:s2_aF t e:=⟨
  o.1,fun x y N O P=>let⟨p,q,k⟩:=o.2 x y N O P;⟨s2_j d p,s2_i q d.le,by
  dsimp[e];linarith[s2_i k d.le]⟩⟩;let Q:s2_aH t e x=s2_aH t b (r*x):=by
  (have i: |x| ≤1/(r*b t)↔r* |x| ≤1/b t:=by rw[s2_bz (s2_j d z),s2_bz z,s2_bA,s2_A]);simp only[
   growthOrlicz,e,abs_mul,s2_L d];split_ifs with h c c;exacts[by
    ring,(c (i.mp h)).elim,(h (i.mpr c)).elim,s2_o (1/t+ ·) (by
   let C:=integral_comp_mul_left (fun y=>1/(y*s2_9 t b y)) (a:=1/(r*b t)) (b:=|x|) d.ne'
   rw[(by field_simp:r*(1/(r*b t))=1/b t),smul_eq_mul,<-s2_bL fun y _=>
    show r⁻¹*(1/(y*s2_9 t e y))=1/(r*y*s2_9 t b (r*y))by
    simp only[e,growthCross,<-s2_A,s2_D y r];field_simp,s2_aZ]at C
   exact mul_left_cancel₀ (inv_ne_zero d.ne') C)]
 let⟨R,_,S,T,_⟩:=s2_aG f J;let⟨U,_,D,V,_⟩:=s2_aG g (by simpa[e]using K.const_mul r);rw[<-Q,T x,V
  x];refine s2_1 (s2_z x) (s2_ai S s2_a (s2_z x)) (s2_ai D s2_a (s2_z x)) fun w E W=>?_
 let j:=(s2_aC f f.1 s2_a);let F:=le t v s2_a;by_cases A:w<1/a t
 · exact(s2_f A:s2_3 t a w=_).trans_le ((s2_bb F f.1.le).trans ((s2_f (s2_T (s2_j d z)):s2_3 t e 0=
    _)▸D s2_dg E.le E.le))
 · let B:=s2_h A;let G:=(s2_bR j F).trans B;let m:=(s2_T j).trans_le B;dsimp[s2_3];rw[s2_t A,s2_t
    G.not_gt];let⟨H,n,I⟩:=R w B;exact s2_bR (s2_j m (U w G).1) (s2_i (s2_ad ⟨H,n,I▸s2_i (le _ (s2_h
    fun l=>((s2_i (le u s2_a v) m.le).trans_lt ((s2_bN (s2_aC g L v)).mp (W.trans M))).not_ge
    (I▸s2_i (f.2 _ u H l.le v).2.1 m.le)) n) m.le⟩) m.le)
end

/-- Gowers limit spaces `L_λ^t` for arbitrary (not necessarily concave) growth functions `λ` on
`(0, t]` (Section 5, pp. 101--104): fundamental function, subadditivity, isometric duality with
`dualGrowth λ` (`s ↦ s / λ(s)`), sharp factor-`2` Luxemburg--Gowers--Amemiya sandwich when
`λ(0^+) = 0`, and `L_∞[0, t)` equivalence when `λ(0^+) > 0`. -/
theorem limitGowersSpace_duality_and_sandwich (t : ℝ) (lam : ℝ → ℝ)
    (hlam : IsGrowthFunction t lam) :
    (∀ s : ℝ, 0 < s → s ≤ t →
      limitGowersNorm t lam (Set.indicator (Set.Ico 0 s) (fun _ => (1 : ℝ))) = lam s) ∧
    (∀ f g : ℝ → ℝ, IsStepFuncOn t f → IsStepFuncOn t g →
      limitGowersNorm t lam (f + g) ≤ limitGowersNorm t lam f + limitGowersNorm t lam g) ∧
    (∀ g : ℝ → ℝ, IsStepFuncOn t g →
      funcDualNorm t (limitGowersNorm t lam) g = limitGowersNorm t (dualGrowth lam) g) ∧
    (Filter.Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      IsOrliczFunction (growthOrlicz t lam) ∧
      ∀ f : ℝ → ℝ, IsStepFuncOn t f →
        funcOrliczNorm t (growthOrlicz t lam) f ≤ limitGowersNorm t lam f ∧
        limitGowersNorm t lam f ≤ funcAmemiyaNorm t (growthOrlicz t lam) f ∧
        funcAmemiyaNorm t (growthOrlicz t lam) f ≤
          2 * funcOrliczNorm t (growthOrlicz t lam) f) ∧
    (¬ Filter.Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      0 < sInf (lam '' Set.Ioc 0 t) ∧
      ∀ f : ℝ → ℝ, IsStepFuncOn t f →
        sInf (lam '' Set.Ioc 0 t) * funcRearr f 0 ≤ limitGowersNorm t lam f ∧
        limitGowersNorm t lam f ≤ lam t * funcRearr f 0) := by
 set L:=lam;let J:=hlam.1;let V(q:s2_bq)(I:q.Valid) (j:s2_d q.u q.ops=t):s2_E t (s2_ap q):=
  j▸(s2_8 I.1 I.2.1 I.2.2).1;have ap {f}(m:s2_b t f){u r}(C:0<u)(K:u<t)(n:1<r)(Y:s2_a7 f u):∃
  p:s2_bq,p.u=u∧p.Valid∧s2_d p.u p.ops=t∧s2_aw p t=L t∧s2_aw p p.u=L p.u∧(∀s,p.u≤s->s≤t->L s≤
  s2_aw p s∧s2_aw p s≤r*L s)∧s2_aj t L f≤s2_ap p f∧s2_ap p f≤r*s2_aj t L f:=
  let⟨l,S,j,pt,H⟩:=s2_bJ hlam C K n;let i:=s2_b4 hlam C K S
  let⟨T,b2⟩:=s2_bo (p:=⟨u,L u/u,l⟩) m i j n.le Y H;⟨⟨u,L u/u,l⟩,rfl,i,j,pt,
   (s2_cQ C S).trans (s2_aE _ C.ne'),H,T,b2⟩
 refine⟨fun s D R=>?_,fun f k m E=>?_,fun k E=>?_,fun h0=>?_,fun hn=>?_⟩
 · let hi:=s2_aO J D.le R;let c:=s2_a8 J D.le R s2_ay;refine s2_m (s2_bD (s2_aC hlam D R).le fun
    r n=>?_) (s2_N (s2_a3 hlam hi).1 fun _ ⟨q,I,j,ql,qc,e⟩=>e▸if qs:q.u≤s then(ql s qs R).trans_eq
    (s2_be I.1 I.2.1 I.2.2 s D ((show s2_d _ _=t from j).symm▸R)).symm
     else by have:=qc s D.le (s2_am qs);simp[c,
    D]at this)
   rcases ap hi (s2_aW D) ((s2_bE D).trans_le R) n fun _ a b=>by
    simp[c,s2_aQ (s:=Set.Ico 0 s) ⟨a,b.trans (s2_bE D)⟩,D]with⟨p,u,i,j,-,-,H,T,-⟩
   exact T.trans ((s2_be i.1 i.2.1 i.2.2 s D (j.symm▸R)).trans_le (H s (u.symm▸half_le_self D.le)
    R).2)
 · let⟨a,ha,ae,u⟩:=s2_aR m;let⟨b,hb,_,q⟩:=s2_aR E;let⟨c,Z,_,o⟩:=s2_aR (s2_ax m E);refine s2_bD
    (add_nonneg (s2_a3 hlam m).2.1 (s2_a3 hlam E).2.1) fun r n=>?_
   let h:=lt_min ha (lt_min hb Z);let K:=(min_le_left a (min b c)).trans_lt ae;let⟨l,S,j,_,H⟩:=
    s2_bJ hlam h K n;let i:=s2_b4 hlam h K S;have e {g d}(U:s2_b t g)(cg:s2_a7 g d) (le:min a
    (min b c)≤d):=s2_bo (p:=⟨_,_,l⟩) U i j n.le (fun s x y=>cg s x (y.trans_le le)) H;linarith[(e m
    u s2_ac).2,(e E q (s2_M.trans s2_ac)).2,(e (s2_ax m E) o (s2_M.trans s2_M)).1,(V
    _ i j).e f k m E]
 · have ds {u c}(C:0<u)(Z:0<c)(l:List FuncSTOp):s2_u l->∀g,s2_b (s2_d u l) g->s2_a7 g u->s2_B u
    (c*u)⁻¹ (l.map .dual) g=s2_a4 u c l g:=by
    induction l with
    | nil=>
     intro _ g U gc;change (c*u)⁻¹*_=c⁻¹*_
     rw[<-s2_aL (t:=u) U,(s2_ab C.le gc).2,sub_zero];field_simp
    | cons o l ih=>
     intro hv g U gc;let⟨ho,w⟩:=s2_F hv;let⟨K,X⟩:=s2_w C w;cases o<;>dsimp[List.map,FuncSTOp.dual,
      s2_B,funcSTNormAux,s2_a4,s2_d,funcHorizon,FuncSTOp.factor]at U ⊢<;>simp only[s2_bP]at U ⊢
     exacts[ih w _ (s2_ar (s2_k U) X (s2_x X ho)) fun s x y=>by
      simp[s2_bc U X (s2_x X ho),s2_l,x,y.trans_le K,X,gc s x y],ih w _ (s2_ao X ho U) fun s x y=>by
       simp[s2_bn X ho U,s2_K,s2_l,x,y.trans_le K,X,gc s x y]]
   let⟨d,B,O,kc⟩:=s2_aR E;have I u r (C:0<u)(w:u≤d)(n:1<r):∃l,FuncSTSpec.Valid ⟨u,L u/u,l⟩∧
    s2_d u l=t∧(∀s,u≤s->s≤t->L s≤s2_g u (L u/u) l s∧s2_g u (L u/u) l s≤r*L s)∧s2_5 t (s2_ap ⟨u,L
    u/u,l⟩) k≤s2_aj t (s2_aJ L) k∧s2_aj t (s2_aJ L) k≤r*s2_5 t (s2_ap ⟨u,L u/u,l⟩) k:=by
    let G:=s2_p n;let⟨l,S,j,_,H⟩:=s2_bJ hlam C (w.trans_lt O) n;let i:=s2_b4 hlam C (w.trans_lt
     O) S;let W:=s2_aB (s2_j i.2.1 C);let v:=s2_cF S;let q:s2_bq:=⟨u,r*(L u/u*u)⁻¹,l.map
     .dual⟩;let qh:s2_d u q.ops=t:=(s2_bP u l).trans j;let ac:s2_a7 k u:=fun s x y=>kc s x
     (y.trans_le w);rcases s2_bo (p:=q) E ⟨C,s2_j G W,v⟩ qh n.le ac (fun s a b=>by
     let e:=C.trans_le a;let gp:=(s2_aC hlam e b);let fp:=s2_by C i.2.1 S e;let⟨w,p2⟩:=H s a
      b;rw[show s2_aw q s=r*(s/s2_g u (L u/u) l s)from((s2_b0 C W G v).1 s).trans (s2_o (r* ·)
      (s2_bG C i.2.1 S s a (j.symm▸b)))];exact⟨(s2_af gp).mpr (by
      rw[mul_div_assoc',s2_4,s2_bz fp];linarith[s2_i p2 e.le]),
      s2_i (s2_cX e.le gp w) G.le⟩)with⟨T,b2⟩
    let eq:s2_ap q k=r*s2_5 t (s2_ap ⟨u,L u/u,l⟩) k:=((s2_b0 C W G v).2 k (qh.symm▸E)).trans
     (s2_o (r* ·) ((ds C i.2.1 l S k (j.symm▸E) ac).trans (j▸((s2_8 C i.2.1 S).2.2.1 k
      (j.symm▸E)).symm)))
    exact⟨l,i,j,H,s2_b9 (eq▸b2) G,T.trans_eq eq⟩
   let e:(0:ℝ)∈{x | ∃f,s2_b t f∧s2_aj t L f≤1∧x=∫ s in 0..t,f s*k s}:=
    let⟨_,i,j,H,_⟩:=I d 2 B s2_a one_lt_two;⟨_,s2_bm J,(s2_bo (s2_bm J) i j one_lt_two.le (fun _ _
     _=>by simp[s2_cC J]) H).1.trans ((((V _ i j).c _ (s2_bm J)).mpr fun _=>rfl).trans_le s2_ay),by
     simp⟩
   have D x (o:x∈{x | ∃f,s2_b t f∧s2_aj t L f≤1∧x=∫ s in 0..t,f s*k s}):x≤s2_aj t (s2_aJ L) k:=by
    obtain⟨f,m,K,rfl⟩:=o;refine s2_bD (s2_a3 (s2_c9 hlam) E).2.1 fun r n=>?_
    let⟨df,aa,_,Y⟩:=s2_aR m;let G:=s2_p n;let⟨_,i,j,H,u,_⟩:=I (min d df) r (lt_min B aa)
     s2_ac n;let sc:=s2_a2 (V _ i j) (s2_at m r⁻¹) E (by
     rw[(V _ i j).d _ _ m,s2_L (s2_aB G),s2_cB G];exact(s2_bo m i j n.le (fun s x y=>Y s x
      (y.trans_le s2_M)) H).2.trans (by simpa using s2_i K G.le))
    simp_rw[s2_A,s2_aZ]at sc;exact((s2_cB G).mp sc).trans (s2_i u
     G.le)
   refine s2_m (csSup_le ⟨0,e⟩ D) (s2_bD (le_csSup ⟨_,D⟩ e) fun r n=>?_)
   let⟨l,i,j,H,_,p⟩:=I d r B s2_a n;let F:=V _ i j;refine p.trans (s2_i (s2_aI F E fun f m
    K=>?_) (s2_p n).le)
   let c:=s2_k m;set A:=(∫ s in 0..d,s2_c f s)/d;let P s:=if 0≤s∧s<d then A else s2_c f s;have
    Q:s2_b t P:=Eq.subst (motive:=s2_b t) (funext fun s=>by
    by_cases h:0≤s∧s<d<;>simp[P,s2_l,Set.indicator,h])
    (s2_ax (s2_bO J s2_a B.le O.le A) (s2_ax (s2_at (s2_a1 (s2_ar c B O.le) O.le) (-1)) c))
   let Au:s2_c f d≤A:=(s2_bM B).mpr (by
    simpa using(s2_P (s2_c f d) B.le (s2_y c s2_a B.le O.le)).1 fun s x y=>s2_v m x.le B.le y.le);
     let X:s2_c P=P:=funext (s2_bv Q (fun s _ _=>by
     dsimp[P];split_ifs<;>[exact(s2_n f d).trans Au;exact s2_n f s]) fun x o y N xy=>by
      dsimp[P];split_ifs with c1 c2 c2;exacts[s2_a,(c2 ⟨o.1,xy.trans_lt c1.2⟩).elim,(s2_v m B.le
       N.1 (s2_h fun l=>c1 ⟨N.1,l⟩)).trans Au,s2_v m o.1 N.1 xy])
   let⟨z,M,Z,l⟩:=s2_bC Q E;let b:=(s2_ab B.le fun _ x y=>(s2_f ⟨x,y⟩:P _=A)).2.trans (by
    rw[sub_zero,s2_aD _ B.ne']);refine(s2_bj m E).trans ((by
    let a:=s2_k E;change _=∫ s in 0..t,z s*k s;rw[l,X,s2_C (s2_s (s2_R c a)) B.le O.le,s2_C
     (s2_s (s2_R Q a)) B.le O.le,
     s2_r B.le fun s x y=>s2_o (_*·) (kc s x y),s2_r B.le fun s x y=>s2_o (_*·) (kc s x
      y),s2_cx,s2_cx,b,s2_r O.le fun _
      x _=>s2_o (· *_) (s2_t fun h=>x.not_gt h.2:P _=_).symm]:_=_).trans_le (le_csSup ⟨_,D⟩ ⟨z,M,
      (s2_bo M i j n.le (fun s x y=>by simp[Z,X,P,x,y,B]) H).1.trans ((s2_bh F M Q Z).trans_le
      ((F.k P f Q m fun q g qt=>X.symm▸((le_or_gt q d).elim (fun qd=>by
      rw[(s2_ab g fun _ x y=>(s2_f ⟨x,y.trans_le qd⟩:P _=A)).2,sub_zero,mul_div_left_comm];
       simpa only[sub_zero,s2_D]using s2_cE g qd (s2_y c s2_a B.le O.le) fun _ x _ y=>s2_v m x.1
       y.1) fun U=>by
       rw[s2_C (s2_y Q s2_a g qt) B.le U.le,s2_C (s2_y c s2_a g qt) B.le U.le,b,s2_r U.le fun
        _ x _=>(s2_t fun h=>x.not_gt h.2:P _=_)]:(∫ s in 0..q,P s)≤∫ s in 0..q,s2_c f s)).trans
        K)),rfl⟩))
 · let hF:=(s2_aG hlam h0).2.2.2.2;set F:=s2_aH t L;refine⟨hF,fun f m=>?_⟩
   let⟨df,aa,I,Y⟩:=s2_aR m;let⟨_,D,w⟩:=s2_cf hF m;have u c r (Z:0<c)(n:1<r):∃p:s2_bq,
    p.Valid∧s2_d p.u p.ops=t∧p.u≤t∧(∀s,c* |f s| <1/L p.u)∧s2_aw p p.u=L p.u∧(∀s,p.u≤s->s≤t->L s≤
    s2_aw p s∧s2_aw p s≤r*L s)∧s2_aj t L f≤s2_ap p f∧s2_ap p f≤r*s2_aj t L f:=by
    let M:0<c*(s2_c f 0+1):=s2_j Z (by linarith[s2_n f 0]);let⟨d,B,A⟩:=(s2_cs.mp h0) _ (s2_T M);
     let C:=lt_min aa (s2_aW B);let K:=(min_le_left df (d/2)).trans_lt I;let gp:=s2_aC hlam C
     K.le;let l:=(lt_div_iff₀' M).mp (by
     simpa only[s2_av,sub_zero,s2_L gp]using A C (by
      simpa[s2_av,s2_L C]using s2_M.trans_lt (s2_bE B)));let⟨p,o,i,j,_,W,H,T,b2⟩:=ap m C K n fun s
       x y=>Y s x (y.trans_le s2_ac);exact⟨p,i,j,o.symm▸K.le,fun s=>o.symm▸(s2_bN gp).mpr
       ((s2_aP (s2_i (by linarith[s2_bB m s]) Z.le) gp.le).trans_lt l),W,H,T,b2⟩
   refine⟨?_,s2_N ⟨_,1,s2_an,rfl⟩ fun _ ⟨k,E,e⟩=>e▸ ?_,D⟩
   · rcases s2_W (s2_a3 hlam m).2.1 with z|q; · rw[w ((s2_a3 hlam m).2.2 z.symm)];exact z.le
     refine s2_bD q.le fun r n=>?_;set N:=r*s2_aj t L f;let b:=s2_j (s2_p n) q
     let⟨p,i,j,K,o,W,H,_,b2⟩:=u N⁻¹ r (s2_aB b) n;let⟨h,g⟩:=s2_aV i.1 i.2.1 i.2.2;refine
      s2_ad ⟨b,(s2_1 J.le (s2_q m fun v=>F (|v| /N)) (s2_q m fun v=>funcGowersOrlicz p |N⁻¹*v|) fun
      s _ _=>?_).trans
      (j▸(s2_cK i.1 i.2.1 i.2.2).1 _ (j.symm▸s2_at m _) (by
       have:=(V p i j).d N⁻¹ f m;dsimp[s2_B,s2_ap,funcSTNorm]at this b2 ⊢;rwa[this,s2_L (s2_aB b),
        s2_cB b,
        mul_one]))⟩
     rw[abs_mul,s2_L (s2_aB b),div_eq_inv_mul,show funcGowersOrlicz p (N⁻¹* |f s|)=_ from
      s2_bx i.1 i.2.1 i.2.2 _,j]
     simpa only[one_mul]using s2_c4 (x:=N⁻¹* |f s|) hlam (j▸h) h0 g i.1 K s2_an (fun x a c=>by
      rw[one_mul];exact(H x a c).1) (by
      rw[s2_H (by positivity),one_mul,show s2_g p.u p.c p.ops p.u=L p.u from W];exact o s)
   · refine s2_bD (s2_bH (by
      linarith[s2_aq J.le (s2_q m fun v=>F (k* |v|)) fun _ _ _=>s2_bg hF (by positivity)]) E.le) fun
       r n=>?_
     let G:=s2_p n;let⟨p,i,j,K,o,_,H,T,_⟩:=u k r E n;let⟨h,g⟩:=s2_aV i.1 i.2.1 i.2.2
     let e:funcHorizon _ _=t:=j;refine(T.trans (((funcSTSpace_embedding_and_sandwich.1 p i).2.2 f
      (e.symm▸m)).2.1.trans (s2_cp (s2_bW i.1 i.2.1 i.2.2) (e.symm▸m) (s2_O E G)))).trans (by
      rw[e,s2_cz,s2_D _ r,mul_div_assoc];refine s2_i (s2_bb (add_le_add_right (s2_1 J.le (s2_q m
       fun v=>funcGowersOrlicz p (k/r* |v|)) (s2_q m fun v=>F (k* |v|)) fun s _ _=>by
        simpa[show funcGowersOrlicz p (k/r* |f s|)=_ from s2_bx i.1 i.2.1 i.2.2 _,j,<-s2_A,
         s2_aD k G.ne']using s2_c4
         (x:=k/r* |f s|) (j▸h) hlam g h0 i.1 K G (fun x a c=>(H x a c).2) (by
         rw[s2_H (by positivity),s2_4,s2_D r,<-div_div,div_lt_div_iff_of_pos_right G];exact o s))
       1) E.le) G.le)
 · let a:BddBelow (L '' Set.Ioc 0 t):=⟨0,fun _ ⟨s,D,r⟩=>r▸(s2_aC hlam D.1 D.2).le⟩;let G {f}:=
    s2_n f 0;have sc(q:s2_bq)(I:q.Valid) (j:s2_d q.u q.ops=t){s c}(D:0<s)(R:s≤t)(Z:0≤c):s2_ap
    q (fun x=>c*s2_G s x)=s2_aw q s*c∧s2_c (fun x=>c*s2_G s x)=fun x=>c*s2_G s x:=
    let hi:=s2_aO J D.le R;⟨by
     rw[(V q I j).d _ _ hi,s2_H Z,s2_D,show s2_ap q (s2_G s)=s2_aw q s from
      s2_be I.1 I.2.1 I.2.2 s D (j.symm▸R)],
     by rw[s2_bV hi,s2_H Z,s2_a8 J D.le R s2_ay]⟩
   refine⟨s2_am fun h=>hn (s2_cs.mpr fun e b=>
    let⟨_,⟨d,⟨B,O⟩,rfl⟩,gd⟩:=(csInf_lt_iff a ⟨L t,t,⟨J,s2_a⟩,rfl⟩).mp (h.trans_lt b);⟨d,B,fun s
     (D:0<s) sd=>by
     rw[s2_av,sub_zero,s2_L D]at sd;simpa[s2_av,s2_L (s2_aC hlam D (sd.le.trans O))]using(hlam.2 s d
      D sd.le O).2.1.trans_lt gd⟩),
    fun f m=>⟨s2_N (s2_a3 hlam m).1 fun _ ⟨q,I,j,ql,qc,e⟩=>e▸ ?_,
     let⟨d,B,O,Y⟩:=s2_aR m;let⟨p,_,i,j,pt,_,_,T,_⟩:=ap m B O one_lt_two Y;T.trans ((s2_bZ (V p i j)
      m (s2_at (s2_aO J J.le s2_a) _) fun s x y=>by
      simpa[(sc p i j J s2_a G).2,s2_aQ (s:=Set.Ico 0 t) ⟨x,y⟩]using s2_v m s2_dg x
       x).trans_eq (pt▸(sc p i j J s2_a G).1))⟩⟩
   let qt:q.u≤t:=j▸(s2_w I.1 I.2.2).1;let⟨k,g⟩:=sc q I j I.1 qt (s2_n f 0);exact((s2_aP ((csInf_le a
    ⟨
    q.u,⟨I.1,qt⟩,rfl⟩).trans (ql q.u s2_a qt)) G).trans_eq k.symm).trans
    (s2_bZ (V q I j) (s2_at (s2_aO J I.1.le qt) _) m fun s x _=>by
     rw[g];by_cases h:s<q.u<;>simp[s2_G,x,h,qc s x,s2_n f s])
noncomputable section
open Set Filter intervalIntegral Real
private abbrev s2_dc:=limitGowersSpace_duality_and_sandwich
private def s2_2 (g : s2_e) (w):=if w≤0 then 0 else 1/(w*s2_aS g w)
private theorem s2_ah:∀{g},s2_bU g->∀{t},0<t->s2_aF t g:=fun{_} h {_} a=>⟨a,fun x y b c _=>h.1
 x
 y b c⟩
private theorem s2_bX {g} (h : s2_bU g):(∀w,0<w->0<s2_aS g w∧w*g (s2_aS g w)=1)∧ (∀w,0<
 w->0<s2_2 g w)∧s2_aU (s2_2 g) (Ici 0)∧s2_bw (s2_aX g)∧∀t u,0<t->s2_aX g u≤s2_aH t g u∧s2_aH t g
  u≤s2_aX g u+1/t:=by
 let e t (c:0<t):=(h.1 t t c s2_a).1;let d t w (c:0<t)(hw:1/g t≤w):s2_aS g w=s2_9 t g w:=
  let q:=(s2_af (e t c)).mp hw;s2_m (s2_N ⟨t,c,s2_a,q⟩ fun _ ⟨a,_,b⟩=>s2_ad ⟨a,b⟩)
   (s2_N ⟨t,c,q⟩ fun s ⟨a,b⟩=>if st:s≤t then s2_ad ⟨a,st,b⟩else(s2_ad ⟨c,s2_a,q⟩).trans (s2_Q st))
 let i w (hw:0<w):∃t>0,1/g t≤w:=
  let⟨T,H⟩:=(s2_ct.mp h.2.2) (1/w);let B:=s2_an.trans_le (le_max_right T 1);⟨_,B,(s2_af (e _ B)).mpr
   ((s2_bd hw).mp (H _ s2_aN))⟩
 let r w (hw:0<w):0<s2_aS g w∧w*g (s2_aS g w)=1:=
  let⟨t,c,C⟩:=i w hw;let⟨a,_,b⟩:=(s2_aG (s2_ah h c) h.2.1).1 w C;d t w c C▸⟨a,b⟩
 have v w (hw:0<w):0<s2_2 g w:=by rw[s2_2,s2_t hw.not_ge];exact s2_T (s2_j hw (r w hw).1)
 let D w:0≤s2_2 g w:=if k:w≤0 then by simp[s2_2,k]else(v w (s2_am k)).le
 let j:s2_aU (s2_2 g) (Ici 0):=fun a _ b _ m=>if a0:a≤0 then by rw[s2_2,s2_f a0];exact D b
  else let n:=s2_am a0;let⟨t,c,o⟩:=i a n;by
   simpa only[s2_2,s2_3,s2_t a0,s2_t (n.trans_le m).not_ge,s2_t o.not_gt,s2_t (o.trans m).not_gt,d t
    a c o,d t b c (o.trans m)]using(s2_aG (s2_ah h c) h.2.1).2.2.1 n.le (n.trans_le m).le m
 let x:=s2_c3 (by simp[s2_2]) v j fun _=>rfl;refine⟨r,v,j,x,fun t u c=>?_⟩;let⟨_,_,I,b,_⟩:=s2_aG
  (s2_ah h c) h.2.1;let f:=s2_T (e t c)
 refine⟨b u▸s2_1 (s2_z u) (s2_ai j s2_a (s2_z u)) (s2_ai I s2_a (s2_z u)) fun w _ _=>?_,?_⟩
 · dsimp[s2_2,s2_3];split_ifs with z p p;exacts[(s2_O (e t c) c).le,(p (z.trans_lt f)).elim,by
    let y:=s2_am z;let⟨E,F⟩:=r w y;rw[<-F,s2_bT _ _ y.ne'];exact s2_cd (s2_ah h E) c (s2_h fun l=>
     ((s2_bN (e t c)).mp p).not_ge (F▸s2_i (h.1 _ t E l.le).2.1 y.le)) s2_a,
    by simp only[s2_aS]at d;rw[d t w c (s2_h p)]]
 · unfold s2_aH growthOrlicz;split_ifs with G
   · have z:0≤s2_aX g u:=s2_aq (s2_z u) (s2_ai j s2_a (s2_z u)) fun w _ _=>D w
     linarith[(s2_4 (g t) t |u|).trans_le (s2_bb ((s2_bM (e t c)).mp G) c.le)]
   · let A:=s2_Q G;change _≤(∫ w in 0..|u|,s2_2 g w)+_;linarith[(s2_r A fun w a _=>show 1/(w*s2_9 t
      g w)=s2_2 g w by simp[s2_2,(f.trans_le a).not_ge,d t w c a]),s2_C (s2_ai j s2_a (f.le.trans
      A)) f.le A,s2_aq f.le (s2_ai j s2_a f.le) fun w _ _=>D w]
private theorem s2_cN {v t g f} (h : s2_bU g) (y : s2_b v f) (A : v ≤ t) :
 limitGowersNorm t g f=limitGowersNorm v g f:=by
 rcases s2_W A with rfl|lt; · rfl
 let j:=y.1;let J:=j.trans lt;let F:=s2_a1 y A;let B:=(h.1 v v j s2_a).1;have an(q:s2_bq)
  (i:q.Valid) (hq1:s2_d q.u q.ops=v) (C:List FuncSTOp)(vh:s2_u C):s2_B q.u q.c (C++q.ops) f=s2_ap q
  f:=by
  induction C with
  | nil=>rfl
  | cons o C T=>
   let⟨ho,w⟩:=s2_F vh;let e:=s2_co (s2_8 i.1 i.2.1 (s2_c2.mpr ⟨w,i.2.2⟩)).1 (s2_bs
    ho) (s2_a1 (hq1.symm▸y) (s2_bQ q.u C q.ops▸(s2_w (s2_w i.1 i.2.2).2 w).1))
   cases o<;>[exact e.2.trans (T w);exact e.1.trans (T w)]
 have U(q:s2_bq){r}(i:q.Valid)(p:s2_d q.u q.ops=v)(s:1<r):∃k:s2_bq,k.u=q.u∧k.Valid∧
  funcHorizon k.u k.ops=t∧s2_ap k f=s2_ap q f∧(∀x≤v,s2_aw k x=s2_aw q x)∧∀x,v≤x->x≤t->
  s2_aw q v/g v*g x≤s2_aw k x∧s2_aw k x≤r*(s2_aw q v/g v*g x):=
  let⟨m,G,a,_,V⟩:=s2_bJ (s2_ah h J) j lt s;let K:=s2_O (s2_by i.1 i.2.1 i.2.2 j) B
  let⟨d,b⟩:=s2_cH i.1 i.2.1 i.2.2 m G;let c:s2_bq:=⟨q.u,q.c,m++q.ops⟩
  ⟨c,rfl,⟨i.1,i.2.1,s2_c2.mpr ⟨G,i.2.2⟩⟩,(s2_bQ _ _ _).trans (p.symm▸a),an q i p m G,
   fun x n=>b x (p.symm▸n),fun x L W=>
    let X:s2_aw c x=s2_aw q v/g v*s2_g v (g v/v) m x:=(d x (p.symm▸L)).trans (by
     rw[p,<-s2_cv B.ne'];exact(s2_b0 j (s2_O B j) K G).1 x)
    ⟨(s2_i (V x L W).1 K.le).trans_eq X.symm,X.trans_le ((s2_i (V x L W).2 K.le).trans_eq
     (s2_bA _ _ _))⟩⟩
 refine s2_m (s2_N (s2_a3 (s2_ah h j) y).1 fun _ ⟨q,i,H,I,M,e⟩=>e▸ ?_) (s2_bD (s2_a3 (s2_ah h J)
  F).2.1 fun R Y=>?_)
 · let⟨k,u,N,z,O,P,Q⟩:=U q i H one_lt_two;exact s2_aY (s2_cT F) ⟨k,N,z,fun x a b=>if n:x≤v then
    (I x (u▸a) n).trans_eq (P x n).symm else(s2_b8 (h.1 x x (j.trans_le (s2_Q n)) s2_a).1.le
    ((one_le_div B).mpr (I v (H▸(s2_w i.1 i.2.2).1) s2_a))).trans (Q x (s2_Q n) b).1,u.symm▸M,
    O.symm⟩
 · set r:=sqrt R;let s:1<r:=by simpa using sqrt_lt_sqrt s2_ay Y
   let Z:=s2_p s;let D:=s2_p Y;let k:r*r=R:=mul_self_sqrt D.le;refine(s2_bd D).mp (s2_N
    (s2_a3 (s2_ah h J) F).1 fun _ ⟨q,i,H,I,M,e⟩=>e▸(s2_bd D).mpr ?_)
   let⟨d,A,t,w⟩:=s2_aR y;let C:=lt_min A i.1;let c:=(min_le_left d q.u).trans_lt t;let⟨l,u,E,_,S⟩:=
    s2_bJ (s2_ah h j) C c s;let o:=s2_b4 (s2_ah h j) C c u;let⟨K,W,N,z,O,P,Q⟩:=U _ o E s
   let m:s2_a7 f (min d q.u):=fun x a b=>w x a (b.trans_le s2_ac);refine(s2_bo (p:=⟨_,_,l⟩) y o E
    s.le m S).1.trans (O.symm.trans_le (funcSTNorm_growth_comparison K q R f N i (z.trans H.symm)
    D (z.symm▸F) (fun x a b=>(lt_max_iff.mp b).elim (fun L=>m x a (L.trans_eq W)) (M x a))
    fun x a b=>le_trans ?_ (s2_i (I x (s2_aM.trans a) (z▸b)) D.le)))
   exact if n:x≤v then(P x n).trans_le ((S x (W.symm.trans_le (s2_aN.trans a)) n).2.trans
    (s2_aP (k▸s2_x Z s) (h.1
    x x (i.1.trans_le (s2_aM.trans a)) s2_a).1.le))else(Q x (s2_Q n) (z▸b)).2.trans (k▸(s2_A r r
    _).symm▸s2_i (s2_aP ((s2_af B).mpr (S v (s2_ac.trans t.le) s2_a).2) (h.1 x x (j.trans_le
    (s2_Q n)) s2_a).1.le) Z.le)
private theorem s2_c8 {g} (E : IsBiHalfLineGrowth g) (v : ℝ):fenchelConj (s2_aX g) v=s2_aX
 (s2_aJ g) v:=by
 let⟨n,o⟩:=E;set m:=s2_aJ g;let⟨_,z,H,I,_⟩:=s2_bX n;let⟨_,h,J,O,_⟩:=s2_bX o
 have B s (c:0<s):g s*m s=s:=s2_aD s (n.1 s s c s2_a).1.ne'
 have R s (c:0<s):m s*g s=s:=s2_D (g s) (m s)▸B s c
 have D{q:s2_e}(a:s2_bU q){u w r s}(f:0<w)(k:0<r)(l:r≤s)(P:u*q r=1)(Q:w*q s=1):w≤u:=
  s2_h fun V=>(s2_c0 V (a.1 r r k s2_a).1).not_ge (by linarith[s2_i (a.1 r s k l).2.1 f.le])
 have C{p q:s2_e}(a:s2_bU p)(e:∀s,0<s->p s*q s=s){u}(f:0<u):s2_2 p u*q (s2_aS p u)=1:=
  let⟨s,k⟩:=(s2_bX a).1 u f;by
   rw[s2_2,s2_t f.not_ge,one_div_mul_eq_div,div_eq_one_iff_eq (s2_j f s).ne']
   linear_combination q (s2_aS p u)*k.symm+u*e _ s
 have W{p q:s2_e}(a:s2_bU p)(b:s2_bU q)(e:∀s,0<s->p s*q s=s){x y}(c:0<x)(d:0<y)
  (l:s2_aS p x≤s2_aS q y):y≤s2_2 p x∧s2_2 q y≤x:=let⟨t,_,_,_,_⟩:=s2_bX a
  let⟨u,w,_,_,_⟩:=s2_bX b;⟨D b d (t x c).1 l (C a e c) (u y d).2,D a (w y d) (t x c).1 l
   (t x c).2 (C b (fun s k=>s2_D (p s) (q s)▸e s k) d)⟩
 have K{x y}(c:0<x)(d:0<y)(F:y<s2_2 g x):s2_2 m y≤x:=(le_total (s2_aS g x) (s2_aS m y)).elim
  (fun l=>(W n o B c d l).2) fun l=>(F.not_ge (W o n R d c l).2).elim
 let i(a:s2_e) x:s2_aX a x=∫ w in 0..|x|,s2_2 a w:=rfl;have L u (f:0≤u):u* |v| - s2_aX g u≤
  s2_aX m v:=(s2_W f).elim (fun e=>by simpa[<-e,I.1,i]using s2_bg O (s2_z v)) fun M=>
  (s2_W (s2_z v)).elim (fun e=>by simpa[<-e,i]using s2_bg I f) fun j=>by
   rw[i g u,s2_L M,i m v];linarith[(s2_cG H J (fun _ x=>(z _ x).le) (fun _ y=>(h _ y).le) M
    j).1 fun x y c _ d _ F=>(le_total (s2_aS g x) (s2_aS m y)).elim
    (fun l=>(F.not_ge (W n o B c d l).1).elim) fun l=>(W o n R d c l).1]
 let u a (r:∃u≥0,a=u* |v| - s2_aX g u):=let⟨x,f,e⟩:=r;e▸L x f;exact s2_m (csSup_le ⟨_,0,s2_a,rfl⟩ u)
  ((s2_W (s2_z v)).elim (fun e=>le_csSup ⟨_,u⟩ ⟨0,s2_a,by simp[<-e,i]⟩) fun j=>le_trans (by
   have:=(s2_cG H J (fun _ x=>(z _ x).le) (fun _ y=>(h _ y).le) (h _ j) j).2 s2_a (fun _ c Q=>s2_h
    fun l=>Q.not_ge (K c j l)) fun _ _ x _ y _=>K x y;rw[i,i,s2_L (h _ j)];linarith)
   (le_csSup ⟨_,u⟩ ⟨_,(h _ j).le,rfl⟩))
private theorem s2_dh:∀{p},1<p->∀u:ℝ,s2_aX (fun s=>if 0<s then s^(1/p)else 0) u=|u|^p/p:=
 fun{p} H u=>by
 let A:=s2_p H;let W:=s2_6.mpr H;rcases s2_W (s2_z u)with e|D
 · simp[s2_aX,halfLineGrowthOrlicz,<-e,zero_rpow A.ne']
 let f(w:ℝ):=w^(p-1);have N{x:ℝ}(d:0<x):x*f x=x^p:=by
  rw[<-rpow_one_add' d.le (by linarith),add_sub_cancel]
 have m:s2_aU f (Ici 0):=fun _ a _ _ h=>rpow_le_rpow a h W.le;set I:=fun a:ℝ=>∫ w in 0..a,f w
 refine(s2_r D.le fun w Y _=>show _=f w from(s2_W Y).elim (fun e=>by simp[f,<-e,zero_rpow W.ne'])
  fun l=>?_).trans
  ?_
 · let d:=rpow_pos_of_pos l;let k:w^(-p)∈{s | 0<s∧1≤w*if 0<s then s^(1/p)else 0}:=⟨d _,by
    simp[d _,<-rpow_mul l.le,A.ne',rpow_neg_one,l.ne']⟩
   rw[s2_t l.not_ge,show halfLineCross _ w=w^(-p)from s2_m (s2_aY (fun _ x=>x.1.le) k) (s2_N ⟨_,k⟩
    fun s ⟨R,S⟩=>by
    rw[rpow_neg l.le,<-inv_rpow l.le];exact(rpow_le_rpow (inv_nonneg.mpr l.le) ((s2_cY l).mpr
     (by dsimp only[]at S;rwa[s2_f R]at S)) A.le).trans_eq
     (by rw[<-rpow_mul R.le,one_div_mul_cancel A.ne',rpow_one])),
    <-rpow_one_add' l.le (by linarith),one_div,<-rpow_neg l.le];exact s2_o (w^·) (by ring)
 have i:0≤I 1:=integral_nonneg s2_ay fun _ h=>rpow_nonneg h.1 _
 have K{a}(d:0<a):I a=a^p*I 1:=by
  have h:=integral_comp_mul_left f (a:=0) (b:=1) d.ne'
  rw[mul_zero,mul_one,smul_eq_mul,(s2_r s2_ay fun s c _=>mul_rpow d.le c).trans (s2_aZ _ _),
   eq_inv_mul_iff_mul_eq₀ d.ne',<-s2_A,N d]at h;exact h.symm
 have E y:exp y-1≤y*exp y:=by
  let d:=exp_pos y;have:=s2_aP (add_one_le_exp (-y)) d.le
  rw[exp_neg,add_mul,one_mul,neg_mul,inv_mul_cancel₀ d.ne']at this;linarith
 have B{r}(k:1<r):p*I 1≤r*1∧1≤r*(p*I 1):=by
  let q:=log r/p;let o:=s2_O (log_pos k) A;let d:=exp_pos q;let g:=one_le_exp o.le
  have x:exp (p*q)=r:=by rw[s2_aD _ A.ne',exp_log (s2_p k)]
  have v:exp q^p=r:=by rw[rpow_def_of_pos d,log_exp,s2_D,x]
  let M:=s2_ai m s2_ay g;have J:(r-1)*I 1=∫ w in 1..exp q,f w:=by
   linarith[s2_C (s2_ai m s2_a d.le) s2_ay g,v▸K d]
  exact⟨s2_b9 (by
    have:=s2_aP (add_one_le_exp (p*q)) i;rw[x]at this;linarith[J.trans_le ((s2_P (f (exp q)) g M).2
     fun _ z y=>m (s2_ay.trans z.le) d.le y.le),(s2_aP (E q) (rpow_nonneg d.le _)).trans_eq
     (by rw[s2_A,N d,v])]) o,s2_b9 (by
    have:=s2_aP (E (p*q)) i;rw[x]at this;linarith[add_one_le_exp q,(s2_P 1 g M).1 fun _ z _=>
     one_rpow (p-1)▸m s2_ay (s2_ay.trans z.le) z.le]) o⟩
 exact(K D).trans (by
  rw[eq_div_iff A.ne',s2_A,s2_D _ p,s2_m (s2_bD s2_ay fun _ k=>(B k).1)
   (s2_bD (s2_ba A.le i) fun _ k=>(B k).2),mul_one])
end

/-- Half-line Gowers limit spaces `L_λ(0, ∞)`: sharp factor-`2` Luxemburg--Gowers--Amemiya
sandwich on compactly supported step functions, exact Legendre--Fenchel conjugacy
`(F_λ)^* = F_{s / λ(s)}` for bi-regular growth functions, and `F_{s^{1/p}}(u) = |u|^p / p`. -/
theorem halfLineGowersSpace_and_fenchel_duality :
    (∀ (lam : ℝ → ℝ), IsHalfLineGrowth lam →
      IsOrliczFunction (halfLineGrowthOrlicz lam) ∧
      ∀ f : ℝ → ℝ, IsCompactStepFunc f →
        halfLineOrliczNorm (halfLineGrowthOrlicz lam) f ≤ halfLineGowersNorm lam f ∧
        halfLineGowersNorm lam f ≤ halfLineAmemiyaNorm (halfLineGrowthOrlicz lam) f ∧
        halfLineAmemiyaNorm (halfLineGrowthOrlicz lam) f ≤
          2 * halfLineOrliczNorm (halfLineGrowthOrlicz lam) f) ∧
    (∀ (lam : ℝ → ℝ), IsBiHalfLineGrowth lam →
      ∀ v : ℝ, fenchelConj (halfLineGrowthOrlicz lam) v =
        halfLineGrowthOrlicz (dualGrowth lam) v) ∧
    (∀ (p u : ℝ), 1 < p →
      halfLineGrowthOrlicz (fun s => if 0 < s then s ^ (1 / p) else 0) u = |u| ^ p / p) := by
 refine⟨fun g h=>?_,fun _=>s2_c8,fun _ u H=>s2_dh H u⟩
 · let⟨_,_,_,o,z⟩:=s2_bX h;refine⟨o,fun f ⟨t,a⟩=>?_⟩
   let i:=a.1;set F:=s2_aX g;let R c (x:ℝ):=F (c* |x|)
   let I c (C:0<c) x:0≤R c x:=s2_bg o (s2_ba C.le (s2_z x));have J c r (C:0<c)(y:0<r):
    ∫ s in 0..r,R c (f s)≤∫ s in 0..t,R c (f s):=(le_total r t).elim (fun D=>by
    let K:=s2_cg a (R c) (by simp[R,o.1]);linarith[s2_C (s2_s K) y.le D,s2_aq D (s2_y K y.le D s2_a)
     fun _ _ _=>I c C _]) fun L=>(s2_bI (s2_q (s2_a1 a L) (R c)) i.le L fun s x _=>by
     simp[R,a.2.1 s (Or.inr x),o.1]).le
   rw[show halfLineGowersNorm g f=limitGowersNorm t g f from s2_m (s2_aY (fun _ ⟨_,B,r⟩=>r▸(s2_a3
    (s2_ah h B.1) B).2.1) ⟨t,a,rfl⟩) (s2_N ⟨_,t,a,rfl⟩ fun _ ⟨_,B,r⟩=>r▸by
    rw[<-s2_cN h B s2_aM,<-s2_cN h a s2_aN]),show halfLineOrliczNorm
     F f=funcOrliczNorm t F f
     from s2_o sInf (Set.ext fun r=>and_congr_right fun y=>⟨fun x=>x t i,fun x q E=>by
     simp_rw[div_eq_inv_mul]at x ⊢;exact(J r⁻¹ q (s2_aB y) E).trans x⟩),show halfLineAmemiyaNorm F
      f=funcAmemiyaNorm t F f from
    let M k (j:0<k):_∈{r | ∃m>0,∀q>0,(1+∫ s in 0..q,R m (f s))/m≤r}:=⟨k,j,fun q E=>s2_bb
     (add_le_add_right (J k q j E) 1) j.le⟩;s2_m (s2_N ⟨_,1,s2_an,rfl⟩ fun _ ⟨k,j,r⟩=>r▸s2_aY (fun _
     ⟨m,N,b⟩=>(s2_bH (by linarith[s2_aq i.le (s2_q a (R m)) fun _ _ _=>I m N _])
     N.le).trans (b t i)) (M k j))
     (s2_N ⟨_,M 1 s2_an⟩ fun _ ⟨k,j,b⟩=>(s2_cp o a j).trans (b t i))]
   let O T (n:t≤T):=s2_cN h a n▸((s2_dc T g (s2_ah h (i.trans_le
    n))).2.2.2.1 h.2.1).2 f (s2_a1 a
    n);refine⟨s2_h fun gt=>
    let⟨r,⟨y,U⟩,V⟩:=exists_lt_of_csInf_lt (s2_cf (s2_aG (s2_ah h i) h.2.1).2.2.2.2 a).1 ((O t
    s2_a).1.trans_lt gt);V.not_ge (s2_ad ⟨y,(s2_1 i.le (s2_q a fun v=>F (|v| /r)) (s2_q a fun v=>
    s2_aH t g (|v| /r)) fun _ _ _=>(z t _ i).1).trans U⟩),
    s2_N ⟨_,1,s2_an,rfl⟩ fun _ ⟨k,j,e⟩=>e▸s2_b7 fun d C=>?_,(s2_cf o a).2.1⟩
   · set y:=t/(k*d);set T:=max t y;let n:t≤T:=s2_aN;let G:=i.trans_le n;let P:=(s2_aG (s2_ah h G)
      h.2.1).2.2.2.2;refine((O T n).2.1.trans (s2_cp P (s2_a1 a n) j)).trans ?_;let Q:=s2_q a (R k)
     rw[s2_bI (s2_q (s2_a1 a n) fun x=>s2_aH T g (k* |x|)) i.le n fun s x _=>by
      simp[a.2.1 s (Or.inr x),P.1],div_add' _ _ _ j.ne',div_le_div_iff_of_pos_right j]
     linarith[s2_1 i.le (s2_q a fun v=>s2_aH T g (k* |v|)) (Q.add s2_bt) fun _ _ _=>(z T _ G).2,
      intervalIntegral.integral_add Q (s2_bt (c:=1/T)),
      (by simp[div_eq_mul_inv]:∫ _ in 0..t,1/T=t/T),(s2_af
      G).mpr ((s2_bd (s2_j j C)).mp (le_max_right t y))]

/-- Exact bijective continuous converse (confirming Gowers, 1999, pp. 89 and 105): every smooth
Young N-function `Φ(u) = ∫_0^{|u|} ϕ(w) dw` induces a bi-regular Gowers growth function
`λ_ϕ = orliczToGrowth ϕ` with `F_{λ_ϕ} = Φ`, `F_{s / λ_ϕ(s)} = Φ^*`, and a canonical self-dual
factor-`2` Gowers renorming sitting directly between `‖·‖_Φ^{Lux}` and `‖·‖_Φ^{Orl}`. -/
theorem orlicz_to_gowers_bijective_renorming (Φ ϕ : ℝ → ℝ) (hN : IsSmoothNFunction Φ ϕ) :
    IsBiHalfLineGrowth (orliczToGrowth ϕ) ∧
    (∀ u : ℝ, halfLineGrowthOrlicz (orliczToGrowth ϕ) u = Φ u) ∧
    (∀ v : ℝ, halfLineGrowthOrlicz (dualGrowth (orliczToGrowth ϕ)) v = fenchelConj Φ v) ∧
    (∀ (t : ℝ) (g : ℝ → ℝ), 0 < t → IsStepFuncOn t g →
      funcDualNorm t (limitGowersNorm t (orliczToGrowth ϕ)) g =
        limitGowersNorm t (dualGrowth (orliczToGrowth ϕ)) g) ∧
    (∀ f : ℝ → ℝ, IsCompactStepFunc f →
      halfLineOrliczNorm Φ f ≤ halfLineGowersNorm (orliczToGrowth ϕ) f ∧
      halfLineGowersNorm (orliczToGrowth ϕ) f ≤ halfLineAmemiyaNorm Φ f ∧
      halfLineAmemiyaNorm Φ f ≤ 2 * halfLineOrliczNorm Φ f) := by
 let⟨ct,Q,L,n,D,hF⟩:=hN;let G u:=u* ϕ u;let o u (h:0<u):=s2_j h (n u h);have N:StrictMonoOn G
  (Set.Ici 0):=fun a(f:0≤a) b (d:0≤b) c=>(s2_W f).elim
  (fun e=>by simpa[<-e,G]using o b (e▸c)) fun g=>(s2_c0 c (n a g)).trans_le (s2_i (Q f d
   c.le) d)
 let p s:=sInf {u | 0<u∧1≤s*G u};set g:=orliczToGrowth ϕ;have q s (i:0<s):0<p s∧s*G (p s)=1:=by
  let⟨M,R⟩:=(s2_ct.mp D) (1/s);set U:=max M 1;let S:1≤U:=s2_aM;rcases intermediate_value_Icc
   (s2_ay.trans S) ((continuousOn_id.mul ct).mono Set.Icc_subset_Ici_self)
   ⟨by simp[L,i.le],(s2_b8 (s2_T i).le S).trans (s2_i (R U s2_aN) (s2_ay.trans S))⟩with⟨u,⟨a,_⟩,
    O⟩
  let j:0<u:=a.lt_of_ne' fun e=>by simp[e,L]at O;linarith[s2_T i]
  let P:s*G u=1:=(show G u=1/s from O)▸mul_one_div_cancel i.ne';exact(show p s=u from s2_m (s2_ad
   ⟨j,P.ge⟩)
   (s2_N ⟨u,j,P.ge⟩ fun w ⟨z,b⟩=>s2_h fun l=>b.not_gt (P▸mul_lt_mul_of_pos_left (N z.le j.le l)
   i))).symm▸⟨j,P⟩
 have mk(k r:s2_e) (f:∀s,0<s->k s=1/r (p s)) (a:∀u,0<u->0<r u) (b:s2_aU r (Set.Ici 0)) (h:∀
  A>0,∃x>0,A≤r x) (g:∀A>0,∃x>0,r x≤A):s2_b5 k∧Filter.Tendsto k Filter.atTop Filter.atTop:=⟨
  s2_cs.mpr fun e T=>let⟨x,c,V⟩:=h (2/e) (s2_O two_pos T);⟨1/G x,s2_T (o x c),fun s i d=>by
  let⟨j,m⟩:=q s i;rw[s2_av,sub_zero,f s i,s2_L (s2_T (a _ j))];exact(s2_bR (s2_O two_pos T)
   (V.trans (b c.le j.le (s2_h fun l=>((s2_bN (o x c)).mp (by simpa[s2_av,s2_L (show 0<s from i),
    G]using
   d)).not_ge (m▸s2_i (N j.le c.le l).le i.le))))).trans_lt (by rw[one_div_div];exact s2_bE T)⟩,
  s2_ct.mpr fun B=>let y:=max B 1;let W:=s2_an.trans_le (s2_aM:1≤y);let⟨x,c,V⟩:=g (1/y) (s2_T W)
   ⟨1/G x,fun s i=>let X:=(s2_T (o x c)).trans_le i;let⟨j,m⟩:=q s X;(s2_aN:B≤y).trans (f s
   X▸(s2_bz (a _ j)).mpr ((s2_i ((b j.le c.le (s2_h fun l=>((s2_af (o x c)).mp i).not_gt
   (m▸mul_lt_mul_of_pos_left (N c.le j.le l) X))).trans V) W.le).trans_eq (mul_one_div_cancel
   W.ne')))⟩⟩
 let e:=mk g id (fun _ h=>s2_f h) (fun _ h=>h) (fun _ _ _ _ h=>h) (fun A E=>⟨A,E,s2_a⟩) fun A E=>⟨
  A,E,s2_a⟩;let F:s2_bU g:=⟨fun x y c H=>by
  let⟨C,d⟩:=q x c;let⟨I,b⟩:=q y (c.trans_le H);let a:p y≤p x:=s2_h fun l=>by
   nlinarith[N C.le I.le l,o _ C]
  simp only[g,orliczToGrowth,s2_f c,s2_f (c.trans_le H)];exact⟨s2_T C,s2_bR I a,by
   rw[mul_one_div,div_div,div_le_div_iff₀ I (s2_j c C),one_mul];exact le_of_mul_le_mul_right ((s2_i
    (Q I.le C.le a) (s2_j c C).le).trans_eq (by dsimp[G]at d b;linarith)) (n _ I)⟩,e.1,e.2⟩
 let a:=mk (s2_aJ g) ϕ (fun s i=>by
  let⟨j,m⟩:=q s i;dsimp[g,s2_aJ,dualGrowth,orliczToGrowth];rw[s2_f i,s2_cz,div_one,eq_div_iff
   (n _ j).ne',s2_A];exact m)
  n Q (fun A _=>
  let⟨M,R⟩:=(s2_ct.mp D) A;⟨max M 1,s2_an.trans_le s2_aM,R _ s2_aN⟩)
  fun A E=>let⟨d,J,b⟩:=(s2_cZ.mp ct) 0 s2_dg A E;let h:=s2_aW J;⟨d/2,h,by
   simpa[s2_av,L,s2_L (n _ h)]using(b _ h.le (by rw[s2_av,sub_zero,s2_L h];exact s2_bE J)).le⟩
 let K:IsBiHalfLineGrowth g:=⟨F,fun x y c H=>(s2_c9 (s2_ah F (c.trans_le H))).2 x y c H s2_a,a.1,
  a.2⟩;let Y:s2_aX g=Φ:=funext fun u=>hF u▸s2_r (s2_z u) fun w w0 _=>if z:0<w then by
  let⟨Z,m⟩:=(s2_bX F).1 w z;let⟨j,O⟩:=q _ Z;dsimp[g,orliczToGrowth]at m;rw[s2_f Z,mul_one_div,
   div_eq_one_iff_eq j.ne']at m;rw[s2_t z.not_ge,eq_comm,eq_div_iff (s2_j z Z).ne'];rw[<-m]at O;
    linarith
  else by simp[s2_m (s2_h z) w0,L]
 exact⟨K,congrFun Y,fun v=>Y▸(s2_c8 K v).symm,fun t k ht=>(s2_dc t g (s2_ah F ht)).2.2.1 k,fun k=>
  Y▸(halfLineGowersSpace_and_fenchel_duality.1 g F).2 k⟩

/-! ### Section 4: Polytope Complexity Dichotomy of Gowers ST-Balls (Section 7(C)) -/

private theorem s3_ab {a b : ℝ} (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h
private theorem s3_m {a : ℕ} (h : 0 < a) : (0 : ℝ) < a := Nat.cast_pos.mpr h
private theorem s3_r {a b x : ℕ} (h : x ∈ Finset.Ico a b) : a ≤ x ∧ x < b := Finset.mem_Ico.mp h
private theorem s3_C {a x : ℕ} (h : x ∈ Finset.range a) : x < a := Finset.mem_range.mp h
private theorem s3_z {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ b := Nat.cast_le.mpr h
private theorem s3_g {n a b : ℕ} {u : a < n} {v : b < n} (h : a ≤ b) :
 (⟨a, u⟩ : Fin n) ≤ ⟨b, v⟩ := Fin.mk_le_mk.mpr h
private theorem s3_M {a : ℕ} (h : a ≠ 0) : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
private theorem s3_l {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : c * a ≤ c * b :=
 mul_le_mul_of_nonneg_left h p
private theorem s3_s {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a * c ≤ b * c :=
 mul_le_mul_of_nonneg_right h p
private theorem s3_h {A : Type*} {s : Finset A} {f g : A → ℝ} (h : ∀ x ∈ s, f x = g x) :
 ∑ x ∈ s, f x = ∑ x ∈ s, g x := Finset.sum_congr rfl h
private def s3_a {n} (x y : Fin n → ℝ) : ℝ := ∑ i, x i * y i
private theorem s3_n {n} (x y : Fin n → ℝ) : s3_a x y = s3_a y x := s3_h fun _ _ =>
 mul_comm _ _
private theorem s3_R {n} (x y z : Fin n → ℝ) : s3_a (x + y) z = s3_a x z + s3_a y z := by
 simp only [s3_a, Pi.add_apply, add_mul, Finset.sum_add_distrib]
private theorem s3_aC {n} (x y z : Fin n → ℝ) : s3_a (x - y) z = s3_a x z - s3_a y z := by
 simp only [s3_a, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
private theorem s3_v {n} (c : ℝ) (x y : Fin n → ℝ) : s3_a (c • x) y = c * s3_a x y := by
 simp only [s3_a, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
private theorem s3_o {n} (w : STWord n) : 1 ≤ n := (stNorm_isOneSymmetricNorm w).1
private theorem s3_e {n} (w : STWord n) : IsOneSymmetricNorm n (stNorm w) :=
 (stNorm_isOneSymmetricNorm w).2
private theorem s3_A : ∀ {n} (w : STWord n), w.dual.dual = w
 | _, .base => rfl | _, .stepT u => congrArg STWord.stepT (s3_A u)
 | _, .stepS u => congrArg STWord.stepS (s3_A u)
private noncomputable def s3_W {T : Type*} [Finite T] (f : T → T) (h : Function.Injective f) :
 Equiv.Perm T := Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)
private noncomputable def s3_c (k : ℕ) : ℝ := Real.sqrt k
private theorem s3_t (k : ℕ) : 0 ≤ s3_c k := Real.sqrt_nonneg k
private theorem s3_X {a b} (h : a ≤ b) : s3_c a ≤ s3_c b := Real.sqrt_le_sqrt (s3_z h)
private theorem s3_J {P : ℕ → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ j < k, ¬ P j := by
 classical exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min h⟩
private theorem s3_aE {n p q} (h : q ≤ n) : (Finset.univ.filter fun j : Fin n => p ≤ j.1 ∧ j.1 <
 q).card = q - p := (Finset.card_bij (fun j _ => j.1) (fun _ m => Finset.mem_Ico.mpr
  (Finset.mem_filter.mp m).2) (fun _ _ _ _ => Fin.ext) fun t m => ⟨⟨t, (Finset.mem_Ico.mp
   m).2.trans_le h⟩,
    by simpa using s3_r m, rfl⟩).trans (Nat.card_Ico p q)
private theorem s3_ak {I T : Type*} (s : Finset I) (t : I → Set T) : (⋃ i ∈ s, t i).ncard ≤ ∑ i ∈ s,
 (t i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h i =>
   rw [Finset.set_biUnion_insert, Finset.sum_insert h]
   exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left i _)
private theorem s3_Y {A B : Type*} {s : Set A} {t : Set B} {f : A → B} {m} (a : s.Finite) (c :
 s.ncard ≤ m) (h : t ⊆ f '' s) : t.Finite ∧ t.ncard ≤ m := ⟨(a.image f).subset h,
  (Set.ncard_le_ncard h (a.image f)).trans ((Set.ncard_image_le a).trans c)⟩
private def s3_D {n} (j k : Fin (n + 1)) (h : k ≠ j) : Fin n := if g : k.1 < j.1
 then ⟨k.1, Nat.lt_of_lt_of_le g (Nat.le_of_lt_succ j.2)⟩
 else ⟨k.1 - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero fun e => h (Fin.ext (e.trans
  (Nat.eq_zero_of_le_zero (e ▸ not_lt.mp g)).symm))) k.2⟩
private theorem s3_S {n} (j k : Fin (n + 1)) (h : k ≠ j) : j.succAbove (s3_D j k h) = k := by
 unfold s3_D; split_ifs with g; · exact Fin.succAbove_of_castSucc_lt j _ (Fin.lt_def.mpr g)
 have : j.1 < k.1 := lt_of_le_of_ne (not_lt.mp g) fun e => h (Fin.ext e.symm)
 exact (Fin.succAbove_of_le_castSucc j _ (s3_g (by change j.1 ≤ k.1 - 1; omega))).trans
  (Fin.ext (by change k.1 - 1 + 1 = k.1; omega))
private theorem s3_N {n} {K : Set (Fin n → ℝ)} {x d : Fin n → ℝ} {e : ℝ} (b : x ∈ K.extremePoints ℝ)
 (a : 0 < e) (m : ∀ s, |s| ≤ e → x + s • d ∈ K) : d = 0 := (smul_eq_zero.mp <| funext fun i => by
   have h := congrFun (b.2 (m e (abs_of_pos a).le) (m (-e) (by simp [abs_of_pos a])) ⟨2⁻¹, 2⁻¹,
    by norm_num, by norm_num, by norm_num, by ext; simp; ring⟩) i
   simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h ⊢
   linarith).resolve_left a.ne'
private theorem s3_Z {n} (w : STWord n) (p : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : stNorm w (fun i
 => x (p i)) = stNorm w x := by
  simpa using (s3_e w).2.2.2.2.2 x (fun _ => 1) p fun _ => by simp
private theorem s3_al {n} {N : (Fin n → ℝ) → ℝ} (h : IsOneSymmetricNorm n N) (x : Fin n → ℝ) : N (|x
 ·|) = N x := by
  convert h.2.2.2.2.2 x (fun i => if 0 ≤ x i then 1 else -1) (.refl _) (fun _ =>
   by split_ifs <;> simp) with i
  split_ifs with g <;> simp [abs_of_nonneg, abs_of_neg, g, not_le.mp]
private theorem s3_E {n} {N : (Fin n → ℝ) → ℝ} (a : IsOneSymmetricNorm n N) {x y : Fin n → ℝ} (b : ∀
 i, |x i| ≤ |y i|) : N x ≤ N y := by
  suffices ∀ (s : Finset (Fin n)) (u : Fin n → ℝ), (∀ i, |u i| ≤ |y i|) → (∀ i ∉ s, u i = y i) → N u
   ≤ N y from this Finset.univ x b fun _ h => by simp at h
  intro s; induction s using Finset.induction_on with
  | empty => exact fun u _ e => by rw [funext fun i => e i (by simp)]
  | insert k s _ d =>
   intro u l e; let w := Function.update u k (y k)
   refine le_trans ?_ (d w (fun i => by by_cases h : i = k <;> simp [w, h, l]) fun i h => by
    by_cases g : i = k <;> [simp [w, g]; simp [w, g, e i (by simp [g, h])]])
   refine if z : y k = 0 then (congrArg N <| funext fun i => by
    by_cases h : i = k <;> simp [w, h, z, show u k = 0 by simpa [z] using l k]).le
    else ?_
   let c := u k / y k; let v : Fin n → ℝ := fun i => (if i = k then -1 else 1) * w i
   rcases abs_le.mp ((abs_div _ _).trans_le ((div_le_one (abs_pos.mpr z)).mpr (l k)) : |c| ≤ 1)
    with ⟨_, _⟩
   rw [show u = ((1 + c) / 2) • w + ((1 - c) / 2) • v from funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, v, c]; by_cases h : i = k
    · subst h; simp only [↓reduceIte, Function.update_self]; field_simp; ring
    · simp only [if_neg h, Function.update_of_ne h]; ring]
   have f : N v = N w := a.2.2.2.2.2 w _ (.refl _) fun _ => by split_ifs <;> simp
   refine (a.2.2.2.1 _ _).trans ?_
   rw [a.2.2.1, a.2.2.1, f, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
private theorem s3_ac {n} {N : (Fin n → ℝ) → ℝ} (h : IsOneSymmetricNorm n N) (x : Fin n → ℝ) (i :
 Fin
 n) : |x i| ≤ N x := by
  have q := s3_E h (x := x i • Pi.single i 1) (y := x) fun k => by by_cases e : k = i <;> simp [e]
  rwa [h.2.2.1, h.2.2.2.2.1 i, mul_one] at q
private theorem s3_0 {n} (w : STWord n) (x y : Fin n → ℝ) : s3_a x y ≤ stNorm w x * stNorm w.dual y
 := by
  have s := s3_e w; rcases (s.1 x).eq_or_lt with z | p
  · rw [← z, (s.2.1 x).mp z.symm]; simp [s3_a]
  · rw [mul_comm, ← div_le_iff₀ p, ← one_div_mul_eq_div, ← s3_v, ← (stNorm_dual_and_fundamental
     w).1]
    refine le_csSup ⟨∑ i, |y i|, ?_⟩ ⟨_,
     by rw [s.2.2.1, abs_of_pos (one_div_pos.mpr p), one_div_mul_cancel p.ne'], rfl⟩
    rintro _ ⟨u, h, rfl⟩; exact Finset.sum_le_sum fun i _ => (le_abs_self _).trans ((abs_mul _
     _).trans_le (mul_le_of_le_one_left (abs_nonneg _) ((s3_ac s u i).trans h)))
private theorem s3_aF {n} (w : STWord n) : (0 : Fin n → ℝ) ∈ stUnitBall w := (((s3_e w).2.1 0).mpr
 rfl).trans_le zero_le_one
private theorem s3_B {n} (w : STWord n) (x : Fin n → ℝ) {c : ℝ} (h : ∀ y ∈ stUnitBall w.dual, s3_a x
 y ≤ c) : stNorm w x ≤ c := by
  rw [← s3_A w, ← (stNorm_dual_and_fundamental w.dual).1]
  exact csSup_le ⟨0, 0, s3_aF _, by simp⟩ fun _ ⟨y, m, e⟩ => e ▸ (s3_n y x).trans_le (h y
   (by simpa [stUnitBall, s3_A] using m))
private theorem s3_w {n} (w : STWord n) (x : Fin n → ℝ) : x ∈ stUnitBall w ↔ ∀ y ∈ stUnitBall
 w.dual, s3_a x y ≤ 1 := ⟨fun h y m => (s3_0 w x y).trans (mul_le_one₀ h ((s3_e w.dual).1 y) m),
  s3_B w x⟩
private theorem s3_am {n} (w : STWord n) : Convex ℝ (stUnitBall w) := fun x b y a _ _ _ _ _ => s3_B
 w _ fun z h => by
  rw [s3_R, s3_v, s3_v]; nlinarith [(s3_w w x).mp b z h, (s3_w w y).mp a z h]
private theorem s3_aG {n} (w : STWord n) {e : Fin n → ℝ} (d : ∀ i, |e i| = 1) (p : Equiv.Perm (Fin
 n)) {x : Fin n → ℝ} (f : x ∈ stVertices w) : (fun i => e i * x (p i)) ∈ stVertices w := by
  have q : ∀ i, e i * e i = 1 := fun i => by rw [← sq, ← sq_abs, d i, one_pow]
  let g : (Fin n → ℝ) → Fin n → ℝ := fun u j => e (p.symm j) * u (p.symm j)
  have m : ∀ {u}, u ∈ stUnitBall w → g u ∈ stUnitBall w := fun h => ((s3_e w).2.2.2.2.2 _ _ p.symm
   fun _ => d _).trans_le h
  refine ⟨((s3_e w).2.2.2.2.2 x e p d).trans_le f.1, fun y l z k ⟨a, b, s, o, t, c⟩ => funext fun i
   => ?_⟩
  have h := congrFun (f.2 (m l) (m k) ⟨a, b, s, o, t, funext fun j => by
   have r := congrFun c (p.symm j)
   simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at r ⊢
   linear_combination e (p.symm j) * r + x j * q (p.symm j)⟩) (p i)
  simp only [g, Equiv.symm_apply_apply] at h; linear_combination e i * h - y i * q i
private theorem s3_x {n} {N : (Fin n → ℝ) → ℝ} (c : ℝ) (x : Fin (n + 1) → ℝ) : opT N x ≤ c ↔ ∀ j :
 Fin (n + 1), N (fun i => x (j.succAbove i)) ≤ c :=
  have f : {r | ∃ j : Fin (n + 1), r = N (x <| j.succAbove ·)}.Finite := (Set.finite_range fun j :
   Fin (n + 1) => N (x <| j.succAbove ·)).subset fun _ ⟨j, e⟩ => ⟨j, e.symm⟩
  ⟨fun h j => (le_csSup f.bddAbove ⟨j, rfl⟩).trans h, fun h => csSup_le ⟨_, 0, rfl⟩ fun _ ⟨j, e⟩ =>
   e ▸ h j⟩
private theorem s3_1 {n} {N : (Fin n → ℝ) → ℝ} (c : IsOneSymmetricNorm n N) {x : Fin (n + 1) → ℝ} (a
 : ∀ j, 0 ≤ x j) (b : Antitone x) : opT N x = N (fun i => x i.castSucc) := le_antisymm ((s3_x _
  x).mpr fun j => s3_E c fun i => by
   rw [abs_of_nonneg (a _), abs_of_nonneg (a _)]; exact b (if h : i.castSucc < j
    then (Fin.succAbove_of_castSucc_lt _ _ h).ge
    else (Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)).symm ▸ i.castSucc_le_succ))
   (by simpa only [Fin.succAbove_last] using (s3_x (opT N x) x).mp le_rfl (.last n))
private theorem s3_ad {n} (x : Fin n → ℝ) : (∀ i, 0 ≤ descRearr x i) ∧ Antitone (descRearr x) ∧ ∃ p
 :
 Equiv.Perm (Fin n), ∀ i, descRearr x i = |x (p i)| := by
  let l := (List.finRange n).mergeSort fun i j => |x i| ≥ |x j|
  have c : l.length = n := by simp [l]
  have f : l.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => l[i.1]'(i.2.trans_eq c.symm))
   (Finite.injective_iff_bijective.mp fun _ _ e => Fin.ext (f.getElem_inj_iff.mp e))
  have w := List.pairwise_iff_getElem.mp (List.pairwise_mergeSort' (fun a b : Fin n =>
   |x a| ≥ |x b|) (List.finRange n))
  have a : Antitone fun i => |x (p i)| := fun i j h => h.eq_or_lt.elim (by rintro rfl; rfl) fun g =>
   by simpa [p] using w i.1 j.1 (i.2.trans_eq c.symm) (j.2.trans_eq c.symm) g
  have e : (List.ofFn (|x ·|)).mergeSort (· ≥ ·) = l.map (|x ·|) := ((List.mergeSort_perm _ _).trans
   (by rw [List.ofFn_eq_map]; exact
    ((List.mergeSort_perm _ _).map _).symm)).eq_of_pairwise (fun _ _ _ _ => flip le_antisymm)
    (List.pairwise_mergeSort' (· ≥ ·) _) (List.pairwise_iff_getElem.mpr fun i j u v h => by
     simp only [List.length_map, c] at u v
     simpa [p] using a (a := ⟨i, u⟩) (b := ⟨j, v⟩) (s3_g h.le))
  have d : ∀ i, descRearr x i = |x (p i)| := fun i => by simp [descRearr, e, c, p]
  exact ⟨fun i => d i ▸ abs_nonneg _, fun _ _ h => by simpa only [d] using a h, p, d⟩
private theorem s3_aH {n} {x : Fin n → ℝ} (b : ∀ i, 0 ≤ x i) (a : Antitone x) : descRearr x = x :=
 funext fun i => by
  simp only [descRearr, show (|x ·|) = x from funext fun j => abs_of_nonneg (b j)]
  rw [List.mergeSort_of_pairwise (List.pairwise_iff_getElem.mpr fun _ _ _ _ h => by
   simpa using a (s3_g h.le))]; simp
private def s3_d {n} (j : Fin (n + 1)) (z : Fin n → ℝ) : Fin (n + 1) → ℝ := j.insertNth (α := fun _
 => ℝ) 0 z
private theorem s3_2 {n} (j : Fin (n + 1)) (z : Fin n → ℝ) (y : Fin (n + 1) → ℝ) : s3_a (s3_d j z) y
 = s3_a z (fun i => y (j.succAbove i)) := by
  simp [s3_a, s3_d, Fin.sum_univ_succAbove _ j]
private theorem s3_3 {n} (w : STWord n) (j : Fin (n + 1)) (z : Fin n → ℝ) : stNorm (.stepT w) (s3_d
 j z) = stNorm w z := le_antisymm ((s3_x _ _).mpr fun k => if e : k = j
  then by subst e; simp [s3_d] else by
   let f : Fin n → Fin n := fun i => if h : k.succAbove i = j
    then s3_D j k e else s3_D j (k.succAbove i) h
   refine (s3_E (s3_e w) fun i => ?_).trans (s3_Z w (s3_W f (fun a b q => by
    have h := congrArg j.succAbove q; dsimp only [f] at h
    split_ifs at h with u v v <;> simp only [s3_S] at h
    · exact Fin.succAbove_right_injective (u.trans v.symm)
    · exact absurd h (k.succAbove_ne b).symm
    · exact absurd h.symm (k.succAbove_ne a).symm
    · exact Fin.succAbove_right_injective h)) z).le
   by_cases h : k.succAbove i = j; · simp [h, s3_d]
   change _ ≤ |z (f i)|; conv_lhs => rw [← s3_S j _ h]
   simp [s3_d, f, dif_neg h])
   (by simpa [s3_d] using (s3_x (stNorm (.stepT w) _) (s3_d j z)).mp le_rfl j)
private theorem s3_4 {n} (w : STWord n) (j : Fin (n + 1)) (z : Fin n → ℝ) : stNorm (.stepS w) (s3_d
 j z) = stNorm w z := le_antisymm (s3_B _ _ fun y h => (s3_2 j z y).trans_le ((s3_0 w z _).trans
   (mul_le_of_le_one_right ((s3_e w).1 z) ((s3_x 1 y).mp h j)))) (s3_B _ _ fun u h => (show s3_a z u
   = s3_a (s3_d j z) (s3_d j u) by
    rw [s3_2]; simp [s3_a, s3_d]).trans_le ((s3_0 (.stepS w) _ _).trans (mul_le_of_le_one_right
     ((s3_e _).1 _) ((s3_3 w.dual j u).trans_le h))))
private theorem s3_an {T : Type*} {B : Set T} (c : B.Finite) (g m : T → ℝ) (f : ∀ a ∈ B, 0 < g a) :
 ∃ e, 0 < e ∧ ∀ a ∈ B, e * |m a| ≤ g a := by
  classical
  refine if h : c.toFinset.Nonempty then ?_
   else ⟨1, one_pos, fun a m => absurd ⟨a, c.mem_toFinset.mpr m⟩ h⟩
  rcases c.toFinset.exists_min_image (fun a => g a / (|m a| + 1)) h with ⟨a, i, l⟩
  refine ⟨_, div_pos (f a (c.mem_toFinset.mp i)) (by positivity), fun b d =>
   (s3_s (l b (c.mem_toFinset.mpr d)) (abs_nonneg _)).trans ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [f b d]
private theorem s3_aI {n} {E : Set (Fin n → ℝ)} (e : E.Finite) {x : Fin n → ℝ} (d : x ∉ convexHull ℝ
 E) : ∃ (f : (Fin n → ℝ) →L[ℝ] ℝ) (r : ℝ), f x < r ∧ ∀ y ∈ convexHull ℝ E, r < f y := by
  rcases geometric_hahn_banach_compact_closed (convex_singleton x) isCompact_singleton
   (convex_convexHull ℝ E) (Set.Finite.isCompact_convexHull (𝕜 := ℝ) e).isClosed
   (Set.disjoint_singleton_left.mpr d) with ⟨f, _, r, a, b, c⟩
  exact ⟨f, r, (a x rfl).trans b, c⟩
private theorem s3_ae {n} (x : Fin n → ℝ) : Convex ℝ {y | s3_a x y ≤ 1} := fun p b q a _ _ _ _ _ =>
 by
  change s3_a x _ ≤ 1 at b a ⊢; rw [s3_n, s3_R, s3_v, s3_v, s3_n p, s3_n q]; nlinarith
private theorem s3_a7 {n} {A : Set (Fin n → ℝ)} (G : A.Finite) (Q : ∀ x, (∀ a ∈ A, s3_a x a ≤ 1) → ∀
 i, |x i| ≤ 1) : ({x | ∀ a ∈ A, s3_a x a ≤ 1}.extremePoints ℝ).Finite ∧ convexHull ℝ ({x | ∀ a ∈ A,
 s3_a x a ≤ 1}.extremePoints ℝ) = {x | ∀ a ∈ A, s3_a x a ≤ 1} := by
  let K := {x | ∀ a ∈ A, s3_a x a ≤ 1}; let g := fun x => {a ∈ A | s3_a x a = 1}
  have E : (K.extremePoints ℝ).Finite := (G.powerset.subset (Set.image_subset_iff.mpr fun _ _ _ h =>
   h.1)).of_finite_image (f := g) fun x k z _ e => by
    rcases s3_an (G.sdiff (t := g x)) (1 - s3_a x ·) (s3_a (x - z)) fun a ⟨p, q⟩ => sub_pos.mpr
     (lt_of_le_of_ne (k.1 a p) (q ⟨p, ·⟩)) with ⟨t, I, l⟩
    exact sub_eq_zero.mp <| s3_N k I fun s h a p => by
     rw [s3_R, s3_v]; by_cases q : s3_a x a = 1
     · rw [s3_aC, q, (show a ∈ g z from e ▸ ⟨p, q⟩).2]; linarith
     · linarith [l a ⟨p, (q ·.2)⟩, (le_abs_self (s * s3_a (x - z) a)).trans ((abs_mul _ _).le.trans
        (s3_s h (abs_nonneg _)))]
  refine ⟨E, Set.Subset.antisymm (convexHull_min extremePoints_subset fun x k y J _ _ _ _ _ a m =>
   by rw [s3_R, s3_v, s3_v]; nlinarith [k a m, J a m]) fun x k => by_contra fun L => ?_⟩
  rcases s3_aI E L with ⟨f, r, fx, R⟩
  have F : IsCompact K := (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (-1 : ℝ)) (b :=
   1)).of_isClosed_subset ((show K = ⋂ a ∈ A, {z
    | s3_a z a ≤ 1} by ext; simp [K]) ▸ isClosed_biInter fun _ _ =>
     isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
      continuous_const)
    fun z h i _ => abs_le.mp (Q z h i)
  rcases F.exists_isMinOn ⟨x, k⟩ f.continuous.continuousOn with ⟨m, M, o⟩
  rcases (F.inter_right (isClosed_eq f.continuous continuous_const)).exists_isMaxOn ⟨m, M, rfl⟩
   (show Continuous fun z : Fin n → ℝ => ∑ i, z i ^ 2 from continuous_finsetSum _ fun i _ =>
    (continuous_apply i).pow 2).continuousOn
   with ⟨e, ⟨N, H⟩, B⟩
  change f e = f m at H
  have S : e ∈ K.extremePoints ℝ := ⟨N, fun u D v C ⟨c, d, P, O, h1, w⟩ => funext fun i => by
   have fc : c * f u + d * f v = f m := by rw [← H, ← w, map_add, map_smul, map_smul]; rfl
   have fu : f m ≤ f u := o D; have fv : f m ≤ f v := o C
   have eq : c * d * ∑ j, (u j - v j) ^ 2 = c * ∑ j, u j ^ 2 + d * ∑ j, v j ^ 2 - ∑ j, e j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact s3_h fun j _ => by
     rw [← congrFun w j, show d = 1 - c by linarith]; simp; ring
   have dc : d = 1 - c := by linarith
   rw [dc] at fc eq
   have u2 : ∑ j, u j ^ 2 ≤ ∑ j, e j ^ 2 := B ⟨D, show f u = f m by nlinarith⟩
   have v2 : ∑ j, v j ^ 2 ≤ ∑ j, e j ^ 2 := B ⟨C, show f v = f m by nlinarith⟩
   have z := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j - v j)).mp (le_antisymm
    (not_lt.mp fun q => by
     linarith [mul_pos (dc ▸ mul_pos P O) q, s3_l u2 P.le, show (1 - c) * ∑ j, v j ^ 2 ≤
      ∑ j, e j ^ 2 - c * ∑ j, e j ^ 2 by convert s3_l v2 (dc ▸ O.le) using 1; ring])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) i (Finset.mem_univ i)
   have : c * u i + d * v i = e i := congrFun w i
   rwa [show v i = u i by linarith [sq_eq_zero_iff.mp z], ← add_mul, h1, one_mul] at this⟩
  linarith [R e (subset_convexHull ℝ _ S), show f m ≤ f x from o k]
private theorem s3_O {n} (w : STWord n) : (stVertices w).Finite ∧ convexHull ℝ (stVertices w) =
 stUnitBall w := by
  have d : ∀ {m} (v : STWord m) (A : Set (Fin m → ℝ)), A.Finite → {x
   | ∀ a ∈ A, s3_a x a ≤ 1} = stUnitBall v →
   (stVertices v).Finite ∧ convexHull ℝ (stVertices v) = stUnitBall v := fun v A f e => by
   have := s3_a7 f fun x h i => (s3_ac (s3_e v) x i).trans (show x ∈ stUnitBall v from e ▸ h)
   unfold stVertices; rwa [← e]
  have vT : ∀ {m} (u : STWord m), (stVertices u.dual).Finite → convexHull ℝ (stVertices u.dual) =
   stUnitBall u.dual → (stVertices (.stepT u)).Finite ∧ convexHull ℝ (stVertices (.stepT u)) =
   stUnitBall (.stepT u) := fun u o k => d (.stepT u) _ (Set.finite_iUnion fun j => o.image (s3_d
   j)) <| Set.ext fun x => ⟨fun h => (s3_x 1 x).mpr fun j => s3_B u _ (k ▸ convexHull_min (fun y m
    => by
     change s3_a _ y ≤ 1; rw [s3_n, ← s3_2, s3_n]
     exact h _ (Set.mem_iUnion.mpr ⟨j, y, m, rfl⟩)) (s3_ae _)),
     fun h _ a => by
      rcases Set.mem_iUnion.mp a with ⟨j, y, m, rfl⟩; rw [s3_n, s3_2, s3_n]
      exact (s3_w u _).mp ((s3_x 1 x).mp h j) y m.1⟩
  induction n with
  | zero => exact absurd (s3_o w) (by omega)
  | succ _ c =>
   cases w with
   | base =>
    refine d .base {fun _ => 1, fun _ => -1} ((Set.finite_singleton _).insert _) (Set.ext ?_)
    intro x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
     forall_eq_or_imp, forall_eq, s3_a, Fin.sum_univ_one, mul_neg, mul_one, stUnitBall, stNorm,
      abs_le]
    exact ⟨fun ⟨a, b⟩ => ⟨by linarith, a⟩, fun ⟨a, b⟩ => ⟨b, by linarith⟩⟩
   | stepT u => exact vT u (c u.dual).1 (c u.dual).2
   | stepS u =>
    rcases vT u.dual (by rw [s3_A]; exact (c u).1) (by rw [s3_A]; exact (c u).2) with ⟨f, l⟩
    exact d (.stepS u) _ f <| Set.ext fun x => ⟨fun g => s3_B _ x (l ▸ convexHull_min g (s3_ae x)),
      fun g a h => (s3_w (.stepS u) x).mp g a h.1⟩
private theorem s3_aJ {n} (w : STWord n) : stVertices (.stepS w) ⊆ ⋃ j, s3_d j '' stVertices w := by
 rcases s3_O w with ⟨y, g⟩; let E := ⋃ j, s3_d j '' stVertices w
 suffices stUnitBall (.stepS w) = convexHull ℝ E by
  unfold stVertices; rw [this]; exact extremePoints_convexHull_subset
 refine Set.Subset.antisymm (fun x l => by_contra fun p => ?_) (convexHull_min
  (by rintro _ ⟨_, ⟨j, rfl⟩, v, m, rfl⟩; exact (s3_4 w j v).trans_le m.1) (s3_am _))
 rcases s3_aI (Set.finite_iUnion fun j => y.image (s3_d j)) p with ⟨f, r, fx, h⟩
 have i : s3_d (0 : Fin (n + 1)) 0 ∈ convexHull ℝ E := convexHull_min (s := stVertices w) (t := {z
  | s3_d (0 : Fin (n + 1)) z ∈ convexHull ℝ E})
   (fun v m => subset_convexHull ℝ E (Set.mem_iUnion.mpr ⟨0, v, m, rfl⟩)) (fun a C b B c d A e D =>
   show s3_d (0 : Fin (n + 1)) (c • a + d • b) ∈ convexHull ℝ E by
    rw [show s3_d (0 : Fin (n + 1)) (c • a + d • b) = c • s3_d 0 a + d • s3_d 0 b from funext
     (Fin.cases (by simp [s3_d]) fun _ => rfl)]
    exact convex_convexHull ℝ E C B A e D) (g.symm ▸ s3_aF w)
 rw [show s3_d (0 : Fin (n + 1)) 0 = 0 from funext (Fin.cases rfl fun _ => rfl)] at i
 have u : 0 < -r := by linarith [show r < 0 by simpa using h 0 i]
 have e : ∀ z, s3_a z (fun k => -f (Pi.single k 1) / -r) = -f z / -r := fun z => by
  conv_rhs => rw [show z = ∑ k, z k • Pi.single k (1 : ℝ) by
   ext; simp [Finset.sum_apply, Pi.single_apply], map_sum, ← Finset.sum_neg_distrib,
   Finset.sum_div]
  exact s3_h fun _ _ => by rw [map_smul, smul_eq_mul]; ring
 linarith [(s3_w w.stepS x).mp l _ ((s3_x 1 _).mpr fun j => s3_B w.dual _ fun q o => convexHull_min
  (fun v m => show s3_a _ v ≤ 1 by
   rw [s3_n, ← s3_2, e, div_le_one u]
   linarith [h _ (subset_convexHull ℝ E (Set.mem_iUnion.mpr ⟨j, v, m, rfl⟩))])
   (s3_ae _) (by rw [g]; simpa only [stUnitBall, s3_A] using o)),
  e x, (one_lt_div u).mpr (by linarith : -r < -f x)]
private theorem s3_ao {n} (w : STWord n) {x : Fin (n + 1) → ℝ} {g : ℝ} (a : ∀ j, 0 ≤ x j) (b :
 Antitone x) (c : ∑ i : Fin n, max (x i.castSucc) g = ∑ j, x j) : stNorm (.stepS w) x = stNorm w
 (fun i => max (x i.castSucc) g) := by
  rcases opS_eq_waterFill (s3_o w) (s3_e w) x with ⟨o, _, s⟩
  have f : ∀ i, waterFill x i = max (x i.castSucc) (waterFillLevel x) := fun i => by
   simp [waterFill, s3_aH a b]
  have e : ∑ i : Fin n, max (x i.castSucc) (waterFillLevel x) = ∑ i : Fin n, max (x i.castSucc) g :=
   by
   simp only [← f, s, abs_of_nonneg (a _), c]
  exact o.trans <| congrArg _ <| funext fun i => (f i).trans <| (le_total (waterFillLevel x) g).elim
   (fun h => (Finset.sum_eq_sum_iff_of_le fun _ _ => max_le_max_left _ h).mp e i (by simp)) fun h =>
   ((Finset.sum_eq_sum_iff_of_le fun _ _ => max_le_max_left _ h).mp e.symm i (by simp)).symm

/-- Every discrete Gowers ST-ball `B_w` is a centrally symmetric convex polytope whose facets are
in exact polar bijection with the vertices of `B_{w.dual}`, and `v(B_{S(w)}) ≤ (n + 1) v(B_w)`. -/
theorem stUnitBall_polytope_and_facet_duality {n : ℕ} (w : STWord n) :
    (stVertices w).Finite ∧
    (stFacets w).Finite ∧
    convexHull ℝ (stVertices w) = stUnitBall w ∧
    (stFacets w).ncard = (stVertices w.dual).ncard ∧
    (stVertices (STWord.stepS w)).ncard ≤ (n + 1) * (stVertices w).ncard := by
 have b : Set.BijOn (fun y => {x ∈ stUnitBall w | s3_a x y = 1})
  (stVertices w.dual) (stFacets w) := by
  let P := fun y => {x ∈ stUnitBall w | s3_a x y = 1}
  rcases s3_O w with ⟨K, J⟩; rcases s3_O w.dual with ⟨_, L⟩
  have fl : ∀ y ∈ stVertices w.dual, ∀ u, (∀ v ∈ stVertices w, s3_a v y = 1 → s3_a v u = 0) → u = 0
   := fun y b u o => by
   rcases s3_an (K.subset fun _ (h : _ ∧ s3_a _ y ≠ 1) => h.1) (1 - s3_a · y) (s3_a · u) fun v ⟨m,
    e⟩ => sub_pos.mpr (lt_of_le_of_ne ((s3_w w v).mp m.1 y b.1) e) with ⟨r, G, l⟩
   exact s3_N b G fun s h => s3_B _ _ fun _ q => convexHull_min (fun v m => by
    change s3_a _ v ≤ 1; rw [s3_R, s3_v, s3_n y, s3_n u]; by_cases e : s3_a v y = 1
    · simp [o v m e, e]
    · linarith [l v ⟨m, e⟩, (le_abs_self (s * s3_a v u)).trans ((abs_mul _ _).le.trans
       (s3_s h (abs_nonneg _)))]) (s3_ae _) (by rwa [J, ← s3_A w])
  have B : ∀ y ∈ stVertices w.dual, ∀ z, P y ⊆ P z → z = y := fun y b z s => sub_eq_zero.mp <| fl y
   b _ fun v m e => by rw [s3_n, s3_aC, s3_n z, (s ⟨m.1, e⟩).2, s3_n y, e, sub_self]
  have mp : Set.MapsTo P (stVertices w.dual) (stFacets w) := fun y b =>
   ⟨⟨Set.nonempty_iff_ne_empty.mpr fun e => (one_ne_zero (α := ℝ)) <| by
    simpa using congrFun (fl y b (Pi.single ⟨0, s3_o w⟩ 1) fun v m h => (Set.notMem_empty v (e ▸
     ⟨m.1, h⟩)).elim) ⟨0, s3_o w⟩,
    y, fun x h => (s3_w w x).mp h y b.1, rfl⟩,
    by rintro _ ⟨_, z, _, rfl⟩ s; exact congrArg P (B y b z s).symm⟩
  refine ⟨mp, fun a M _ _ e => (B a M _ e.subset).symm, ?_⟩; rintro _ ⟨⟨_, z, I, rfl⟩, H⟩
  have A : z ∈ convexHull ℝ (stVertices w.dual) := L.symm ▸ s3_B _ z fun x h => (s3_n z x).trans_le
   (I x (by simpa [stUnitBall, s3_A] using h))
  rw [convexHull_eq] at A; rcases A with ⟨_, t, c, f, D, C, k, N⟩
  have ⟨i, d, ci⟩ : ∃ i ∈ t, 0 < c i := by_contra fun h => by
   linarith [Finset.sum_eq_zero (s := t) (f := c) fun i m => le_antisymm (not_lt.mp (h ⟨i, m,
    ·⟩)) (D i m)]
  refine ⟨f i, k i d, (H _ (mp (k i d)).1 fun x ⟨p, E⟩ => ⟨p, le_antisymm ((s3_w w x).mp p _ (k i
   d).1) (not_lt.mp fun g => ?_)⟩).symm⟩
  have se : ∑ j ∈ t, c j * s3_a x (f j) = 1 := by
   rw [← E, ← show ∑ j ∈ t, c j • f j = z by simpa [t.centerMass_eq_of_sum_1 _ C] using N]
   simp only [s3_a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
   exact Finset.sum_comm
  have F : ∑ j ∈ t, c j * s3_a x (f j) < ∑ j ∈ t, c j * 1 := Finset.sum_lt_sum (fun j m =>
   s3_l ((s3_w w x).mp p _ (k j m).1) (D j m)) ⟨i, d, mul_lt_mul_of_pos_left g
   ci⟩
  simp only [mul_one, C] at F; linarith
 rcases s3_O w with ⟨f, h⟩; have e := b.image_eq
 refine ⟨f, e ▸ (s3_O w.dual).1.image _, h, e ▸ b.injOn.ncard_image, (Set.ncard_le_ncard (s3_aJ w)
  (Set.finite_iUnion fun j => f.image (s3_d j))).trans ?_⟩
 simpa using (s3_ak (Finset.univ : Finset (Fin (n + 1))) fun j => s3_d j '' stVertices w).trans
  (Finset.sum_le_sum fun _ _ => Set.ncard_image_le f)
private def s3_y {m n} (h : m = n) (x : Fin m → ℝ) : Fin n → ℝ := fun i => x (i.cast h.symm)
private theorem s3_aK : ∀ b {p q} {u : STWord p} {v : STWord q} (h : p = q), (∀ x, stNorm v (s3_y h
 x) = stNorm u x) → ∀ x, stNorm (iterT b v) (s3_y (congrArg (· + b) h) x) = stNorm (iterT b u) x
  | 0, _, _, _, _, _, e, x => e x
  | b + 1, _, _, _, _, rfl, e, x => congrFun (congrArg opT (funext (s3_aK b rfl e))) x
private theorem s3_ap : ∀ a {p q} {u : STWord p} {v : STWord q} (h : p = q), (∀ x, stNorm v (s3_y h
 x) = stNorm u x) → ∀ x, stNorm (iterS a v) (s3_y (congrArg (· + a) h) x) = stNorm (iterS a u) x
  | 0, _, _, _, _, _, e, x => e x
  | a + 1, _, _, _, _, rfl, e, x => congrFun (congrArg opS (funext (s3_ap a rfl e))) x
private theorem s3_af : ∀ {m} (b : ℕ) (u : STWord m), (iterT b u).dual = iterS b u.dual
 | _, 0, _ => rfl | _, b + 1, u => congrArg STWord.stepS (s3_af b u)
private theorem s3_5 : ∀ {m} (a : ℕ) (u : STWord m), (iterS a u).dual = iterT a u.dual
 | _, 0, _ => rfl | _, a + 1, u => congrArg STWord.stepT (s3_5 a u)
private theorem s3_u {n k} (h : k ≤ n) (x : Fin n → ℝ) (f : ℕ → ℝ) (e : ∀ i : Fin n, x i = f i.1) :
 ∑ i, x i = ∑ t ∈ Finset.range k, f t + ∑ t ∈ Finset.Ico k n, f t := (s3_h fun i _
  => e i).trans ((Fin.sum_univ_eq_sum_range f n).trans (Finset.sum_range_add_sum_Ico f h).symm)
private theorem s3_6 : ∀ {m} (b : ℕ) (w : STWord m) {x : Fin (m + b) → ℝ}, (∀ j, 0 ≤ x j) → Antitone
 x → stNorm (iterT b w) x = stNorm w fun i => x ⟨i.1, i.2.trans_le (m.le_add_right b)⟩
  | _, 0, _, _, _, _ => rfl
  | _, b + 1, w, _, z, a => (s3_1 (s3_e (iterT b w)) z a).trans
   (s3_6 b w (fun i => z i.castSucc) fun _ _ h => a h)
private theorem s3_ag : ∀ {m} (b : ℕ) (w : STWord m) {x : Fin (m + b) → ℝ} {c : ℝ}, (∀ j, 0 ≤ x j) →
 (∀ j : Fin (m + b), j.1 < m → c ≤ x j) → (∀ j : Fin (m + b), m ≤ j.1 → x j = c) → stNorm (iterT b
 w) x = stNorm w fun i => x ⟨i.1, i.2.trans_le (m.le_add_right b)⟩
  | _, 0, _, _, _, _, _, _ => rfl
  | m, b + 1, w, x, _, a, l, d => (le_antisymm
   ((s3_x (stNorm (iterT b w) fun i => x i.castSucc) x).mpr fun j => if k : j = .last (m + b)
    then by
     subst k; change stNorm _ (fun i => x ((Fin.last (m + b)).succAbove i)) ≤ _
     rw [Fin.succAbove_last]
    else by
     have n : j.1 < m + b := lt_of_le_of_ne (Nat.le_of_lt_succ j.2) (k <| Fin.ext ·)
     let f : Fin (m + b) → Fin (m + b) := fun i => if i.1 < j.1
      then i else if h : i.1 + 1 < m + b then ⟨i.1 + 1, h⟩ else ⟨j.1, n⟩
     refine (s3_E (s3_e (iterT b w)) fun i => ?_).trans (s3_Z _ (s3_W f (fun _ _ e => by
      dsimp only [f] at e; split_ifs at e <;> first | exact e |
       (have v := congrArg Fin.val e; dsimp only at v; exact Fin.ext (by omega))))
      fun i => x i.castSucc).le
     rw [abs_of_nonneg (a _), abs_of_nonneg (a _)]; change x (j.succAbove i) ≤ x (f i).castSucc
     by_cases p : i.1 < j.1
     · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr p)]; simp [f, p]
     · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp p))]
       by_cases q : i.1 + 1 < m + b; · simp only [f, if_neg p, dif_pos q]; rfl
       simp only [f, if_neg p, dif_neg q, d i.succ (by change m ≤ i.1 + 1; omega)]
       exact if g : j.1 < m then l _ g else (d _ (not_lt.mp g)).ge)
   (by
    have h := (s3_x (opT (stNorm (iterT b w)) x) x).mp le_rfl (.last (m + b))
    change stNorm _ (fun i => x ((Fin.last (m + b)).succAbove i)) ≤ _ at h
    rwa [Fin.succAbove_last] at h)).trans
   (s3_ag b w (fun i => a i.castSucc) (fun i => l i.castSucc) fun i => d i.castSucc)
private theorem s3_aq : ∀ {r} (a : ℕ) (w : STWord r) {x : Fin (r + a) → ℝ}, (∀ j, 0 ≤ x j) →
 Antitone x → ∃ g, 0 ≤ g ∧ (∑ i : Fin r, max (x ⟨i.1, i.2.trans_le (r.le_add_right a)⟩) g = ∑ j, x
 j) ∧ stNorm (iterS a w) x = stNorm w fun i => max (x ⟨i.1, i.2.trans_le (r.le_add_right a)⟩) g
  | _, 0, _, x, z, _ => ⟨0, le_refl 0, s3_h fun i _ => max_eq_left (z i),
   congrArg _ (funext fun i => (max_eq_left (z i)).symm)⟩
  | r, a + 1, w, x, z, b => by
   rcases opS_eq_waterFill (s3_o (iterS a w)) (s3_e (iterS a w)) x with ⟨o, g, s⟩
   have f : ∀ i, waterFill x i = max (x i.castSucc) (waterFillLevel x) := fun i => by
    simp [waterFill, s3_aH z b]
   rcases s3_aq a w (fun i => (f i).symm ▸ le_max_of_le_right g) (fun _ _ h =>
    by simp only [f]; exact max_le_max_right _ (b h)) with ⟨t, _, u, v⟩
   have m : ∀ i : Fin r, max (waterFill x ⟨i.1, i.2.trans_le (r.le_add_right a)⟩) t = max (x ⟨i.1,
    i.2.trans_le (r.le_add_right (a + 1))⟩) (max (waterFillLevel x) t) := fun i =>
    by rw [f, max_assoc]; rfl
   exact ⟨_, le_max_of_le_left g, (s3_h fun i _ => (m i).symm).trans (u.trans
    (s.trans (s3_h fun j _ => abs_of_nonneg (z j)))), o.trans (v.trans (congrArg _
    (funext m)))⟩
private def s3_b (r n : ℕ) (y : Fin r → ℝ) : Fin n → ℝ := fun j => if h : j.1 < r
 then y ⟨j.1, h⟩ else 0
private theorem s3_P {r} (y : Fin r → ℝ) : s3_b r r y = y := funext fun i => dif_pos i.2
private theorem s3_T {r n} (h : r ≤ n) (y : Fin r → ℝ) : s3_b r (n + 1) y = s3_d (.last n) (s3_b r n
 y) := funext (Fin.lastCases (by simp [s3_d, s3_b, Nat.not_lt.mpr h]) fun j => by
   rw [← congrFun Fin.succAbove_last j]; simp [s3_d, s3_b])
private theorem s3_ah {m} (u : STWord m) (c : ℕ) : ∀ k (y : Fin (m + c) → ℝ), stNorm (iterS (c + k)
 u) (s3_b (m + c) (m + (c + k)) y) = stNorm (iterS c u) y ∧ stNorm (iterT (c + k) u) (s3_b (m + c)
 (m + (c + k)) y) = stNorm (iterT c u) y
  | 0, y => ⟨congrArg _ (s3_P y), congrArg _ (s3_P y)⟩
  | k + 1, y =>
   have e := s3_T (show m + c ≤ m + (c + k) by omega) y
   ⟨(congrArg (stNorm (.stepS _)) e).trans ((s3_4 _ _ _).trans (s3_ah u c k y).1), (congrArg (stNorm
    (.stepT _)) e).trans ((s3_3 _ _ _).trans (s3_ah u c k y).2)⟩
private theorem s3_ar {r a b c d} (w : STWord r) (h : c ≤ a) (f : d ≤ b) (g : c = a ∨ d = 0) (y :
 Fin (r + c + d) → ℝ) : stNorm (iterT b (iterS a w)) (s3_b (r + c + d) (r + a + b) y) = stNorm
 (iterT d (iterS c w)) y := by
  rcases g with rfl | rfl
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le f; exact (s3_ah (iterS c w) d l y).2
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ∀ (m : ℕ) z, stNorm (iterT m (iterS (c + k) w)) (s3_b (r + (c + k)) (r + (c + k) + m)
     z) = stNorm (iterS (c + k) w) z := fun m => by
     induction m with
     | zero => exact fun z => congrArg _ (s3_P z)
     | succ m i => exact fun z => (congrArg (stNorm (.stepT _))
      (s3_T (Nat.le_add_right _ m) z)).trans ((s3_3 _ _ _).trans (i z))
    rw [show s3_b (r + c + 0) (r + (c + k) + b) y = s3_b (r + (c + k)) _ (s3_b (r + c) _ y) from
     by ext; simp only [s3_b]; split_ifs <;> first | rfl | omega, e, (s3_ah w c k y).1]
    rfl
private theorem s3_aL : ∀ {r} (a : ℕ) (w : STWord r) (z : Fin (r + a) → ℝ) (e : Fin r → Fin (r +
 a)), Function.Injective e → stNorm w (z <| e ·) ≤ stNorm (iterT a w) z
  | _, 0, w, z, e, h => (s3_Z w (s3_W e (h)) z).le
  | _, a + 1, w, z, e, c => by
   have ⟨j, b⟩ : ∃ j, ∀ i, e i ≠ j := by_contra fun h => by
    have := Fintype.card_le_of_surjective e fun j => by_contra fun g => h ⟨j, fun i f => g ⟨i, f⟩⟩
    simp at this
   refine le_trans ?_ ((s3_x (stNorm (iterT (a + 1) w) z) z).mp le_rfl j)
   have h := s3_aL a w (z <| j.succAbove ·) (fun i => s3_D j (e i) (b i)) fun _ _ q => c
    (by simpa [s3_S] using congrArg j.succAbove q)
   rwa [show (fun i => z (j.succAbove (s3_D j (e i) (b i)))) = (z <| e ·) from funext fun i =>
    congrArg z (s3_S j (e i) (b i))] at h
private theorem s3_aM {r} (w : STWord r) (a k : ℕ) (o : k ≤ r) {y : Fin r → ℝ} (I : y ∈ stUnitBall
 w) {g : ℝ} (_ : 0 ≤ g) (J : ∀ i : Fin r, k ≤ i.1 → y i = g) {u : Fin (r + a) → ℝ} (H : ∀ j : Fin
 (r + a), ∀ h : j.1 < k, u j = y ⟨j.1, h.trans_le o⟩) (G : ∀ j : Fin (r + a), k ≤ j.1 → 0 ≤ u j ∧ u
 j ≤ g) (E : ∑ t ∈ Finset.Ico k (r + a), (if h : t < r + a then u ⟨t, h⟩ else 0) = ((r - k : ℕ) : ℝ)
 * g) : u ∈ stUnitBall (iterS a w) := s3_B _ u fun z B => by
  rw [stUnitBall, s3_5] at B; let m := r + a - k
  let q : Fin m → ℝ := fun t => |z ⟨k + t.1, by omega⟩|; rcases s3_ad q with ⟨L, da, p, K⟩
  have C : ∀ t, descRearr q t = q (p t) := fun t => (K t).trans (abs_of_nonneg (abs_nonneg _))
  let n : Fin m → Fin (r + a) := fun t => ⟨k + (p t).1, by omega⟩
  let e : Fin r → Fin (r + a) := fun i => if h : i.1 < k
   then ⟨i.1, by omega⟩ else n ⟨i.1 - k, by have := i.2; dsimp only [m]; omega⟩
  let v : Fin r → ℝ := fun i => if i.1 < k then z (e i) else |z (e i)|
  have D : s3_a y v ≤ 1 := (s3_0 w y v).trans <| mul_le_one₀ I ((s3_e w.dual).1 v) <| by
   rw [← s3_al (s3_e w.dual) v, show (|v ·|) = fun i => |z (e i)| by
    ext i; dsimp only [v]; split_ifs <;> simp]
   exact (s3_aL a w.dual (|z ·|) e fun i j s => by
    have h := congrArg Fin.val s; dsimp only [e] at h; split_ifs at h with c d d
    · exact Fin.ext h
    · dsimp only [n] at h; omega
    · dsimp only [n] at h; omega
    · dsimp only [n] at h
      have d := congrArg Fin.val (p.injective (Fin.ext (show (p ⟨i.1 - k, _⟩).1 = (p ⟨j.1 - k, _⟩).1
       by omega)))
      dsimp only at d; exact Fin.ext (by omega)).trans ((s3_al (s3_e _) z).trans_le B)
  have bj : ∀ F : Fin (r + a) → ℝ, ∑ t ∈ Finset.Ico k (r + a), (if h : t < r + a
   then F ⟨t, h⟩ else 0) = ∑ t, F (n t) := fun F => by
    rw [Finset.sum_Ico_eq_sum_range, ← Fin.sum_univ_eq_sum_range _ m, ← Equiv.sum_comp p]
    exact s3_h fun _ _ => dif_pos (by dsimp only [m]; omega)
  let c := if h : r - k < m then descRearr q ⟨r - k, h⟩ else 0
  let F := fun t => if h : t < m then g * descRearr q ⟨t, h⟩ else 0
  have A : ∀ f : ℕ → ℝ, ∑ t : Fin m, (if t.1 < r - k then f t.1 else 0) = ∑ t ∈ Finset.range (r -
   k), f t := fun f => by
   rw [s3_u (by omega : r - k ≤ m) _ (fun t => if t < r - k then f t else 0) fun _ => rfl,
    Finset.sum_eq_zero fun _ h => if_neg (s3_r h).1.not_gt, add_zero]
   exact s3_h fun _ h => if_pos (s3_C h)
  have hs : ∑ t : Fin m, u (n t) * z (n t) ≤ ∑ t ∈ Finset.range (r - k), F t := (Finset.sum_le_sum
   fun t _ => show u (n t) * z (n t) ≤ (if t.1 < r - k then F t.1 else 0) + (u (n t) - if t.1 < r -
    k then g else 0) * c by
    rcases G (n t) (by dsimp only [n]; omega) with ⟨l, b⟩; simp only [F, dif_pos t.2]
    refine (s3_l ((le_abs_self _).trans_eq (C t).symm) l).trans ?_
    split_ifs with h
    · have : c ≤ descRearr q t := by
       dsimp only [c]; split_ifs <;> [exact da (s3_g h.le); exact L t]
      nlinarith
    · have x : r - k < m := by dsimp only [m]; omega
      rw [show c = descRearr q ⟨r - k, x⟩ from dif_pos x]
      nlinarith [da (s3_g (by omega) : ⟨r - k, x⟩ ≤ t)]).trans_eq <| by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, A F, A fun _ => g,
     Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← bj u, E, sub_self, zero_mul, add_zero]
  rw [s3_a, s3_u (o.trans (r.le_add_right a)) _ (fun t => if h : t < r + a
   then u ⟨t, h⟩ * z ⟨t, h⟩ else 0) fun j => (dif_pos j.2).symm, bj fun j => u j * z j]
  rw [s3_a, s3_u o _ (fun t => if h : t < r then y ⟨t, h⟩ * v ⟨t, h⟩ else 0) fun i => (dif_pos
   i.2).symm, Finset.sum_Ico_eq_sum_range] at D
  linarith [show ∑ t ∈ Finset.range k, _ = _ from s3_h fun t m =>
   show (if h : t < r + a then u ⟨t,
   h⟩ * z ⟨t, h⟩ else 0) = if h : t < r then y ⟨t, h⟩ * v ⟨t, h⟩ else 0 by
    have h := s3_C m
    simp [h, h.trans_le o, show t < r + a by omega, H ⟨t, by omega⟩ h, v, e],
   show ∑ t ∈ Finset.range (r - k), _ = _ from s3_h fun t s =>
    show F t = if h : k + t < r
    then y ⟨k + t, h⟩ * v ⟨k + t, h⟩ else 0 by
     have := s3_C s; simp only [F, dif_pos (by omega : t < m), dif_pos
      (by omega : k + t < r), J ⟨k + t, by omega⟩ (k.le_add_right t), C]; simp [v, e, n, q]]
private def s3_F (n r : ℕ) (z : Bool) : Set (Fin n → ℝ) := {x
 | if z then ∀ i : Fin n, r ≤ i.1 → x i = 0 else ∀ i j : Fin n, r ≤ i.1 → r ≤ j.1 → x i = x j}
private def s3_f {n} (w : STWord n) (r : ℕ) (z : Bool) : Set (Fin n → ℝ) := {x ∈ (stUnitBall w ∩
 s3_F n r z).extremePoints ℝ | (∀ i, 0 ≤ x i) ∧ Antitone x}
private theorem s3_aN {n q} (w : STWord n) (h : n ≤ q) : s3_f w q true = s3_f w q false := by
 simp only [s3_f, show s3_F n q true = s3_F n q false from Set.ext fun _ => ⟨fun _ i _ p _ => absurd
  p (i.2.trans_le h).not_ge, fun _ i p => absurd p (i.2.trans_le h).not_ge⟩]
private theorem s3_as {r n q} {z : Bool} (k : r < n) (w : STWord r) (v : STWord n) (B : ∀ y, stNorm
 v (s3_b r n y) = stNorm w y) {x : Fin n → ℝ} (e : x ∈ s3_f v q z) (l : x ⟨r, k⟩ = 0) : ∃ y ∈ s3_f w
 (min q r) (if q < r then true else z), x = s3_b r n y := by
  rcases e.2 with ⟨A, m⟩; let y : Fin r → ℝ := fun i => x ⟨i.1, i.2.trans k⟩
  have f : x = s3_b r n y := funext fun j => by
   dsimp only [s3_b]; split_ifs; · rfl
   exact le_antisymm (l ▸ m (s3_g (by omega))) (A j)
  have mp : ∀ u ∈ stUnitBall w ∩ s3_F r (min q r) (if q < r then true else z), s3_b r n u ∈
   stUnitBall v ∩ s3_F n q z := fun u ⟨b, t⟩ => ⟨(B u).trans_le b, by
   have o : ∀ j : Fin n, q ≤ j.1 → s3_b r n u j = 0 := fun j h => if g : j.1 < r then (dif_pos
    g).trans (by simp only [s3_F, Set.mem_ofPred_eq, if_pos (h.trans_lt g),
     ↓reduceIte, min_eq_left (h.trans_lt g).le] at t; exact t ⟨j.1, g⟩ h) else dif_neg g
   cases z <;> [exact fun i j a c => (o i a).trans (o j c).symm; exact o]⟩
  refine ⟨y, ⟨⟨⟨by change stNorm w y ≤ 1; rw [← B, ← f]; exact e.1.1.1, by
   by_cases g : q < r
   · simp only [s3_F, Set.mem_ofPred_eq, if_pos g, ↓reduceIte, min_eq_left g.le]; intro i h
     cases z <;> [exact (e.1.1.2 _ _ h g.le).trans l; exact e.1.1.2 _ h]
   · simp only [s3_F, Set.mem_ofPred_eq, if_neg g, min_eq_right (Nat.not_lt.mp g)]
     cases z <;> [exact fun i _ h _ => absurd h i.2.not_ge; exact fun i h => absurd h i.2.not_ge]⟩,
   fun u C p D ⟨c, d, F, E, s, G⟩ => funext fun i => by
    simpa only [f, s3_b, dif_pos i.2] using congrFun (e.1.2 (mp u C) (mp p D) ⟨c, d, F, E, s, funext
     fun j => by
      rw [f]; simp only [s3_b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with g <;> [exact congrFun G ⟨j.1, g⟩; ring]⟩) ⟨i.1, i.2.trans k⟩⟩,
   fun _ => A _, fun _ _ h => m (s3_g h)⟩, f⟩
private theorem s3_aO {n} (w : STWord n) {x : Fin n → ℝ} (a : x ∈ s3_f w 0 false) : x = fun _ => 1 /
 stFund w n := by
  have e := s3_o w; have s := s3_e w; let o : Fin n := ⟨0, e⟩; let f := stFund w n
  have xc (i) : x i = x o := a.1.1.2 i o (Nat.zero_le _) (Nat.zero_le _)
  have b : stNorm w (fun _ => (1 : ℝ)) = f := by
   simpa using ((stNorm_dual_and_fundamental w).2 n e le_rfl).1
  have c (t) : stNorm w (fun _ => t) = |t| * f := by
   rw [show (fun _ : Fin n => t) = t • fun _ => (1 : ℝ) by ext; simp, s.2.2.1, b]
  have g : 0 < f := lt_of_le_of_ne (b ▸ s.1 _) fun h => one_ne_zero (congrFun ((s.2.1 _).mp (b.trans
   h.symm)) o)
  have xl : x o ≤ 1 / f := (le_div_iff₀ g).mpr <| (abs_of_nonneg (a.2.1 o) ▸ c (x o)).symm.trans_le
   ((congrArg (stNorm w) (funext xc)).symm.trans_le a.1.1.1)
  have d := congrFun (s3_N (d := fun _ => 1 / f - x o) a.1 one_pos fun t h => ⟨by
    change stNorm w (fun j => x j + t * _) ≤ 1; simp only [xc]; rw [c, ← le_div_iff₀ g, abs_le]
    rcases abs_le.mp h with ⟨_, _⟩; exact ⟨by nlinarith [a.2.1 o], by nlinarith⟩,
    fun i j _ _ => by simp [xc i, xc j]⟩) o
  ext i; rw [xc i]; linarith [show 1 / f - x o = 0 from d]
private noncomputable def s3_k (r a b : ℕ) (k : Fin r) (y : Fin r → ℝ) : Fin (r + a + b) → ℝ := fun
 j => if h : j.1 < k.1 then y ⟨j.1, h.trans k.2⟩ else ↑(r - k.1) / ↑(r - k.1 + a) * y k
private theorem s3_aP {r a b q} (w : STWord r) (k : Fin r) (kq : k.1 ≤ q) {x : Fin (r + a + b) → ℝ}
 {y : Fin r → ℝ} (O : x ∈ s3_f (iterT b (iterS a w)) q false) (J : x = s3_k r a b k y) (g : y ∈
 stUnitBall w) (f : y ∈ s3_F r k.1 false) (I : ∀ i, 0 ≤ y i) (H : Antitone y) (G : 0 < y k) (V : ∀ i
 : Fin r, i.1 < k.1 → ((r - k.1 : ℕ) : ℝ) / (r - k.1 + a : ℕ) * y k < y i) : y ∈ s3_f w k.1 false :=
 by
  let R : ℝ := (r - k.1 : ℕ) / (r - k.1 + a : ℕ)
  have n : 0 < R := div_pos (s3_m (by omega)) (s3_m (by omega))
  refine ⟨⟨⟨g, f⟩, fun u ⟨L, A⟩ v ⟨K, _⟩ ⟨c, d, o, T, U, X⟩ => ?_⟩, I, H⟩
  let z := u - y
  rcases s3_an Set.finite_univ (fun i : Fin r => if i.1 < k.1 then y i - R * y k else y k) (fun i =>
   R * |z k| + |z i|) (fun i _ => by split_ifs with h <;> [linarith [V i h]; exact G])
   with ⟨e, S, P⟩
  have E := s3_N O.1 (lt_min (lt_min one_pos (div_pos o T)) S) fun s l => by
   let p := y + s • z; have N : |s| ≤ 1 := l.trans ((min_le_left _ _).trans (min_le_left _ _))
   have M : p ∈ stUnitBall w := if B : 0 ≤ s then by
    rw [show p = (1 - s) • y + s • u by ext; simp [p, z]; ring]
    exact s3_am w g L (by linarith [(abs_of_nonneg B).symm.trans_le N]) B (by ring)
    else by
     have m : -s * (d / c) ≤ 1 := (s3_s (show -s ≤ c / d by
      linarith [neg_le_abs s, l.trans ((min_le_left _ _).trans (min_le_right _ _))])
      (by positivity)).trans_eq (by field_simp)
     rw [show p = (1 - -s * (d / c)) • y + (-s * (d / c)) • v from funext fun i => by
      have Q : c * u i + d * v i = y i := congrFun X i; have := o.ne'
      simp only [p, z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
      apply mul_right_cancel₀ o.ne'; field_simp; linear_combination s * (Q - y i * U)]
     exact s3_am w g K (by linarith) (mul_nonneg (by linarith) (by positivity)) (by ring)
   have F : ∀ i, |s| * (R * |z k| + |z i|) ≤ if i.1 < k.1 then y i - R * y k else y k := fun i =>
    (s3_s (l.trans (min_le_right _ _)) (by positivity)).trans
     (by simpa [abs_of_nonneg (by positivity : 0 ≤ R * |z k| + |z i|)] using P i trivial)
   have t : ∀ i, -(|s| * |z i|) ≤ s * z i ∧ s * z i ≤ |s| * |z i| := fun i => abs_le.mp (abs_mul s
    (z i)).le
   have C : 0 ≤ p k := by
    have := F k; rw [if_neg (lt_irrefl _)] at this
    nlinarith [show p k = y k + s * z k from rfl, (t k).1, mul_nonneg (abs_nonneg s) (mul_nonneg
     n.le (abs_nonneg (z k)))]
   have D : ∀ i : Fin r, i.1 < k.1 → R * p k ≤ p i := fun i h => by
    have := F i; rw [if_pos h] at this
    nlinarith [show p i = y i + s * z i from rfl, show p k = y k + s * z k from rfl, (t i).1,
     s3_l (t k).2 n.le]
   rw [show x + s • s3_k r a b k z = s3_k r a b k p by
    ext; simp only [J, s3_k, p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring]
   refine ⟨?_, fun i j _ _ => by
    simp [s3_k, show ¬ i.1 < k.1 by omega, show ¬ j.1 < k.1 by omega]⟩
   change stNorm _ _ ≤ 1; rw [s3_ag b _ (c := R * p k) (fun j =>
    by dsimp only [s3_k]; split_ifs with h <;>
     [exact (by positivity : 0 ≤ R * p k).trans (D _ h); positivity])
    (fun j _ => by dsimp only [s3_k]; split_ifs with h <;> [exact D _ h; exact le_refl _])
    fun _ _ => dif_neg (by omega)]
   exact s3_aM w a k.1 k.2.le M C (fun i h =>
    by simp [p, z, f i k h le_rfl, A i k h le_rfl]) (fun _ h => dif_pos h) (fun _ _ =>
    by dsimp only [s3_k]; rw [dif_neg (by omega)]; exact ⟨by positivity,
     mul_le_of_le_one_left C ((div_le_one (s3_m (by omega))).mpr (Nat.cast_le.mpr
      (by omega)))⟩)
    (by
     rw [s3_h fun _ h => (dif_pos (s3_r h).2).trans (dif_neg
      (s3_r h).1.not_gt), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show r + a -
      k.1 = r - k.1 + a by omega, ← mul_assoc,
      mul_div_cancel₀ _ (s3_M (by omega))])
  have W : u k = y k := sub_eq_zero.mp <| (mul_eq_zero.mp (show R * z k = 0 by
   simpa only [s3_k, dif_neg (lt_irrefl k.1), Pi.zero_apply] using congrFun E ⟨k.1,
    by omega⟩)).resolve_left n.ne'
  ext i; exact if h : i.1 < k.1 then sub_eq_zero.mp
   (by simpa [s3_k, h, z] using congrFun E ⟨i.1, by omega⟩)
   else (A i k (by omega) le_rfl).trans (W.trans (f k i le_rfl (by omega)))
private theorem s3_a9 {m b q} (w : STWord m) (hb : 0 < b) {x : Fin (m + b) → ℝ} (g : x ∈ s3_f (iterT
 b w) q false) (j : Fin (m + b)) (B : m - 1 ≤ j.1) : x j = x ⟨m - 1, (Nat.sub_lt (s3_o w)
 one_pos).trans_le (m.le_add_right b)⟩ := by
  have := s3_o w; rcases g.2 with ⟨f, e⟩
  let u : Fin (m + b) := ⟨m - 1, by omega⟩; let l : Fin (m + b) := ⟨m + b - 1, by omega⟩
  refine le_antisymm (e (s3_g B)) ((by_contra fun ne => ?_ : x l = x u) ▸ e
   (s3_g (by omega)))
  rcases s3_J (P := fun t => m ≤ t ∧ ∃ h : t < m + b, x ⟨t, h⟩ = x l) ⟨m + b - 1,
   by omega, by omega, rfl⟩ with ⟨t, ⟨mt, r, n⟩, y⟩
  let v : Fin (m + b) := ⟨t, r⟩; let p : Fin (m + b) := ⟨t - 1, by omega⟩
  have C : x v < x p := n.symm ▸ lt_of_le_of_ne (e (s3_g (by omega))) fun h => if hm : t
   = m then ne (h.trans (congrArg x (Fin.ext (by change t - 1 = m - 1; omega))))
   else y (t - 1) (by omega) ⟨by omega, by omega, h.symm⟩
  have tq : t ≤ q := not_lt.mp fun _ => C.ne (g.1.1.2 v p
   (by change q ≤ t; omega) (by change q ≤ t - 1; omega))
  have o : stNorm (iterT b w) (fun i => if i.1 < m then x i else x u) ≤ 1 := by
   rw [s3_ag b w (fun _ => by split_ifs <;> exact f _) (fun _ h => (if_pos h).symm ▸ e
    (s3_g (by omega))) (fun _ _ => if_neg
    (by omega)), funext fun i : Fin m => if_pos i.2]
   exact (s3_6 b w f e).symm.trans_le g.1.1.1
  have z := congrFun (s3_N (d := fun i => if t ≤ i.1 then x p - x v else 0) g.1 one_pos fun s A =>
   ⟨(s3_E (s3_e _) fun i => by
    rcases abs_le.mp A with ⟨_, _⟩; have := e (s3_g (by omega) : u ≤ p)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs with a
    · omega
    · rw [show x i = x v from le_antisymm (e (s3_g a)) (n.symm ▸ e (Fin.mk_le_mk.mpr
       (by omega))), abs_of_nonneg (f u), abs_le]
      exact ⟨by nlinarith [f v], by nlinarith [f v]⟩
    · simp
    · simpa [abs_of_nonneg (f _)] using e (s3_g (by omega) : u ≤ i)).trans o,
    fun i k a c => by simp [show t ≤ i.1 by omega, show t ≤ k.1 by omega, g.1.1.2 i k a c]⟩) v
  simp only [show t ≤ v.1 from le_refl t, ↓reduceIte, Pi.zero_apply] at z; linarith
private theorem s3_ba {r a b q} (w : STWord r) (W : r < r + a + b) {x : Fin (r + a + b) → ℝ} (E : x
 ∈ s3_f (iterT b (iterS a w)) q false) (Y : 0 < x ⟨r, W⟩) : ∃ k : Fin r, ∃ y ∈ s3_f w k.1 false, x =
 s3_k r a b k y := by
  have hr := s3_o w; rcases E.2 with ⟨H, n⟩; let v := x ⟨r + a - 1, by omega⟩
  have J : ∀ t (h : t < r + a + b), x ⟨t - 1, (t.sub_le 1).trans_lt h⟩ ≠ x ⟨t, h⟩ → t ≤ q := fun t _
   ne => not_lt.mp fun _ => ne (E.1.1.2 _ _ (by change q ≤ t - 1; omega) (by change q ≤ t; omega))
  have tb : ∀ j : Fin (r + a + b), r + a - 1 ≤ j.1 → x j = v := fun j h => if hb : b = 0
   then congrArg x (Fin.ext (by change j.1 = r + a - 1; omega))
   else s3_a9 (iterS a w) (by omega) E j h
  have L : ∀ p (h : p < r + a), x ⟨p, by omega⟩ = v → ∀ j : Fin (r + a + b), p ≤ j.1 → x j = v :=
   fun p _ e j h => if g : j.1 < r + a then le_antisymm (e ▸ n (s3_g h)) (n
    (s3_g (by omega)))
   else tb j (by omega)
  by_cases a0 : a = 0
  · subst a0; rcases s3_J (P := fun t => ∃ _ : t < r, x ⟨t, by omega⟩ = v) ⟨r - 1, by omega,
     congrArg x (Fin.ext (by change r - 1 = r + 0 - 1; omega))⟩ with ⟨p, ⟨B, m⟩, T⟩
    have G : ∀ t (h : t < p), v < x ⟨t, by omega⟩ := fun t h => lt_of_le_of_ne (m ▸ n
     (s3_g h.le)) fun e => T t h ⟨h.trans B, e.symm⟩
    have r1 : ((r - p : ℕ) : ℝ) / (r - p + 0 : ℕ) = 1 := div_self (s3_M (by omega))
    let k : Fin r := ⟨p, B⟩; let y : Fin r → ℝ := fun i => x ⟨i.1, by omega⟩
    have K : x = s3_k r 0 b k y := funext fun j => by
     dsimp only [s3_k, k, y]; split_ifs; · rfl
     rw [r1, one_mul, m, L p B m j (by omega)]
    exact ⟨k, y, s3_aP w k (show p ≤ q from if V : p = 0 then V.symm ▸ q.zero_le else J p (by omega)
     (m ▸ (G (p - 1) (by omega)).ne')) E K ((s3_6 b w H n).symm.trans_le E.1.1.1) (fun _ _ g s => (L
     p B m _ g).trans (L p B m _ s).symm) (fun _ => H _) (fun _ _ h => n (s3_g h)) (by
      change 0 < x ⟨p, _⟩; rwa [m, ← tb ⟨r, W⟩ (by change r + 0 - 1 ≤ r; omega)])
     (fun i h => by dsimp only [k, y]; rw [r1, one_mul, m]; exact G i.1 h), K⟩
  let A := fun t => if h : t < r + a then x ⟨t, by omega⟩ else 0
  rcases s3_aq a w (x := fun j => x ⟨j.1, by omega⟩) (fun _ => H _) (fun _ _ h => n (Fin.le_def.mpr
   h)) with ⟨g, g0, sm, ns⟩
  have sp : ∀ p ≤ r, (∀ t < p, g ≤ A t) → ∑ t ∈ Finset.Ico p r, max (A t) g = ∑ t ∈ Finset.Ico p (r
   + a), A t := fun p B F => by
   rw [s3_u B _ (fun t => max (A t) g) fun i => by simp [A, i.2.trans_le (r.le_add_right a)],
    s3_u (B.trans (r.le_add_right a)) _ A fun j => (dif_pos j.2).symm,
    s3_h fun _ h => max_eq_left (F _ (s3_C h))] at sm; linarith
  have rl : x ⟨r - 1, by omega⟩ < g := not_le.mp fun ge => Y.not_ge <| by
   have h := sp r le_rfl fun t _ => by
    simp only [A, dif_pos (by omega : t < r + a)]; exact ge.trans (n (s3_g (by omega)))
   have := Finset.single_le_sum (f := A) (fun _ _ => by
    dsimp only [A]; split_ifs; · exact H _
    exact le_rfl) (Finset.mem_Ico.mpr ⟨le_rfl, show r < r + a by omega⟩)
   simp only [Finset.Ico_self, Finset.sum_empty, A, dif_pos (by omega : r < r + a)] at h this
   linarith
  rcases s3_J (P := fun t => ∃ _ : t < r, x ⟨t, by omega⟩ < g) ⟨r - 1, by omega, rl⟩
   with ⟨p, ⟨B, m⟩, T⟩
  let c := x ⟨p, by omega⟩
  have G : ∀ t (h : t < p), g ≤ x ⟨t, by omega⟩ := fun t h => not_lt.mp fun l => T t h ⟨h.trans B,
   l⟩
  let y : Fin r → ℝ := fun i => max (x ⟨i.1, by omega⟩) g
  have X : y ∈ stUnitBall w := ns.symm.trans_le ((s3_6 b _ H n).symm.trans_le E.1.1.1)
  have s1 : ∑ t ∈ Finset.Ico p (r + a), A t = ((r - p : ℕ) : ℝ) * g := (sp p B.le fun t h =>
   by simp only [A, dif_pos (by omega : t < r + a)]; exact G t h
    ).symm.trans <| by rw [s3_h fun _ h => max_eq_right (by
     rcases s3_r h with ⟨l, u⟩; dsimp only [A]; rw [dif_pos (by omega)]
     exact (n (s3_g l)).trans m.le), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have cv : c = v := by_contra fun ne => by
   have gt : v < c := lt_of_le_of_ne (n (s3_g (by omega))) (Ne.symm ne)
   rcases s3_J (P := fun t => ∃ _ : t < r + a, x ⟨t, by omega⟩ = v) ⟨r + a - 1, by omega, rfl⟩
    with ⟨t, ⟨tm, N⟩, mn⟩
   have Z := L t tm N; have pt : p < t := not_le.mp fun h => gt.not_ge (N ▸ n (s3_g h))
   let I := x ⟨t - 1, by omega⟩
   have vg : v < I := lt_of_le_of_ne (N ▸ n (s3_g (by omega))) fun f => mn (t - 1)
    (by omega) ⟨by omega, f.symm⟩
   have tq := J t (by omega) (N.symm ▸ vg.ne')
   let C := if v = 0 then t - 1 else t; let F := if v = 0 then t else r + a + b
   have pl : p < C := by
    dsimp only [C]; split_ifs with D; swap; · exact pt
    have : r < t := not_le.mp fun h => Y.ne' ((Z ⟨r, W⟩ h).trans D); omega
   let e := min (g - c) (min ((I - v) / 2) (if v = 0 then I else v))
   have R : 0 < e := lt_min (sub_pos.mpr m) (lt_min (by linarith)
    (by split_ifs with D <;> [linarith; exact lt_of_le_of_ne (H _) (Ne.symm D)]))
   let M := min F (r + a) - C; have M1 : 1 ≤ M := by dsimp only [M, C, F]; split_ifs <;> omega
   have Mp : (0 : ℝ) < M := s3_m M1
   let d := fun j => if j = p then e else if C ≤ j ∧ j < F then -(e / M) else 0
   have z := congrFun (s3_N (d := fun j => d j.1) E.1 one_pos fun s hs => by
    have e3 : e ≤ if v = 0 then I else v := (min_le_right _ _).trans (min_le_right _ _)
    rcases abs_le.mp (show |s * e| ≤ e by
     simpa [abs_mul, abs_of_pos R] using mul_le_of_le_one_left R.le hs) with ⟨_, _⟩
    rcases abs_le.mp (show |s * (e / M)| ≤ e by
     rw [abs_mul, abs_of_pos (div_pos R Mp)]; exact (mul_le_of_le_one_left (by positivity) hs).trans
      (div_le_self R.le (Nat.one_le_cast.mpr M1))) with ⟨_, _⟩
    let u : Fin (r + a + b) → ℝ := fun j => x j + s * d j.1
    let o := if v = 0 then 0 else v - s * (e / M)
    have o0 : 0 ≤ o := by
     dsimp only [o]; split_ifs with D <;> [exact le_refl 0; (rw [if_neg D] at e3; linarith)]
    have O (j : Fin (r + a + b)) (h : t ≤ j.1) : u j = o := by
     simp only [u, d, o, C, F, if_neg (by omega : j.1 ≠ p), Z j h]; by_cases D : v = 0
     · simp only [D, ↓reduceIte, if_neg (show ¬ (t - 1 ≤ j.1 ∧ j.1 < t) by omega), mul_zero,
        add_zero]
     · simp only [if_neg D, if_pos (show t ≤ j.1 ∧ j.1 < r + a + b from ⟨h, j.2⟩)]; ring
    have U (j) : o ≤ u j := if h : t ≤ j.1 then (O j h).ge else by
     have : -e ≤ s * d j.1 := by dsimp only [d]; split_ifs <;> linarith
     have : e ≤ (I - v) / 2 := (min_le_right _ _).trans (min_le_left _ _)
     have : I ≤ x j := n (s3_g (by omega))
     dsimp only [u, o]; split_ifs <;> linarith
    have sd : ∑ j ∈ Finset.Ico p (r + a), d j = 0 := by
     rw [s3_h fun j h => show d j = (if j = p then e else 0) + if C ≤ j ∧ j < min F
      (r + a) then -(e / M) else 0 by
       simp only [d, lt_min_iff, and_iff_left (s3_r h).2]
       split_ifs <;> first | omega | ring,
      Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (by simp; omega), ← Finset.sum_filter, show
      (Finset.Ico p (r + a)).filter _ = Finset.Ico C (min F (r + a)) by ext; simp; omega,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg, mul_div_cancel₀ _ Mp.ne',
      add_neg_cancel]
    refine ⟨?_, fun i j _ _ => (O i (by omega)).trans (O j (by omega)).symm⟩
    change stNorm _ u ≤ 1; rw [s3_ag b _ (fun j => o0.trans (U j)) (fun j _ => U j) fun j _ => O j
     (by omega)]
    exact s3_aM w a p B.le X g0 (fun _ h => max_eq_right ((n (s3_g h)).trans m.le)) (fun j
     h => by simp [u, d, y, max_eq_left (G j.1 h), show j.1 ≠ p by omega,
      show ¬ C ≤ j.1 by omega])
     (fun j h => ⟨o0.trans (U _), by
      have := n (s3_g h : (⟨p, by omega⟩ : Fin _) ≤ ⟨j.1, by omega⟩)
      dsimp only [u, d]; split_ifs <;> linarith [min_le_left (g - c) (min ((I - v) / 2) (if v = 0
       then I else v))]⟩)
     (by
      rw [s3_h fun j h => show (if l : j < r + a then u ⟨j, by omega⟩ else 0) = A j
       + s * d j by simp only [A, u, dif_pos (s3_r h).2],
       Finset.sum_add_distrib, ← Finset.mul_sum, sd, mul_zero, add_zero]; exact s1))
    ⟨p, by omega⟩
   simp only [d, ↓reduceIte, Pi.zero_apply] at z; linarith
  have Q := L p (by omega) cv
  rw [s3_h fun j h => (dif_pos (s3_r h).2).trans (Q _
   (s3_r h).1), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show r + a - p = r - p +
   a by omega] at s1
  have ce : v = ((r - p : ℕ) : ℝ) / (r - p + a : ℕ) * g := by
   rw [div_mul_eq_mul_div, eq_div_iff (s3_M (by omega))]; linarith
  let k : Fin r := ⟨p, B⟩; have S : y k = g := max_eq_right m.le
  have K : x = s3_k r a b k y := funext fun j => by
   dsimp only [s3_k, k]; split_ifs with h
   · exact (max_eq_left (G j.1 h)).symm
   · rw [Q j (by omega), S, ce]
  exact ⟨k, y, s3_aP w k (show p ≤ q from if V : p = 0 then V.symm ▸ q.zero_le else J p (by omega)
   (m.trans_le (G (p - 1) (by omega))).ne') E K X (fun i j l s =>
   by simp only [y, Q ⟨i.1, by omega⟩ l, Q ⟨j.1, by omega⟩ s]) (fun _ => le_max_of_le_right g0) (fun
   _ _ h => max_le_max_right _ (n (s3_g h))) (S.symm ▸ (H _).trans_lt m) (fun i h =>
   by rw [S, ← ce, ← cv]; exact (m.trans_le (G i.1 h)).trans_le (le_max_left _ _)), K⟩
private def s3_G {n} (x : Fin n → ℝ) : Set ℕ := {k
 | 0 < k ∧ ∃ h : k < n, x ⟨k - 1, (k.sub_le 1).trans_lt h⟩ ≠ x ⟨k, h⟩}
private theorem s3_at {m n} {x : Fin n → ℝ} {y : Fin m → ℝ} {c B : ℝ} {F : Finset ℕ} (k : ℕ) (a : k
 ≤ m) (d : ∀ j : Fin n, ∀ h : j.1 < k, x j = y ⟨j.1, h.trans_le a⟩) (b : ∀ j : Fin n, k ≤ j.1 → x j
 = c) (f : s3_G y ⊆ F) (hB : ∑ u ∈ F, s3_c u ≤ B) : ∃ G : Finset ℕ, s3_G x ⊆ G ∧ ∑ u ∈ G, s3_c u ≤
 s3_c k + B := by
  classical exact ⟨insert k F, fun t ⟨p, _, e⟩ => Finset.mem_insert.mpr <| if h : t < k then Or.inr
   (f ⟨p, h.trans_le a, by rwa [d _ (by change t - 1 < k; omega), d _ h] at e⟩)
   else Or.inl (by_contra fun ne => e ((b _ (by change k ≤ t - 1; omega)).trans (b _
    (by change k ≤ t; omega)).symm)),
   if m : k ∈ F then by rw [Finset.insert_eq_of_mem m]; linarith [s3_t k]
   else by rw [Finset.sum_insert m]; linarith⟩
private def s3_p : List (ℕ × ℕ) → List ℕ | [] => [] | _ :: a => blockDim a :: s3_p a
private noncomputable def s3_q (l : List ℕ) : ℝ := (l.map fun d : ℕ => s3_c d).sum
private theorem s3_aQ (l : List ℕ) : 0 ≤ s3_q l := List.sum_nonneg fun _ h =>
 by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; exact s3_t _
private theorem s3_aR : ∀ (A : List (ℕ × ℕ)) (q : ℕ) (z : Bool), (s3_f (blockSTWord A) q z).Finite ∧
 (s3_f (blockSTWord A) q z).ncard ≤ ((s3_p A).map (· + 1)).prod ∧ ∀ x ∈ s3_f (blockSTWord A) q z, ∃
 F : Finset ℕ, s3_G x ⊆ F ∧ ∑ t ∈ F, s3_c t ≤ (if z then s3_c q else 0) + s3_q (s3_p A)
  | [], q, z => by
   have s : s3_f .base q z ⊆ {fun _ => if z && q = 0 then 0 else 1} := fun x I => funext fun i => if
    h : z = true ∧ q = 0 then by rcases h with ⟨rfl, rfl⟩; exact I.1.1.2 i (Nat.zero_le _)
    else by
     rw [Fin.eq_zero i, show (z && q = 0) = false by simpa using h]
     have := congrFun (s3_N (d := fun _ => 1 - x 0) I.1 one_pos fun t g => ⟨by
       change |x 0 + t * (1 - x 0)| ≤ 1; rcases abs_le.mp g with ⟨_, _⟩
       exact abs_le.mpr ⟨by nlinarith [I.2.1 0],
        by nlinarith [(le_abs_self (x 0)).trans I.1.1.1]⟩,
       by
        cases z
        · exact fun a b _ _ => by simp [Fin.eq_zero a, Fin.eq_zero b]
        · exact fun a p => absurd p (by have := a.2; simp at h; omega)⟩) 0
     simp only [Bool.false_eq_true, ↓reduceIte, Pi.zero_apply] at this ⊢; linarith
   exact ⟨(Set.finite_singleton _).subset s, (Set.ncard_le_ncard s (Set.finite_singleton _)).trans
    (Set.ncard_singleton _).le, fun _ _ => ⟨∅, fun _ ⟨_, h, _⟩ => by change _ < 1 at h; omega,
     by simp only [s3_q, s3_p, List.map_nil, List.sum_nil, add_zero]
        split_ifs <;> [exact s3_t q; exact le_rfl]⟩⟩
  | (a, b) :: A, q, z => by
   classical
   let w := blockSTWord A; have C := s3_aR A; let r := blockDim A
   let M := ((s3_p A).map (· + 1)).prod
   have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero fun h => by
    rcases List.mem_map.mp h with ⟨_, _, e⟩; omega)
   by_cases Q : a + b = 0
   · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩; rcases C q z with ⟨f, c, j⟩
     exact ⟨f, c.trans (Nat.le_mul_of_pos_left M r.succ_pos), fun x m =>
      let ⟨F, u, v⟩ := j x m; ⟨F, u, by
       simp only [s3_p, s3_q, List.map_cons, List.sum_cons] at v ⊢
       linarith [s3_t r]⟩⟩
   have O : ∀ {n q} {y : Fin r → ℝ} {F : Finset ℕ}, q < r → y ∈ s3_f w q true → s3_G y ⊆ F → s3_G
    (s3_b r n y) ⊆ F := fun {n q y _} K V u t ⟨p, N, e⟩ => by
    have o : ∀ j : Fin n, q ≤ j.1 → s3_b r n y j = 0 := fun j h => if g : j.1 < r
     then (dif_pos g).trans (V.1.1.2 ⟨j.1, g⟩ h) else dif_neg g
    exact if g : t < r then u ⟨p, g, by
     simpa only [s3_b, dif_pos (by omega : t - 1 < r), dif_pos g] using e⟩
    else absurd ((o ⟨t - 1, (t.sub_le 1).trans_lt N⟩ (by change q ≤ t - 1; omega)).trans (o ⟨t, N⟩
     (by change q ≤ t; omega)).symm) e
   have L : ∀ {m n} {y : Fin m → ℝ} {B} {F : Finset ℕ}, s3_G y ⊆ F → ∑ u ∈ F, s3_c u ≤ B → ∃ G :
    Finset ℕ, s3_G (s3_b m n y) ⊆ G ∧ ∑ u ∈ G, s3_c u ≤ s3_c m + B := fun {m _ _ _ _} => s3_at m
    le_rfl (fun _ h => dif_pos h) fun _ h => dif_neg (Nat.not_lt.mpr h)
   have bf : ∀ {a b} q, a + b ≠ 0 → (s3_f (blockSTWord ((a, b) :: A)) q false).Finite ∧ (s3_f
    (blockSTWord ((a, b) :: A)) q false).ncard ≤ (r + 1) * M ∧ ∀ x ∈ s3_f (blockSTWord ((a, b) ::
    A)) q false, ∃ F : Finset ℕ, s3_G x ⊆ F ∧ ∑ t ∈ F, s3_c t ≤ s3_c r + s3_q (s3_p A) := fun {a b}
     q nz =>
    if E : q = 0 then by
     subst E; have s : s3_f (blockSTWord ((a, b) :: A)) 0 false ⊆ {_} := fun _ => s3_aO _
     exact ⟨(Set.finite_singleton _).subset s, (Set.ncard_le_ncard s (Set.finite_singleton _)).trans
      (by rw [Set.ncard_singleton]; nlinarith), fun _ m => ⟨∅, fun _ ⟨_, _, e⟩ => (e
       (by rw [s3_aO _ m])).elim,
        by simp; linarith [s3_t r, s3_aQ (s3_p A)]⟩⟩
    else by
     let H := if q < r then true else false
     have P : ∀ x ∈ s3_f (blockSTWord ((a, b) :: A)) q false, (∃ y ∈ s3_f w (min q r) H, x = s3_b r
      _ y) ∨ ∃ k : Fin r, ∃ y ∈ s3_f w k.1 false, x = s3_k r a b k y := fun x m => if h : x ⟨r,
      by change r < r + a + b; omega⟩ = 0 then Or.inl (s3_as
       (by omega) _ _ (s3_ar _ a.zero_le b.zero_le (Or.inr rfl)) m h)
      else Or.inr (s3_ba _ (by omega) m (lt_of_le_of_ne (m.2.1 _) (Ne.symm h)))
     let U : Fin (r + 1) → Set (Fin (r + a + b) → ℝ) := Fin.lastCases (s3_b r _ '' s3_f w (min q r)
      H) fun k => s3_k r a b k '' s3_f w k.1 false
     have J : ∀ j, (U j).Finite ∧ (U j).ncard ≤ M := Fin.lastCases (s3_Y (C _ _).1 (C _ _).2.1
      (by dsimp only [U]; rw [Fin.lastCases_last])) fun k => s3_Y (C k.1 _).1 (C k.1 _).2.1
      (by dsimp only [U]; rw [Fin.lastCases_castSucc])
     have D : s3_f (blockSTWord ((a, b) :: A)) q false ⊆ ⋃ j, U j := fun x m => Set.mem_iUnion.mpr
      <| (P x m).elim (fun ⟨y, h, e⟩ => ⟨.last r,
       by simp only [U, Fin.lastCases_last]; exact e ▸ Set.mem_image_of_mem _ h⟩) fun ⟨k, y, h, e⟩
       => ⟨k.castSucc, by simp only [U, Fin.lastCases_castSucc]; exact e ▸ Set.mem_image_of_mem _ h⟩
     refine ⟨(Set.finite_iUnion fun j => (J j).1).subset D, (Set.ncard_le_ncard D (Set.finite_iUnion
      fun j => (J j).1)).trans ((show (⋃ j, U j).ncard ≤ ∑ j, (U j).ncard by
       simpa using s3_ak Finset.univ U).trans ((Finset.sum_le_sum fun j _ => (J j).2).trans
        (by simp [r, M]))), fun x m => ?_⟩
     rcases P x m with ⟨y, h, rfl⟩ | ⟨k, y, h, rfl⟩
     · rcases (C _ H).2.2 y h with ⟨F, u, v⟩; by_cases g : q < r
       · simp only [H, if_pos g, ↓reduceIte, min_eq_left g.le] at h v
         exact ⟨F, O g h u, by linarith [s3_X (g.le)]⟩
       · exact L u (by simpa [H, g] using v)
     · rcases (C k.1 false).2.2 y h with ⟨F, u, v⟩
       rcases s3_at (x := s3_k r a b k y) k.1 k.2.le (fun _ h => dif_pos h) (fun _ l => dif_neg
        (Nat.not_lt.mpr l)) u (by simpa using v) with ⟨G, p, s⟩
       exact ⟨G, p, by linarith [s3_X (k.2.le)]⟩
   have S : s3_q (s3_p ((a, b) :: A)) = s3_c r + s3_q (s3_p A) := rfl; cases z
   · rcases bf q Q with ⟨f, c, j⟩
     exact ⟨f, c, fun x m => by
      simpa only [Bool.false_eq_true, ↓reduceIte, zero_add, S] using j x m⟩
   · simp only [↓reduceIte, S]; change _ ∧ _ ≤ (r + 1) * M ∧ _
     by_cases R : r + a + b ≤ q
     · rcases bf q Q with ⟨f, c, j⟩; rw [s3_aN (blockSTWord ((a, b) :: A)) R]
       exact ⟨f, c, fun x m => let ⟨F, u, v⟩ := j x m; ⟨F, u, by linarith [s3_t q]⟩⟩
     · by_cases K : q ≤ r
       · have D : s3_f (blockSTWord ((a, b) :: A)) q true ⊆ s3_b r _ '' s3_f w q true := fun x m =>
          by
           rcases s3_as (by omega : r < r + a + b) _ _ (s3_ar _ a.zero_le b.zero_le (Or.inr rfl))
            m (m.1.1.2 _ K) with ⟨y, h, e⟩
           simp only [min_eq_left K, ite_self] at h; exact ⟨y, h, e.symm⟩
         rcases s3_Y (C q true).1 (C q true).2.1 D with ⟨f, c⟩
         refine ⟨f, c.trans (Nat.le_mul_of_pos_left M r.succ_pos), fun x m => ?_⟩
         rcases D m with ⟨y, h, rfl⟩; rcases (C q true).2.2 y h with ⟨F, u, v⟩
         simp only [↓reduceIte] at v
         exact if g : q < r then ⟨F, O g h u, by linarith [s3_t r]⟩
          else let ⟨G, p, s⟩ := L (y := y) u v; ⟨G, p, by linarith⟩
       · let c := min a (q - r); let d := q - r - c; have E : r + c + d = q := by omega
         have D : s3_f (blockSTWord ((a, b) :: A)) q true ⊆ s3_b (r + c + d) _ '' s3_f (blockSTWord
          ((c, d) :: A)) q false := fun x m => by
          rcases s3_as (by omega : r + c + d < r + a + b) _ _ (s3_ar _ (min_le_left _ _)
           (by omega) (by dsimp only [c, d]; omega)) m (m.1.1.2 _ E.ge) with ⟨y, h, e⟩
          rw [if_neg (by omega), min_eq_right E.le, s3_aN (iterT d (iterS c w)) le_rfl] at h
          exact ⟨y, E ▸ h, e.symm⟩
         rcases bf (a := c) (b := d) q (by omega) with ⟨f, k, j⟩
         rcases s3_Y f k D with ⟨W, T⟩; refine ⟨W, T, fun x m => ?_⟩
         rcases D m with ⟨y, h, rfl⟩; rcases j y h with ⟨F, u, v⟩; exact E ▸ L u v
private def s3_7 {n} (x : Fin n → ℝ) : Set (Fin n → ℝ) := {z
 | ∃ (e : Fin n → ℝ) (p : Equiv.Perm (Fin n)), (∀ i, |e i| = 1) ∧ z = fun i => e i * x (p i)}
private theorem s3_aS {n} (E : 1 ≤ n) (x : Fin n → ℝ) (F : Finset ℕ) (I : s3_G x ⊆ F) : (s3_7
 x).Finite ∧ ((s3_7 x).ncard : ℝ) ≤ Real.exp (n + 2 * (∑ q ∈ F, s3_c q) * s3_c n) := by
  classical
  have u : (0 : ℝ) < n := s3_m E
  let g : (Fin n → Bool) × Equiv.Perm (Fin n) → Fin n → ℝ := fun p i => (if p.1 i
   then 1 else -1) * x (p.2 i)
  let O := Finset.univ.image g
  have s : s3_7 x ⊆ O := fun _ ⟨e, p, H, z⟩ => Finset.mem_image.mpr ⟨(fun i => 0 ≤ e i, p),
   Finset.mem_univ _, funext fun i => by
    rcases eq_or_eq_neg_of_abs_eq (H i) with h | h <;> simp [g, z, h]⟩
  refine ⟨O.finite_toSet.subset s, (s3_z ((Set.ncard_le_ncard s O.finite_toSet).trans_eq
   (Set.ncard_coe_finset O))).trans ?_⟩
  let C : (Fin n → Bool) × Equiv.Perm (Fin n) → (Fin n → Bool) × ∀ q : F, (Finset.univ : Finset (Fin
   n)).powersetCard (min q.1 n) := fun p => (p.1, fun q => ⟨Finset.univ.filter fun i => (p.2 i).1 <
   q.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.card_bij (fun i _ => (p.2 i).1)
     (fun i h => Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp h).2 (p.2 i).2)) (fun _ _ _ _ e
     => p.2.injective (Fin.ext e)) fun j h => ⟨p.2.symm ⟨j, (lt_min_iff.mp (Finset.mem_range.mp
      h)).2⟩,
       by simp [(lt_min_iff.mp (s3_C h)).1], by simp⟩).trans
     (Finset.card_range _)⟩⟩)
  have r : ∀ a b (h : a ≤ b) (y : b < n), (∀ q ∈ F, a < q → b < q) → x ⟨a, h.trans_lt y⟩ = x ⟨b, y⟩
   := fun a b h => by
   induction h with
   | refl => exact fun _ _ => rfl
   | @step d K D => exact fun A w => (D (Nat.lt_of_succ_lt A) fun q k l =>
    Nat.lt_of_succ_lt (w q k l)).trans (by_contra fun e => lt_irrefl _ (w _ (I ⟨d.succ_pos, A, e⟩)
     (Nat.lt_succ_of_le K)))
  have hs : Function.Surjective (fun p => (⟨g p, Finset.mem_image_of_mem g (Finset.mem_univ p)⟩ :
   O)) := fun z => let ⟨p, _, e⟩ := Finset.mem_image.mp z.2; ⟨p, Subtype.ext e⟩
  have c := Fintype.card_le_of_injective (fun z : O => C (Function.surjInv hs z)) fun a b e =>
   Subtype.ext <| by
    let p := Function.surjInv hs a; let q := Function.surjInv hs b
    rw [← congrArg Subtype.val (Function.surjInv_eq hs a),
     ← congrArg Subtype.val (Function.surjInv_eq hs b)]
    ext i; dsimp only [g]; rw [(Prod.mk.inj e).1]; congr 1
    have f : ∀ k ∈ F, (p.2 i).1 < k ↔ (q.2 i).1 < k := fun k m => by
     simpa using Finset.ext_iff.mp (congrArg (·.1) (congrFun (Prod.mk.inj e).2 ⟨k, m⟩)) i
    exact (le_total (p.2 i).1 (q.2 i).1).elim (fun h => r _ _ h (q.2 i).2 fun k m => (f k m).mp)
     fun h => (r _ _ h (p.2 i).2 fun k m => (f k m).mpr).symm
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
   Fintype.card_fin, Fintype.card_pi, Finset.card_powersetCard, Finset.card_univ] at c
  rw [Finset.prod_coe_sort F fun q => n.choose (min q n)] at c
  have ch (q) : ((n.choose (min q n) : ℕ) : ℝ) ≤ Real.exp (2 * s3_c q * s3_c n) := if G :
   min q n = 0 then by
    simpa [G] using Real.one_le_exp (by nlinarith [s3_t q, s3_t n])
   else by
    let k := min q n; have v : (0 : ℝ) < k := s3_m (by omega)
    let t := Real.sqrt (k / n); have o : 0 < t := Real.sqrt_pos.mpr (div_pos v u)
    have tk : t ^ 2 * n = k := by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ u.ne']
    have J : t ^ k * n.choose k ≤ Real.exp (t * n) := by
     simpa using ((Finset.single_le_sum (f := fun j => t ^ j * 1 ^ (n - j) * n.choose j) (fun _ _ =>
      by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right q n)))).trans_eq
       (add_pow t 1 n).symm).trans ((pow_le_pow_left₀
        (by positivity) (Real.add_one_le_exp t) n).trans_eq (by rw [← Real.exp_nat_mul, mul_comm]))
    have B := mul_le_mul ((pow_le_pow_left₀ (a := t⁻¹) (b := Real.exp t⁻¹) (by positivity)
     (by linarith [Real.add_one_le_exp t⁻¹]) k).trans_eq (by
      rw [← Real.exp_nat_mul, show (k : ℝ) * t⁻¹ = t * n by
       rw [mul_inv_eq_iff_eq_mul₀ o.ne']; nlinarith])) J (by positivity) (by positivity)
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ o.ne', one_pow, one_mul, ← Real.exp_add] at B
    refine B.trans <| s3_ab ?_
    have tn : t * n ≤ s3_c q * s3_c n := by
     rw [show t * n = Real.sqrt (k * n) by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ t * n)]; congr 1; nlinarith,
      Real.sqrt_mul v.le]
     exact s3_s (s3_X ((min_le_left q n))) (s3_t n)
    linarith
  refine (s3_z c).trans ?_; push_cast; rw [Real.exp_add]
  exact mul_le_mul ((pow_le_pow_left₀ (b := Real.exp 1) zero_le_two
   (by linarith [Real.add_one_le_exp (1 : ℝ)]) n).trans_eq (by rw [← Real.exp_nat_mul, mul_one]))
   ((Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q _ => ch q).trans_eq
    (by rw [← Real.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum]))
   (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
private theorem s3_aT {m} (w : STWord m) : ∀ b (x : Fin (m + b) → ℝ), x ∈ stVertices (iterS b w) → ∃
 y ∈ s3_f w m false, x ∈ s3_7 (s3_b m (m + b) y)
  | 0, x, g => by
   rcases s3_ad x with ⟨t, da, p, r⟩; let e : Fin m → ℝ := fun i => if 0 ≤ x (p i) then 1 else -1
   have d : ∀ i, |e i| = 1 := fun i => by dsimp only [e]; split_ifs <;> simp
   have de : descRearr x = fun i => e i * x (p i) := funext fun i => by
    rw [r]; dsimp [e]; split_ifs with h <;> simp [abs_of_nonneg, abs_of_neg, h, not_le.mp]
   have l : descRearr x ∈ stVertices w := de ▸ s3_aG w d p g
   exact ⟨_, ⟨⟨⟨l.1, fun i _ h _ => absurd h i.2.not_ge⟩, fun _ u _ v s => l.2 u.1 v.1 s⟩, t, da⟩,
    (e <| p.symm ·), p.symm, fun _ => d _, funext fun j => by
     change x j = _ * s3_b m m _ _; rw [s3_P, de]; simp only [Equiv.apply_symm_apply]
     have q : e (p.symm j) * e (p.symm j) = 1 := by rw [← sq, ← sq_abs, d, one_pow]
     linear_combination -x j * q⟩
  | b + 1, x, g => by
   rcases Set.mem_iUnion.mp (s3_aJ (iterS b w) g) with ⟨j, z, n, rfl⟩
   rcases s3_aT w b z n with ⟨y, o, e, p, d, rfl⟩
   let f : Fin (m + b + 1) → Fin (m + b + 1) := fun k => if h : k = j
    then .last _ else (p (s3_D j k h)).castSucc
   refine ⟨y, o, fun k => if h : k = j then 1 else e (s3_D j k h), s3_W f (fun _ _ q => by
    dsimp only [f] at q; split_ifs at q with a c c
    · exact a.trans c.symm
    · exact absurd q.symm (Fin.castSucc_ne_last _)
    · exact absurd q (Fin.castSucc_ne_last _)
    · simpa [s3_S] using congrArg j.succAbove (p.injective (Fin.castSucc_injective _ q))),
    fun k => by by_cases h : k = j <;> simp [h, d], funext fun k => ?_⟩
   by_cases h : k = j; · subst h; simp [s3_d, s3_W, f, s3_b]
   conv_lhs => rw [← s3_S j k h]
   simp only [s3_d, Fin.insertNth_apply_succAbove, dif_neg h]; congr 1
   change _ = s3_b m (m + (b + 1)) y (f k)
   simp only [s3_b, show (f k).1 = (p (s3_D j k h)).1 by simp [f, h]]
private def s3_H : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
 | a, [] => [(0, a)] | a, (u, v) :: b => (v, a) :: s3_H u b
private theorem s3_aU : ∀ a (b : List (ℕ × ℕ)), ∃ h : blockDim b + a = blockDim (s3_H a b), (∀ x,
 stNorm (blockSTWord (s3_H a b)) (s3_y h x) = stNorm (iterT a (blockSTWord b).dual) x) ∧
 List.Forall₂ (· ≤ ·) (s3_p (s3_H a b)) (s3_p ((a, 0) :: b))
  | a, [] => ⟨by simp [s3_H, blockDim], fun _ => rfl, .cons le_rfl .nil⟩
  | a, (u, v) :: b => by
   rcases s3_aU u b with ⟨d, n, p⟩
   refine ⟨by simp [s3_H, blockDim, ← d], fun x => ?_, .cons (by simp [blockDim, ← d]) p⟩
   change stNorm (iterT a (iterS v _)) _ = stNorm (iterT a (iterT v (iterS u _)).dual) x
   simp only [s3_af, s3_5]; exact s3_aK a (by simp [← d, Nat.add_assoc]) (s3_ap v d n) x
private theorem s3_aV {A : ℝ} (d : 1 < A) : ∀ c, IsGeometricBlocks A c → s3_q (s3_p c) ≤ s3_c
 (blockDim c) / (Real.sqrt A - 1)
  | [], _ => div_nonneg (Real.sqrt_nonneg _)
   (sub_pos.mpr (by rwa [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one])).le
  | (a, b) :: c, ⟨s, h⟩ => by
   have p : 0 < Real.sqrt A - 1 := sub_pos.mpr
    (by rwa [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one])
   refine (add_le_add le_rfl (s3_aV d c h)).trans ((le_div_iff₀ p).mpr ?_)
   rw [add_mul, div_mul_cancel₀ _ p.ne']
   nlinarith [show Real.sqrt A * s3_c (blockDim c) ≤ s3_c (blockDim ((a, b) :: c)) by
    unfold s3_c; rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by simpa [blockDim] using s)]
private theorem s3_au {A : ℝ} (a : List (ℕ × ℕ)) (b : ℕ) (o : s3_q (s3_p a) ≤ s3_c (blockDim a + b)
 / (Real.sqrt A - 1)) : ((stVertices (iterS b (blockSTWord a))).ncard : ℝ) ≤ Real.exp (blockExpConst
 A * ((blockDim a + b : ℕ) : ℝ)) := by
  classical
  let m := blockDim a; let n := m + b; let S := s3_q (s3_p a)
  have e : 1 ≤ n := (s3_o (blockSTWord a)).trans (m.le_add_right b)
  have i : ∀ l : List ℕ, (((l.map (· + 1)).prod : ℕ) : ℝ) ≤ Real.exp (2 * s3_q l) := fun l => by
   induction l with
   | nil => simp [s3_q]
   | cons d l j =>
    simp only [s3_q, List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul, mul_add,
     Real.exp_add]
    exact mul_le_mul (((show ((d + 1 : ℕ) : ℝ) ≤ (1 + s3_c d) ^ 2 by
     unfold s3_c; push_cast; nlinarith [Real.sq_sqrt d.cast_nonneg, Real.sqrt_nonneg d]).trans
     (pow_le_pow_left₀ (b := Real.exp (s3_c d)) (by linarith [s3_t d])
      (by linarith [Real.add_one_le_exp (s3_c d)]) 2)).trans_eq
     (by rw [← Real.exp_nat_mul]; push_cast; rfl)) j (by positivity) (by positivity)
  rcases s3_aR a m false with ⟨c, s, r⟩; let C := c.toFinset
  let B := 3 * n + 2 * S * s3_c n
  have k : stVertices (iterS b (blockSTWord a)) ⊆ ⋃ y ∈ C, s3_7 (s3_b m n y) := fun x h =>
   let ⟨y, u, v⟩ := s3_aT _ b x h; Set.mem_biUnion (c.mem_toFinset.mpr u) v
  have f : ((stVertices (iterS b (blockSTWord a))).ncard : ℝ) ≤ C.card * Real.exp B :=
   (s3_z ((Set.ncard_le_ncard k (C.finite_toSet.biUnion fun _ _ => (s3_aS e _
    (Finset.range n) fun _ ⟨_, h, _⟩ => by simpa using h).1)).trans (s3_ak C _))).trans <| by
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (g := fun _ => Real.exp B) fun y h => ?_).trans (by simp)
    rcases r y (c.mem_toFinset.mp h) with ⟨F, u, v⟩
    rcases s3_at (x := s3_b m n y) m le_rfl (fun _ h => dif_pos h) (fun _ l => dif_neg
     (Nat.not_lt.mpr l)) u (by simpa using v) with ⟨G, p, q⟩
    refine (s3_aS e _ G p).2.trans (s3_ab ?_)
    have : s3_c m ≤ s3_c n := s3_X ((m.le_add_right b))
    have qn : s3_c n ^ 2 = n := Real.sq_sqrt n.cast_nonneg
    dsimp only [B]; nlinarith [qn, s3_s (q.trans
     (add_le_add_left this _)) (s3_t n)]
  rw [← Set.ncard_coe_finset C, c.coe_toFinset] at f
  refine f.trans ((s3_s ((s3_z s).trans (i _))
   (by positivity)).trans ?_)
  rw [← Real.exp_add]; refine s3_ab ?_; unfold blockExpConst; dsimp only [B]
  have := (s3_s o (s3_t n)).trans_eq
   (by unfold s3_c; rw [div_mul_eq_mul_div, Real.mul_self_sqrt n.cast_nonneg])
  nlinarith [s3_aQ (s3_p a), show 1 ≤ s3_c n by simpa [s3_c] using s3_X e, show (3 + 4
   / (Real.sqrt A - 1)) * n = 3 * (n : ℝ) + 4 * (n / (Real.sqrt A - 1)) by ring]

/-- Affirmative resolution of Gowers's Section 7(C) single-exponential conjecture (p. 107): for
every `α > 1` and every `α`-geometric block sequence `bs`, both the vertex count and the facet
count of the unit ball of `blockSTWord bs` are bounded above by
`exp((3 + 4 / (√α - 1)) · blockDim bs)`. -/
theorem geometric_block_stPolytope_single_exp (α : ℝ) (hα : 1 < α)
    (bs : List (ℕ × ℕ)) (hbs : IsGeometricBlocks α bs) :
    ((stVertices (blockSTWord bs)).ncard : ℝ) ≤
      Real.exp (blockExpConst α * (blockDim bs : ℝ)) ∧
    ((stFacets (blockSTWord bs)).ncard : ℝ) ≤
      Real.exp (blockExpConst α * (blockDim bs : ℝ)) := by
 have S := s3_aV hα bs hbs
 refine ⟨by simpa only [iterS, Nat.add_zero] using s3_au bs 0 (by simpa using S), ?_⟩
 rw [(stUnitBall_polytope_and_facet_duality (blockSTWord bs)).2.2.2.1]
 cases bs with
 | nil => exact s3_au [] 0 (by simpa using S)
 | cons p bs =>
  rcases s3_aU p.1 bs with ⟨d, n, f⟩
  have e : blockDim (p :: bs) = blockDim (s3_H p.1 bs) + p.2 := by simp [blockDim, ← d]
  have b : ∀ x, s3_y e x ∈ stUnitBall (iterS p.2 (blockSTWord (s3_H p.1 bs))) ↔ x ∈ stUnitBall
   (blockSTWord (p :: bs)).dual := fun x => by
   change stNorm _ _ ≤ 1 ↔ stNorm (iterT p.2 (iterS p.1 _)).dual x ≤ 1
   rw [s3_af, s3_5, show stNorm (iterS p.2 _) (s3_y e x) = _ from s3_ap p.2 d n x]
  have m : ∀ {u v}, List.Forall₂ (· ≤ ·) u v → s3_q u ≤ s3_q v := fun h => by
   induction h with
   | nil => exact le_refl 0
   | cons h _ i => exact add_le_add (Real.sqrt_le_sqrt (s3_z h)) i
  have c : ∀ z, s3_y e (s3_y e.symm z) = z := fun _ => rfl
  refine (s3_z (s3_Y (f := s3_y e.symm) (s3_O _).1 le_rfl fun x g => ⟨s3_y e x, ⟨(b
   x).mpr g.1, fun u l v k ⟨a, t, r, q, o, s⟩ => funext fun i => congrFun (g.2 ((b _).mp ((c u).symm
    ▸ l)) ((b _).mp ((c v).symm ▸ k)) ⟨a, t, r, q, o, funext fun j => congrFun s (j.cast e)⟩)
     (i.cast e.symm)⟩,
    rfl⟩).2).trans ?_
  simpa [← e] using s3_au (s3_H p.1 bs) p.2 (by rw [← e]; exact (m f).trans S)
private theorem s3_av : ∀ d : List (ℕ × ℕ), altCount (blockSTWord d) ≤ 2 * d.length
 | [] => le_refl 0
 | (a, b) :: d => by
  have s : ∀ c {n} (w : STWord n), altCount (iterS c w) ≤ altCount w + 1 ∧ altCount (iterT c w) ≤
   altCount w + 1 := fun c => by
   induction c with
   | zero => exact fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩
   | succ c i => intro _ w; cases c with
    | zero => cases w <;> simp [iterS, iterT, altCount, STWord.headOp]
    | succ => simpa [iterS, iterT, altCount, STWord.headOp] using i w
  have := (s b (iterS a (blockSTWord d))).2; have := (s a (blockSTWord d)).1; have := s3_av d
  change altCount (iterT b (iterS a _)) ≤ 2 * (d.length + 1); omega
private theorem s3_Q {n} (x : Fin n → ℝ) : lpNorm 2 x = Real.sqrt (∑ i, x i ^ 2) := by
 simp only [lpNorm, Real.sqrt_eq_rpow, Real.rpow_two, sq_abs]
private theorem s3_aw (x : Fin 1 → ℝ) : stNorm .base x = lpNorm 2 x := by
 rw [s3_Q, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]; rfl
private theorem s3_U {k a b} (w : STWord k) (e : k * a ≤ k * b + b ^ 2) {C : ℝ} (F : 0 ≤ C) (E : ∀
 z, stNorm w z ≤ C * lpNorm 2 z) (x : Fin (k + b + a) → ℝ) : stNorm (iterS a (iterT b w)) x ≤ C *
 lpNorm 2 x := by
  rcases s3_ad x with ⟨H, da, p, m⟩; let d := descRearr x
  let f := fun t => if h : t < k + b + a then d ⟨t, h⟩ else 0
  rw [← show stNorm (iterS a (iterT b w)) d = stNorm _ x by
   change stNorm _ (descRearr x) = _; rw [funext m, s3_al (s3_e _), s3_Z], s3_Q,
   ← (s3_h fun i _ => show descRearr x i ^ 2 = _ by rw [m i, sq_abs]).trans
    (Equiv.sum_comp p (x · ^ 2))]
  rcases s3_aq a (iterT b w) H da with ⟨g, G, A, D⟩
  rw [D, s3_6 b w (fun _ => le_max_of_le_right G) fun _ _ h => max_le_max_right _ (da
   (s3_g h))]
  suffices h : ∑ i : Fin k, max (d ⟨i.1, by omega⟩) g ^ 2 ≤ ∑ j, d j ^ 2 from (E _).trans
   (s3_l (by rw [s3_Q]; exact Real.sqrt_le_sqrt h) F)
  by_cases o : ∃ r < k, f r < g
  · rcases s3_J o with ⟨r, ⟨c, s⟩, B⟩
    have n (t) (h : t < r) : g ≤ f t := not_lt.mp fun q => B t h ⟨h.trans c, q⟩
    have l (t) (u : r ≤ t) (v : t < k + b + a) : f t ≤ g := by
     simp only [f, dif_pos v, dif_pos (by omega : r < k + b + a)] at s ⊢
     exact (da (s3_g u)).trans s.le
    rw [s3_u (by omega : r ≤ k + b) _ (fun t => max (f t) g) fun i =>
     by simp [f, d, show i.1 < k + b + a by omega],
     s3_u (by omega : r ≤ k + b + a) _ f fun j => (dif_pos j.2).symm, s3_h fun _
     h => max_eq_left (n _ (s3_C h)), s3_h fun _ h => max_eq_right (l
     _ (s3_r h).1 (by have := (s3_r h).2; omega)), Finset.sum_const,
     Nat.card_Ico, nsmul_eq_mul] at A
    have y := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico r (k + b + a)) f 1
    simp only [Pi.one_apply, mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at y
    rw [mul_comm] at y
    rw [show ∑ t ∈ Finset.Ico r (k + b + a), f t = (k + b - r : ℕ) * g by linarith,
     mul_pow, Nat.card_Ico] at y
    have nt : ((k - r : ℕ) : ℝ) * (k + b + a - r : ℕ) ≤ ((k + b - r : ℕ) : ℝ) ^ 2 := by
     exact_mod_cast show (k - r) * (k + b + a - r) ≤ (k + b - r) ^ 2 by
      zify [c.le, show r ≤ k + b by omega, show r ≤ k + b + a by omega]
      nlinarith [show (k : ℤ) * a ≤ k * b + b ^ 2 by exact_mod_cast e]
    rw [s3_u c.le _ (fun t => max (f t) g ^ 2) fun i => by
     simp [f, show i.1 < k + b + a by omega],
     s3_u (by omega : r ≤ k + b + a) _ (fun t => f t ^ 2) fun j => by simp [f, j.2],
     s3_h fun _ h => congrArg (· ^ 2) (max_eq_left (n _ (s3_C h))),
     s3_h fun _ h => congrArg (· ^ 2) (max_eq_right (l _ (s3_r h).1
      (by have := (s3_r h).2; omega))), Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    nlinarith [pow_pos (s3_m (by omega) : (0 : ℝ) < (k + b - r : ℕ)) 2,
     s3_l y (Nat.cast_nonneg (k - r)), Finset.sum_nonneg fun t (_ : t ∈
     Finset.Ico r (k + b + a)) => sq_nonneg (f t)]
  · rw [s3_u le_rfl _ (fun t => f t ^ 2) fun i => by
     have h : g ≤ f i.1 := not_lt.mp fun q => o ⟨i.1, i.2, q⟩
     simp only [f, dif_pos (by omega : i.1 < k + b + a)] at h ⊢; rw [max_eq_left h],
     s3_u (by omega : k ≤ k + b + a) _ (fun t => f t ^ 2) fun j => by simp [f, j.2],
     Finset.Ico_self, Finset.sum_empty]
    linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.Ico k (k + b + a)) => sq_nonneg (f t)]
private theorem s3_ax {n} (w : STWord n) {C : ℝ} (b : 0 < C) (a : ∀ y, stNorm w.dual y ≤ C * lpNorm
 2 y) (x : Fin n → ℝ) : 1 / C * lpNorm 2 x ≤ stNorm w x := by
  rcases (s3_Q x ▸ Real.sqrt_nonneg _ : 0 ≤ lpNorm 2 x).eq_or_lt with e | p
  · rw [← e, mul_zero]; exact (s3_e w).1 x
  · rw [one_div_mul_eq_div, div_le_iff₀ b]
    have : s3_a x x = lpNorm 2 x ^ 2 := by
     rw [s3_a, s3_Q, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; simp [sq]
    nlinarith [(s3_0 w x x).trans (s3_l (a x) ((s3_e w).1 x))]
private theorem s3_aW (z : Fin 2 → ℝ) : stNorm (.stepS .base) z ≤ Real.sqrt 2 * lpNorm 2 z := by
 rcases opS_eq_waterFill le_rfl (s3_e .base) z with ⟨o, _, s⟩
 have w : 0 ≤ waterFill z 0 := le_max_of_le_left ((s3_ad z).1 0)
 rw [show stNorm (.stepS .base) z = waterFill z 0 from o.trans (abs_of_nonneg w), ← Real.sqrt_sq w,
  s3_Q, ← Real.sqrt_mul zero_le_two]
 exact Real.sqrt_le_sqrt (by simpa [Fin.sum_univ_one, ← s, sq_abs, mul_comm]
  using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (|z ·|) 1)
private theorem s3_8 {P : ℝ → ℝ} (a : IsOrliczFunction P) {u : ℝ} (h : 0 ≤ u) : 0 ≤ P u :=
 h.eq_or_lt.elim (· ▸ a.1.ge) fun p => (a.2.2.2 u p).le
private theorem s3_9 {P : ℝ → ℝ} (a : IsOrliczFunction P) {c u : ℝ} (d : 0 ≤ c) (e : c ≤ 1) (b : 0 ≤
 u) : P (c * u) ≤ c * P u := by
  simpa [a.1] using a.2.2.1.2 (le_refl (0 : ℝ)) b (sub_nonneg.mpr e) d (by ring)
private theorem s3_ay {n} {P : ℝ → ℝ} (c : IsOrliczFunction P) (x : Fin n → ℝ) : {r : ℝ | 0 < r ∧ ∑
 i, P (|x i| / r) ≤ 1}.Nonempty := by
  let s := ∑ i, |x i|; let R := max 1 (P 1) * (1 + s)
  have b : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have a : 0 < R := mul_pos (one_pos.trans_le (le_max_left _ _)) (by linarith)
  refine ⟨R, a, (Finset.sum_le_sum (g := fun i => |x i| / R * P 1) fun i _ => ?_).trans ?_⟩
  · have := Finset.single_le_sum (f := (|x ·|)) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    simpa [mul_one] using s3_9 c (u := 1) (by positivity) ((div_le_one a).mpr
     (by nlinarith [le_max_left 1 (P 1)])) zero_le_one
  · rw [← Finset.sum_mul, ← Finset.sum_div, div_mul_eq_mul_div, div_le_one a]
    change s * P 1 ≤ R; dsimp only [R]
    nlinarith [le_max_right 1 (P 1), s3_l (le_max_right 1 (P 1)) b]
private theorem s3_aX {P : ℝ → ℝ} (d : IsOrliczFunction P) (D : P 1 = 1) : StrictMonoOn P (Set.Ici
 0) ∧ (∀ y, 0 < y → y ≤ 1 → 0 < orliczInv P y ∧ orliczInv P y ≤ 1 ∧ P (orliczInv P y) = y) ∧ ∀ j k :
 ℕ, 1 ≤ j → j ≤ k → orliczInv P (1 / k) ≤ orliczInv P (1 / j) ∧ (j : ℝ) * orliczInv P (1 / j) ≤ k *
 orliczInv P (1 / k) := by
  have l : StrictMonoOn P (Set.Ici 0) := fun a (C : 0 ≤ a) b (B : 0 ≤ b) h => C.eq_or_lt.elim (fun e
   => e ▸ d.1.symm ▸ d.2.2.2 b (e ▸ h)) fun p => by
    have q := p.trans h; have s := s3_9 d (by positivity) ((div_le_one q).mpr h.le) B
    rw [div_mul_cancel₀ _ q.ne'] at s; nlinarith [(div_lt_one q).mpr h, d.2.2.2 b q]
  have iv : ∀ y, 0 < y → y ≤ 1 → 0 < orliczInv P y ∧ orliczInv P y ≤ 1 ∧ P (orliczInv P y) = y :=
   fun y o y1 => by
    rcases intermediate_value_Icc zero_le_one (d.2.1.mono Set.Icc_subset_Ici_self) ⟨d.1.symm ▸ o.le,
     D.symm ▸ y1⟩ with ⟨u, ⟨i, A⟩, uy⟩
    have e : orliczInv P y = u := le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ ⟨i, uy.ge⟩) (le_csInf
     ⟨u, i, uy.ge⟩ fun _ ⟨z, x⟩ => not_lt.mp (x.not_gt <| uy ▸ l z i ·))
    exact e.symm ▸ ⟨lt_of_le_of_ne i fun f => o.ne' (by rw [← uy, ← f, d.1]), A, uy⟩
  refine ⟨l, iv, fun j k r h => ?_⟩
  have n : (0 : ℝ) < j := s3_m r; have m : (0 : ℝ) < k := s3_m (by omega)
  rcases iv _ (by positivity) ((div_le_one m).mpr (Nat.one_le_cast.mpr (by omega))) with ⟨u, _, w⟩
  rcases iv _ (by positivity) ((div_le_one n).mpr (Nat.one_le_cast.mpr r)) with ⟨v, _, t⟩
  refine ⟨not_lt.mp fun g => (one_div_le_one_div_of_le n (s3_z h)).not_gt (w ▸ t ▸ l v.le
   u.le g), (div_le_iff₀' m).mp <| not_lt.mp fun g => ?_⟩
  have q := s3_9 d (c := (j : ℝ) / k) (by positivity) ((div_le_one m).mpr (s3_z h)) v.le
  rw [t, show (j : ℝ) / k * (1 / j) = 1 / k by field_simp, ← w] at q; rw [mul_div_right_comm] at g
  exact q.not_gt (l u.le (Set.mem_Ici.mpr (by positivity)) g)
private theorem s3_I {n} (w : STWord n) {m} (a : 1 ≤ m) (b : m ≤ n) : 0 < stFund w m :=
 have e := ((stNorm_dual_and_fundamental w).2 m a b).1
 lt_of_le_of_ne (e ▸ (s3_e w).1 _) fun g => by
  simpa [show 0 < m by omega] using congrFun (((s3_e w).2.1 _).mp (e.trans g.symm)) ⟨0, by omega⟩
private theorem s3_aY : ∀ {n} (w : STWord n), stFund w 1 = 1
 | _, .base => rfl | _ + 1, .stepT u | _ + 1, .stepS u => by simpa [stFund, s3_o u] using s3_aY u
private theorem s3_az : ∀ {n} (w : STWord n) {m}, 1 ≤ m → m < n → stFund w (m + 1) = stFund w m ∨
 stFund w (m + 1) = ((m + 1 : ℕ) : ℝ) / m * stFund w m
  | _, .base, _, _, _ => by omega
  | k + 1, .stepT u, m, a, _ => if h : m < k then by
   simpa [stFund, Nat.min_eq_left h, min_eq_left h.le] using s3_az u a h
   else Or.inl (by simp [stFund, show m = k by omega])
  | k + 1, .stepS u, m, a, _ => if h : m < k then by
   simpa [stFund, show m + 1 ≤ k by omega, h.le] using s3_az u a h
   else Or.inr (by simp [stFund, show m = k by omega])
private theorem s3_V : ∀ {n} (w : STWord n) {m}, 1 ≤ m → m ≤ n → gowersOrlicz w (1 / stFund w m) ≤ 1
 / m
  | _, .base, m, _, _ => by simp [show m = 1 by omega, gowersOrlicz, stFund]
  | k + 1, .stepS u, m, a, _ => if h : m ≤ k then by
   simpa [gowersOrlicz, stFund, h] using s3_V u a h
   else by
    have b := s3_o u; have := (s3_I u b le_rfl).ne'
    have : (k : ℝ) ≠ 0 := s3_M (by omega)
    simp only [show m = k + 1 by omega, gowersOrlicz, stFund, show ¬ k + 1 ≤ k by omega,
     ↓reduceIte, show 1 / (((k + 1 : ℕ) : ℝ) / k * stFund u k) = k / ((k + 1 : ℕ) : ℝ) * (1 / stFund
      u k) by field_simp]
    exact (s3_9 (gowersOrlicz_structure_and_young u).1 (by positivity) ((div_le_one
     (by positivity)).mpr (by exact_mod_cast k.le_succ)) (one_div_pos.mpr (s3_I u b
     le_rfl)).le).trans ((s3_l (s3_V u b le_rfl) (by positivity)).trans_eq
      (by field_simp))
  | k + 1, .stepT u, m, a, _ => by
   have b := s3_o u; have c : (0 : ℝ) < k := s3_m b; by_cases h : m ≤ k
   · simp only [gowersOrlicz, gowersStep, stFund, min_eq_left h]
     exact max_le ((mul_le_of_le_one_left (s3_8 (gowersOrlicz_structure_and_young u).1
      (one_div_pos.mpr (s3_I u a h)).le) ((div_le_one (by positivity)).mpr
       (by exact_mod_cast k.le_succ))).trans (s3_V u a h))
      (by linarith [s3_V u a h, show (0 : ℝ) ≤ 1 / (k * (k + 1 : ℕ)) by positivity])
   · have s := s3_V u b le_rfl; have := c.ne'; have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
     simp only [show m = k + 1 by omega, gowersOrlicz, gowersStep, stFund,
      min_eq_right k.le_succ]
     exact max_le ((s3_l s (by positivity)).trans_eq (by field_simp))
      ((sub_le_sub_right s _).trans_eq (by field_simp; push_cast; ring))
private theorem s3_ai {n} (w : STWord n) {t : ℝ} (a : 0 ≤ t) : stFund w n / n * t ≤ gowersOrlicz w t
 ∧ ∀ m, 1 ≤ m → m ≤ n → (stFund w m * t - 1) / m ≤ gowersOrlicz w t := by
  have l := (gowersOrlicz_structure_and_young w).2.2.2.2.2.2.1 t
  have b : BddAbove (insert (stFund w n / n * |t|) {r : ℝ
   | ∃ m ∈ Finset.Icc 1 n, r = (stFund w m * |t| - 1) / m}) :=
   ((((Finset.Icc 1 n).finite_toSet.image fun m : ℕ => (stFund w m * |t| - 1) / m).subset
    (by rintro _ ⟨m, h, rfl⟩; exact ⟨m, h, rfl⟩)).insert _).bddAbove
  exact ⟨by simpa [abs_of_nonneg a] using (le_csSup b (Set.mem_insert _ _)).trans l, fun m p q =>
   by simpa [abs_of_nonneg a] using
    (le_csSup b (.inr ⟨m, Finset.mem_Icc.mpr ⟨p, q⟩, rfl⟩)).trans l⟩
private theorem s3_i {n} (w : STWord n) {P : ℝ → ℝ} (o : IsOrliczFunction P) (R : P 1 = 1) (E : ∀ k,
 1 ≤ k → k ≤ n → 1 / 2 ≤ stFund w k * orliczInv P (1 / k) ∧ stFund w k * orliczInv P (1 / k) ≤ 2) (x
 : Fin n → ℝ) : 1 / 4 * orliczNorm P x ≤ stNorm w x ∧ stNorm w x ≤ 8 * orliczNorm P x := by
  have m := s3_o w; rcases s3_aX o R with ⟨M, iv, _⟩
  let F := gowersOrlicz w; rcases gowersOrlicz_structure_and_young w with ⟨G, _, _, _, T, _⟩
  have K : ∀ {d : ℕ}, 1 ≤ d → 0 < orliczInv P (1 / d) ∧ P (orliczInv P (1 / d)) = 1 / d := fun h =>
   let q := iv _ (by positivity) ((div_le_one (s3_m h)).mpr
    (Nat.one_le_cast.mpr h)); ⟨q.1, q.2.2⟩
  have J : ∀ {d}, 1 ≤ d → d ≤ n → ∀ {t}, 0 ≤ t → t ≤ 2 / stFund w d → P (t / 4) ≤ stFund w d / d *
   (t / 2) := fun {d} a b {t} c A => by
   rcases K a with ⟨u, H⟩; have f := s3_I w a b; have := u.ne'
   have q := s3_s ((le_div_iff₀ f).mp A) u.le; rw [mul_assoc] at q
   rw [show t / 4 = t / (4 * orliczInv P (1 / d)) * orliczInv P (1 / d) by field_simp]
   refine (s3_9 o (by positivity) ((div_le_one (by positivity)).mpr
    (by nlinarith [s3_l (E d a b).1 c])) u.le).trans ?_
   rw [H, div_mul_div_comm, mul_one, div_mul_div_comm (stFund w d), div_le_div_iff₀
    (by positivity) (by positivity)]
   nlinarith [s3_l (E d a b).1 (mul_nonneg c d.cast_nonneg)]
  have C : ∀ {d}, 1 ≤ d → d ≤ n → ∀ {v}, 0 ≤ v → P v ≤ 1 / d → F (v / 2) ≤ 1 / d := fun {d} a b {v}
   l S => by
    rcases K a with ⟨u, H⟩; have f := s3_I w a b
    have := (not_lt.mp fun g => S.not_gt (H ▸ M u.le l g)).trans ((le_div_iff₀' f).mpr (E _ a b).2)
    exact (T.monotoneOn (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity))
     (by rw [div_le_div_iff₀ two_pos f]; linarith [(le_div_iff₀ f).mp this])).trans (s3_V w a b)
  rcases stSpace_luxemburg_amemiya_sandwich w x with ⟨O, N, _⟩
  refine ⟨(le_csInf (s3_ay G x) fun r ⟨Q, D⟩ => ?_).trans O, N.trans ?_⟩
  · suffices orliczNorm P x ≤ 4 * r by linarith
    refine csInf_le ⟨0, fun _ h => h.1.le⟩
     ⟨by positivity, (Finset.sum_le_sum fun i _ => ?_).trans D⟩
    let t := |x i| / r; have c : 0 ≤ t := by positivity
    rw [mul_comm (4 : ℝ), div_mul_eq_div_div]; change P (t / 4) ≤ F t
    by_cases A : t ≤ 2 / stFund w n
    · exact (J m le_rfl c A).trans ((s3_l (by linarith) (div_nonneg (s3_I w m
       le_rfl).le n.cast_nonneg)).trans (s3_ai w c).1)
    · rcases s3_J (P := fun d => ∃ _ : d + 1 ≤ n, 2 / stFund w (d + 1) < t) ⟨n - 1, by omega,
       by simpa [show n - 1 + 1 = n by omega] using not_le.mp A⟩ with ⟨d, ⟨p, gt⟩, I⟩
      have B : 1 ≤ d := by_contra fun _ => by
       have q := (s3_ai w c).2 1 le_rfl m; simp [show d = 0 by omega, s3_aY] at gt q
       linarith [Finset.single_le_sum (fun j _ => s3_8 G (by positivity : 0 ≤ |x j| / r))
        (Finset.mem_univ i)]
      have f := s3_I w B (by omega); have L := s3_I w d.succ_pos p; have := f.ne'
      have : (d : ℝ) ≠ 0 := s3_M (by omega)
      refine (J B (by omega) c (not_lt.mp fun g => I (d - 1) (by omega) ⟨by omega,
       by simpa [show d - 1 + 1 = d by omega] using g⟩)).trans ((s3_l (show t /
        2 ≤ t - 1 / stFund w (d + 1) by
         rw [le_sub_comm, div_le_iff₀ L]; linarith [(div_lt_iff₀ L).mp gt])
        (by positivity)).trans ?_)
      rcases s3_az w B p with e | e
      · exact (le_of_eq (by rw [e]; field_simp)).trans ((s3_ai w c).2 d B (by omega))
      · have : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact (le_of_eq (by rw [e]; field_simp)).trans ((s3_ai w c).2 _ d.succ_pos p)
  · suffices amemiyaNorm F x / 8 ≤ orliczNorm P x by linarith
    have B : BddBelow {y : ℝ | ∃ k : ℝ, 0 < k ∧ y = (1 + ∑ i, F (k * |x i|)) / k} := ⟨0, by
     rintro _ ⟨_, q, rfl⟩; exact div_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
      s3_8 G (mul_nonneg q.le (abs_nonneg _)))) q.le⟩
    refine le_csInf (s3_ay o x) fun r ⟨Q, D⟩ => (div_le_iff₀ (by norm_num)).mpr <|
     (csInf_le B ⟨1 / (2 * r), by positivity, rfl⟩).trans ?_
    have s : ∑ i, F (1 / (2 * r) * |x i|) ≤ 2 * ∑ i, P (|x i| / r) + 1 := (Finset.sum_le_sum (g :=
     fun i => 2 * P (|x i| / r) + 1 / n) fun i _ => by
      let v := |x i| / r; have l : 0 ≤ v := by positivity
      have : (0 : ℝ) ≤ 1 / n := by positivity
      rw [show 1 / (2 * r) * |x i| = v / 2 by ring]
      refine if h : 1 / (n : ℝ) ≤ P v then ?_
       else by linarith [C m le_rfl l (by linarith), s3_8 o l]
      rcases s3_J (P := fun d => d < n ∧ 1 / ((d + 1 : ℕ) : ℝ) ≤ P v) ⟨n - 1,
       by omega, by simpa [show n - 1 + 1 = n by omega] using h⟩ with ⟨d, ⟨p, ge⟩, I⟩
      refine if z : d = 0 then by
       subst z; simp at ge
       linarith [show F (v / 2) ≤ 1 by simpa using C le_rfl m l ((Finset.single_le_sum
        (fun j _ => s3_8 o (by positivity : 0 ≤ |x j| / r))
        (Finset.mem_univ i)).trans (by simpa using D))]
      else by
       have : (1 : ℝ) / d ≤ 2 * (1 / (d + 1 : ℕ)) := by
        rw [mul_one_div, div_le_div_iff₀ (s3_m (by omega)) (s3_m d.succ_pos), one_mul]
        exact_mod_cast (by omega : d + 1 ≤ 2 * d)
       linarith [C (d := d) (by omega) p.le l (not_lt.mp fun g => I (d - 1) (by omega)
        ⟨by omega, by simpa [show d - 1 + 1 = d by omega] using g.le⟩)]).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
       nsmul_eq_mul, mul_one_div_cancel (by positivity)])
    rw [one_div] at s; rw [div_eq_mul_inv, one_div, inv_inv]; nlinarith
private theorem s3_aZ {s} (w : STWord s) (a b k : ℕ) (k1 : 1 ≤ k) (f : k ≤ s + a + b) : stFund
 (iterT b (iterS a w)) k = if k ≤ s then stFund w k else ((min k (s + a) : ℕ) : ℝ) / s * stFund w s
 := by
  have := s3_o w
  have l (c) : ∀ j, 1 ≤ j → j ≤ s + c → stFund (iterS c w) j = if j ≤ s
   then stFund w j else (j : ℝ) / s * stFund w s := by
   induction c with
   | zero => intro _ _ h; simp [iterS, show _ ≤ s by omega]
   | succ c d =>
    intro j e _; change (if j ≤ s + c then _ else _) = _; split_ifs with p q q
    · rw [d j e p, if_pos q]
    · rw [d j e p, if_neg q]
    · omega
    · rw [show j = s + c + 1 by omega]; change _ * stFund (iterS c w) (s + c) = _
      rw [d _ (by omega) le_rfl]; split_ifs; · simp [show c = 0 by omega]
      simp only [Nat.add_eq]
      have : ((s + c : ℕ) : ℝ) ≠ 0 := s3_M (by omega); field_simp
  have i (c) : ∀ {m} (u : STWord m) j, j ≤ m + c → stFund (iterT c u) j = stFund u (min j m) := by
   induction c with
   | zero => intro _ _ _ h; rw [Nat.add_zero] at h; rw [iterT, min_eq_left h]
   | succ c d =>
    intro _ u _ _; exact (d u _ (min_le_right _ _)).trans
     (by rw [min_assoc, min_eq_right (Nat.le_add_right _ c)])
  rw [i b _ k f, l a _ (by omega) (min_le_right _ _)]; split_ifs with ks g
  · rw [min_eq_left (by omega)]
  · simp [show a = 0 by omega, min_eq_right (by omega : s ≤ k),
     div_self (s3_M (by omega) : (s : ℝ) ≠ 0)]
  · omega
  · rfl
private theorem s3_a0 (P : ℝ → ℝ) (n : ℕ) (E : IsOrliczFunction P) (v : P 1 = 1) (N : 1 ≤ n) : ∃ w :
 STWord n, altCount w ≤ 2 * Nat.clog 2 n ∧ (∀ x, 1 / 4 * orliczNorm P x ≤ stNorm w x ∧ stNorm w x ≤
 8 * orliczNorm P x) ∧ ((stVertices w).ncard : ℝ) ≤ Real.exp (13 * n) ∧ ((stFacets w).ncard : ℝ) ≤
 Real.exp (13 * n) := by
  rcases s3_aX E v with ⟨G, iv, o⟩; let u := fun k : ℕ => orliczInv P (1 / k)
  have p : ∀ k : ℕ, 1 ≤ k → 0 ≤ u k := fun k h => (iv _
   (by positivity) ((div_le_one (s3_m h)).mpr (Nat.one_le_cast.mpr h))).1.le
  have r := iv 1 one_pos le_rfl
  have B : orliczInv P 1 = 1 := le_antisymm r.2.1 (not_lt.mp fun g => (r.2.2.trans v.symm).not_lt (G
   r.1.le (Set.mem_Ici.mpr zero_le_one) g))
  have bd : ∀ M, 1 ≤ M → ∃ d, 2 ^ d.length < 2 * M ∧ IsGeometricBlocks 2 d ∧ blockDim d = M ∧ (∀ k,
   1 ≤ k → k ≤ M → 1 / 2 ≤ stFund (blockSTWord d) k * u k ∧ stFund (blockSTWord d) k * u k ≤ 2) ∧
   stFund (blockSTWord d) M * u M ≤ 1 := fun M => by
   induction M using Nat.strong_induction_on with | h M K =>
   intro t; by_cases e : M = 1
   · subst e; exact ⟨[], one_lt_two, trivial, rfl, fun k _ _ => by
      simp [show k = 1 by omega, blockSTWord, stFund, u, B]; norm_num,
      by simp [blockSTWord, stFund, u, B]⟩
   rcases K (M / 2) (by omega) (by omega) with ⟨d, O, s, S, A, D⟩
   let w := blockSTWord d; let m := blockDim d; have f := s3_o w
   let l := stFund w m; have j := (s3_I w f le_rfl).le
   have mp : (0 : ℝ) < m := s3_m f; rw [← S] at A D
   have C : ∀ k : ℕ, m ≤ k → 1 / 2 ≤ (k : ℝ) / m * l * u k := fun k h => (A m f le_rfl).1.trans
    <| by
     rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ mp]
     nlinarith [s3_l (o m k f h).2 j]
   rcases s3_J (P := fun a => a = M - m ∨ 1 < ((m + a + 1 : ℕ) : ℝ) / m * l * u M) ⟨M - m, .inl rfl⟩
    with ⟨a, T, am⟩
   have aM : a ≤ M - m := not_lt.mp fun g => am _ g (.inl rfl)
   have a1 : ((m + a : ℕ) : ℝ) / m * l * u M ≤ 1 := if z : a = 0 then by
    simpa only [z, add_zero, div_self mp.ne', one_mul] using (s3_l (o m M f
     (by omega)).1 j).trans D
    else not_lt.mp fun g => am (a - 1) (by omega) (.inr
     (by simpa [show m + (a - 1) + 1 = m + a by omega] using g))
   have U : 1 / 2 ≤ ((m + a : ℕ) : ℝ) / m * l * u M := T.elim (fun _ =>
    by simpa [show m + a = M by omega] using C M (by omega)) fun gt => by
     have h := s3_s (show ((m + a + 1 : ℕ) : ℝ) ≤ 2 * (m + a : ℕ) by
      exact_mod_cast show m + a + 1 ≤ 2 * (m + a) by omega)
      (div_nonneg (mul_nonneg j (p M t)) mp.le)
     linarith [show ((m + a + 1 : ℕ) : ℝ) * (l * u M / m) = ((m + a + 1 : ℕ) : ℝ) / m * l * u M
      by ring, show 2 * ((m + a : ℕ) : ℝ) * (l * u M / m) =
       2 * (((m + a : ℕ) : ℝ) / m * l * u M) by ring]
   let b := M - m - a; have y : m + a + b = M := by omega
   refine ⟨(a, b) :: d, by rw [List.length_cons, pow_succ]; omega,
    ⟨by exact_mod_cast show 2 * m ≤ m + a + b by omega, s⟩, y, fun k i q => ?_, by
     change stFund (iterT b (iterS a w)) M * u M ≤ 1
     rwa [s3_aZ w a b M t y.ge, if_neg (by omega), min_eq_right (by omega)]⟩
   change _ ≤ stFund (iterT b (iterS a w)) k * _ ∧ stFund (iterT b (iterS a w)) k * _ ≤ _
   rw [s3_aZ w a b k i (q.trans_eq y.symm)]; split_ifs with H; · exact A k i H
   refine ⟨if I : k ≤ m + a then (min_eq_left I).symm ▸ C k (by omega)
    else (min_eq_right (by omega : m + a ≤ k)).symm ▸ U.trans (s3_l (o k M i
     q).1 (by positivity)),
    if J : k ≤ 2 * m then (mul_le_mul (s3_s (div_le_div_of_nonneg_right
     (s3_z (min_le_left _ _)) mp.le) j) (o m k f (by omega)).1 (p k i)
     (by positivity)).trans (by
      rw [mul_assoc]; nlinarith [(div_le_iff₀ mp).mpr (show (k : ℝ) ≤ 2 * m by
       exact_mod_cast J), mul_nonneg j (p m f)])
    else by
     let c := ((m + a : ℕ) : ℝ) / m * l; have F : 0 ≤ c := by positivity
     nlinarith [s3_s (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (min_le_right k (m + a))) mp.le) (mul_nonneg j (mul_nonneg k.cast_nonneg (p k i))),
      s3_l (o k M i q).2 F, show (M : ℝ) ≤ 2 * k by
       exact_mod_cast show M ≤ 2 * k by omega, show (0 : ℝ) < k from s3_m i,
      mul_nonneg F (p M t)]⟩
  rcases bd n N with ⟨d, O, s, rfl, Q, _⟩
  have c13 : blockExpConst 2 ≤ 13 := by
   have : (1.4 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
   rw [blockExpConst, show (13 : ℝ) = 3 + 10 by norm_num, add_le_add_iff_left,
    div_le_iff₀ (by linarith)]; linarith
  rcases geometric_block_stPolytope_single_exp 2 one_lt_two d s with ⟨L, R⟩
  have e := s3_ab (s3_s c13 (blockDim d).cast_nonneg)
  have bl : d.length ≤ Nat.clog 2 (blockDim d) := not_lt.mp fun g => by
   have := Nat.pow_le_pow_right two_pos g; rw [pow_succ] at this
   have := Nat.le_pow_clog one_lt_two (blockDim d); omega
  exact ⟨_, (s3_av d).trans (by omega), s3_i _ E v Q, L.trans e, R.trans e⟩

/-- Explicit logarithmic-alternation single-exponential ST-polytope approximations of Gowers's
dyadic `ℓ_2^{4^L}` spaces (distortion `√2`, rate `e^{7n}`), all `ℓ_p^n` spaces for `1 ≤ p < ∞` and
`n ≥ 1` (rate `e^{13n}` independent of `p` and `n`), and all normalized Orlicz spaces `ℓ_Φ^n`. -/
theorem lp_and_orlicz_dyadic_stPolytope_approximation :
    (∀ L : ℕ,
      blockDim (gowersDyadicBlocks L) = 4 ^ L ∧
      altCount (blockSTWord (gowersDyadicBlocks L)) ≤ 2 * L ∧
      (∀ x : Fin (blockDim (gowersDyadicBlocks L)) → ℝ,
        lpNorm 2 x ≤ stNorm (blockSTWord (gowersDyadicBlocks L)) x ∧
        stNorm (blockSTWord (gowersDyadicBlocks L)) x ≤ Real.sqrt 2 * lpNorm 2 x) ∧
      ((stVertices (blockSTWord (gowersDyadicBlocks L))).ncard : ℝ) ≤
        Real.exp (7 * (blockDim (gowersDyadicBlocks L) : ℝ)) ∧
      ((stFacets (blockSTWord (gowersDyadicBlocks L))).ncard : ℝ) ≤
        Real.exp (7 * (blockDim (gowersDyadicBlocks L) : ℝ))) ∧
    (∀ (p : ℝ) (n : ℕ), 1 ≤ p → 1 ≤ n →
      ∃ w : STWord n, altCount w ≤ 2 * Nat.clog 2 n ∧
        (∀ x : Fin n → ℝ, (1 / 4) * lpNorm p x ≤ stNorm w x ∧ stNorm w x ≤ 8 * lpNorm p x) ∧
        ((stVertices w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ)) ∧
        ((stFacets w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ))) ∧
    (∀ (Φ : ℝ → ℝ) (n : ℕ), IsOrliczFunction Φ → Φ 1 = 1 → 1 ≤ n →
      ∃ w : STWord n, altCount w ≤ 2 * Nat.clog 2 n ∧
        (∀ x : Fin n → ℝ,
          (1 / 4) * orliczNorm Φ x ≤ stNorm w x ∧ stNorm w x ≤ 16 * orliczNorm Φ x) ∧
        ((stVertices w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ)) ∧
        ((stFacets w).ncard : ℝ) ≤ Real.exp (13 * (n : ℝ))) := by
 refine ⟨fun L => ?_, fun p n I q => ?_, fun P n o A q => ?_⟩
 · let B := gowersDyadicBlocks
   have f : ∀ k, blockDim (B k) = 4 ^ k := fun k => by
    induction k with
    | zero => rfl
    | succ k h => simp only [B, gowersDyadicBlocks, blockDim, h]; ring
   have C : ∀ k, (B k).length = k ∧ IsGeometricBlocks 4 (B k) := fun k => by
    induction k with
    | zero => exact ⟨rfl, trivial⟩
    | succ k h =>
     refine ⟨congrArg (· + 1) h.1, ?_, h.2⟩
     change 4 * _ ≤ ((blockDim (B (k + 1)) : ℕ) : ℝ)
     rw [f k, f (k + 1), pow_succ]; push_cast; linarith
   have K : ∀ k y, stNorm (blockSTWord (B k)).dual y ≤ 1 * lpNorm 2 y := fun k => by
    induction k with
    | zero => exact fun y => (s3_aw y).trans_le (one_mul _).symm.le
    | succ k h =>
     intro y; change stNorm (iterT _ (iterS _ _)).dual y ≤ _; rw [s3_af, s3_5]
     exact s3_U _ (by rw [f k]; nlinarith) zero_le_one h y
   have t (j) : ∀ z, stNorm (iterS (4 ^ j) (blockSTWord (B j))) z ≤ Real.sqrt 2 * lpNorm 2 z := by
    induction j with
     | zero => exact s3_aW
     | succ j h =>
      exact s3_U _ (by rw [f j, pow_succ]; dsimp only; nlinarith [pow_pos (by norm_num : 0 < 4) j])
       (by positivity) h
   have D := geometric_block_stPolytope_single_exp 4 (by norm_num) _ (C L).2
   rw [show blockExpConst 4 = 7 by
    unfold blockExpConst; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num] at D
   exact ⟨f L, (s3_av (B L)).trans_eq (by rw [(C L).1]), fun x =>
    ⟨by simpa using s3_ax _ one_pos (K L) x,
    by
     cases L with
     | zero => exact (s3_aw x).trans_le (le_mul_of_one_le_left
      (s3_Q x ▸ Real.sqrt_nonneg _) (Real.sqrt_one ▸ Real.sqrt_le_sqrt one_le_two))
     | succ k => exact s3_U (a := 0) _ (by simp) (by positivity) (t k) x⟩, D⟩
 · have l : 0 < p := by linarith
   have o : IsOrliczFunction (|·| ^ p) := ⟨by simp [Real.zero_rpow l.ne'],
    continuous_abs.continuousOn.rpow_const fun _ _ => .inr l.le,
    ⟨convex_Ici 0, fun a (t : 0 ≤ a) b (v : 0 ≤ b) c d E f A => by
     simpa only [smul_eq_mul, abs_of_nonneg t, abs_of_nonneg v, abs_of_nonneg (add_nonneg
      (mul_nonneg E t) (mul_nonneg f v))] using (convexOn_rpow I).2 t v E f A⟩,
    fun _ h => Real.rpow_pos_of_pos (abs_pos.mpr h.ne') p⟩
   have e : ∀ x : Fin n → ℝ, orliczNorm (|·| ^ p) x = lpNorm p x := fun x => if z : x = 0 then by
     subst z; simp [((orliczNorm_isNorm_and_amemiya_bounds q o).1 0).2.1.mpr rfl, lpNorm,
      Real.zero_rpow l.ne', Real.zero_rpow (inv_ne_zero l.ne')]
    else by
     have ⟨i, J⟩ : ∃ i, x i ≠ 0 := by_contra fun h => z (funext fun i => by_contra (h ⟨i, ·⟩))
     let S := ∑ j, |x j| ^ p; let R := S ^ (1 / p)
     have u : 0 < S := (Real.rpow_pos_of_pos (abs_pos.mpr J) p).trans_le (Finset.single_le_sum (fun
      _ _ => Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i))
     have F : ∀ {r : ℝ}, 0 < r → ∑ j, |(|x j| / r)| ^ p = S / r ^ p := fun h => (Finset.sum_congr
      rfl fun _ _ => by
       rw [abs_of_nonneg (by positivity), Real.div_rpow (abs_nonneg _) h.le]).trans
       (Finset.sum_div _ _ _).symm
     have G : 0 < R := Real.rpow_pos_of_pos u _
     have H : R ^ p = S := by rw [← Real.rpow_mul u.le, one_div_mul_cancel l.ne', Real.rpow_one]
     exact le_antisymm (csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨G, show ∑ j,
      |(|x j| / R)| ^ p ≤ 1 by rw [F G, H, div_self u.ne']⟩) (le_csInf (s3_ay o x) fun r ⟨h, s⟩ =>
      not_lt.mp fun g => ((div_le_one (Real.rpow_pos_of_pos h p)).mp (F h ▸ s)).not_gt (H ▸
        Real.rpow_lt_rpow h.le g l))
   rcases s3_a0 _ n o (by simp) q with ⟨w, a, h, c⟩; simp only [e] at h; exact ⟨w, a, h, c⟩
 · rcases s3_a0 P n o A q with ⟨w, a, h, c⟩
   exact ⟨w, a, fun x => ⟨(h x).1, (h x).2.trans
    (by linarith [((orliczNorm_isNorm_and_amemiya_bounds q o).1 x).1])⟩, c⟩
private theorem s3_aa : ∀ m, (altSTWord m).dual = altTSWord m
 | 0 => rfl | m + 1 => congrArg STWord.stepT (congrArg STWord.stepS (s3_aa m))
private theorem s3_aA (m : ℕ) : (altTSWord m).dual = altSTWord m := s3_aa m ▸ s3_A _
private theorem s3_K {a b} (h : a ≤ b) : (2⁻¹ : ℝ) ^ b ≤ (2⁻¹ : ℝ) ^ a := pow_le_pow_of_le_one
 (by norm_num) (by norm_num) h
private theorem s3_aj {a b} (h : (2⁻¹ : ℝ) ^ a = (2⁻¹ : ℝ) ^ b) : a = b := by_contra fun e =>
 (lt_or_gt_of_ne e).elim (h.not_gt <| pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) ·)
  (h.not_lt <| pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) ·)
private theorem s3_a1 : ∀ n, ∑ t ∈ Finset.range n, (2⁻¹ : ℝ) ^ (t + 1) = 1 - (2⁻¹ : ℝ) ^ n
 | 0 => by simp
 | n + 1 => by rw [Finset.sum_range_succ, s3_a1 n, pow_succ]; ring
private noncomputable def s3_j (m : ℕ) : Fin (2 * m + 1) → ℝ := fun i => (2⁻¹ : ℝ) ^ min (i.1 / 2 +
 1) m
private noncomputable def s3_i' (m : ℕ) : Fin (2 * m + 1) → ℝ := fun i => if i.1 = 2 * m
 then 0 else (2⁻¹ : ℝ) ^ min ((i.1 + 1) / 2) (m - 1)
private theorem s3_L (m : ℕ) : (∀ i, 0 ≤ s3_j m i) ∧ Antitone (s3_j m) := ⟨fun _ =>
 by unfold s3_j; positivity, fun _ _ (h : _ ≤ _) => s3_K (by omega)⟩
private theorem s3_E' (m : ℕ) : (∀ i, 0 ≤ s3_i' m i) ∧ Antitone (s3_i' m) := ⟨fun _ =>
 by unfold s3_i'; split_ifs <;> positivity, fun _ _ (h : _ ≤ _) => by
  unfold s3_i'; split_ifs <;> first | exact le_refl 0 | positivity | omega | exact s3_K (by omega)⟩
private theorem s3_a2 : ∀ m, 1 ≤ m → s3_j m ∈ stUnitBall (altTSWord m) := by
 have b : ∀ m, ∑ t ∈ Finset.range (2 * m), (2⁻¹ : ℝ) ^ min (t / 2 + 1) m = 2 - 2 * (2⁻¹ : ℝ) ^ m :=
  fun m => (s3_h fun t h => by
   rw [min_eq_left (by have := s3_C h; omega)]).trans <| by
  induction m with
  | zero => simp
  | succ k i =>
   rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, i, show 2 * k / 2 = k
    by omega, show (2 * k + 1) / 2 = k by omega, pow_succ]; ring
 intro m hm; induction m with
 | zero => omega
 | succ k c => cases k with
  | zero =>
   change opT (stNorm (.stepS .base)) _ ≤ 1
   rw [s3_1 (s3_e (.stepS .base)) (s3_L 1).1 (s3_L 1).2, s3_ao .base (g := 1) (fun _ => (s3_L 1).1
    _) (fun _ _ h => (s3_L 1).2 h) (by rw [Fin.sum_univ_two]; simp [s3_j]; norm_num)]
   change |max _ _| ≤ 1; simp [s3_j]; norm_num
  | succ k =>
   let m := k + 1; change opT (stNorm (.stepS (altTSWord m))) (s3_j (m + 1)) ≤ 1
   rw [s3_1 (s3_e _) (s3_L (m + 1)).1 (s3_L (m + 1)).2]
   have a (i : Fin (2 * m + 1)) : max (s3_j (m + 1) i.castSucc.castSucc) ((2⁻¹ : ℝ) ^ m) = s3_j m i
    := by
    dsimp only [s3_j, Fin.val_castSucc]; by_cases h : i.1 < 2 * m
    · rw [min_eq_left (by omega), min_eq_left (by omega)]; exact max_eq_left (s3_K (by omega))
    · rw [show i.1 = 2 * m by omega, show 2 * m / 2 + 1 = m + 1 by omega,
       min_eq_right m.le_succ, min_eq_right le_rfl]; exact max_eq_right (s3_K m.le_succ)
   refine (s3_ao (altTSWord m) (x := fun i => s3_j (m + 1) i.castSucc) (g := (2⁻¹ : ℝ) ^ m)
    (fun _ => (s3_L (m + 1)).1 _) (fun _ _ h => (s3_L (m + 1)).2 h) (by
     rw [s3_h fun i _ => a i]
     exact (Fin.sum_univ_eq_sum_range (fun t => (2⁻¹ : ℝ) ^ min (t / 2 + 1) m) _).trans ((by
       rw [Finset.sum_range_succ, b m, show 2 * m + 2 = 2 * (m + 1) from rfl, b (m + 1),
        min_eq_right (by omega), pow_succ]
       ring : _ = ∑ t ∈ Finset.range (2 * m + 2), (2⁻¹ : ℝ) ^ min (t / 2 + 1) (m + 1)).trans
       (Fin.sum_univ_eq_sum_range (fun t => (2⁻¹ : ℝ) ^ min (t / 2 + 1) (m + 1)) _).symm))
    ).trans_le ?_
   rw [funext a]; exact c k.succ_pos
private theorem s3_aB (m : ℕ) (hm : 1 ≤ m) : s3_i' m ∈ stUnitBall (altSTWord m) := by
 obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
 have b : ∀ k, (fun i : Fin (2 * k + 1) => (2⁻¹ : ℝ) ^ ((i.1 + 1) / 2)) ∈ stUnitBall (altSTWord k)
  := fun k => by
  induction k with
  | zero => change |(2⁻¹ : ℝ) ^ 0| ≤ 1; norm_num
  | succ k a =>
   let f : Fin (2 * (k + 1) + 1) → ℝ := fun i => (2⁻¹ : ℝ) ^ ((i.1 + 1) / 2)
   have e (i : Fin (2 * k + 2)) : max (f i.castSucc) ((2⁻¹ : ℝ) ^ k) =
    if i.1 = 2 * k + 1 then (2⁻¹ : ℝ) ^ k else f i.castSucc := by
    split_ifs <;> [exact max_eq_right (s3_K (by change k ≤ (i.1 + 1) / 2; omega));
     exact max_eq_left (s3_K (by change (i.1 + 1) / 2 ≤ k; omega))]
   change stNorm (.stepS (.stepT (altSTWord k))) f ≤ 1
   refine (s3_ao (.stepT (altSTWord k)) (x := f) (g := (2⁻¹ : ℝ) ^ k) (fun _ => by positivity)
    (fun i j h => s3_K (by have : i.1 ≤ j.1 := h; omega)) (by
     conv_lhs => rw [s3_h fun i _ => e i, Fin.sum_univ_castSucc,
      s3_h fun i _ => if_neg (show i.castSucc.1 ≠ 2 * k + 1 from i.2.ne)]
     conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
     simp only [f, Fin.val_last, Fin.val_castSucc, ↓reduceIte, pow_succ,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 2 + 1) / 2 = k + 1 by omega]
     ring)).trans_le ((s3_1 (s3_e (altSTWord k)) (fun _ => by positivity) fun i j h =>
      max_le_max_right _ (s3_K (by have : i.1 ≤ j.1 := h; dsimp only [Fin.val_castSucc]; omega))
     ).trans_le ?_)
   rwa [show (fun i : Fin (2 * k + 1) => max (f i.castSucc.castSucc) _) = _ from funext fun i =>
    (e i.castSucc).trans (if_neg i.2.ne)]
 change stNorm (.stepS (.stepT (altSTWord m))) _ ≤ 1
 rw [show s3_i' (m + 1) = s3_d (.last _) fun i => s3_i' (m + 1) i.castSucc from funext
  (Fin.lastCases (by simp [s3_d, s3_i']) fun i => by
   rw [← congrFun Fin.succAbove_last i]; simp [s3_d]), s3_4]
 change opT (stNorm (altSTWord m)) _ ≤ 1
 exact ((s3_1 (s3_e _) (fun i => (s3_E' (m + 1)).1 i.castSucc) fun _ _ h => (s3_E' (m + 1)).2
  h).trans (congrArg _ (funext fun i => by
   have : i.1 < 2 * m + 1 := i.2
   change (if i.1 = 2 * (m + 1) then _ else (2⁻¹ : ℝ) ^ min ((i.1 + 1) / 2) m) = _
   rw [if_neg (by omega), min_eq_left (by omega)]))).trans_le (b m)
private theorem s3_a3 {k m} (a : k ≤ m) (z : Fin (2 * k + 1) → ℝ) : stNorm (altSTWord m) (s3_b (2 *
 k + 1) (2 * m + 1) z) = stNorm (altSTWord k) z ∧ stNorm (altTSWord m) (s3_b (2 * k + 1) (2 * m + 1)
 z) = stNorm (altTSWord k) z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le a; induction d with
  | zero => exact ⟨congrArg _ (s3_P z), congrArg _ (s3_P z)⟩
  | succ d i =>
   have h : 2 * k + 1 ≤ 2 * (k + d) + 1 := by omega
   exact ⟨by
    change stNorm (.stepS (.stepT _)) (s3_b _ (2 * (k + d) + 2 + 1) z) = _
    rw [s3_T (h.trans (Nat.le_succ _)), s3_4, s3_T h, s3_3]
    exact (i (k.le_add_right d)).1,
    by
     change stNorm (.stepT (.stepS _)) (s3_b _ (2 * (k + d) + 2 + 1) z) = _
     rw [s3_T (h.trans (Nat.le_succ _)), s3_3, s3_T h, s3_4]
     exact (i (k.le_add_right d)).2⟩
private theorem s3_bb (m : ℕ) : (∀ r < m, s3_b (2 * (r + 1) + 1) _ (s3_i' (r + 1)) ∈ stUnitBall
 (altTSWord m).dual ∧ s3_a (s3_j m) (s3_b (2 * (r + 1) + 1) _ (s3_i' (r + 1))) = 1) ∧ ∀ r, 1 ≤ r →
 r ≤ m → s3_b (2 * r + 1) _ (s3_j r) ∈ stUnitBall (altSTWord m).dual ∧ s3_a (s3_i' m)
 (s3_b (2 * r + 1) _ (s3_j r)) = 1 := by
  have f : ∀ d (a : d + 1 ≤ 2 * m + 1) (x y : Fin (2 * m + 1) → ℝ), (∀ i : Fin (2 * m + 1), d + 1 ≤
   i.1 → y i = 0) → (∀ t (h : t < d + 1), x ⟨t, h.trans_le a⟩ * y ⟨t, h.trans_le a⟩ = (2⁻¹ : ℝ) ^ if
    t = d then d else t + 1) → s3_a x y = 1 := fun d a x y n b => by
   let g := fun t => if h : t < 2 * m + 1 then x ⟨t, h⟩ * y ⟨t, h⟩ else 0
   rw [s3_a, s3_u a _ g fun i => (dif_pos i.2).symm, Finset.sum_eq_zero (s := Finset.Ico (d + 1) (2
    * m + 1)) fun t h => by
     dsimp only [g]; split_ifs with p <;> [simp [n ⟨t, p⟩ (s3_r h).1]; rfl],
    add_zero, Finset.sum_range_succ,
    s3_h fun t h => show g t = (2⁻¹ : ℝ) ^ (t + 1) by
     have p := s3_C h; dsimp only [g]
     rw [dif_pos (by omega), b t (Nat.lt_succ_of_lt p), if_neg p.ne], s3_a1 d]
   dsimp only [g]; rw [dif_pos (by omega), b d d.lt_succ_self, if_pos rfl]; ring
  have c : ∀ r < m, _ ∧ s3_a (s3_j m) (s3_b _ _ (s3_i' (r + 1))) = 1 := fun r q => ⟨s3_aA m ▸ (s3_a3
   q _).1.trans_le (s3_aB _ r.succ_pos), f (2 * r + 1) (by omega) _ _ (fun i _ =>
    by dsimp only [s3_b]; split_ifs <;>
     [simp [s3_i', show i.1 = 2 * (r + 1) by omega]; rfl]) fun t _ => by
     rw [s3_j, s3_b, dif_pos (show t < 2 * (r + 1) + 1 by omega), s3_i', if_neg (show t ≠ 2 * (r +
      1) by omega), ← pow_add]
     exact congrArg _ (by
      change min (t / 2 + 1) m + min ((t + 1) / 2) r = _
      split_ifs <;> omega)⟩
  exact ⟨c, fun r l j => ⟨s3_aa m ▸ (s3_a3 j _).2.trans_le (s3_a2 r l), if e : r = m then by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    subst e; simpa only [s3_P, s3_n] using (c k k.lt_succ_self).2
   else f (2 * r) (by omega) _ _ (fun _ h => dif_neg (Nat.not_lt.mpr h)) fun t o => by
    rw [s3_i', if_neg (by omega : t ≠ 2 * m), s3_b, dif_pos o, s3_j, ← pow_add]
    exact congrArg _ (by
     change min ((t + 1) / 2) (m - 1) + min (t / 2 + 1) r = _
     split_ifs <;> omega)⟩⟩
private theorem s3_a4 {n} (w : STWord n) {x u v : Fin n → ℝ} {a b : ℝ} (s : u ∈ stUnitBall w) (r : v
 ∈ stUnitBall w) (ha : 0 < a) (hb : 0 < b) (ab : a + b = 1) (B : a • u + b • v = x) : (∀ i, x i = 1
 → u i = 1) ∧ ∀ y ∈ stUnitBall w.dual, s3_a x y = 1 → s3_a u y = 1 ∧ (∀ i, x i = 0 → y i ≠ 0 → u i =
 0) ∧ ∀ i j, x i = x j → y i ≠ y j → u i = u j := by
  have o (y) (f : y ∈ stUnitBall w.dual) (k : s3_a x y = 1) : s3_a u y = 1 := by
   have : a * s3_a u y + b * s3_a v y = 1 := by rw [← s3_v, ← s3_v, ← s3_R, B, k]
   nlinarith [(s3_w w u).mp s y f, (s3_w w v).mp r y f]
  have A : ∀ {y z}, y ∈ stUnitBall w.dual → z ∈ stUnitBall w.dual → s3_a x y = 1 → s3_a x z = 1 → ∑
   t, u t * (y t - z t) = 0 := fun f E p q => by
   simpa [s3_a, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr ((o _ f p).trans (o _ E
    q).symm)
  refine ⟨fun i F => by
   have c := congrFun B i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F] at c
   nlinarith [(abs_le.mp ((s3_ac (s3_e w) u i).trans s)).2, (abs_le.mp ((s3_ac (s3_e w) v i).trans
    r)).2], fun y f k => ⟨o y f k,
   fun i D C => by
    let z : Fin n → ℝ := fun t => (if t = i then -1 else 1) * y t
    have d := A f (((s3_e _).2.2.2.2.2 y (fun t => if t = i then -1 else 1) (.refl _) fun _ =>
     by split_ifs <;> simp).trans_le f) k (by
      exact (s3_h fun t _ => by by_cases e : t = i <;> simp [e, D]).trans k)
    rw [Finset.sum_eq_single i (fun _ _ h => by simp [h]) (by simp)] at d
    simp only [↓reduceIte, neg_one_mul, sub_neg_eq_add, Equiv.refl_apply] at d
    exact (mul_eq_zero.mp d).resolve_right fun h => C (by linarith),
   fun i j m l => by
    have ne : i ≠ j := fun e => l (e ▸ rfl); let p := Equiv.swap i j
    have d := A f ((s3_Z _ p y).trans_le f) k (by
     rw [← k, s3_a, ← Equiv.sum_comp p]; refine s3_h fun t _ => ?_
     by_cases c : t = i; · simp [p, c, m]
     by_cases g : t = j <;> simp [p, c, g, m, Equiv.swap_apply_of_ne_of_ne])
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun t _ h => by
     simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
     simp [p, Equiv.swap_apply_of_ne_of_ne h.1 h.2], Finset.sum_pair ne] at d
    simp only [p, Equiv.swap_apply_left, Equiv.swap_apply_right] at d
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (u i - u j) * (y i - y j) = 0 by
     linarith)).resolve_right (sub_ne_zero.mpr l))⟩⟩
private theorem s3_a5 {n L} (w : STWord n) {x : Fin n → ℝ} (A : x ∈ stVertices w) (l : ∀ i, 0 ≤ x i)
 (d : Fin n → Fin L) (B : ∀ i j, x i = x j → d i = d j) : (2 : ℝ) ^ (Finset.univ.filter (x · ≠
 0)).card * n.factorial ≤ ((∏ t, (Finset.univ.filter (d · = t)).card.factorial : ℕ) : ℝ) *
 (stVertices w).ncard := by
  classical
  let g : (Fin n → Bool) × Equiv.Perm (Fin n) → Fin n → ℝ := fun p i => (if p.1 i
   then 1 else -1) * x (p.2 i)
  have k : ∀ b : Bool, |(if b then (1 : ℝ) else -1)| = 1 := fun b => by cases b <;> simp
  let K := ∏ t, (Finset.univ.filter (d · = t)).card.factorial
  let Z := Finset.univ.filter (x · = 0)
  let H := Finset.univ.filter fun p : Equiv.Perm (Fin n) => (x <| p ·) = x
  have u : H.card ≤ K := by
   have c := Fintype.card_le_of_injective (fun p : H => fun t => Equiv.ofBijective (fun i : {i : Fin
    n // d i = t} => (⟨p.1 i.1, (B _ _ (congrFun (Finset.mem_filter.mp p.2).2 i.1)).trans i.2⟩ : {i
     // d i = t}))
    (Finite.injective_iff_bijective.mp fun _ _ e => Subtype.ext (p.1.injective (congrArg Subtype.val
     e))))
    fun _ _ e => Subtype.ext <| Equiv.ext fun i => congrArg (fun f : ∀ t, Equiv.Perm {j // d j = t}
     => (f (d i) ⟨i, rfl⟩).1) e
   simpa [K, Fintype.card_coe, Fintype.card_pi, Fintype.card_perm, Fintype.card_subtype] using c
  have C : 2 ^ n * n.factorial ≤ 2 ^ Z.card * K * (stVertices w).ncard := by
   simpa [Fintype.card_perm] using (Finset.card_le_mul_card_image (f := g) Finset.univ _ fun _ y =>
    by
     rcases Finset.mem_image.mp y with ⟨o, _, rfl⟩
     have eq {p} (h : g p = g o) (i) : x (p.2 i) = x (o.2 i) := by
      have := congrArg abs (congrFun h i)
      rwa [abs_mul, abs_mul, k, k, one_mul, one_mul, abs_of_nonneg (l _), abs_of_nonneg (l _)]
       at this
     refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Z → Bool)) ×ˢ H) (fun p =>
      (fun j => p.1 (o.2.symm j.1), p.2 * o.2⁻¹)) (fun p m =>
      by simp [H, funext fun j => eq (Finset.mem_filter.mp m).2 (o.2.symm j)]) fun p mp q v e => by
       have r : p.2 = q.2 := mul_right_cancel (Prod.mk.inj e).2
       exact Prod.ext (funext fun i => if z : x (p.2 i) = 0 then (by
        simpa using congrFun (Prod.mk.inj e).1 ⟨o.2 i,
         by simp [Z, ← eq (Finset.mem_filter.mp mp).2 i, z]⟩)
        else by
         have s := congrFun ((Finset.mem_filter.mp mp).2.trans (Finset.mem_filter.mp v).2.symm)
          i; simp only [g, ← r] at s
         cases a : p.1 i <;> cases b : q.1 i <;> simp [a, b] at s <;> first
          | rfl | exact absurd (by linarith) z) r).trans
      (by simpa [Finset.card_product] using Nat.mul_le_mul_left (2 ^ Z.card) u)).trans
    (Nat.mul_le_mul_left _ ((Set.ncard_coe_finset _).symm.trans_le (Set.ncard_le_ncard
     (by intro _ m; rcases Finset.mem_image.mp m with ⟨p, _, rfl⟩
         exact s3_aG w (fun i => k (p.1 i)) p.2 A) (s3_O w).1)))
  have h : (2 : ℝ) ^ n * n.factorial ≤ (2 : ℝ) ^ Z.card * (K * (stVertices w).ncard) :=
   by rw [← mul_assoc]; exact_mod_cast C
  rw [show (2 : ℝ) ^ n = 2 ^ (Finset.univ.filter (x · ≠ 0)).card * 2 ^ Z.card by
   rw [← pow_add]; refine congrArg _ (by simpa [Z] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (x · ≠ 0)).symm)] at h
  nlinarith [(by positivity : (0 : ℝ) < 2 ^ Z.card)]
private theorem s3_a6 {n} (w : STWord n) {x : Fin n → ℝ} (p q : ℕ) (K : p ≤ 1 ∧ p + 2 * q + 3 ≤ n ∧
 n ≤ p + 2 * q + 4) (V : x ∈ stUnitBall w) (L : ∀ i : Fin n, i.1 < p → x i = 1) (R : ∀ i : Fin n, p
 + 2 * q + 3 ≤ i.1 → x i = 0 ∧ ∃ y ∈ stUnitBall w.dual, s3_a x y = 1 ∧ y i ≠ 0) (Y : ∀ i : Fin n, p
 ≤ i.1 → i.1 < p + 2 * q + 3 → 0 < x i ∧ x i < 1) (Q : ∀ i j : Fin n, p ≤ i.1 → p ≤ j.1 → i.1 < p +
 2 * q + 3 → j.1 < p + 2 * q + 3 → (x i = x j ↔ min ((i.1 - p) / 2) q = min ((j.1 - p) / 2) q)) (J :
 ∀ r ≤ q, ∃ y ∈ stUnitBall w.dual, s3_a x y = 1 ∧ (∀ i : Fin n, p + 2 * r + 2 ≤ i.1 → y i = 0) ∧ (∀
 a (h : a < n), p + 2 * r ≤ a → a < p + 2 * r + 2 → 0 < y ⟨a, h⟩) ∧ (0 < r → ∀ a b, y ⟨p + 2 * (r -
 1), a⟩ ≠ y ⟨p + 2 * (r - 1) + 1, b⟩)) : (2 : ℝ) ^ (p + 2 * q + 3) * n.factorial ≤ 3 * (2 : ℝ) ^ (q
 + 1) * (stVertices w).ncard := by
  classical
  rcases K with ⟨_, D, _⟩; let M := p + 2 * q + 3
  have eq : ∀ a b (u : a < n) (v : b < n), p ≤ a → p ≤ b → a < M → b < M → min ((a - p) / 2) q = min
   ((b - p) / 2) q → x ⟨a, u⟩ = x ⟨b, v⟩ := fun _ _ _ _ a b c d => (Q ⟨_, _⟩ ⟨_, _⟩ a b c d).mpr
  have xv : x ∈ stVertices w := ⟨V, fun u X v W ⟨a, b, Z, K, ab, cb⟩ => by
   rcases s3_a4 w X W Z K ab cb with ⟨I, F⟩; let o : Fin n := ⟨p + 2 * q + 2, by omega⟩
   have H (c : ℕ) (_ : c < 2) : u ⟨p + 2 * q + c, by omega⟩ = u o :=
    let ⟨y, A, y1, G, yp, _⟩ := J q le_rfl
    (F y A y1).2.2 _ o (eq _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) ((G o
     le_rfl).symm ▸ (yp _ _ (by omega) (by omega)).ne')
   have N (r) : r ≤ q + 1 → ∀ i : Fin n, i.1 < p + 2 * r → u i = x i := by
    induction r with
    | zero => exact fun _ i h => (I i (L i h)).trans (L i h).symm
    | succ r P =>
     intro _ i hi; by_cases h : i.1 < p + 2 * r; · exact P (by omega) i h
     let j : Fin n := ⟨p + 2 * r, by omega⟩; let k : Fin n := ⟨p + 2 * r + 1, by omega⟩
     have z := eq (p + 2 * r) (p + 2 * r + 1) j.2 k.2
      (by omega) (by omega) (by omega) (by omega) (by omega)
     have B : u j = u k := by
      by_cases g : r < q
      · rcases J (r + 1) g with ⟨y, m, s, _, _, d⟩
        exact (F y m s).2.2 j k z (d r.succ_pos _ _)
      · simp only [show r = q by omega, j, k]
        exact (H 0 (by omega)).trans (H 1 (by omega)).symm
     rcases J r (by omega) with ⟨y, A, y1, G, yp, _⟩
     have d : ∑ t, (u t - x t) * y t = 0 := by
      simpa [s3_a, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr ((F y A y1).1.trans
       y1.symm)
     rw [← Finset.sum_subset (Finset.subset_univ {j, k}) fun t _ m => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at m
      exact if g : t.1 < p + 2 * r then by rw [P (by omega) t g, sub_self, zero_mul]
       else by
        rw [G t (by simp only [Fin.ext_iff, j, k] at m; omega), mul_zero],
      Finset.sum_pair (Fin.ne_of_val_ne (by dsimp only [j, k]; omega)), ← B, ← z,
      ← mul_add] at d
     have e := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (add_pos (yp (p + 2 * r) j.2
      le_rfl (by omega)) (yp (p + 2 * r + 1) k.2 (by omega) (by omega))).ne')
     exact (show i = j ∨ i = k by simp only [Fin.ext_iff, j, k]; omega).elim
      (· ▸ e) (· ▸ B.symm.trans (e.trans z))
   ext i; by_cases g : i.1 < p + 2 * (q + 1); · exact N _ le_rfl i g
   refine if e : i = o then e ▸ (H 0 (by omega)).symm.trans ((N _ le_rfl ⟨p + 2 * q, by omega⟩
    (by change p + 2 * q < _; omega)).trans (eq _ _ _ _ (by omega) (by omega) (by omega)
     (by omega) (by omega))) else ?_
   rcases R i (by simp only [Fin.ext_iff, o] at e; change M ≤ i.1; omega) with ⟨s, y, A, y1, T⟩
   exact ((F y A y1).2.1 i s T).trans s.symm⟩
  let l := fun k => if k < p then 0 else if M ≤ k then q + 2 else min ((k - p) / 2) q + 1
  let C : Fin n → Fin (q + 1 + 1 + 1) := fun i => ⟨l i.1, by dsimp only [l]; split_ifs <;> omega⟩
  have E (t) (a b) (bn : b ≤ n) (h : ∀ k < n, l k = t.1 ↔ a ≤ k ∧ k < b) :
   (Finset.univ.filter (C · = t)).card.factorial = (b - a).factorial := congrArg
   Nat.factorial <| (congrArg Finset.card (Finset.ext fun i => by
    simp [C, Fin.ext_iff, h i.1 i.2])).trans (s3_aE bn)
  have S : ∀ {k}, k ≤ 1 → k.factorial = 1 := by rintro (_ | _ | _) <;> simp
  have U : ∏ t, (Finset.univ.filter (C · = t)).card.factorial = 3 * 2 ^ (q + 1) := by
   rw [Fin.prod_univ_castSucc, E (.last _) M n le_rfl fun _ _ => by
     dsimp [l, M]
     split_ifs <;> exact ⟨fun h => by first | omega | (cases h), fun _ => by omega⟩,
    S (by omega), mul_one, Fin.prod_univ_succ, E (Fin.castSucc 0) 0 p (by omega) fun _ _ => by
     rw [Fin.val_castSucc, Fin.val_zero]; dsimp [l, M]
     split_ifs <;> exact ⟨fun h => by first | omega | (cases h), fun _ => by omega⟩,
    S (by omega), one_mul, Fin.prod_univ_castSucc,
    E (Fin.last q).succ.castSucc (p + 2 * q) M D fun _ _ => by
     dsimp [l, M]
     split_ifs <;> exact ⟨fun h => by first | omega | (cases h), fun _ => by omega⟩,
    Finset.prod_congr rfl fun t _ => (E t.castSucc.succ.castSucc (p + 2 * t.1) (p + 2 * t.1 + 2)
     (by omega) fun _ _ => by
      dsimp [l, M]
      split_ifs <;> exact ⟨fun h => by first | omega | (cases h), fun _ => by omega⟩).trans
     (by rw [show p + 2 * t.1 + 2 - (p + 2 * t.1) = 2 by omega]),
    Finset.prod_const, Finset.card_fin, show M - (p + 2 * q) = 3 by omega, pow_succ]
   norm_num [Nat.factorial]; ring
  have f (k : Fin n) : (x k = 1 ↔ k.1 < p) ∧ (x k = 0 ↔ M ≤ k.1) ∧ 0 ≤ x k := if a : k.1 <
   p then by simp [L k a, a, show ¬ M ≤ k.1 by omega]
   else if b : k.1 < M then
    let ⟨u, v⟩ := Y k (by omega) b; by simp [a, b.not_ge, u.ne', v.ne, u.le]
   else by simp [(R k (by omega)).1, a, not_lt.mp b]
  simpa only [U, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, show (Finset.univ.filter (x
   · ≠ 0)).card = M by rw [show Finset.univ.filter (x · ≠ 0) = Finset.univ.filter
    fun i => 0 ≤ i.1 ∧ i.1 < M by ext i; simp [(f i).2.1], s3_aE D, Nat.sub_zero]] using
   s3_a5 w xv (fun i => (f i).2.2) C fun i j e => Fin.ext <| by
    simp only [C, l, ← (f i).1, ← (f j).1, ← (f i).2.1, ← (f j).2.1, e]
    split_ifs with g h <;> [rfl; rfl; rw [(Q i j (by rw [← e, (f i).1] at g; omega)
     (by rw [(f j).1] at g; omega) (by rw [← e, (f i).2.1] at h; omega)
     (by rw [(f j).2.1] at h; omega)).mp e]]

/-- Sharpness of the logarithmic-alternation regime: for every `m ≥ 1`, both unit-step alternating
ST-spaces `(ST)^m(ℝ)` and `(TS)^m(ℝ)` in `ℝ^{2m+1}` are `√2`-equivalent to `ℓ_2^{2m+1}` yet have
simultaneously super-exponential vertex and facet counts at least
`(2/3) 2^m (2m + 1)! > (2m + 1)!`. -/
theorem alternating_stPolytope_superexponential (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stVertices (altSTWord m)).ncard : ℝ) ∧
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stFacets (altSTWord m)).ncard : ℝ) ∧
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stVertices (altTSWord m)).ncard : ℝ) ∧
    (2 : ℝ) / 3 * (2 : ℝ) ^ m * ((2 * m + 1).factorial : ℝ) ≤
      ((stFacets (altTSWord m)).ncard : ℝ) ∧
    (2 * m + 1).factorial < min (stVertices (altSTWord m)).ncard (stFacets (altSTWord m)).ncard ∧
    (2 * m + 1).factorial < min (stVertices (altTSWord m)).ncard (stFacets (altTSWord m)).ncard ∧
    (∀ x : Fin (2 * m + 1) → ℝ,
      (1 / Real.sqrt 2) * lpNorm 2 x ≤ stNorm (altSTWord m) x ∧
      stNorm (altSTWord m) x ≤ lpNorm 2 x ∧
      lpNorm 2 x ≤ stNorm (altTSWord m) x ∧
      stNorm (altTSWord m) x ≤ Real.sqrt 2 * lpNorm 2 x) := by
 classical
 rcases s3_bb m with ⟨E, l⟩
 have B {k} : 0 < k → (2⁻¹ : ℝ) ^ k < 1 := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
 let Q := (2 : ℝ) / 3 * 2 ^ m * (2 * m + 1).factorial
 have C : ∀ {V q : ℕ}, (2 : ℝ) ^ (q + m + 1) * (2 * m + 1).factorial ≤ 3 * 2 ^ q * V → Q ≤ V :=
  fun {_ q} h => by
   dsimp [Q]; rw [pow_add, pow_add, pow_one] at h; nlinarith [(by positivity : (0 : ℝ) < 2 ^ q)]
 have a : Q ≤ (stVertices (altSTWord m)).ncard := if F : m
  = 1 then by
   subst F; let f : Fin 3 → Fin 2 := fun i => if i = 2 then 1 else 0
   have h := s3_a5 (altSTWord 1) ⟨s3_aB 1 hm, fun u H v G ⟨a, b, s, I, K, J⟩ => by
    rcases s3_a4 _ H G s I K J with ⟨o, c⟩; ext i; fin_cases i
    · exact o 0 rfl
    · exact o 1 rfl
    · exact (c _ (l 1 hm hm).1 (l 1 hm hm).2).2.1 2 rfl (by simp [s3_b, s3_j])⟩
    (s3_E' 1).1 f fun i j e => by fin_cases i <;> fin_cases j <;> simp [s3_i', f] at e ⊢
   have D : ∀ S : Finset (Fin 3), (∀ i, i ∈ S ↔ i ≠ 2) → S = {0, 1} := fun _ g => Finset.ext fun i
    => by fin_cases i <;> simp [g]
   rw [Fin.prod_univ_two, D (Finset.univ.filter (s3_i' 1 · ≠ 0)) fun i => by
    fin_cases i <;> simp [s3_i'], D (Finset.univ.filter (f · = 0)) fun _ => by simp [f],
    show Finset.univ.filter (f · = 1) = {2} by ext; simp [f]] at h
   norm_num [Q, Nat.factorial] at h ⊢
   exact_mod_cast (by linarith : (8 : ℝ) ≤ (stVertices (altSTWord 1)).ncard)
  else C (q := m - 1) <| by
   simpa only [show 1 + 2 * (m - 2) + 3 = m - 1 + m + 1 by omega,
    show m - 2 + 1 = m - 1 by omega] using s3_a6 _ 1 (m - 2) ⟨le_rfl, by omega, by omega⟩
    (s3_aB m hm) (fun i _ => by simp [s3_i', show i.1 = 0 by omega, show 0 ≠ 2 * m by omega])
    (fun i _ => ⟨by simp [s3_i', show i.1 = 2 * m by omega], _, (l _ hm le_rfl).1,
     (l _ hm le_rfl).2, by simp [s3_b, s3_j, show i.1 = 2 * m by omega]⟩)
    (fun i _ _ => by
     simp only [s3_i', show i.1 ≠ 2 * m by omega, ↓reduceIte]
     exact ⟨by positivity, B (by omega)⟩)
    (fun i j _ _ _ _ => by
     simp only [s3_i', show i.1 ≠ 2 * m by omega, show j.1 ≠ 2 * m by omega, ↓reduceIte]
     exact ⟨fun e => by have := s3_aj e; omega, fun _ => congrArg _ (by omega)⟩)
    fun r _ => ⟨_, (l _ r.succ_pos (by omega)).1, (l _ r.succ_pos (by omega)).2, fun _ _
     => dif_neg (by omega), fun t _ _ _ => by
      rw [s3_b, dif_pos (show t < 2 * (r + 1) + 1 by omega), s3_j]
      positivity,
     fun _ _ _ e => by
      rw [s3_b, dif_pos (show 1 + 2 * (r - 1) < 2 * (r + 1) + 1 by omega), s3_b, dif_pos (show 1 + 2
       * (r - 1) + 1 < 2 * (r + 1) + 1 by omega)] at e
      have := s3_aj e; dsimp only at this; omega⟩
 have c : Q ≤ (stVertices (altTSWord m)).ncard := C (q :=
  m) <| by
   simpa only [show 0 + 2 * (m - 1) + 3 = m + m + 1 by omega, show m - 1 + 1 = m by omega] using
    s3_a6 _ 0 (m - 1) ⟨Nat.zero_le 1, by omega, by omega⟩ (s3_a2 m hm) (fun _ _ => by omega)
    (fun i _ =>
    absurd i.2 (by omega)) (fun _ _ _ => ⟨by unfold s3_j; positivity, B (by omega)⟩) (fun _ _ _ _ _
    _ => by simp only [s3_j, Nat.sub_zero]; exact
     ⟨fun e => by have := s3_aj e; omega, fun h => congrArg _ (by omega)⟩)
    fun r _ => ⟨_, (E r (by omega)).1, (E r (by omega)).2, fun i _ => by
     dsimp only [s3_b]; split_ifs <;> [simp [s3_i', show i.1 = 2 * (r + 1) by omega]; rfl],
     fun t _ _ _ => by
      rw [s3_b, dif_pos (show t < 2 * (r + 1) + 1 by omega), s3_i', if_neg (show t ≠ 2 * (r + 1)
       by omega)]; positivity,
     fun _ _ _ e => by
      have u : 2 * (r - 1) < 2 * (r + 1) := by omega
      simp only [s3_b, Nat.zero_add, dif_pos (by omega : 2 * (r - 1) < 2 * (r + 1) + 1), dif_pos
       (by omega : 2 * (r - 1) + 1 < 2 * (r + 1) + 1), s3_i', if_neg u.ne, if_neg
       (by omega : 2 * (r - 1) + 1 ≠ 2 * (r + 1))] at e
      have := s3_aj e; omega⟩
 have f {k} (u : STWord k) := (stUnitBall_polytope_and_facet_duality u).2.2.2.1
 have b : Q ≤ (stFacets (altSTWord m)).ncard := by rwa [f, s3_aa]
 have d : Q ≤ (stFacets (altTSWord m)).ncard := by rwa [f, s3_aA]
 have g {k : ℕ} (h : Q ≤ k) : (2 * m + 1).factorial < k := by
  have : (2 : ℝ) ≤ 2 ^ m := by simpa using pow_le_pow_right₀ one_le_two hm
  have := s3_m (Nat.factorial_pos (2 * m + 1))
  exact_mod_cast (by dsimp [Q] at h; nlinarith : ((2 * m + 1).factorial : ℝ) < k)
 have A (k) : ∀ x, stNorm (altSTWord k) x ≤ 1 * lpNorm 2 x := by
  induction k with
  | zero => exact fun x => ((s3_aw x).trans (one_mul _).symm).le
  | succ _ h => exact s3_U (a := 1) (b := 1) _ (by omega) zero_le_one h
 have s (j) : ∀ z, stNorm (.stepS (altTSWord j)) z ≤ Real.sqrt 2 * lpNorm 2 z := by
  induction j with
  | zero => exact s3_aW
  | succ _ h => exact s3_U (a := 1) (b := 1) _ (by omega) (by positivity) h
 have y (x) : stNorm (altTSWord m) x ≤ Real.sqrt 2 * lpNorm 2 x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact s3_U (a := 0) (b := 1) _ (by simp) (by positivity) (s k) x
 exact ⟨a, b, c, d, lt_min (g a) (g b), lt_min (g c) (g d), fun x => ⟨s3_ax _
  (by positivity) (s3_aa m ▸ y) x, by simpa using A m x,
   by simpa using s3_ax _ one_pos (s3_aA m ▸ A m) x, y x⟩⟩

end Mathoverflow279708

open OMA.S_mo_279708 in
theorem OMA.solution : type_of% @OMA.S_mo_279708.main :=
  let ⟨C, hC, h⟩ := Mathoverflow279708.mathoverflow_279708
  ⟨C, hC, fun n ν hν => h n ν (IsSTSpace.rec .base (fun _ => .stepT) (fun _ => .stepS) hν)⟩
