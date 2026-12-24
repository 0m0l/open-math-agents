import Mathlib.Logic.Basic

/-!
# Construction of Algebraic Curves Using Line Bundles on Graphs (`mo-225703`)

This formalizes the two complementary sides of MathOverflow 225703:

1. **Line bundles with connection on a connected graph (Kenyon, arXiv:1107.5588) and
   the $\mathrm{Proj}$ obstruction**:
   For any field $K$, any connected directed graph $G = (V, E)$ with basepoint $v_0$,
   and any line bundle with connection $\mathcal{L}$ (parallel transport $\phi_e \in K^\times$
   along each edge $e \in E$), the evaluation map $\mathrm{ev}_{v_0} : H^0(G, \mathcal{L}^{\otimes n}) \to K$
   on global flat sections is injective for every $n \in \mathbb{N}$. Consequently:
   - $\dim_K H^0(G, \mathcal{L}^{\otimes n}) \le 1$ for every $n \ge 0$ (any two global
     sections are $K$-linearly dependent);
   - $H^0(G, \mathcal{L}^{\otimes n})$ has dimension $1$ (bijective with $K$ via $\mathrm{ev}_{v_0}$)
     if and only if $\mathcal{L}^{\otimes n}$ is gauge-trivial, and vanishes otherwise;
   - the graded section ring $R(\mathcal{L}) = \bigoplus_{n \ge 0} H^0(G, \mathcal{L}^{\otimes n})$
     embeds multiplicatively into $K[T]$ via $s \mapsto s(v_0) T^n$, so its $\mathrm{Proj}$
     is either $\mathrm{Spec}(K)$ (0-dimensional) or $\emptyset$ — it can never yield a
     positive-dimensional algebraic curve (nor an elliptic curve).

2. **Baker–Norine divisor theory and Riemann–Roch on genus-1 cycle graphs $C_m$ (arXiv:0707.1309)**:
   By contrast, for the $m$-cycle graph $C_m$ ($m \ge 3$, genus $g = |E| - |V| + 1 = 1$,
   canonical divisor $K_{C_m} = 0$), the graph Laplacian preserves degree and the cycle moment
   modulo $m$, has kernel equal to the constant functions, induces the Abel–Jacobi isomorphism
   $\mathrm{Pic}^0(C_m) \cong \mathbb{Z}/m\mathbb{Z}$, and satisfies the exact Baker–Norine
   Riemann–Roch theorem $r(D) - r(K_{C_m} - D) = \deg(D) + 1 - g = \deg(D)$ for every
   divisor $D \in \mathrm{Div}(C_m)$.
-/

namespace OMA.S_mo_225703

/-- First-principles commutative field structure on a carrier type `K`. -/
structure FieldData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

/-- Directed multigraph with vertex set `V` and edge set `E`. -/
structure DirGraph (V E : Type) where
  src : E → V
  tgt : E → V

/-- Undirected edge path from `u` to `w` in a directed graph `G`. -/
inductive EdgePath {V E : Type} (G : DirGraph V E) : V → V → Prop where
  | refl (v : V) : EdgePath G v v
  | fwd {u v w : V} (e : E) : G.src e = u → G.tgt e = v → EdgePath G v w → EdgePath G u w
  | bwd {u v w : V} (e : E) : G.tgt e = u → G.src e = v → EdgePath G v w → EdgePath G u w

/-- A directed graph is connected from basepoint `v₀` if every vertex is reachable from `v₀`. -/
def IsConnected {V E : Type} (G : DirGraph V E) (v₀ : V) : Prop :=
  ∀ v : V, EdgePath G v₀ v

/-- A line bundle with connection on `G` over `K` (invertible parallel transport on each edge). -/
structure LineBundle {V E K : Type} (F : FieldData K) (G : DirGraph V E) where
  transport : E → K
  transport_ne_zero : ∀ e : E, transport e ≠ F.zero

/-- Natural-number power in `FieldData K`. -/
def powK {K : Type} (F : FieldData K) (a : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul a (powK F a n)

/-- Parallel transport of the `n`-th tensor power `L^{⊗ n}`. -/
def tensorPow {V E K : Type} {F : FieldData K} {G : DirGraph V E}
    (L : LineBundle F G) (n : Nat) : E → K :=
  fun e => powK F (L.transport e) n

/-- A global flat section `s : V → K` for edge transport `phi : E → K`. -/
def IsGlobalSection {V E K : Type} (F : FieldData K) (G : DirGraph V E)
    (phi : E → K) (s : V → K) : Prop :=
  ∀ e : E, F.mul (phi e) (s (G.src e)) = s (G.tgt e)

/-- An edge transport `phi` is gauge-trivial if it admits an everywhere-nonzero global flat section. -/
def IsGaugeTrivial {V E K : Type} (F : FieldData K) (G : DirGraph V E)
    (phi : E → K) : Prop :=
  ∃ g : V → K, (∀ v : V, g v ≠ F.zero) ∧ IsGlobalSection F G phi g

/-- Sum of an integer-valued function on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
      finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Degree of a divisor on `Fin m`. -/
def divDeg {m : Nat} (D : Fin m → Int) : Int :=
  finSum D

/-- Weighted moment `∑ j · D(j)` representing the Abel–Jacobi class in `ℤ/mℤ`. -/
def cycleMoment {m : Nat} (D : Fin m → Int) : Int :=
  finSum (fun i : Fin m => (i.val : Int) * D i)

/-- Next vertex on the cycle graph `C_m`. -/
def nextIdx {m : Nat} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

/-- Previous vertex on the cycle graph `C_m`. -/
def prevIdx {m : Nat} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

/-- Graph Laplacian `(Δ f)(i) = 2 f(i) - f(i - 1) - f(i + 1)` on the cycle graph `C_m`. -/
def cycleLaplacian {m : Nat} (hm : 0 < m) (f : Fin m → Int) : Fin m → Int :=
  fun i => 2 * f i - f (prevIdx hm i) - f (nextIdx hm i)

/-- Linear equivalence of divisors on `C_m`: `D₂ = D₁ + Δ f` for some chip-firing function `f`. -/
def CycleLinEq {m : Nat} (hm : 0 < m) (D₁ D₂ : Fin m → Int) : Prop :=
  ∃ f : Fin m → Int, ∀ i : Fin m, D₂ i = D₁ i + cycleLaplacian hm f i

/-- A divisor is effective if all vertex multiplicities are nonnegative. -/
def IsEffective {m : Nat} (D : Fin m → Int) : Prop :=
  ∀ i : Fin m, 0 ≤ D i

/-- Baker–Norine rank lower bound `r(D) ≥ k` on `C_m`. -/
def RankAtLeast {m : Nat} (hm : 0 < m) (D : Fin m → Int) (k : Int) : Prop :=
  ∀ E : Fin m → Int, IsEffective E → divDeg E = k →
    ∃ D' : Fin m → Int, IsEffective D' ∧ CycleLinEq hm (fun i => D i - E i) D'

/-- Exact Baker–Norine rank `r(D) = r` on `C_m`. -/
def IsExactRank {m : Nat} (hm : 0 < m) (D : Fin m → Int) (r : Int) : Prop :=
  RankAtLeast hm D r ∧ ¬ RankAtLeast hm D (r + 1)

theorem main :
    -- Part 1: Line bundles with connection on a connected graph have dim H⁰(G, L^{⊗ n}) ≤ 1
    -- for all n, so Proj(⨁_{n ≥ 0} H⁰(G, L^{⊗ n})) cannot produce an algebraic/elliptic curve.
    (∀ (V E K : Type) (F : FieldData K), (∀ a : K, a = F.zero ∨ a ≠ F.zero) → ∀
        (G : DirGraph V E) (v₀ : V), IsConnected G v₀ →
      ∀ (L : LineBundle F G),
        -- (1a) Evaluation at v₀ is injective on H⁰(G, L^{⊗ n}) for every n.
        (∀ (n : Nat) (s₁ s₂ : V → K),
          IsGlobalSection F G (tensorPow L n) s₁ →
          IsGlobalSection F G (tensorPow L n) s₂ →
          s₁ v₀ = s₂ v₀ → ∀ v : V, s₁ v = s₂ v) ∧
        -- (1b) Any two global sections in H⁰(G, L^{⊗ n}) are K-linearly dependent (dim ≤ 1).
        (∀ (n : Nat) (s₁ s₂ : V → K),
          IsGlobalSection F G (tensorPow L n) s₁ →
          IsGlobalSection F G (tensorPow L n) s₂ →
          ∃ c₁ c₂ : K, (c₁ ≠ F.zero ∨ c₂ ≠ F.zero) ∧
            ∀ v : V, F.add (F.mul c₁ (s₁ v)) (F.mul c₂ (s₂ v)) = F.zero) ∧
        -- (1c) Monodromy dichotomy: dim H⁰(G, L^{⊗ n}) = 1 iff L^{⊗ n} is gauge-trivial, else 0.
        (∀ (n : Nat),
          (IsGaugeTrivial F G (tensorPow L n) ↔
            ∃ s : V → K, IsGlobalSection F G (tensorPow L n) s ∧ s v₀ ≠ F.zero) ∧
          (IsGaugeTrivial F G (tensorPow L n) →
            ∀ c : K, ∃ s : V → K, IsGlobalSection F G (tensorPow L n) s ∧ s v₀ = c) ∧
          (¬ IsGaugeTrivial F G (tensorPow L n) →
            ∀ s : V → K, IsGlobalSection F G (tensorPow L n) s → ∀ v : V, s v = F.zero)) ∧
        -- (1d) Graded section ring multiplicativity and trivial/non-torsion trichotomy.
        (∀ (m n : Nat) (s₁ s₂ : V → K),
          IsGlobalSection F G (tensorPow L m) s₁ →
          IsGlobalSection F G (tensorPow L n) s₂ →
          IsGlobalSection F G (tensorPow L (m + n)) (fun v => F.mul (s₁ v) (s₂ v))) ∧
        (IsGaugeTrivial F G L.transport → ∀ n : Nat, IsGaugeTrivial F G (tensorPow L n))) ∧
    -- Part 2: Baker–Norine divisor theory, Abel–Jacobi classification Pic⁰(C_m) ≅ ℤ/mℤ,
    -- and exact Riemann–Roch theorem r(D) - r(K_{C_m} - D) = deg(D) + 1 - g on C_m (g = 1, K = 0).
    (∀ (m : Nat) (hm : 3 ≤ m),
      let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm
      -- (2a) Laplacian preserves degree and moment mod m; kernel is constant functions.
      (∀ f : Fin m → Int,
        divDeg (cycleLaplacian hm0 f) = 0 ∧
        (∃ q : Int, cycleMoment (cycleLaplacian hm0 f) = (m : Int) * q) ∧
        ((∀ i : Fin m, cycleLaplacian hm0 f i = 0) ↔ ∀ i j : Fin m, f i = f j)) ∧
      -- (2b) Exact Abel–Jacobi characterization of linear equivalence on C_m.
      (∀ D₁ D₂ : Fin m → Int,
        CycleLinEq hm0 D₁ D₂ ↔
          divDeg D₁ = divDeg D₂ ∧
          ∃ q : Int, cycleMoment D₂ - cycleMoment D₁ = (m : Int) * q) ∧
      -- (2c) Exact Baker–Norine Riemann–Roch on C_m: r(D) - r(-D) = deg(D).
      (∀ D : Fin m → Int,
        ∃ r₁ r₂ : Int,
          IsExactRank hm0 D r₁ ∧
          IsExactRank hm0 (fun i => -D i) r₂ ∧
          r₁ - r₂ = divDeg D)) := by
  sorry

end OMA.S_mo_225703
