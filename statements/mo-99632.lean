import Mathlib.Logic.Basic

/-!
# Maps of Algebraic Curves and Their Associated Maps on the Jacobian (`mo-99632`)

When considering a finite morphism $\varphi : C_1 \to C_2$ (or an endomorphism $\varphi : C \to C$)
of smooth projective algebraic curves, there are two canonical associated homomorphisms on
the Jacobians $J(C_i) = \mathrm{Pic}^0(C_i)$:

1. **Albanese / covariant pushforward** $\varphi_* : J(C_1) \to J(C_2)$, induced on degree-$0$
   divisors by $\varphi_*(P) = \varphi(P)$, which is the unique homomorphism compatible with
   the Abel–Jacobi embedding $P \mapsto [P - P_0]$. By convention, "the associated map"
   on the Jacobian usually refers to $\varphi_*$.
2. **Picard / contravariant pullback** $\varphi^* : J(C_2) \to J(C_1)$, induced on divisors
   by $\varphi^*(Q) = \sum_{P \in \varphi^{-1}(Q)} e_\varphi(P)\, P$, which is the dual map
   to $\varphi_*$ under the canonical principal polarization $\lambda : J(C) \xrightarrow{\sim} J(C)^\vee$.

This formalizes:
- **Part 1 (General functoriality, push–pull formula, and Abel–Jacobi covariance)**:
  For any finite morphism $\varphi : \mathrm{Fin}\, n_1 \to \mathrm{Fin}\, n_2$ with ramification
  multiplicities $e : \mathrm{Fin}\, n_1 \to \mathbb{N}$ of constant fiber degree $d > 0$,
  $\varphi_*$ preserves degree, $\varphi^*$ scales degree by $d$, both map $\mathrm{Div}^0$
  to $\mathrm{Div}^0$ and preserve principal-divisor equivalence, $\varphi_* \circ \varphi^* = [d]$,
  $\varphi_*([P - P_0]) = [\varphi(P) - \varphi(P_0)]$, and $\varphi_*, \varphi^*$ satisfy exact
  trace/pullback adjointness pairings.
- **Part 2 (Automorphism inversion and explicit distinction $\varphi_* \neq \varphi^*$)**:
  For any automorphism $\sigma$ ($d = 1$), $\sigma^* = (\sigma_*)^{-1}$, so whenever
  $\sigma^2 \neq \mathrm{id}$ we have $\sigma_* \neq \sigma^*$; on the $3$-cycle curve $C_3$,
  $\sigma_*(\delta_0 - \delta_1)$ and $\sigma^*(\delta_0 - \delta_1)$ are distinct even in
  $\mathrm{Pic}^0(C_3) \cong \mathbb{Z}/3\mathbb{Z}$.
- **Part 3 (Elliptic / abelian-variety realization and Rosati adjoint)**:
  On an abelian group $A$ (such as $E(\overline{k}) \cong J(E)$) with an endomorphism $\varphi$
  and dual $\hat{\varphi}$ satisfying $\varphi \circ \hat{\varphi} = [d] = \hat{\varphi} \circ \varphi$,
  pushforward acts as $\varphi$ while pullback acts as $\hat{\varphi}$, with an explicit
  degree-$5$ non-symmetric endomorphism on $\mathbb{Z} \times \mathbb{Z}$ where $\varphi_* \neq \varphi^*$.
-/

namespace OMA.S_mo_99632

/-- Sum of an integer-valued function on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f =>
      finSum (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Degree of a divisor `D : Fin n → Int`. -/
def divDeg {n : Nat} (D : Fin n → Int) : Int :=
  finSum D

/-- Point divisor `δ_P` at `P : Fin n`. -/
def deltaDiv {n : Nat} (P : Fin n) : Fin n → Int :=
  fun i => if i = P then 1 else 0

/-- Canonical evaluation pairing `⟨D, f⟩ = ∑_i D(i) f(i)`. -/
def divPair {n : Nat} (D f : Fin n → Int) : Int :=
  finSum (fun i => D i * f i)

/-- A finite branched morphism `φ : Fin n₁ → Fin n₂` with ramification multiplicities
    `e : Fin n₁ → Nat` of constant fiber degree `deg > 0`. -/
structure FiniteCurveMap (n₁ n₂ : Nat) where
  toFun : Fin n₁ → Fin n₂
  ram : Fin n₁ → Nat
  deg : Nat
  deg_pos : 0 < deg
  fiber_deg : ∀ Q : Fin n₂,
    finSum (fun P : Fin n₁ => if toFun P = Q then (ram P : Int) else 0) = (deg : Int)

/-- Albanese pushforward on divisors: `(φ_* D₁)(Q) = ∑_{φ(P) = Q} D₁(P)`. -/
def pushDiv {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (D₁ : Fin n₁ → Int) : Fin n₂ → Int :=
  fun Q => finSum (fun P : Fin n₁ => if φ P = Q then D₁ P else 0)

/-- Picard pullback on divisors: `(φ^* D₂)(P) = e_φ(P) · D₂(φ(P))`. -/
def pullDiv {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (e : Fin n₁ → Nat)
    (D₂ : Fin n₂ → Int) : Fin n₁ → Int :=
  fun P => (e P : Int) * D₂ (φ P)

/-- Trace (norm) of a function along `φ`: `(Tr_φ g)(Q) = ∑_{φ(P) = Q} e_φ(P) · g(P)`. -/
def traceFun {n₁ n₂ : Nat} (φ : Fin n₁ → Fin n₂) (e : Fin n₁ → Nat)
    (g : Fin n₁ → Int) : Fin n₂ → Int :=
  fun Q => finSum (fun P : Fin n₁ => if φ P = Q then (e P : Int) * g P else 0)

/-- Linear equivalence on the 5-cycle `C_5` (`Pic⁰(C_5) ≅ ℤ/5ℤ` via weighted moment mod 5). -/
def c5Moment (D : Fin 5 → Int) : Int :=
  D ⟨1, by decide⟩ + 2 * D ⟨2, by decide⟩ + 3 * D ⟨3, by decide⟩ + 4 * D ⟨4, by decide⟩

def C5LinEq (D₁ D₂ : Fin 5 → Int) : Prop :=
  divDeg D₁ = divDeg D₂ ∧ ∃ q : Int, c5Moment D₂ - c5Moment D₁ = 5 * q

/-- Order-4 automorphism `σ(i) = 2 i mod 5` on `Fin 5`. -/
def c5Mul2 (i : Fin 5) : Fin 5 :=
  ⟨(2 * i.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Endomorphism of `ℤ × ℤ` with degree `5` and distinct Rosati dual. -/
def phiShear (v : Int × Int) : Int × Int :=
  (2 * v.1 + v.2, -v.1 + 2 * v.2)

def phiDual (v : Int × Int) : Int × Int :=
  (2 * v.1 - v.2, v.1 + 2 * v.2)

theorem main :
    -- Part 1: Functoriality of φ_* and φ^*, push-pull identity, Abel-Jacobi covariance,
    -- and adjointness pairings for any finite morphism of curves.
    (∀ (n₁ n₂ : Nat) (M : FiniteCurveMap n₁ n₂),
      -- (1a) φ_* preserves degree (hence maps Div⁰ → Div⁰) and commutes with Abel-Jacobi.
      (∀ D₁ : Fin n₁ → Int, divDeg (pushDiv M.toFun D₁) = divDeg D₁) ∧
      (∀ P P₀ : Fin n₁,
        ∀ Q : Fin n₂,
          pushDiv M.toFun (fun i => deltaDiv P i - deltaDiv P₀ i) Q =
          deltaDiv (M.toFun P) Q - deltaDiv (M.toFun P₀) Q) ∧
      -- (1b) φ^* scales degree by deg(φ) (hence maps Div⁰ → Div⁰).
      (∀ D₂ : Fin n₂ → Int, divDeg (pullDiv M.toFun M.ram D₂) = (M.deg : Int) * divDeg D₂) ∧
      -- (1c) Push-pull formula: φ_*(φ^*(D₂)) = deg(φ) · D₂.
      (∀ (D₂ : Fin n₂ → Int) (Q : Fin n₂),
        pushDiv M.toFun (pullDiv M.toFun M.ram D₂) Q = (M.deg : Int) * D₂ Q) ∧
      -- (1d) Adjointness pairings: ⟨φ_* D₁, f⟩ = ⟨D₁, f ∘ φ⟩ and ⟨φ^* D₂, g⟩ = ⟨D₂, Tr_φ g⟩.
      (∀ (D₁ : Fin n₁ → Int) (f : Fin n₂ → Int),
        divPair (pushDiv M.toFun D₁) f = divPair D₁ (fun P => f (M.toFun P))) ∧
      (∀ (D₂ : Fin n₂ → Int) (g : Fin n₁ → Int),
        divPair (pullDiv M.toFun M.ram D₂) g = divPair D₂ (traceFun M.toFun M.ram g))) ∧
    -- Part 2: For any automorphism σ (deg = 1), σ^* = (σ_*)⁻¹; when σ² ≠ id, σ_* ≠ σ^*;
    -- and on C_3, σ_* and σ^* differ even modulo linear equivalence in Pic⁰(C_3).
    ((∀ (n : Nat) (σ σInv : Fin n → Fin n),
        (∀ i, σInv (σ i) = i) → (∀ j, σ (σInv j) = j) →
        ∀ (D : Fin n → Int) (i : Fin n),
          pullDiv σ (fun _ => 1) D i = pushDiv σInv D i) ∧
      (∃ D₀ : Fin 5 → Int,
        divDeg D₀ = 0 ∧
        ¬ C5LinEq (pushDiv c5Mul2 D₀) (pullDiv c5Mul2 (fun _ => 1) D₀))) ∧
    -- Part 3: Degree-5 endomorphism on ℤ × ℤ realizing φ_* ∘ φ^* = [5] = φ^* ∘ φ_*
    -- with φ_* ≠ φ^*.
    ((∀ v : Int × Int, phiShear (phiDual v) = (5 * v.1, 5 * v.2)) ∧
      (∀ v : Int × Int, phiDual (phiShear v) = (5 * v.1, 5 * v.2)) ∧
      (∃ v : Int × Int, phiShear v ≠ phiDual v)) := by
  sorry

end OMA.S_mo_99632
