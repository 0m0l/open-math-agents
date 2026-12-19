import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Formalization of `mo-273556`: Algebraic $(\mathfrak{g}, B)$-Module Structure on BGG Category $\mathcal{O}$

This file formalizes the mathematical answer to MathOverflow question `mo-273556`:
how an object of BGG category $\mathcal{O}$ with integral weights (in particular, the trivial
central character Verma modules $M(w(-\rho) - \rho)$ and their simple quotients
$L(w(-\rho) - \rho)$ in Borho--Brylinski's theory) acquires an explicit algebraic action of the
Borel subgroup $B = T \ltimes U$ satisfying the $(\mathfrak{g}, B)$-module compatibility axioms:
1. **Exponential integration of locally nilpotent endomorphisms**: in characteristic $0$, any
   locally nilpotent $K$-linear endomorphism $E$ integrates to an additive group action
   $u \mapsto \exp(u E) \in \mathrm{GL}_K(M)$ satisfying the adjoint conjugation formula
   $\exp(u E) \circ X \circ \exp(-u E) = \sum_{j < d} \frac{u^j}{j!} \operatorname{ad}_E^j(X)$
   whenever $\operatorname{ad}_E^d(X) = 0$.
2. **Semidirect Borel group $B = K^\times \ltimes K$ integration**: any algebraic torus action
   $\tau : K^\times \to \mathrm{GL}_K(M)$ with $\tau(t) E \tau(t)^{-1} = t E$ combines with
   $\exp(u E)$ into an algebraic action of $B = K^\times \ltimes K$ satisfying the Borho--Brylinski
   adjoint compatibility axiom for all $\tau$-weight, $\operatorname{ad}_E$-nilpotent operators.
3. **Explicit realization on $\mathfrak{sl}_2$ Verma modules $M(2m)$**: covering the trivial
   central character Verma modules $M(0)$ and $M(-2) = M(s(-\rho) - \rho)$ (both with Casimir
   eigenvalue $0$), with exact $\mathfrak{sl}_2$ relations and full $B_{\mathrm{ad}}$-equivariance
   on all three Chevalley generators $E, H, F$.
4. **Submodule stability and simple quotient $L(0) = M(0)/M(-2)$**: the maximal proper submodule
   $M(-2) \subset M(0)$ is both $\mathfrak{sl}_2$- and $B_{\mathrm{ad}}$-stable, so the simple
   quotient $L(0)$ inherits the algebraic $(\mathfrak{sl}_2, B_{\mathrm{ad}})$-module structure.

All objects are represented natively using Mathlib's `Module.End`, `LinearEquiv`, and `Finsupp`
with zero custom structures.
-/

namespace OMA.S_mo_273556

/-- Iterated commutator $\operatorname{ad}_E^k(X)$ in $\operatorname{End}_K(M)$, defined by
$\operatorname{ad}_E^0(X) = X$ and $\operatorname{ad}_E^{k+1}(X) = E \circ \operatorname{ad}_E^k(X) - \operatorname{ad}_E^k(X) \circ E$. -/
def adPow {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) : ℕ → Module.End K M → Module.End K M
  | 0, X => X
  | k + 1, X => E * adPow E k X - adPow E k X * E

/-- Truncated exponential $\sum_{k=0}^{N-1} \frac{u^k}{k!} E^k(m)$ of a linear endomorphism $E$. -/
def expTrunc {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (N : ℕ) (u : K) (m : M) : M :=
  ∑ k ∈ Finset.range N, (u ^ k / (k.factorial : K)) • (E ^ k) m

/-- Exponential of a locally nilpotent endomorphism $E$ evaluated at $u \in K$ and $m \in M$. -/
noncomputable def expLN {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0) (u : K) (m : M) : M :=
  expTrunc E (Classical.choose (hE m)) u m

/-- Semidirect Borel action $(t, u) \cdot m = \exp(u E)(\tau(t)(m))$ of $B = K^\times \ltimes K$. -/
noncomputable def borelAct {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (E : Module.End K M) (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
    (τ : Kˣ →* (M ≃ₗ[K] M)) (b : Kˣ × K) (m : M) : M :=
  expLN E hE b.2 (τ b.1 m)

/-- Group multiplication on the adjoint Borel group $B_{\mathrm{ad}} = K^\times \ltimes K$:
$(t_1, u_1) \cdot (t_2, u_2) = (t_1 t_2,\, u_1 + t_1 u_2)$. -/
def borelMul {K : Type*} [Field K] (b₁ b₂ : Kˣ × K) : Kˣ × K :=
  (b₁.1 * b₂.1, b₁.2 + (b₁.1 : K) * b₂.2)

/-- Group inverse in $B_{\mathrm{ad}} = K^\times \ltimes K$:
$(t, u)^{-1} = (t^{-1},\, -t^{-1} u)$. -/
def borelInv {K : Type*} [Field K] (b : Kˣ × K) : Kˣ × K :=
  (b.1⁻¹, -((b.1⁻¹ : Kˣ) : K) * b.2)

/-- Cartan operator $H$ on the $\mathfrak{sl}_2$ Verma module $M(2m) = \bigoplus_{n \ge 0} K v_n$,
acting by $H(v_n) = (2m - 2n) v_n$. -/
noncomputable def vermaH {K : Type*} [Field K] (m : ℤ) : Module.End K (ℕ →₀ K) :=
  { toFun := fun x => x.sum fun n c => Finsupp.single n (((2 * m - 2 * (n : ℤ) : ℤ) : K) * c)
    map_add' := fun x y => by
      rw [Finsupp.sum_add_index']
      · intro n; simp
      · intro n c₁ c₂; rw [← Finsupp.single_add, mul_add]
    map_smul' := fun r x => by
      dsimp only [RingHom.id_apply]
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ =>
        rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [← Finsupp.single_add, mul_add]),
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [← Finsupp.single_add, mul_add]),
          smul_add, ih₁, ih₂]
      | single n c =>
        rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm] }

/-- Lowering operator $F$ on $M(2m)$, acting by $F(v_n) = v_{n+1}$. -/
noncomputable def vermaF {K : Type*} [Field K] : Module.End K (ℕ →₀ K) :=
  { toFun := fun x => x.sum fun n c => Finsupp.single (n + 1) c
    map_add' := fun x y => by
      rw [Finsupp.sum_add_index']
      · intro n; simp
      · intro n c₁ c₂; rw [← Finsupp.single_add]
    map_smul' := fun r x => by
      dsimp only [RingHom.id_apply]
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ =>
        rw [smul_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [← Finsupp.single_add]),
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [← Finsupp.single_add]),
          smul_add, ih₁, ih₂]
      | single n c =>
        rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.smul_single] }

/-- Raising operator $E$ on $M(2m)$, acting by $E(v_0) = 0$ and
$E(v_{n+1}) = (n + 1)(2m - n) v_n$. -/
noncomputable def vermaE {K : Type*} [Field K] (m : ℤ) : Module.End K (ℕ →₀ K) :=
  { toFun := fun x =>
      x.sum fun n c =>
        match n with
        | 0 => 0
        | k + 1 => Finsupp.single k (((((k + 1 : ℕ) : ℤ) * (2 * m - (k : ℤ)) : ℤ) : K) * c)
    map_add' := fun x y => by
      rw [Finsupp.sum_add_index']
      · intro n; cases n <;> simp
      · intro n c₁ c₂
        cases n with
        | zero => simp
        | succ k =>
          dsimp only
          rw [← Finsupp.single_add, mul_add]
    map_smul' := fun r x => by
      dsimp only [RingHom.id_apply]
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ =>
        have hadd : ∀ a b : ℕ →₀ K,
            (a + b).sum (fun n c => match n with | 0 => 0 | k + 1 => Finsupp.single k (((((k + 1 : ℕ) : ℤ) * (2 * m - (k : ℤ)) : ℤ) : K) * c)) =
            a.sum (fun n c => match n with | 0 => 0 | k + 1 => Finsupp.single k (((((k + 1 : ℕ) : ℤ) * (2 * m - (k : ℤ)) : ℤ) : K) * c)) +
            b.sum (fun n c => match n with | 0 => 0 | k + 1 => Finsupp.single k (((((k + 1 : ℕ) : ℤ) * (2 * m - (k : ℤ)) : ℤ) : K) * c)) := fun a b =>
          Finsupp.sum_add_index' (fun n => by cases n <;> simp)
            (fun n c₁ c₂ => by cases n with | zero => simp | succ k => dsimp only; rw [← Finsupp.single_add, mul_add])
        rw [smul_add, hadd, hadd, smul_add, ih₁, ih₂]
      | single n c =>
        rw [Finsupp.smul_single, Finsupp.sum_single_index (by cases n <;> simp),
          Finsupp.sum_single_index (by cases n <;> simp)]
        cases n with
        | zero => simp
        | succ k =>
          dsimp only
          rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm] }

/-- Main theorem for `mo-273556`: over any field $K$ of characteristic $0$:
1. **Locally nilpotent exponential integration**: for any $K$-module $M$, locally nilpotent
   $E \in \mathrm{End}_K(M)$, and operator $X \in \mathrm{End}_K(M)$ with $\operatorname{ad}_E^d(X) = 0$,
   `expLN E hE` defines a $K$-linear additive group action $(K, +) \to \mathrm{GL}_K(M)$ satisfying
   $\exp(u E) \circ X \circ \exp(-u E) = \sum_{j < d} \frac{u^j}{j!} \operatorname{ad}_E^j(X)$.
2. **Semidirect Borel group $B = K^\times \ltimes K$ integration**: if $\tau : K^\times \to \mathrm{GL}_K(M)$
   satisfies $\tau(t) E = t E \tau(t)$, then `borelAct E hE τ` is a $K$-linear group action of
   $B_{\mathrm{ad}} = K^\times \ltimes K$ satisfying the Borho--Brylinski adjoint compatibility axiom
   for any operator $X$ of $\tau$-weight $r \in \mathbb{Z}$ with $\operatorname{ad}_E^d(X) = 0$.
3. **Explicit $(\mathfrak{sl}_2, B_{\mathrm{ad}})$-module on Verma modules $M(2m)$**:
   for every $m \in \mathbb{Z}$ (including trivial central character $M(0)$ and $M(-2) = M(s(-\rho)-\rho)$,
   where the Casimir operator $H^2 + 2H + 4FE$ acts by $4m(m+1) = 0$), `vermaE m` is locally nilpotent
   and integrates with the weight torus $t \cdot v_n = t^{m - n} v_n$ to an algebraic $B_{\mathrm{ad}}$-action
   satisfying the exact adjoint formulas $\operatorname{Ad}(t, u)(E) = t E$,
   $\operatorname{Ad}(t, u)(H) = H - 2u E$, and $\operatorname{Ad}(t, u)(F) = t^{-1}(F + u H - u^2 E)$.
4. **Simple quotient $L(0) = M(0) / M(-2)$**: the maximal proper submodule $\{x \mid x\ 0 = 0\} \subset M(0)$
   is invariant under $\mathfrak{sl}_2$ and $B_{\mathrm{ad}}$, and the quotient map $x \mapsto x\ 0$
   intertwines the $(\mathfrak{sl}_2, B_{\mathrm{ad}})$-action on $M(0)$ with the trivial action on $K$. -/
theorem main :
    ∀ {K : Type} [Field K] [CharZero K],
    (∀ {M : Type} [AddCommGroup M] [Module K M] (E : Module.End K M)
       (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0),
       (∀ m : M, expLN E hE 0 m = m) ∧
       (∀ (u₁ u₂ : K) (m : M), expLN E hE (u₁ + u₂) m = expLN E hE u₁ (expLN E hE u₂ m)) ∧
       (∀ (u : K) (m₁ m₂ : M), expLN E hE u (m₁ + m₂) = expLN E hE u m₁ + expLN E hE u m₂) ∧
       (∀ (u c : K) (m : M), expLN E hE u (c • m) = c • expLN E hE u m) ∧
       (∀ (X : Module.End K M) (d : ℕ), adPow E d X = 0 →
         ∀ (u : K) (m : M),
           expLN E hE u (X (expLN E hE (-u) m)) =
             ∑ j ∈ Finset.range d, (u ^ j / (j.factorial : K)) • adPow E j X m)) ∧
    (∀ {M : Type} [AddCommGroup M] [Module K M] (E : Module.End K M)
       (hE : ∀ m : M, ∃ N : ℕ, (E ^ N) m = 0)
       (τ : Kˣ →* (M ≃ₗ[K] M)),
       (∀ (t : Kˣ) (m : M), τ t (E m) = (t : K) • E (τ t m)) →
       (∀ m : M, borelAct E hE τ (1, 0) m = m) ∧
       (∀ (b₁ b₂ : Kˣ × K) (m : M),
         borelAct E hE τ (borelMul b₁ b₂) m = borelAct E hE τ b₁ (borelAct E hE τ b₂ m)) ∧
       (∀ (X : Module.End K M) (r : ℤ) (d : ℕ),
         (∀ (t : Kˣ) (m : M), τ t (X ((τ t).symm m)) = (t : K) ^ r • X m) →
         adPow E d X = 0 →
         ∀ (b : Kˣ × K) (m : M),
           borelAct E hE τ b (X (borelAct E hE τ (borelInv b) m)) =
             (b.1 : K) ^ r • ∑ j ∈ Finset.range d, (b.2 ^ j / (j.factorial : K)) • adPow E j X m)) ∧
    (∀ m : ℤ,
       (vermaH (K := K) m * vermaE m - vermaE m * vermaH m = (2 : K) • vermaE m) ∧
       (vermaH (K := K) m * vermaF - vermaF * vermaH m = (-2 : K) • vermaF) ∧
       (vermaE (K := K) m * vermaF - vermaF * vermaE m = vermaH m) ∧
       (vermaH (K := K) m * vermaH m + (2 : K) • vermaH m + (4 : K) • (vermaF * vermaE m) =
         (((4 * m * (m + 1) : ℤ) : K)) • (1 : Module.End K (ℕ →₀ K))) ∧
       (∃ (hE : ∀ x : ℕ →₀ K, ∃ N : ℕ, ((vermaE (K := K) m) ^ N) x = 0)
          (τ : Kˣ →* ((ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K))),
         (∀ (t : Kˣ) (n : ℕ), τ t (Finsupp.single n 1) = Finsupp.single n ((t : K) ^ (m - (n : ℤ)))) ∧
         (∀ (b : Kˣ × K) (x : ℕ →₀ K),
           borelAct (vermaE m) hE τ b (vermaE m (borelAct (vermaE m) hE τ (borelInv b) x)) =
             (b.1 : K) • vermaE m x) ∧
         (∀ (b : Kˣ × K) (x : ℕ →₀ K),
           borelAct (vermaE m) hE τ b (vermaH m (borelAct (vermaE m) hE τ (borelInv b) x)) =
             vermaH m x - (2 * b.2) • vermaE m x) ∧
         (∀ (b : Kˣ × K) (x : ℕ →₀ K),
           borelAct (vermaE m) hE τ b (vermaF (borelAct (vermaE m) hE τ (borelInv b) x)) =
             ((b.1⁻¹ : Kˣ) : K) • (vermaF x + b.2 • vermaH m x - (b.2 ^ 2) • vermaE m x)))) ∧
    (∃ (hE : ∀ x : ℕ →₀ K, ∃ N : ℕ, ((vermaE (K := K) 0) ^ N) x = 0)
       (τ : Kˣ →* ((ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K))),
       (∀ (t : Kˣ) (n : ℕ), τ t (Finsupp.single n 1) = Finsupp.single n ((t : K) ^ (-(n : ℤ)))) ∧
       (∀ x : ℕ →₀ K, x 0 = 0 →
         vermaE 0 x 0 = 0 ∧ vermaH 0 x 0 = 0 ∧ vermaF x 0 = 0 ∧
         ∀ b : Kˣ × K, borelAct (vermaE 0) hE τ b x 0 = 0) ∧
       (∀ (b : Kˣ × K) (x : ℕ →₀ K),
         vermaE 0 x 0 = 0 ∧ vermaH 0 x 0 = 0 ∧ vermaF x 0 = 0 ∧
         borelAct (vermaE 0) hE τ b x 0 = x 0)) := by
  sorry

end OMA.S_mo_273556
