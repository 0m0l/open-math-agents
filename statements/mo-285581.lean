import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic

namespace OMA.S_mo_285581

/-!
# Holonomic Modules and Holonomic Functions

Formalization of MathOverflow 285581:
"Holonomic modules and Holonomic functions"

Over the rational field `ℚ`, we work directly with formal power series
`F : ℕ → ℚ` (representing `∑_{n ≥ 0} F(n) x^n ∈ ℚ[[x]]`) and the first Weyl
algebra `A₁(ℚ) = ℚ⟨x, ∂⟩ / (∂x - x∂ - 1)` in normal-ordered form
`P : ℕ → ℕ → ℚ` representing `∑_{i + j ≤ k} P(i, j) x^i ∂^j ∈ F_k A₁`
with respect to the Bernstein filtration `F_k A₁`.

We establish:
1. **Weyl Algebra `A₁(ℚ)` & Faithful Action on `ℚ[[x]]`**:
   - Exact commutation relation `[∂, x] = 1` on `ℚ[[x]]`;
   - Exact normal-ordered Weyl multiplication `weylMul` preserving the Bernstein
     filtration `F_a A₁ · F_b A₁ ⊆ F_{a+b} A₁`;
   - Exact module action compatibility `(P · Q) • F = P • (Q • F)`;
   - Integral domain property of `A₁(ℚ)` (`P ≠ 0 ∧ Q ≠ 0 → P · Q ≠ 0`).
2. **Question 1 — Exact Equivalence (D-Finite Function ↔ Holonomic `A₁`-Module)
   and 1D Bernstein Inequality**:
   - Bernstein lower bound: for every nonzero `F ∈ ℚ[[x]]` and `k : ℕ`,
     `F, xF, …, x^k F ∈ F_k(A₁ · F)` are `ℚ`-linearly independent
     (`dim_ℚ F_k(A₁ · F) ≥ k + 1`);
   - D-finite → Holonomic with exact Bernstein multiplicity bound: if a nonzero
     `P ∈ F_e A₁` (`e ≥ 1`) annihilates `F`, then for all `k ≥ e`,
     `dim_ℚ F_k(A₁ · F) ≤ T(k) - T(k - e)` where `T(m) = (m + 1)(m + 2) / 2`
     (hence `dim_ℚ F_k(A₁ · F) ≤ e · k + e`, Bernstein dimension `1` and
     multiplicity `≤ e`);
   - Holonomic → D-finite: if `dim_ℚ F_k(A₁ · F) ≤ c · k + c₀` for all `k`,
     then there exists a nonzero `P ∈ F_e A₁` (`e ≥ 1`) annihilating `F`.
3. **Question 2 — Exact Multiplicity-to-(Order, Degree) Trade-Off Bound**:
   - If `dim_ℚ F_k(A₁ · F) ≤ c · k + c₀` for all `k`, then for every pair
     `(r, d)` with `c · (r + d) + c₀ < (r + 1) · (d + 1)`, there exists a
     nonzero differential operator `P` of order `≤ r` and polynomial degree
     `≤ d` annihilating `F`;
   - Explicit specialization corollaries bounding degree `d` for any fixed
     order `r ≥ c` and bounding order `r` for any fixed degree `d ≥ c`.
4. **Concrete Verification on `exp(x)` and the Problem's EGF `f_d(h)`**:
   - `exp(x) = ∑ x^n / n!` is annihilated by `∂ - 1` and attains the sharp
     Bernstein lower bound `dim_ℚ F_k(A₁ · exp) = k + 1` for all `k`;
   - For constant `G ≡ c_G ≠ 0`, the problem's exact series
     `f_d(h) = ∑_{k=1}^d (-1)^k C(d-1, k-1) ∏_{i=1}^d G((i-k)h)` yields
     `f_1(h) = -c_G`, `f_d(h) = 0` (`d ≥ 2`), and its EGF `F(x) = -c_G x`
     is annihilated by the order-1, degree-1 operator `x ∂ - 1`.
-/

theorem main :
    let sumQ : ℕ → (ℕ → ℚ) → ℚ := fun n f =>
      Nat.rec 0 (fun k acc => acc + f k) n
    let prodQ : ℕ → (ℕ → ℚ) → ℚ := fun n f =>
      Nat.rec 1 (fun k acc => acc * f k) n
    let iter : {α : Type} → ℕ → (α → α) → α → α := fun n f x =>
      Nat.rec x (fun _ acc => f acc) n
    let X : (ℕ → ℚ) → (ℕ → ℚ) := fun F n =>
      match n with
      | 0 => 0
      | n + 1 => F n
    let D : (ℕ → ℚ) → (ℕ → ℚ) := fun F n =>
      ((n + 1 : ℕ) : ℚ) * F (n + 1)
    let weylAct : ℕ → (ℕ → ℕ → ℚ) → (ℕ → ℚ) → (ℕ → ℚ) := fun k P F n =>
      sumQ (k + 1) (fun i =>
        sumQ (k + 1 - i) (fun j =>
          P i j * (iter i X (iter j D F)) n))
    let inBernstein : ℕ → (ℕ → ℕ → ℚ) → Prop := fun k P =>
      ∀ i j, k < i + j → P i j = 0
    let isNonzeroOp : ℕ → (ℕ → ℕ → ℚ) → Prop := fun k P =>
      ∃ i j, i + j ≤ k ∧ P i j ≠ 0
    let weylMul : ℕ → ℕ → (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) → (ℕ → ℕ → ℚ) :=
      fun a b P Q u v =>
        sumQ (a + 1) (fun i =>
          sumQ (a + 1 - i) (fun j =>
            sumQ (j + 1) (fun s =>
              if i ≤ u ∧ j ≤ v + s ∧ (u + s - i) + (v + s - j) ≤ b then
                ((Nat.factorial s * Nat.choose j s *
                    Nat.choose (u + s - i) s : ℕ) : ℚ) *
                  P i j * Q (u + s - i) (v + s - j)
              else 0)))
    let linDep : ℕ → (ℕ → ℕ → ℚ) → Prop := fun m v =>
      ∃ c : ℕ → ℚ, (∃ idx, idx < m ∧ c idx ≠ 0) ∧
        ∀ n : ℕ, sumQ m (fun idx => c idx * v idx n) = 0
    let dimLe : ℕ → (ℕ → ℚ) → ℕ → Prop := fun k F B =>
      ∀ Ps : ℕ → ℕ → ℕ → ℚ, linDep (B + 1) (fun idx => weylAct k (Ps idx) F)
    -- Part 1: Weyl algebra A₁(ℚ) commutation, filtration, action, and integral domain
    ((∀ F : ℕ → ℚ, ∀ n : ℕ, D (X F) n - X (D F) n = F n) ∧
     (∀ a b : ℕ, ∀ P Q : ℕ → ℕ → ℚ,
        inBernstein (a + b) (weylMul a b P Q)) ∧
     (∀ a b : ℕ, ∀ P Q : ℕ → ℕ → ℚ, ∀ F : ℕ → ℚ, ∀ n : ℕ,
        weylAct (a + b) (weylMul a b P Q) F n =
          weylAct a P (weylAct b Q F) n) ∧
     (∀ a b : ℕ, ∀ P Q : ℕ → ℕ → ℚ,
        isNonzeroOp a P → isNonzeroOp b Q →
          isNonzeroOp (a + b) (weylMul a b P Q))) ∧
    -- Part 2: Question 1 — 1D Bernstein inequality and D-finite ↔ Holonomic equivalence
    ((∀ F : ℕ → ℚ, (∃ n, F n ≠ 0) → ∀ k : ℕ,
        ¬ linDep (k + 1) (fun idx => iter idx X F)) ∧
     (∀ F : ℕ → ℚ, ∀ e : ℕ, 1 ≤ e → ∀ P : ℕ → ℕ → ℚ,
        isNonzeroOp e P → (∀ n, weylAct e P F n = 0) →
        ∀ k : ℕ, e ≤ k →
          dimLe k F
            (((k + 1) * (k + 2)) / 2 - ((k - e + 1) * (k - e + 2)) / 2)) ∧
     (∀ F : ℕ → ℚ, (∃ c c0 : ℕ, ∀ k : ℕ, dimLe k F (c * k + c0)) →
        ∃ e : ℕ, 1 ≤ e ∧ ∃ P : ℕ → ℕ → ℚ,
          inBernstein e P ∧ isNonzeroOp e P ∧ ∀ n, weylAct e P F n = 0)) ∧
    -- Part 3: Question 2 — Multiplicity-to-(Order, Degree) trade-off bounds
    ((∀ F : ℕ → ℚ, ∀ c c0 : ℕ, (∀ k : ℕ, dimLe k F (c * k + c0)) →
        ∀ r d : ℕ, c * (r + d) + c0 < (r + 1) * (d + 1) →
          ∃ P : ℕ → ℕ → ℚ,
            (∀ i j, d < i → P i j = 0) ∧
            (∀ i j, r < j → P i j = 0) ∧
            (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
            (∀ n, weylAct (r + d) P F n = 0)) ∧
     (∀ F : ℕ → ℚ, ∀ c c0 : ℕ, (∀ k : ℕ, dimLe k F (c * k + c0)) →
        ∀ r : ℕ, c ≤ r →
          let d := (c * r + c0) / (r + 1 - c)
          ∃ P : ℕ → ℕ → ℚ,
            (∀ i j, d < i → P i j = 0) ∧
            (∀ i j, r < j → P i j = 0) ∧
            (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
            (∀ n, weylAct (r + d) P F n = 0)) ∧
     (∀ F : ℕ → ℚ, ∀ c c0 : ℕ, (∀ k : ℕ, dimLe k F (c * k + c0)) →
        ∀ d : ℕ, c ≤ d →
          let r := (c * d + c0) / (d + 1 - c)
          ∃ P : ℕ → ℕ → ℚ,
            (∀ i j, d < i → P i j = 0) ∧
            (∀ i j, r < j → P i j = 0) ∧
            (∃ i j, i ≤ d ∧ j ≤ r ∧ P i j ≠ 0) ∧
            (∀ n, weylAct (r + d) P F n = 0))) ∧
    -- Part 4: Concrete verification on exp(x) and the problem's EGF f_d(h)
    ((let expSeries : ℕ → ℚ := fun n => 1 / ((Nat.factorial n : ℕ) : ℚ)
      let Pexp : ℕ → ℕ → ℚ := fun i j =>
        if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
      (∃ n, expSeries n ≠ 0) ∧
      (∀ n, weylAct 1 Pexp expSeries n = 0) ∧
      (∀ k : ℕ, ¬ linDep (k + 1) (fun idx => iter idx X expSeries) ∧
                dimLe k expSeries (k + 1))) ∧
     (∀ cG h : ℚ, cG ≠ 0 →
        let G : ℚ → ℚ := fun _ => cG
        let f_coeff : ℕ → ℚ := fun d =>
          sumQ d (fun k0 =>
            (if (k0 + 1) % 2 = 0 then (1 : ℚ) else (-1 : ℚ)) *
              ((Nat.choose (d - 1) k0 : ℕ) : ℚ) *
              prodQ d (fun i0 => G ((((i0 + 1 : ℕ) : ℚ) - ((k0 + 1 : ℕ) : ℚ)) * h)))
        let F_egf : ℕ → ℚ := fun d =>
          match d with
          | 0 => 0
          | d + 1 => f_coeff (d + 1) / ((Nat.factorial (d + 1) : ℕ) : ℚ)
        let P_egf : ℕ → ℕ → ℚ := fun i j =>
          if i = 1 ∧ j = 1 then 1 else if i = 0 ∧ j = 0 then -1 else 0
        f_coeff 1 = -cG ∧
        (∀ d : ℕ, 2 ≤ d → f_coeff d = 0) ∧
        (∃ n, F_egf n ≠ 0) ∧
        (∀ n, weylAct 2 P_egf F_egf n = 0))) := by
  sorry

end OMA.S_mo_285581
