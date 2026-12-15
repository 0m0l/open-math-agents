import Mathlib

/-!
# Closed-form solution of a higher-spin tensor recursion

Source: https://mathoverflow.net/questions/284268

In the implicit-symmetrization calculus for fully symmetric higher-spin tensors, one works in a
`ℚ`-vector space `V` equipped with an invertible d'Alembertian `□` (`box`), symmetrized gradients
`∂^p` (`grad p`), divergence `∂·` (`div`), and trace `(')` (`trace`), obeying the three rules
- `(∂^p ψ)' = □ ∂^{p-2} ψ + 2 ∂^{p-1} (∂·ψ) + ∂^p ψ'`
- `∂·(∂^p ψ) = □ ∂^{p-1} ψ + ∂^p (∂·ψ)`
- `∂^p ∂^q = Nat.choose (p + q) q • ∂^{p+q}`
together with `∂^0 = id`, `□` commuting with `∂^p`, `∂·`, `(')`, and `∂·` commuting with `(')`.

The recursion
`F_0 = □ ϕ`,
`F_{n+1} = F_n - (1 / (n + 1)) (∂ / □)(∂·F_n) + (1 / ((n + 1)(2n + 1))) (∂^2 / □)(F_n')`
has the exact closed-form solution
`F_n = ∑_{r=0}^n ∑_{q=0}^{n-r} ((-2)^q C(n, r) C(n - r, q) / C(2n, q + 2r)) □^{1-q-r} ∂^{q+2r} (∂^q · ϕ^{[r]})`.
-/

namespace OMA.S_mo_284268

/-- Axiomatic higher-spin symmetric tensor calculus over `ℚ` capturing the rules of MO 284268. -/
structure HigherSpinCalculus (V : Type*) [AddCommGroup V] [Module ℚ V] where
  box : V ≃ₗ[ℚ] V
  grad : ℕ → V →ₗ[ℚ] V
  div : V →ₗ[ℚ] V
  trace : V →ₗ[ℚ] V
  grad_zero : grad 0 = LinearMap.id
  grad_grad : ∀ (p q : ℕ) (x : V),
    grad p (grad q x) = (Nat.choose (p + q) q : ℚ) • grad (p + q) x
  div_grad_succ : ∀ (p : ℕ) (x : V),
    div (grad (p + 1) x) = box (grad p x) + grad (p + 1) (div x)
  trace_grad_one : ∀ (x : V),
    trace (grad 1 x) = (2 : ℚ) • div x + grad 1 (trace x)
  trace_grad_add_two : ∀ (p : ℕ) (x : V),
    trace (grad (p + 2) x) = box (grad p x) + (2 : ℚ) • grad (p + 1) (div x) + grad (p + 2) (trace x)
  box_grad : ∀ (p : ℕ) (x : V), box (grad p x) = grad p (box x)
  box_div : ∀ (x : V), box (div x) = div (box x)
  box_trace : ∀ (x : V), box (trace x) = trace (box x)
  div_trace : ∀ (x : V), div (trace x) = trace (div x)

/-- Integer powers `□^z` of the invertible d'Alembertian operator `box`. -/
def boxPow {V : Type*} [AddCommGroup V] [Module ℚ V]
    (C : HigherSpinCalculus V) : ℤ → V →ₗ[ℚ] V
  | Int.ofNat n => (C.box.toLinearMap) ^ n
  | Int.negSucc n => (C.box.symm.toLinearMap) ^ (n + 1)

/-- The recursive sequence `F_n` starting from `F_0 = □ ϕ`. -/
def tensorRec {V : Type*} [AddCommGroup V] [Module ℚ V]
    (C : HigherSpinCalculus V) (ϕ : V) : ℕ → V
  | 0 => C.box ϕ
  | n + 1 =>
    let Fn := tensorRec C ϕ n
    Fn - ((1 : ℚ) / (n + 1 : ℚ)) • C.box.symm (C.grad 1 (C.div Fn))
      + ((1 : ℚ) / (((n + 1 : ℚ) * (2 * n + 1 : ℚ)))) • C.box.symm (C.grad 2 (C.trace Fn))

/-- Closed-form rational coefficient `(-2)^q C(n, r) C(n - r, q) / C(2n, q + 2r)`. -/
def closedCoeff (n q r : ℕ) : ℚ :=
  ((-2 : ℚ) ^ q * (Nat.choose n r : ℚ) * (Nat.choose (n - r) q : ℚ)) /
    (Nat.choose (2 * n) (q + 2 * r) : ℚ)

theorem main :
    ∀ {V : Type*} [AddCommGroup V] [Module ℚ V]
      (C : HigherSpinCalculus V) (ϕ : V) (n : ℕ),
      tensorRec C ϕ n =
        ∑ r ∈ Finset.range (n + 1),
          ∑ q ∈ Finset.range (n + 1 - r),
            closedCoeff n q r •
              boxPow C (1 - (q : ℤ) - (r : ℤ))
                (C.grad (q + 2 * r) (C.div^[q] (C.trace^[r] ϕ))) := by
  sorry

end OMA.S_mo_284268
