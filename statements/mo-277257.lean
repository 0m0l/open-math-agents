import Mathlib

/-!
# Two-sided principal ideals in quantum complete intersections

Source: https://mathoverflow.net/questions/277257
Credit: @kent234535

This answers question 3. Use the field k, algebra A, generators x_i and
ordered PBW basis e_s (s is the bounded exponent vector) of the quantum
complete intersection. For g = ∑ i, c_i • x_i ^ b_i, construct one matrix
with column s the coordinate vector of g * e_s. The principal right ideal
is two-sided exactly when the coordinate vector of x_i * g lies in the
column space for every i. The theorem works for every g, so allows zero
coefficients, b_i = 0, and any cancellations in the specified generator.
-/

namespace OMA.S_mo_277257

theorem main :
    ∀ {k A ι σ : Type*} [Field k] [Ring A] [Algebra k A]
      [Fintype σ] (x : ι → A) (e : Module.Basis σ k A),
    Algebra.adjoin k (Set.range x) = ⊤ → ∀ g : A,
    (∀ a z : A, ∃ w : A, a * (g * z) = g * w) ↔
      ∀ i : ι, ∃ c : σ → k, ∀ j : σ,
        (e.repr (x i * g)) j = ∑ s, c s * (e.repr (g * e s)) j := by
  sorry

end OMA.S_mo_277257
