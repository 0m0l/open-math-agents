import Mathlib

/-!
# Asymptotics of the quantum exponential

Source: https://mathoverflow.net/questions/186364

For a positive integer N, an Nth root of unity ε, and q = ε exp(h) with h < 0,
the question asks for the displayed asymptotic of the product starting at n = 1.
Its claimed leading term is

  exp(-L₂(z^N)/(N²h)) (1-z^N)^(1/2) ∏_{m=0}^N (1-ε^m z)^(-m/N),

with relative error O(h) as h tends to zero from below. Here L₂ is the integral
of log(1-t)/t from 0 to z. We read the unbound superscript n in that display
as N. We state the claim on |z| < 1, where -L₂ is given by its convergent power
series and all the displayed powers use the principal complex branch.
The post assumes ε^N = 1 and does not require exact order N.
-/

namespace OMA.S_mo_186364

open Filter
open scoped Topology Asymptotics

noncomputable def quantumProduct (z q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - z * q ^ (n + 1))

noncomputable def dilog (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / (↑(n + 1) : ℂ) ^ 2

noncomputable def prefactor (N : ℕ) (ε z : ℂ) : ℂ :=
  (1 - z ^ N) ^ (1 / 2 : ℂ) *
    ∏ m ∈ Finset.range (N + 1), (1 - ε ^ m * z) ^ (-(m : ℂ) / (N : ℂ))

noncomputable def leading (N : ℕ) (ε z : ℂ) (h : ℝ) : ℂ :=
  Complex.exp ((dilog (z ^ N) / (N : ℂ) ^ 2) / (h : ℂ)) * prefactor N ε z

theorem main :
    ∀ (N : ℕ) (ε z : ℂ), 0 < N → ε ^ N = 1 → ‖z‖ < 1 →
      ∃ error : ℝ → ℂ,
        (error =O[𝓝[<] (0 : ℝ)] (fun h : ℝ => h)) ∧
        ∀ᶠ h in 𝓝[<] (0 : ℝ),
          quantumProduct z (ε * (Real.exp h : ℂ)) =
            leading N ε z h * (1 + error h) := by
  sorry

end OMA.S_mo_186364
