import FormalConjectures.ErdosProblems.«454»

/-!
# Erdős Problem 454: an integer core for `limsup (f(n) - 2 p_n) = ∞`

The target asks that the `ℕ∞`-valued `limsup` of `f(n) - 2 p_n` is `⊤`. `H2` is the integer core:
for every `M` and `N` there is `n ≥ N` with `M + 2 p_n ≤ f(n)`. `H1` is the bridge: then
`M ≤ f(n) - 2 p_n` frequently, so `M ≤ limsup` for every natural `M`, hence it is `⊤`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos454_erdos_454_R2

open Filter Asymptotics

/-- Bridge: `M + 2 p_n ≤ f(n)` at arbitrarily large `n`, for every `M`, gives `limsup (f(n) - 2 p_n) = ⊤`. -/
def H1 : Prop :=
  (∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M + 2 * n.nth Prime ≤ Erdos454.f n) →
    limsup (fun n => (Erdos454.f n - 2 * n.nth Prime : ℕ∞)) atTop = ⊤

/-- Integer core: for every `M` and `N`, some `n ≥ N` has `M + 2 p_n ≤ f(n)`. -/
def H2 : Prop :=
  ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M + 2 * n.nth Prime ≤ Erdos454.f n

theorem main : H1 → H2 → type_of% @Erdos454.erdos_454 := fun h1 h2 => h1 h2

end OMA.R_Erdos454_erdos_454_R2
