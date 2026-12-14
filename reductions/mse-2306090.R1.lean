import OMAStatements.S_mse_2306090

namespace OMA.R_mse_2306090_R1

open OMA.S_mse_2306090

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ a x : ℝ, 2 < a → 0 < x → 2 + K a x + K (1 - a) x = 0)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ a x : ℝ, 1 < a → 0 < x → 2 + (1 / a) * K a x + ((a - 1) / a) * K (a / (a - 1)) ((a - 1) * x) = a * x * (a - 1) ^ (x - 1) * (a / (a - 1)) ^ (a * x - 2) * betaFn x ((a - 1) * x))

theorem main : H1 → H2 → type_of% @OMA.S_mse_2306090.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mse_2306090_R1
