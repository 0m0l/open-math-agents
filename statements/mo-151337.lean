import Mathlib
/-! # Using Crump-Mode-Jagers processes to get logarithmic bound on a random tree height
https://mathoverflow.net/questions/151337 -/
namespace OMA.S_mo_151337
abbrev State := List (ℕ × ℕ)
def mass (s : State) := (s.map Prod.snd).sum
def height (s : State) := (s.map Prod.fst).foldr max 0
def addBatch (s : State) (i : Fin s.length) (k : ℕ) : State :=
  s.set i (s[i].1,s[i].2+1) ++ List.replicate k (s[i].1+1,1)
noncomputable def avg {b : ℕ} (p : Fin (b+1) → ℝ) (f : State → ℝ) : ℕ → State → ℝ
| 0,s => f s
| n+1,s => ∑ i : Fin s.length, (s[i].2 : ℝ) / mass s * ∑ j, p j * avg p f n (addBatch s i j.val)
theorem main : ∀ (b : ℕ) (p : Fin (b+1) → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, avg p (fun s => if C * Real.log (n+1) < height s then 1 else 0) n [(0,1)] ≤ 1 / (n+1 : ℝ)^2 := by sorry
end OMA.S_mo_151337
