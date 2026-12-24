import Mathlib
/-! # Can the compactification of a (co)tangent bundle equipped with Saski metric be viewed as a Wick rotation?
https://mathoverflow.net/questions/212943

Flat model: compare the complex vertical substitution with the lattice quotient map.
-/
namespace OMA.S_mo_212943
abbrev V (n : ℕ) := Fin n → ℝ
def rel (n : ℕ) (p q : V n × V n) : Prop := p.1 = q.1 ∧ ∃ k : Fin n → ℤ, ∀ i, q.2 i = p.2 i + k i
noncomputable def wick (n : ℕ) (p : V n × V n) : (Fin n → ℂ) × (Fin n → ℂ) := (fun i => p.1 i, fun i => Complex.I * (p.2 i : ℂ))
theorem main : ∀ n : ℕ, 0 < n → Equivalence (rel n) ∧ (∀ p q, Quot.mk (rel n) p = Quot.mk (rel n) q ↔ rel n p q) ∧ (∀ u v : V n, (∑ i, ((u i : ℂ)^2 + (Complex.I * (v i : ℂ))^2)) = ∑ i, ((u i : ℂ)^2 - (v i : ℂ)^2)) ∧ ¬ ∃ f : Quot (rel n) → (Fin n → ℂ) × (Fin n → ℂ), ∀ p, f (Quot.mk (rel n) p) = wick n p := by sorry
end OMA.S_mo_212943
