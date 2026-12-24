import Mathlib

namespace OMA.S_mo_133983

open Set
namespace Parabolic

/-- Growth in the slope variable, locally uniformly in the value of the solution. -/
def Quadratic (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ z p : ℝ, |z| ≤ M →
    |F z p| ≤ C * (1 + p^2)

def Data (P : ℝ) (g : ℝ → ℝ) : Prop :=
  Function.Periodic g P ∧ ContDiff ℝ 1 g

/-- A classical periodic solution on [a,b), classical in the interior. -/
structure Sol (F : ℝ → ℝ → ℝ) (P a b : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun q : ℝ × ℝ => u q.1 q.2) (Ico a b ×ˢ univ)
  data : ∀ t ∈ Ico a b, Data P (u t)
  xx : ∀ t ∈ Ioo a b, Differentiable ℝ (deriv (u t))
  eqn : ∀ t ∈ Ioo a b, ∀ x : ℝ, HasDerivAt (fun s => u s x)
    (deriv (deriv (u t)) x + F (u t x) (deriv (u t) x)) t

/-- The local theory input only concerns short-time existence on bounded C¹ balls
and uniqueness on overlaps. No continuation or a priori gradient estimate is assumed. -/
structure LocalTheory (F : ℝ → ℝ → ℝ) (P : ℝ) : Prop where
  existence : ∀ R : ℝ, 0 < R → ∃ d : ℝ, 0 < d ∧
    ∀ (a : ℝ) (g : ℝ → ℝ), Data P g → (∀ x, |g x| ≤ R) →
      (∀ x, |deriv g x| ≤ R) → ∃ u, Sol F P a (a+d) u ∧ u a = g
  uniq : ∀ {a b c : ℝ} {u v}, Sol F P a b u → Sol F P a c v →
    u a = v a → ∀ t ∈ Ico a (min b c), u t = v t

/-- Bounds may depend on the finite time horizon. -/
def Apriori (F : ℝ → ℝ → ℝ) (P : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ M : ℝ, 0 < M ∧ ∀ (b : ℝ) (u : ℝ → ℝ → ℝ),
    Sol F P 0 b u → u 0 = g → ∀ t ∈ Ico 0 b, t ≤ T → ∀ x, |u t x| ≤ M

end Parabolic
open Parabolic

theorem main :
    (∀ lam : ℝ, Quadratic (fun z p => lam * z + z * p)) ∧
    ∀ (F : ℝ → ℝ → ℝ) (P : ℝ) (g : ℝ → ℝ), 0 < P → Quadratic F →
      LocalTheory F P → Data P g → Apriori F P g →
      ∃ u : ℝ → ℝ → ℝ, u 0 = g ∧ ∀ b : ℝ, 0 < b → Sol F P 0 b u := by sorry

end OMA.S_mo_133983
