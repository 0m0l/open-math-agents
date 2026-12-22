import Mathlib

/-! Approximation of free effective resistance by word balls of a Cayley graph.
Source: https://mathoverflow.net/questions/195557
The limit uses unrestricted *finitely supported* unit currents, so it is the
free exhaustion in the question. The quantitative issue is whether degree,
radius and adjacent endpoints alone yield a uniform rate, even for hyperbolic
groups. Finite-by-Z examples already belong to that class.
Credit: @seionwon -/

namespace OMA.S_mo_195557

open Filter

noncomputable def ball {G : Type} [Group G] (S : Finset G) : ℕ → Finset G := by
  classical
  exact Nat.rec {1} (fun _ B => B ∪ B.biUnion fun x => S.image (x * ·))

def marking {G : Type} [Group G] (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ ∀ x, ∃ r, x ∈ ball S r

abbrev Current (G : Type) := (G × G) →₀ ℝ

noncomputable def energy {G : Type} (f : Current G) : ℝ :=
  f.sum (fun _ i => i^2) / 2

noncomputable def net {G : Type} (f : Current G) (v : G) : ℝ := by
  classical
  exact f.sum fun e i => if e.1 = v then i else 0

def unitFlow {G : Type} [Group G] (S : Finset G) (x y : G) (f : Current G) : Prop := by
  classical
  exact (∀ a b, f (a,b) = -f (b,a)) ∧
    (∀ e ∈ f.support, e.1⁻¹ * e.2 ∈ S) ∧
    ∀ v, net f v = (if v=x then (1:ℝ) else 0) - (if v=y then 1 else 0)

def fits {G : Type} (f : Current G) (B : Finset G) : Prop :=
  ∀ e ∈ f.support, e.1 ∈ B ∧ e.2 ∈ B

def energies {G : Type} [Group G] (S : Finset G) (x y : G)
    (allow : Current G → Prop) : Set ℝ :=
  {t | ∃ f, unitFlow S x y f ∧ allow f ∧ energy f = t}

noncomputable def finiteR {G : Type} [Group G] (S : Finset G) (x y : G) (r : ℕ) : ℝ :=
  sInf (energies S x y (fun f => fits f (ball S r)))

noncomputable def freeR {G : Type} [Group G] (S : Finset G) (x y : G) : ℝ :=
  sInf (energies S x y (fun _ => True))

/-- Infinite and virtually cyclic: a quotient Z with finite kernel. -/
def finiteByZ (G : Type) [Group G] : Prop :=
  ∃ f : G →* Multiplicative ℤ, Function.Surjective f ∧ Set.Finite (f.ker : Set G)

/-- A unit current exists when the terminals are joined by a finite path.
The explicit assumption avoids assigning an electrical meaning to an empty
class of admissible flows. The second clause fixes the degree at four and the
terminal distance at one, while allowing an arbitrarily large observation radius. -/
theorem main :
    (∀ (G : Type) [Group G] (S : Finset G) (x y : G),
      marking S → (∃ f, unitFlow S x y f) →
      Tendsto (finiteR S x y) atTop (nhds (freeR S x y))) ∧
    (∀ r : ℕ, 0 < r → ∃ (G : Type) (_ : Group G) (S : Finset G),
      marking S ∧ S.card = 4 ∧ finiteByZ G ∧
      ∃ s ∈ S, finiteR S 1 s r = 1 ∧ freeR S 1 s ≤ 1/2) := by
  sorry

end OMA.S_mo_195557
