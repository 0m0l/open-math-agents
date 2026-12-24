import Mathlib

/-!
# Elementary proof of lack of phase transition in Ising models with external fields

Source: https://mathoverflow.net/questions/152448
Question by Anthony Quas · Credit: @Cameron-Lyons

Use the nearest-neighbour ferromagnetic Ising model on the square
lattice. The spin true is +1 and false is −1. The constant coupling
is K and the constant positive field energy H includes the moment.
The inverse temperature β may be any nonnegative real.

Use the local formulation of equality of thermodynamic limits. For
each cylinder event, its two probabilities have a common limit over
the directed set of finite volumes ordered by inclusion. This tests
every finite joint spin distribution and in particular applies to
increasing boxes exhausting the lattice.
-/

namespace OMA.S_mo_152448
noncomputable section
open Filter Topology

abbrev Site := ℤ × ℤ
abbrev Config := Site → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1

def nbr (i : Site) : Finset Site :=
  {(i.1+1,i.2), (i.1-1,i.2), (i.1,i.2+1), (i.1,i.2-1)}

def bond (i j : Site) : ℝ := if j ∈ nbr i then 1 else 0

/-- Finite-volume log weight. J and h include inverse temperature.
The double sum counts every interior edge twice. The last field
contribution counts missing neighbours, all of spin b. -/
def energy (J h : ℝ) (V : Finset Site) (b : Bool) (σ : V → Bool) : ℝ :=
  (∑ i : V, ∑ j : V, (J / 2 * bond i j) * spin (σ i) * spin (σ j)) +
  ∑ i : V, (h + spin b * (J * (4 - ∑ j : V, bond i j))) * spin (σ i)

def fill (V : Finset Site) (b : Bool) (σ : V → Bool) : Config :=
  fun i => if hi : i ∈ V then σ ⟨i,hi⟩ else b

def mean {α : Type} [Fintype α] (w f : α → ℝ) : ℝ :=
  (∑ a, w a * f a) / ∑ a, w a

def expect (J h : ℝ) (V : Finset Site) (b : Bool) (f : Config → ℝ) : ℝ :=
  mean (fun σ => Real.exp (energy J h V b σ)) (fun σ => f (fill V b σ))

/-- Membership depends only on the pattern on a finite set. -/
def Cylinder (A : Set Config) : Prop :=
  ∃ D : Finset Site, ∀ σ τ : Config, (∀ i ∈ D, σ i = τ i) → (σ ∈ A ↔ τ ∈ A)

def prob (J h : ℝ) (b : Bool) (A : Set Config) (V : Finset Site) : ℝ :=
  expect J h V b (A.indicator (fun _ => 1))

theorem main :
    ∀ (β K H : ℝ), 0 ≤ β → 0 ≤ K → 0 < H →
    ∀ A : Set Config, Cylinder A →
    ∃ p : ℝ, Tendsto (prob (β * K) (β * H) true A) atTop (𝓝 p) ∧
      Tendsto (prob (β * K) (β * H) false A) atTop (𝓝 p) := by
  sorry

end
end OMA.S_mo_152448
