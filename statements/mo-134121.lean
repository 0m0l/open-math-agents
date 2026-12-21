import Mathlib

/-!
# An explicit stabilized flux for the blocking electrolyte

Source: https://mathoverflow.net/questions/134121
Credit: @asieke. For entropy-based finite volumes for these ion volume
constraints see *Entropy and convergence analysis for two finite volume
schemes for a Nernst–Planck–Poisson system with ion volume constraints*,
https://doi.org/10.1007/s00211-022-01279-y. Here the damping is local
and explicit and we estimate the original discrete free energy.

Interpret the last equation as the Poisson equation -ε² φ'' = ρ.
Use the physical regime ε,v > 0. Write P = (c+ρ)/2, N = (c-ρ)/2 and
S = 1-v(P+N) for the free fraction. Adding and subtracting the equations
gives the two fluxes -ε X ∂ₓ(log X - log S ± φ) for X = P,N. The walls
block both ionic currents. We allow any fixed voltage difference.

On n interior nodes, h = 2/(n+1), set d = ε/h², κ = h²/ε² and let U
be the voltage difference divided by n+1. Edge e lies between nodes e-1
and e, with edges 0,n meeting the walls. E is the right potential minus
the left potential. The two identities for E are exactly the finite
difference Poisson equation with prescribed voltage. The electric
energy includes the applied voltage term, up to a constant on each
mass class. A common factor h in the energy and masses is omitted.

Use logarithmic mean mobility and the rationally limited transfer below
for each species on each face, all evaluated at the old state. The flux
limit as the time step shrinks recovers the centered difference of X
plus the logarithmic mean times the electric and free-volume drift.
The face values 1 at the walls are dummy values with zero mobility.

At every time step of arbitrary positive size we retain strictly positive
ion densities and free volume, conserve both masses and dissipate free
energy with a computable decrement. This addresses numerical stabilization.
No estimate of convergence to a continuum solution or claim that all
pointwise oscillations disappear is intended.
-/

open Filter Topology
noncomputable section
namespace OMA.S_mo_134121

abbrev Cells (n : ℕ) := Fin n → ℝ
abbrev Edges (n : ℕ) := Fin (n+1) → ℝ

variable {n : ℕ}

def left (X : Cells n) : Edges n := Fin.cons (α := fun _ => ℝ) 1 X
def right (X : Cells n) : Edges n := Fin.snoc (α := fun _ => ℝ) X 1

def free (v : ℝ) (P N : Cells n) : Cells n := fun i => 1-v*(P i + N i)

def physical (v : ℝ) (P N : Cells n) : Prop :=
  ∀ i, 0 < P i ∧ 0 < N i ∧ 0 < free v P N i

def cumulative (ρ : Cells n) : Edges n :=
  Fin.induction (motive := fun _ => ℝ) 0 (fun i a => a + ρ i)

def mean (A : Edges n) : ℝ := (∑ e, A e) / ((n:ℝ)+1)

def centered (A : Edges n) : Edges n := fun e => A e - mean A

def field (κ U : ℝ) (P N : Cells n) : Edges n :=
  fun e => U - κ * centered (cumulative (P-N)) e

def electric (κ U : ℝ) (ρ : Cells n) : ℝ :=
  ∑ e, (κ/2 * (centered (cumulative ρ) e)^2 - U * cumulative ρ e)

def entropy (x : ℝ) := x * Real.log x

def energy (v κ U : ℝ) (P N : Cells n) : ℝ :=
  (∑ i, (entropy (P i) + entropy (N i) + entropy (free v P N i) / v)) +
    electric κ U (P-N)

def lm (a b : ℝ) : ℝ :=
  if a = b then a else (a-b) / (Real.log a - Real.log b)

def chem (a s : ℝ) := Real.log a - Real.log s

def cost (v a s : ℝ) := 4 * (1/a + v/s)

def force (X S : Cells n) (E : Edges n) (e : Fin (n+1)) : ℝ :=
  chem (left X e) (left S e) - chem (right X e) (right S e) - E e

def resistance (v κ : ℝ) (X S : Cells n) (e : Fin (n+1)) : ℝ :=
  cost v (left X e) (left S e) + cost v (right X e) (right S e) + κ

def mobility (d : ℝ) (X : Cells n) (e : Fin (n+1)) : ℝ :=
  if e = 0 ∨ e = Fin.last n then 0 else d * lm (left X e) (right X e)

def damping (τ w R g : ℝ) := 1 + τ*w*R*(1+|g|)

def transfer (τ w R g : ℝ) := τ*w*g / damping τ w R g

def flux (τ d v κ : ℝ) (X S : Cells n) (E : Edges n) : Edges n :=
  fun e => transfer τ (mobility d X e) (resistance v κ X S e) (force X S E e)

def loss (τ d v κ : ℝ) (X S : Cells n) (E : Edges n) : ℝ :=
  ∑ e, τ * mobility d X e *
    (force X S E e / damping τ (mobility d X e) (resistance v κ X S e) (force X S E e))^2

def advance (X : Cells n) (A : Edges n) : Cells n :=
  fun i => X i + (A i.castSucc - A i.succ)

theorem main :
    ∀ (n : ℕ) (P N : Cells n) (d v κ U : ℝ), 0 < d → 0 < v → 0 < κ →
    physical v P N →
    let S := free v P N
    let E := field κ U P N
    (∑ e, E e) = ((n:ℝ)+1)*U ∧
    (∀ i : Fin n, E i.castSucc - E i.succ = κ * (P i - N i)) ∧
    (∀ (X : Cells n) (H : Edges n), (∀ i, 0 < X i) →
      ∀ e, e ≠ 0 → e ≠ Fin.last n →
        Tendsto (fun τ => flux τ d v κ X S H e / τ) (𝓝[>] 0)
          (𝓝 (d * ((left X e - right X e) + lm (left X e) (right X e) *
            (Real.log (right S e) - Real.log (left S e) - H e))))) ∧
    ∀ τ : ℝ, 0 < τ →
      let A := flux τ d v κ P S E
      let B := flux τ d v κ N S (-E)
      let P' := advance P A
      let N' := advance N B
      let D := loss τ d v κ P S E + loss τ d v κ N S (-E)
      (A 0 = 0 ∧ A (Fin.last n) = 0 ∧ B 0 = 0 ∧ B (Fin.last n) = 0) ∧
      physical v P' N' ∧
      (∑ i, P' i) = ∑ i, P i ∧
      (∑ i, N' i) = ∑ i, N i ∧
      0 ≤ D ∧ (D = 0 ↔ (A = 0 ∧ B = 0)) ∧
      energy v κ U P' N' + D ≤ energy v κ U P N := by
  sorry

end OMA.S_mo_134121
end
