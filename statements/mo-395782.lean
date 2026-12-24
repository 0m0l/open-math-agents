import Mathlib

/-!
Sample immediately before each kick, rescale velocity by b, and put
k = b times sigma. The angular coordinate is measured in turns.
The compact attracting set at that phase is the intersection of the
forward images of an absorbing cylinder. We certify chaos in the
topological sense by realizing every doubly infinite binary itinerary
and exponentially many uniformly distinguishable periodic trajectories.
The lower bound for topological entropy is the natural logarithm of two.
At arbitrarily large parameter values a repelling fixed point forces
the attracting set to contain a two-dimensional open neighborhood.

Source: https://mathoverflow.net/questions/395782
Credit: @dzako.
-/

namespace OMA.S_mo_395782

noncomputable section

abbrev Cyl := AddCircle (1:ℝ) × ℝ

def sine (t : AddCircle (1:ℝ)) : ℝ :=
  (show Function.Periodic (fun x : ℝ ↦ Real.sin (2*Real.pi*x)) 1 from
    fun x ↦ by simp [mul_add,Real.sin_add_two_pi]).lift t

def step (b σ : ℝ) (kick : Bool) (z : Cyl) : Cyl :=
  (z.1+((b*z.2 : ℝ) : AddCircle (1:ℝ)), z.2/2 + if kick then σ*sine z.1 else 0)

def scale (b : ℝ) (z : Cyl) : Cyl := (z.1,b*z.2)

def F (k : ℝ) (z : Cyl) : Cyl :=
  (z.1+((3*z.2/2+k*sine z.1 : ℝ) : AddCircle (1:ℝ)),z.2/4+k*sine z.1/2)

def strip (k : ℝ) : Set Cyl := {z | |z.2| ≤ 1+|k|}
def attractor (k : ℝ) : Set Cyl := ⋂ n : ℕ, (F k)^[n] '' strip k

def digit (d : Bool) : ℝ := if d then 1 else 0

def Codes (k : ℝ) (d : ℤ → Bool) (x u : ℤ → ℝ) : Prop :=
  ∀ n, |x n| ≤ 1/4 ∧ |u n| ≤ 2 ∧
    x n + 3*u n/2 + k*Real.sin (2*Real.pi*x n) = digit (d n) + x (n+1) ∧
    u (n+1) = u n/4 + k*Real.sin (2*Real.pi*x n)/2

theorem main :
    (∀ b σ : ℝ, ∀ z, scale b (step b σ false (step b σ true z)) = F (b*σ) (scale b z)) ∧
    (∀ k : ℝ, IsCompact (attractor k) ∧ (F k '' attractor k = attractor k) ∧
      ∀ B : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Cyl, |z.2| ≤ B → (F k)^[n] z ∈ strip k) ∧
    (∀ k : ℝ, ∀ U : Set Cyl, IsOpen U → attractor k ⊆ U → ∀ B : ℝ,
      ∃ N : ℕ, ∀ n ≥ N, ∀ z : Cyl, |z.2| ≤ B → (F k)^[n] z ∈ U) ∧
    (∀ k : ℝ, 100 ≤ k → (∀ d : ℤ → Bool, ∃ x u : ℤ → ℝ, Codes k d x u ∧
      ∀ n, (((x n : ℝ) : AddCircle (1:ℝ)),u n) ∈ attractor k) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∃ P : (Fin n → Bool) → Cyl,
        (∀ w, P w ∈ attractor k ∧ (F k)^[n] (P w) = P w) ∧
        ∀ v w, v ≠ w → ∃ j < n, δ ≤ dist ((F k)^[j] (P v)) ((F k)^[j] (P w))) ∧
      ENNReal.log 2 ≤ Dynamics.coverEntropy (F k) (attractor k)) ∧
    (∀ A : ℝ, ∃ k : ℝ, A ≤ k ∧ 100 ≤ k ∧
      (interior (attractor k)).Nonempty ∧
      ∃ t u r : ℝ, 0 < r ∧ ∀ x v : ℝ, |x| ≤ r → |v| ≤ r →
        (((t+x : ℝ) : AddCircle (1:ℝ)),u+v) ∈ attractor k) := by
  sorry

end

end OMA.S_mo_395782
