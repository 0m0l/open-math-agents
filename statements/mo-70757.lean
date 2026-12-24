import Mathlib

/-!
# Reflection intensity for the Fibonacci stack

Source: https://mathoverflow.net/questions/70757
Credit: @asieke. Question by Robin Saunders. The classical Fibonacci
transfer-matrix method goes back to Kohmoto, Sutherland and Iguchi,
Localization of optics, Phys. Rev. Lett. 58 (1987), 2436–2438.

We use the probability weights of the question for each path, including
multiple reflections. They need not be Fresnel amplitude coefficients.
A layer of type 0 or 1 is encoded by false or true. Air has label none.
The suffix u denotes Λ/λ, and the angular frequency ω is 2πc/λ.
The answer works for every real phase parameter u and every ω > 0.

The defining path sum below is truncated in number of encounters, with
amplitude zero assigned to paths that have yet to emerge. Independently,
the formula uses three cached two by two matrices per Fibonacci word.
Each new word requires just three matrix multiplications. The error bound
is uniform in the phase, decays at least as fast as inverse Fibonacci
numbers, and vanishes after four words in the degenerate cases.
-/

open Filter Topology
noncomputable section
namespace OMA.S_mo_70757

structure Data where
  p : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
  t : ℝ

def Valid (A : Data) : Prop :=
  A.p ∈ Set.Icc (0:ℝ) 1 ∧ A.q ∈ Set.Icc (0:ℝ) 1 ∧ A.r ∈ Set.Icc (0:ℝ) 1 ∧
  A.s ∈ Set.Icc (0:ℝ) 1 ∧ A.t ∈ Set.Icc (0:ℝ) 1

/-- Index 0 is the first word, index 1 the second. -/
def fibWord : ℕ → List Bool
  | 0 => [false]
  | 1 => [false, true]
  | n+2 => fibWord (n+1) ++ fibWord n

def layer (j : ℕ) : Bool := (fibWord j)[j]?.getD false

def before : ℕ → Option Bool
  | 0 => none
  | j+1 => some (layer j)

/-- Ordered probabilities of reflection on downward and upward incidence.
The unused pair of two 1 layers is assigned the same law as two 0 layers. -/
def pair (A : Data) : Option Bool → Bool → ℝ × ℝ
  | none, _ => (A.p, A.t)
  | some false, true => (A.q, A.r)
  | some true, false => (A.r, A.q)
  | _, _ => (A.s, A.s)

def phase (u : ℝ) (a : Bool) : ℂ :=
  Complex.exp (((if a then u else (1 + Real.sqrt 5) / 2 * u : ℝ) : ℂ) * Complex.I)

/-- A state is described by a direction and an interface number.
The downward state (false,j) is just above layer j. The upward state
(true,j+1) must first traverse layer j to reach its upper interface.
The upward state at index 0 is the terminal return to air. -/
def next (A : Data) (u : ℝ) (v : Bool → ℕ → ℂ) : Bool → ℕ → ℂ
  | false, j =>
    let P := (pair A (before j) (layer j)).1
    (P:ℂ) * v true j + (1 - (P:ℂ)) * phase u (layer j) * v false (j+1)
  | true, 0 => 1
  | true, j+1 =>
    let Q := (pair A (before j) (layer j)).2
    phase u (layer j) * ((1 - (Q:ℂ)) * v true j +
      (Q:ℂ) * phase u (layer j) * v false (j+1))

def paths (A : Data) (u : ℝ) (N : ℕ) :=
  (next A u)^[N] (fun d j => if d = true ∧ j = 0 then 1 else 0)

def wave (z : ℂ) (ω τ : ℝ) : ℝ :=
  (z * Complex.exp (((ω * τ:ℝ) : ℂ) * Complex.I)).re

def rms (z : ℂ) (ω T : ℝ) :=
  Real.sqrt ((∫ τ in -T..T, (wave z ω τ)^2) / (2*T))

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- The transfer matrix for one layer. A perfectly reflecting reverse
interface traps any transmitted ray on its far side. -/
def transfer (A : Data) (u : ℝ) (b : Option Bool) (a : Bool) : Mat :=
  let P := ((pair A b a).1 : ℂ)
  let Q := ((pair A b a).2 : ℂ)
  let w := phase u a ^ 2
  if (pair A b a).2 = 1 then !![0, P; 0, 1]
  else !![(1-P-Q)*w, P; -Q*w, 1]

structure Packet where
  air : Mat
  zero : Mat
  one : Mat
  last : Bool

def single (A : Data) (u : ℝ) (a : Bool) : Packet :=
  ⟨transfer A u none a, transfer A u (some false) a, transfer A u (some true) a, a⟩

def concat (X Y : Packet) : Packet :=
  let R := if X.last then Y.one else Y.zero
  ⟨X.air * R, X.zero * R, X.one * R, Y.last⟩

def packets (A : Data) (u : ℝ) : ℕ → Packet × Packet
  | 0 => (single A u false, concat (single A u false) (single A u true))
  | n+1 =>
    let Z := packets A u n
    (Z.2, concat Z.2 Z.1)

def transparent (A : Data) := A.q = 0 ∧ A.r = 0 ∧ A.s = 0

def estimate (A : Data) (u : ℝ) (j : ℕ) : ℂ := by
  classical
  exact if transparent A then (A.p:ℂ) else
    let M := (packets A u (j+3)).1.air
    M 0 1 / M 1 1

def regular (A : Data) : Prop :=
  A.p < 1 ∧ A.q < 1 ∧ A.r < 1 ∧ A.s < 1 ∧ A.t < 1

def error (A : Data) (j : ℕ) : ℝ := by
  classical
  exact if regular A ∧ ¬ transparent A then
    let c := (1-A.p)/(1-A.t)
    let d := (A.q+A.r)/(1-A.q) + A.s/(1-A.s)
    c / (c + Nat.fib (j+1) * d)
  else 0

theorem main : ∀ A : Data, Valid A →
    Tendsto (error A) atTop (𝓝 0) ∧ ∀ u : ℝ, ∃ z : ℂ,
      Tendsto (fun N => paths A u N false 0) atTop (𝓝 z) ∧
      (∀ ω : ℝ, 0 < ω → Tendsto (rms z ω) atTop (𝓝 (‖z‖ / Real.sqrt 2))) ∧
      (∀ j : ℕ, (packets A u (j+3)).1.air 1 1 ≠ 0 ∧
        ‖z - estimate A u j‖ ≤ error A j ∧
        |‖z‖ / Real.sqrt 2 - ‖estimate A u j‖ / Real.sqrt 2| ≤ error A j / Real.sqrt 2) ∧
      Tendsto (fun j => ‖estimate A u j‖ / Real.sqrt 2) atTop (𝓝 (‖z‖ / Real.sqrt 2)) := by
  sorry

end OMA.S_mo_70757
end
