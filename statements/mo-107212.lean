import Mathlib

/-!
# Reconstructing a biholomorphism in several variables

Source: https://mathoverflow.net/questions/107212
Credit: @asieke. Question by Ahmed Sulejmani.

The question asks for a method given just the domains and the knowledge
of biholomorphic equivalence. Here is an infinitary procedure. It uses
finite real feasibility tests, pruning through countable ordinals and
ordinary limits. No finite time or computability assertion is intended.

Fix any dense lists of points and of finite tables of pairs of complex
first jets. These lists are independent of the domains. They can for
instance use rational real and imaginary parts. The domain data used in
a finite test are membership of sampled points and containment of closed
balls. One natural number per stage records a bound for one chart and
an index pinning down a whole finite table up to the prescribed error.
The feasibility tests quantify only over finite dimensional variables.
The pruning and choice of successors use only the Boolean test results.

Complex differentiability on the two open domains is Fréchet
differentiability. The procedure needs no boundary regularity,
boundedness, base point, or derivative of the desired map as input.
-/

open Set Metric Filter
noncomputable section

namespace OMA.S_mo_107212

abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Jet (d : ℕ) := E d × (E d →L[ℂ] E d)
abbrev Row (d : ℕ) := Jet d × Jet d

structure Grid (d : ℕ) where
  p : ℕ → E d
  book : ∀ n : ℕ, ℕ → Fin (n+1) → Row d

variable {d : ℕ}

def Full (a : Grid d) : Prop :=
  DenseRange a.p ∧ ∀ n, DenseRange (a.book n)

def rad (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

def chart (a : Grid d) (U : Set (E d)) (k : ℕ) : Set (E d) :=
  {x | x ∈ ball (a.p k.unpair.1) (rad k.unpair.2) ∧
    closedBall (a.p k.unpair.1) (3 * rad k.unpair.2) ⊆ U}

def tile (a : Grid d) (U : Set (E d)) (k : ℕ) : Set (E d) :=
  {x | x ∈ closedBall (a.p k.unpair.1) (rad k.unpair.2) ∧
    closedBall (a.p k.unpair.1) (3 * rad k.unpair.2) ⊆ U}

def safe (a : Grid d) (U : Set (E d)) (b : ℕ) : Set (E d) :=
  ⋃ k ≤ b, tile a U k

/-- Local Taylor and inverse tests using two entries from one table
and one entry from the reciprocal table. -/
def test (a : Grid d) (U V : Set (E d)) (k i j b : ℕ) (s t u : Jet d) : Prop :=
  a.p i ∈ chart a U k →
    s.1 ∈ safe a V b ∧
    (a.p j ∈ chart a U k →
      dist s t ≤ b * dist (a.p i) (a.p j) ∧
      ‖t.1 - s.1 - s.2 (a.p j - a.p i)‖ ≤ b * dist (a.p j) (a.p i)^2) ∧
    (a.p j ∈ V → u.1 ∈ chart a U k →
      dist s.1 (a.p j) ≤ b * dist (a.p i) u.1)

def atRow {n : ℕ} (T : Fin n → Row d) (i : ℕ) : Row d :=
  if h : i < n then T ⟨i,h⟩ else 0

def pin (a : Grid d) (k c i : ℕ) : Row d :=
  atRow (a.book k c.unpair.2) i

def valid (a : Grid d) (U V : Set (E d)) (s : List ℕ) : Prop :=
  ∃ T : Fin s.length → Row d,
    (∀ k, ∀ hk : k < s.length, ∀ i ≤ k,
      dist (atRow T i) (pin a k s[k] i) ≤ rad k) ∧
    ∀ k, ∀ hk : k < s.length, ∀ i < s.length, ∀ j < s.length,
      test a U V k i j s[k].unpair.1 (atRow T i).1 (atRow T j).1 (atRow T j).2 ∧
      test a V U k i j s[k].unpair.1 (atRow T i).2 (atRow T j).2 (atRow T j).1

/-- Delete failed nodes and nodes whose children have all been deleted. -/
def prune (P : List ℕ → Prop) (D : Set (List ℕ)) :=
  D ∪ {s | ¬ P s ∨ ∀ n, s ++ [n] ∈ D}

def survives (P : List ℕ → Prop) (s : List ℕ) : Prop :=
  ∀ o : Ordinal.{0}, s ∉ transfiniteIterate (prune P) o ∅

def digit (P : List ℕ → Prop) (s : List ℕ) :=
  sInf {n : ℕ | survives P (s ++ [n])}

def walk (P : List ℕ → Prop) (k : ℕ) : List ℕ :=
  (fun s => s ++ [digit P s])^[k] []

def code (P : List ℕ → Prop) (k : ℕ) := digit P (walk P k)

def row (a : Grid d) (P : List ℕ → Prop) (i : ℕ) : Row d :=
  limUnder atTop (fun k => pin a k (code P k) i)

def near (a : Grid d) (x : E d) (n : ℕ) :=
  sInf {i : ℕ | dist x (a.p i) < rad n}

def extend (a : Grid d) (F : ℕ → Jet d) (x : E d) : Jet d :=
  limUnder atTop (fun n => F (near a x n))

def forward (a : Grid d) (U V : Set (E d)) (x : E d) : E d :=
  (extend a (fun i => (row a (valid a U V) i).1) x).1

def backward (a : Grid d) (U V : Set (E d)) (y : E d) : E d :=
  (extend a (fun i => (row a (valid a U V) i).2) y).1

def Biholo (U V : Set (E d)) (f g : E d → E d) : Prop :=
  DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g V ∧ MapsTo f U V ∧ MapsTo g V U ∧
  LeftInvOn g f U ∧ LeftInvOn f g V

theorem main : ∀ d : ℕ, 1 < d → (∃ a : Grid d, Full a) ∧
    ∀ a : Grid d, Full a → ∀ U V : Set (E d), IsOpen U → IsOpen V →
    IsConnected U → IsConnected V → (∃ f g, Biholo U V f g) →
    Biholo U V (forward a U V) (backward a U V) := by
  sorry

end OMA.S_mo_107212
end
