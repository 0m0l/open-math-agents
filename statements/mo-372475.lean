import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tropical automorphisms need not embed even as an abstract group
Catherine Ray, https://mathoverflow.net/questions/372475
Credit: @PianothShaveck
Acknowledgement: amp2600's PLAN 1343895 suggested four punctures,
Hahn series and a particular nonlifting swap. We allow all configurations
of at least five punctures and rule out every injection, regardless of
which automorphism is supposed to lift which.

Work over trivially valued ℂ. Embed the projective line minus infinity
and n distinct finite points aᵢ in the torus by t ↦ (t−aᵢ)ᵢ.
We use its standard algebraic automorphism group, the stabilizer of the
punctures in PGL₂(ℂ) acting on the projective line. This description uses
the classical extension of isomorphisms to smooth projective completions
and Aut(P¹) = PGL₂. Homogeneous coordinates avoid any convention at poles.

We compute the entire valuation image over real-exponent Hahn series.
The parametrization below uses primitive lattice directions eᵢ and
(−1,…,−1). All weights are one since every puncture has a simple zero
in one coordinate or simultaneous simple poles at infinity. Thus the
intrinsic tropical metric is the star path metric, not ambient Euclidean
distance. Its isometries preserve multiplicities and are homeomorphisms.
This addresses the containment question, not the Jacobian question.
-/
namespace OMA.S_mo_372475
noncomputable section
open scoped Classical
variable {n : ℕ}

abbrev Point := Option ℂ
abbrev End (n : ℕ) := Option (Fin n)
def marked (a : Fin n → ℂ) : End n → Point := Option.map a

def coord (p : Point) : ℂ × ℂ :=
  match p with
  | none => (1,0)
  | some z => (z,1)

def Mobius (f : Equiv.Perm Point) : Prop :=
  ∃ A B C D : ℂ, A*D ≠ B*C ∧ ∀ p : Point, ∃ l : ℂ, l ≠ 0 ∧
    A*(coord p).1 + B*(coord p).2 = l*(coord (f p)).1 ∧
    C*(coord p).1 + D*(coord p).2 = l*(coord (f p)).2

def AutX (a : Fin n → ℂ) := {f : Equiv.Perm Point // Mobius f ∧
  ∃ σ : Equiv.Perm (End n), ∀ i, f (marked a i) = marked a (σ i)}

abbrev Arm := {r : ℝ // 0 < r}
abbrev Star (n : ℕ) := Option (End n × Arm)

def draw : Star n → Fin n → ℝ
  | none => fun _ => 0
  | some (none,r) => fun _ => -r.val
  | some (some i,r) => fun j => if j = i then r.val else 0

def length : Star n → Star n → ℝ
  | none, none => 0
  | none, some (_,r) | some (_,r), none => r.val
  | some (i,r), some (j,s) => if i = j then |r.val-s.val| else r.val+s.val

def AutY (n : ℕ) := {f : Equiv.Perm (Star n) // ∀ u v, length (f u) (f v) = length u v}

def tropical (a : Fin n → ℂ) : Set (Fin n → ℝ) :=
  {w | ∃ t : HahnSeries ℝ ℂ, ∀ i,
    t - HahnSeries.single 0 (a i) ≠ 0 ∧ (t - HahnSeries.single 0 (a i)).order = w i}

theorem main : ∀ (n : ℕ), 4 ≤ n → ∀ (a : Fin n → ℂ), Function.Injective a →
    tropical a = Set.range (draw (n := n)) ∧ Function.Injective (draw (n := n)) ∧
      ¬ Nonempty (AutY n ↪ AutX a) := by
  sorry
end
end OMA.S_mo_372475
