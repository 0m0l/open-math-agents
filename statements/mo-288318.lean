import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Constructions

/-!
# The orbit-closure criterion for GIT semistability can fail

Source: https://mathoverflow.net/questions/288318
Credit: @kent234535

Take the action of the complex torus on the projective line given by
`t · [a:b] = [a:tb]` and the induced linearization of `O(1)`, the dual
of the tautological bundle. A representative `(a,b,c)` describes a
functional on the line spanned by `(a,b)` with value `c` on that vector.
Thus changing the spanning vector multiplies all three coordinates by
the same scalar. The quotient carries the analytic topology, so membership
in the analytic closure also implies membership in the Zariski closure.
The section represented by the linear polynomial `a` is invariant and
nonvanishing at `[1:1]`. It already witnesses semistability in degree one.
-/

namespace OMA.S_mo_288318

abbrev Frame := { v : ℂ × ℂ // v ≠ (0, 0) }

def ChangeFrame (p q : Frame × ℂ) : Prop :=
  ∃ k : ℂ, k ≠ 0 ∧ q.1.val.1 = k * p.1.val.1 ∧
    q.1.val.2 = k * p.1.val.2 ∧ q.2 = k * p.2

abbrev Total := Quot ChangeFrame

def point (a b c : ℂ) (h : (a, b) ≠ (0, 0)) : Total :=
  Quot.mk ChangeFrame (⟨(a, b), h⟩, c)

def zeroSection : Set Total :=
  Set.range fun v : Frame => Quot.mk ChangeFrame (v, 0)

/-- The fiber value of the coordinate section on the spanning vector. -/
def coordinate (v : Frame) : ℂ := v.val.1

def torusFrame (t : ℂˣ) (v : Frame) : Frame :=
  ⟨(v.val.1, (t : ℂ) * v.val.2), by
    intro h
    apply v.property
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    exact Prod.ext ha ((mul_eq_zero.mp hb).resolve_left (Units.ne_zero t))⟩

def testFrame : Frame := ⟨(1, 1), by simp⟩

/-- Torus action on a dual fiber preserves evaluation on the transported frame. -/
def liftOrbit : Set Total :=
  Set.range fun t : ℂˣ => Quot.mk ChangeFrame (torusFrame t testFrame, 1)

theorem main :
    (∀ p q : Frame × ℂ, ChangeFrame p q →
      (q.2 = coordinate q.1 ↔ p.2 = coordinate p.1)) ∧
    (∀ (t : ℂˣ) (v : Frame), coordinate (torusFrame t v) = coordinate v) ∧
    coordinate testFrame ≠ 0 ∧
    (zeroSection ∩ closure liftOrbit).Nonempty := by
  sorry

end OMA.S_mo_288318
