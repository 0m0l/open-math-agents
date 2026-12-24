import Mathlib

namespace OMA.S_mo_244475
noncomputable section
namespace Apollonius

structure Disc where
  x : ℝ
  y : ℝ
  r : ℝ

/-- Euclidean contact, excluding coincident circles. -/
def touches (p a : Disc) : Prop :=
  let d := Real.sqrt ((p.x - a.x)^2 + (p.y - a.y)^2)
  0 < d ∧ (d = p.r + a.r ∨ d = |p.r - a.r|)

def orient (a : Disc) (s : Bool) : Disc :=
  { a with r := if s then a.r else -a.r }

structure Cut where
  x : ℝ
  y : ℝ
  z : ℝ

def valueAt (l : Cut) (u v : ℝ) := l.x*u + l.y*v + l.z

/-- Explicit real intersection of an affine line with the unit conic. -/
def sectionAt (l : Cut) (u v : ℝ) : Prop :=
  let n := l.x^2 + l.y^2
  if n = 0 then l.z = 0 ∧ u^2 + v^2 = 1
  else
    0 ≤ n - l.z^2 ∧ ∃ w : ℝ,
      (w = √(n - l.z^2) ∨ w = -√(n - l.z^2)) ∧
      u = (-l.x*l.z - l.y*w)/n ∧ v = (-l.y*l.z + l.x*w)/n

def powerDiff (a b : Disc) :=
  (b.x-a.x)^2 + (b.y-a.y)^2 - (b.r-a.r)^2

def polar (a b : Disc) : Cut :=
  ⟨2*(b.x-a.x), 2*(b.y-a.y), -2*(b.r-a.r)⟩

def through (a : Disc) (u v t : ℝ) : Disc :=
  ⟨a.x+t*u, a.y+t*v, a.r+t⟩

def eliminate (l m : Cut) (k h : ℝ) : Cut :=
  ⟨h*l.x-k*m.x, h*l.y-k*m.y, h*l.z-k*m.z⟩

def directions (l m : Cut) (k h u v : ℝ) : Prop :=
  if k = 0 ∧ h = 0 then sectionAt l u v ∧ sectionAt m u v
  else sectionAt (eliminate l m k h) u v

def scales (d k t : ℝ) : Prop :=
  if d = 0 then k = 0 else t = k/d

/-- Intersect the first contact cone with the two difference planes. -/
def construct (a b c p : Disc) : Prop :=
  let l := polar a b
  let m := polar a c
  let k := powerDiff a b
  let h := powerDiff a c
  ∃ u v t : ℝ, directions l m k h u v ∧
    scales (valueAt l u v) k t ∧ scales (valueAt m u v) h t ∧
    t ≠ 0 ∧ a.r+t ≠ b.r ∧ a.r+t ≠ c.r ∧ p = through a u v t

def answers (a b c : Disc) : Set Disc :=
  {p | 0 < p.r ∧ ∃ i j k : Bool, construct (orient a i) (orient b j) (orient c k) p}

end Apollonius
end
open Apollonius

theorem main :
    (∀ a b : Disc, 0 < a.r → 0 < b.r →
      {p : Disc | 0 < p.r ∧ touches p a ∧ touches p b} = answers a b b) ∧
    (∀ a b c : Disc, 0 < a.r → 0 < b.r → 0 < c.r →
      {p : Disc | 0 < p.r ∧ touches p a ∧ touches p b ∧ touches p c} = answers a b c) := by sorry
end OMA.S_mo_244475
