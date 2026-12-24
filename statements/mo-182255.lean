import Mathlib

namespace OMA.S_mo_182255

/-!
Every simple polygon can be triangulated by diagonals, paired by the
identity along the cuts. Conversely triangles are themselves polygons.
Face tags implement disjoint copies, so translations can be suppressed.
-/
namespace FlatGluing

abbrev Plane := ℝ × ℝ
abbrev Delta := {p : Plane // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
abbrev Interval := Set.Icc (0 : ℝ) 1

def rev (t : Interval) : Interval :=
  ⟨1 - t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩

def side (e : Fin 3) (t : Interval) : Delta :=
  if e = 0 then ⟨(t.val, 0), t.property.1, le_rfl, by simpa using t.property.2⟩
  else if e = 1 then
    ⟨(1 - t.val, t.val), sub_nonneg.mpr t.property.2, t.property.1, by simp⟩
  else ⟨(0, 1 - t.val), le_rfl, sub_nonneg.mpr t.property.2, by
    simpa using sub_le_self (1 : ℝ) t.property.1⟩

structure Face where
  u : Plane
  v : Plane
  oriented : 0 < u.1 * v.2 - u.2 * v.1

def Face.pos (F : Face) (p : Delta) : Plane :=
  (p.val.1 * F.u.1 + p.val.2 * F.v.1, p.val.1 * F.u.2 + p.val.2 * F.v.2)

abbrev Edge (n : ℕ) := Fin n × Fin 3

/-- Reverse boundary parameters for consistent orientation.
The two signs allow translations and translated half turns. -/
structure Pattern where
  n : ℕ
  positive : 0 < n
  face : Fin n → Face
  mate : Edge n → Edge n
  twice : Function.Involutive mate
  different : ∀ e, mate e ≠ e
  compatible : ∀ e, ∃ b : Plane, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ t : Interval, (face (mate e).1).pos (side (mate e).2 (rev t)) =
      b + s • (face e.1).pos (side e.2 t)
  connected : ∀ i j : Fin n, Relation.ReflTransGen
    (fun a b => ∃ e : Fin 3, (mate (a,e)).1 = b) i j

def seam (P : Pattern) (x y : Fin P.n × Delta) : Prop :=
  ∃ e : Edge P.n, ∃ t : Interval,
    x = (e.1, side e.2 t) ∧ y = ((P.mate e).1, side (P.mate e).2 (rev t))

/-- Quotient topology including vertices. -/
abbrev Surface (P : Pattern) := Quot (seam P)

def point (P : Pattern) (i : Fin P.n) (p : Delta) : Surface P :=
  Quot.mk (seam P) (i,p)

noncomputable def euclid (p q : Plane) : ℝ :=
  Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

/-- Broken straight paths with endpoints matched in the quotient. -/
inductive Chain (P : Pattern) : Surface P → Surface P → ℝ → Prop
  | line (i : Fin P.n) (p q : Delta) :
      Chain P (point P i p) (point P i q) (euclid ((P.face i).pos p) ((P.face i).pos q))
  | join {x y z a b} : Chain P x y a → Chain P y z b → Chain P x z (a + b)

/-- Intrinsic polyhedral distance with common length scale r. -/
noncomputable def rho (P : Pattern) (r : ℝ) (x y : Surface P) : ℝ :=
  r * sInf {a | Chain P x y a}

/-- Global isometric embedding of the open metric cylinder. Taking the
minimum over period shifts forces periodicity and injectivity modulo L. -/
def Cylinder (P : Pattern) (r w : ℝ) : Prop :=
  0 < w ∧ ∃ L : ℝ, 0 < L ∧ ∃ f : ℝ → Set.Ioo (0 : ℝ) w → Surface P,
    ∀ a b : ℝ, ∀ h k : Set.Ioo (0 : ℝ) w,
      IsLeast (Set.range fun m : ℤ => euclid (a,h.val) (b + m * L,k.val))
        (rho P r (f a h) (f b k))

end FlatGluing

open FlatGluing

/-- As posted, without area normalization. S represents the topological type. -/
theorem main : ∀ S : Pattern, ∃ K : ℝ, 0 < K ∧
    ∀ P : Pattern, Nonempty (Surface P ≃ₜ Surface S) →
    ∀ r : ℝ, 0 < r → ∃ w : ℝ, K ≤ w ∧ Cylinder P r w := by sorry

end OMA.S_mo_182255
