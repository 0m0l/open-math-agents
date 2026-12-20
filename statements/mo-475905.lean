import Mathlib.Init

namespace OMA.S_mo_475905

/-!
MO 475905. Length in the ambient category of sheaves of left D-modules.

On a complex disc take M = O, the basic holonomic D-module. For distinct
points x₀,x₁,..., let Mₙ consist of sections vanishing in a neighborhood
of each xᵢ, i < n. One must check this defines a subsheaf stable under
local differential operators, not merely a family of subgroups of stalks.

We prove the stronger assertion for arbitrary sheaves with nonzero germs
along such a sequence on a T₁ space. Only the operations and restriction
laws used by the proof are recorded. U ranges over *open* subsets.
For O one can take the section 1 near every point. No assumption about
coherence of the subobjects is made or needed. This does not address
length within the smaller category of coherent subobjects.
-/

/-- Open subsets, with finite intersections and complements of points. -/
structure Opens where
  X : Type
  U : Type
  mem : U → X → Prop
  whole : U
  all_mem : ∀ x, mem whole x
  meet : U → U → U
  mem_meet : ∀ u v x, mem (meet u v) x ↔ mem u x ∧ mem v x
  withoutPoint : X → U
  mem_withoutPoint : ∀ x y, mem (withoutPoint x) y ↔ y ≠ x

def Sub (T : Opens) (v u : T.U) : Prop := ∀ x, T.mem v x → T.mem u x

/-- Restriction data used from a sheaf of modules over a sheaf of rings.
In the application D u consists of differential operators on u. -/
structure Sections (T : Opens) where
  M : T.U → Type
  D : T.U → Type
  zero : ∀ u, M u
  sub : ∀ u, M u → M u → M u
  act : ∀ u, D u → M u → M u
  sub_zero : ∀ u, sub u (zero u) (zero u) = zero u
  act_zero : ∀ u d, act u d (zero u) = zero u
  res : ∀ {u v}, Sub T v u → M u → M v
  resD : ∀ {u v}, Sub T v u → D u → D v
  res_zero : ∀ {u v} (h : Sub T v u), res h (zero u) = zero v
  res_sub : ∀ {u v} (h : Sub T v u) s t, res h (sub u s t) = sub v (res h s) (res h t)
  res_act : ∀ {u v} (h : Sub T v u) d s, res h (act u d s) = act v (resD h d) (res h s)
  trans : ∀ {u v w} (h : Sub T v u) (k : Sub T w v) (l : Sub T w u) s,
    res k (res h s) = res l s

/-- Local membership ensures that gluing sections in the ambient sheaf
gives a section of the subobject. Closure under subtraction and local
operators gives a left D-submodule on every open. -/
structure Subsheaf {T : Opens} (A : Sections T) where
  has : ∀ u, A.M u → Prop
  zero : ∀ u, has u (A.zero u)
  sub : ∀ u s t, has u s → has u t → has u (A.sub u s t)
  act : ∀ u d s, has u s → has u (A.act u d s)
  restrict : ∀ u v (h : Sub T v u) s, has u s → has v (A.res h s)
  glue : ∀ u s, (∀ x, T.mem u x → ∃ v, ∃ h : Sub T v u,
    T.mem v x ∧ has v (A.res h s)) → has u s

def ZeroGerm {T : Opens} (A : Sections T) (u : T.U) (s : A.M u) (x : T.X) : Prop :=
  ∃ v, ∃ h : Sub T v u, T.mem v x ∧ A.res h s = A.zero v

def StrictlySmaller {T : Opens} {A : Sections T} (B C : Subsheaf A) : Prop :=
  (∀ u s, B.has u s → C.has u s) ∧ (∃ u s, C.has u s ∧ ¬ B.has u s)

/-- Infinite strict descent in the full sheaf category. -/
theorem main :
    ∀ (T : Opens) (A : Sections T) (x : Nat → T.X),
      (∀ i j, x i = x j → i = j) →
      (∀ n, ∃ u, T.mem u (x n) ∧ ∃ s : A.M u, ¬ ZeroGerm A u s (x n)) →
      ∃ F : Nat → Subsheaf A,
        (∀ n u s, (F n).has u s ↔ ∀ i, i < n → T.mem u (x i) → ZeroGerm A u s (x i)) ∧
        (∀ n, StrictlySmaller (F (n + 1)) (F n)) := by
  sorry

end OMA.S_mo_475905
