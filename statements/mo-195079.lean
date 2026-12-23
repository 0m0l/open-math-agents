import Mathlib

/-!
Source: https://mathoverflow.net/questions/195079

If an outer automorphism of a finite-rank free group is induced by a self-homeomorphism
of a compact connected nonorientable surface with nonempty boundary, is it also
induced by a self-homeomorphism of a compact connected orientable surface with nonempty
boundary, using a possibly different marking of the same free group?

We use the algebraic form of geometricity given by surface classification and the
Dehn–Nielsen–Baer theorem for surfaces with boundary. A marking identifies the free
group on the standard surface generators with the given free group. A homeomorphism
permutes the boundary components and preserves their conjugacy classes up to inversion.
Conversely, an automorphism with this property is induced up to inner automorphism by
a homeomorphism of the marked surface. Rank zero and one have the usual elementary
disk, annulus, and Möbius strip interpretations.
-/

namespace OMA.S_mo_195079

def handleCount (orientable : Bool) (g : ℕ) : ℕ :=
  if orientable then 2 * g else g + 1

def commWord {G : Type*} [Group G] (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

def handleWord {G : Type*} [Group G] (o : Bool) (g k : ℕ) :
    (Fin (handleCount o g + k) → G) → G :=
  match o with
  | true => fun x =>
      (List.ofFn fun i : Fin g =>
        commWord (x ⟨2 * i.val, by simp [handleCount]; omega⟩)
          (x ⟨2 * i.val + 1, by simp [handleCount]; omega⟩)).prod
  | false => fun x =>
      (List.ofFn fun i : Fin (g + 1) =>
        x (Fin.castLE (Nat.le_add_right _ _) i) ^ 2).prod

def boundary {G : Type*} [Group G] (o : Bool) (g k : ℕ)
    (x : Fin (handleCount o g + k) → G) (j : Fin (k + 1)) : G :=
  Fin.lastCases
    ((handleWord o g k x *
      (List.ofFn fun i : Fin k => x (Fin.natAdd (handleCount o g) i)).prod)⁻¹)
    (fun i => x (Fin.natAdd (handleCount o g) i)) j

def BoundaryConj {G : Type*} [Group G] (x y : G) : Prop :=
  IsConj x y ∨ IsConj x y⁻¹

def Geometric {n : ℕ} (o : Bool) (φ : MulAut (FreeGroup (Fin n))) : Prop :=
  ∃ g k : ℕ, n = handleCount o g + k ∧
    ∃ mark : FreeGroup (Fin (handleCount o g + k)) ≃* FreeGroup (Fin n),
    ∃ σ : Equiv.Perm (Fin (k + 1)),
      ∀ j, BoundaryConj (φ (boundary o g k (mark ∘ FreeGroup.of) j))
        (boundary o g k (mark ∘ FreeGroup.of) (σ j))

theorem main : ∀ (n : ℕ) (φ : MulAut (FreeGroup (Fin n))),
    Geometric false φ → Geometric true φ := by
  sorry

end OMA.S_mo_195079
