import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
A positive detection result in every dimension. Use the two-colour
topological field theory. On a compact boundary take the free complex
vector space on the finite set of continuous colourings. On a bordism
use the matrix whose entries count extensions. We verify the axioms
at the level of these nonnegative integral matrix entries, before
extending scalars. The disjoint-union identification of bases is
restriction to the two summands. The gluing law uses the actual quotient
identifying outgoing and incoming copies of a boundary. Its proof does
not require collars. Homeomorphism invariance includes diffeomorphisms.
The cylinder result applies in particular to the unit interval.

Compact locally connected spaces include all compact smooth manifolds
with or without boundary. This TQFT detects exactly the number of
connected components on closed manifolds. This answers the topological
part, and does not distinguish exotic smoothings.
-/

namespace OMA.S_mo_425073

abbrev FieldOn (M : Type) [TopologicalSpace M] := C(M, Bool)

variable {A B D M N : Type} [TopologicalSpace M] [TopologicalSpace N]

def Extends (i : A → M) (j : B → M) (a : A → Bool) (b : B → Bool) :=
  {f : FieldOn M // (∀ x, f (i x) = a x) ∧ (∀ y, f (j y) = b y)}

noncomputable def entry (i : A → M) (j : B → M) (a : A → Bool) (b : B → Bool) :=
  Nat.card (Extends i j a b)

def seam (j : B → M) (k : B → N) (u v : M ⊕ N) : Prop :=
  ∃ y, u = .inl (j y) ∧ v = .inr (k y)

def left (j : B → M) (k : B → N) (m : M) := Quot.mk (seam j k) (.inl m)
def right (j : B → M) (k : B → N) (n : N) := Quot.mk (seam j k) (.inr n)

theorem main :
    (∀ (M : Type) [TopologicalSpace M] [CompactSpace M] [LocallyConnectedSpace M],
      Finite (FieldOn M) ∧ Nat.card (FieldOn M) = 2 ^ Nat.card (ConnectedComponents M)) ∧
    (∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
      [CompactSpace M] [LocallyConnectedSpace M] [CompactSpace N] [LocallyConnectedSpace N],
      Nat.card (FieldOn M) = Nat.card (FieldOn N) ↔
        Nat.card (ConnectedComponents M) = Nat.card (ConnectedComponents N)) ∧
    (∀ (M N A B : Type) [TopologicalSpace M] [TopologicalSpace N]
      (e : M ≃ₜ N) (i : A → M) (j : B → M) a b,
      entry (e ∘ i) (e ∘ j) a b = entry i j a b) ∧
    (∀ (A T : Type) [TopologicalSpace A] [TopologicalSpace T] [PreconnectedSpace T]
      (s t : T) (a b : FieldOn A),
      (a = b → entry (fun x => (x,s)) (fun x => (x,t)) a b = 1) ∧
      (a ≠ b → entry (fun x => (x,s)) (fun x => (x,t)) a b = 0)) ∧
    (∀ (M N : Type) [TopologicalSpace M] [TopologicalSpace N],
      Function.Bijective (fun f : FieldOn (M ⊕ N) =>
        ((⟨fun x => f (.inl x), f.continuous.comp continuous_inl⟩ : FieldOn M),
         (⟨fun y => f (.inr y), f.continuous.comp continuous_inr⟩ : FieldOn N)))) ∧
    (∀ (M N A B D E : Type) [TopologicalSpace M] [TopologicalSpace N]
      (i : A → M) (j : B → M) (k : D → N) (l : E → N)
      (a : A → Bool) (b : B → Bool) (d : D → Bool) (e : E → Bool),
      entry (Sum.map i k) (Sum.map j l) (Sum.elim a d) (Sum.elim b e) =
        entry i j a b * entry k l d e) ∧
    (∀ (M N A B D : Type) [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
      [CompactSpace M] [LocallyConnectedSpace M] [CompactSpace N] [LocallyConnectedSpace N]
      [Fintype (FieldOn B)] (i : A → M) (j : C(B,M)) (k : C(B,N)) (l : D → N)
      (a : A → Bool) (d : D → Bool),
      entry (left j k ∘ i) (right j k ∘ l) a d =
        ∑ b : FieldOn B, entry i j a b * entry k l b d) := by
  sorry
end OMA.S_mo_425073
