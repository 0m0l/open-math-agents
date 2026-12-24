import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- From B0.lean. -/
namespace BK

open Finset

section defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `v` inside `S`. -/
private def nb (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

/-- `S` is a clique. -/
private def Clq (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b

/-- `c` is a proper colouring on `S`. -/
private def PC {k : ℕ} (S : Finset V) (c : V → Fin k) : Prop := ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- A minimum counterexample. -/
private structure Host : Prop where
  stored_deg : ∀ v, (nb G univ v).card ≤ 9
  stored_clq : ∀ S, Clq G S → S.card ≤ 8
  stored_nc : ∀ c : V → Fin 8, ¬ PC G univ c
  stored_min : ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W) [DecidableRel K.Adj],
    Fintype.card W < Fintype.card V → (∀ v, (nb K univ v).card ≤ 9) →
    (∀ S, Clq K S → S.card ≤ 8) → ∃ c : W → Fin 8, PC K univ c

private abbrev Host.deg := @Host.stored_deg
private abbrev Host.clq := @Host.stored_clq
private abbrev Host.nc := @Host.stored_nc
private abbrev Host.min := @Host.stored_min

end defs

section basic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end basic

end BK

/- From B7.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A clique `C` joined to a set `T` of independent tips. -/
private structure Core (G : SimpleGraph V) (C T : Finset V) : Prop where
  stored_hC : Clq G C
  stored_c4 : 4 ≤ C.card
  stored_hT : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b
  stored_t2 : 2 ≤ T.card
  stored_hCT : ∀ u ∈ C, ∀ t ∈ T, G.Adj u t
  stored_s8 : C.card + T.card ≤ 8

private abbrev Core.hC := @Core.stored_hC
private abbrev Core.c4 := @Core.stored_c4
private abbrev Core.hT := @Core.stored_hT
private abbrev Core.t2 := @Core.stored_t2
private abbrev Core.hCT := @Core.stored_hCT
private abbrev Core.s8 := @Core.stored_s8

namespace Core
variable {C T : Finset V}

end Core

end BK

/- From B8.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex set that induces a five-clique. -/
private def Five (G : SimpleGraph V) (K : Finset V) : Prop := Clq G K ∧ K.card = 5

private def FiveStep (G : SimpleGraph V) (K F : Finset V) : Prop :=
  Five G K ∧ Five G F ∧ 4 ≤ (K ∩ F).card

private abbrev FiveReach (G : SimpleGraph V) := Relation.ReflTransGen (FiveStep G)

/-- The union of the five-cliques reachable from the seed by four-vertex overlaps. -/
private noncomputable def fiveClass (G : SimpleGraph V) (K : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ F, FiveReach G K F ∧ Five G F ∧ v ∈ F

namespace FiveReach

end FiveReach

namespace Core

end Core

/-- A six-clique and a five-clique in distinct classes sharing a triple. -/
private structure SpecialPair (G : SimpleGraph V) (D F : Finset V) : Prop where
  stored_sixClique : Clq G D
  stored_sixCard : D.card = 6
  stored_fiveClique : Five G F
  stored_commonCard : (D ∩ F).card = 3
  stored_distinctClasses : ∃ K, Five G K ∧ K ⊆ D ∧ fiveClass G K ≠ fiveClass G F

private abbrev SpecialPair.sixClique := @SpecialPair.stored_sixClique
private abbrev SpecialPair.sixCard := @SpecialPair.stored_sixCard
private abbrev SpecialPair.fiveClique := @SpecialPair.stored_fiveClique
private abbrev SpecialPair.commonCard := @SpecialPair.stored_commonCard
private abbrev SpecialPair.distinctClasses := @SpecialPair.stored_distinctClasses

namespace SpecialPair

end SpecialPair

end BK

/- From B9.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges of the induced graph on (Y), as unordered pairs of vertices. -/
private def inducedEdges (Y : Finset V) : Finset (Sym2 V) := G.edgeFinset ∩ Y.sym2

private def edgeCount (Y : Finset V) : ℕ := (inducedEdges G Y).card

private def Pack (Q : Finset V) : Prop := Clq G Q ∧ Q.card = 4

private def covered (P : Finset (Finset V)) : Finset V := P.biUnion id

private def unpacked (Y : Finset V) (P : Finset (Finset V)) : Finset V := Y \ covered P

private structure Packing (Y : Finset V) (P : Finset (Finset V)) : Prop where
  stored_blocks : ∀ Q ∈ P, Pack G Q
  stored_inside : ∀ Q ∈ P, Q ⊆ Y
  stored_disjoint : ∀ Q ∈ P, ∀ R ∈ P, Q ≠ R → Disjoint Q R

private abbrev Packing.blocks := @Packing.stored_blocks
private abbrev Packing.inside := @Packing.stored_inside
private abbrev Packing.disjoint := @Packing.stored_disjoint

private def packValue (Y : Finset V) (P : Finset (Finset V)) : ℕ :=
  edgeCount G (unpacked Y P) + 7 * P.card

private def packings (Y : Finset V) : Finset (Finset (Finset V)) :=
  univ.filter (Packing G Y)

private def alpha (Y : Finset V) : ℕ :=
  (packings G Y).sup (packValue G Y)

private def marginal (Y : Finset V) (x : V) : ℤ :=
  (alpha G Y : ℤ) - alpha G (Y.erase x)

variable {G}

private def FiveFree (G : SimpleGraph V) (Y : Finset V) : Prop :=
  ∀ K ⊆ Y, ¬ Five G K

private structure State (G : SimpleGraph V) where
  stored_left : Finset V
  stored_right : Finset V
  stored_vacancies : Finset V
  stored_sepSides : Disjoint stored_left stored_right
  stored_sepLeft : Disjoint stored_left stored_vacancies
  stored_sepRight : Disjoint stored_right stored_vacancies
  stored_cover : stored_left ∪ stored_right ∪ stored_vacancies = univ
  stored_freeLeft : FiveFree G stored_left
  stored_freeRight : FiveFree G stored_right

private abbrev State.left := @State.stored_left
private abbrev State.right := @State.stored_right
private abbrev State.vacancies := @State.stored_vacancies
private abbrev State.sepSides := @State.stored_sepSides
private abbrev State.sepLeft := @State.stored_sepLeft
private abbrev State.sepRight := @State.stored_sepRight
private abbrev State.cover := @State.stored_cover
private abbrev State.freeLeft := @State.stored_freeLeft
private abbrev State.freeRight := @State.stored_freeRight

namespace State

private def value (s : State G) : ℕ := alpha G s.left + alpha G s.right + 5 * s.vacancies.card

private def Primary (s : State G) : Prop := ∀ t : State G, s.value ≤ t.value

private def swap (s : State G) : State G :=
  ⟨s.right, s.left, s.vacancies, s.sepSides.symm, s.sepRight, s.sepLeft,
    by rw [union_comm s.right, s.cover], s.freeRight, s.freeLeft⟩

private lemma primary_swap {s : State G} (h : s.Primary) : s.swap.Primary := by
  intro t
  simpa only [value, swap, add_comm (alpha G s.right) (alpha G s.left)] using h t

private def OpenLeft (s : State G) (v : V) := FiveFree G (insert v s.left)

private def ReleasableLeft (s : State G) (x : V) := marginal G s.left x = 5

private def fillLeft (s : State G) {v : V} (hv : v ∈ s.vacancies) (ho : s.OpenLeft v) : State G where
  stored_left := insert v s.left
  stored_right := s.right
  stored_vacancies := s.vacancies.erase v
  stored_sepSides := Finset.disjoint_left.mpr (by
    intro x hx hy
    rcases mem_insert.mp hx with rfl | hx
    · exact Finset.disjoint_left.mp s.sepRight hy hv
    · exact Finset.disjoint_left.mp s.sepSides hx hy)
  stored_sepLeft := Finset.disjoint_left.mpr (by
    intro x hx hy
    rcases mem_insert.mp hx with rfl | hx
    · exact (mem_erase.mp hy).1 rfl
    · exact Finset.disjoint_left.mp s.sepLeft hx (mem_of_mem_erase hy))
  stored_sepRight := s.sepRight.mono_right (erase_subset _ _)
  stored_cover := by
    ext x
    have hh : x ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ _
    rw [mem_union, mem_union] at hh
    simp only [mem_union, mem_insert, mem_erase, mem_univ, iff_true]
    by_cases hx : x = v <;> tauto
  stored_freeLeft := ho
  stored_freeRight := s.freeRight

private def vacateLeft (s : State G) {x : V} (hx : x ∈ s.left) : State G where
  stored_left := s.left.erase x
  stored_right := s.right
  stored_vacancies := insert x s.vacancies
  stored_sepSides := s.sepSides.mono_left (erase_subset _ _)
  stored_sepLeft := Finset.disjoint_left.mpr (by
    intro v hv hv'
    rcases mem_insert.mp hv' with rfl | hv'
    · exact (mem_erase.mp hv).1 rfl
    · exact Finset.disjoint_left.mp s.sepLeft (mem_of_mem_erase hv) hv')
  stored_sepRight := Finset.disjoint_left.mpr (by
    intro v hv hv'
    rcases mem_insert.mp hv' with rfl | hv'
    · exact Finset.disjoint_left.mp s.sepSides hx hv
    · exact Finset.disjoint_left.mp s.sepRight hv hv')
  stored_cover := by
    ext v
    have hh : v ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ _
    rw [mem_union, mem_union] at hh
    simp only [mem_union, mem_insert, mem_erase, mem_univ, iff_true]
    by_cases hv : v = x <;> tauto
  stored_freeLeft := fun K hK => s.freeLeft K (hK.trans (erase_subset _ _))
  stored_freeRight := s.freeRight

end State

namespace Critical4

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

end Critical4

end

end BK

/- From B10.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

/-- A deletion passing the vacancy from v to w, without increasing the potential. -/
private def MovableLeft (s : State G) (v w : V) : Prop :=
  FiveFree G ((insert v s.left).erase w) ∧
    marginal G (insert v s.left) v ≤ marginal G (insert v s.left) w

end State

end

end BK

/- From B11.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The class of an extension is the label on the specified side. -/
private def LabelledPack (Y Q C : Finset V) : Prop :=
  Q ⊆ Y ∧ Pack G Q ∧ ∃ F, Five G F ∧ Q ⊆ F ∧ fiveClass G F = C

private def Present (Y C : Finset V) : Prop :=
  ∃ Q, LabelledPack (G := G) Y Q C

private def Incidence (Y : Finset V) (v : V) (C : Finset V) : Prop :=
  ∃ F ⊆ insert v Y, Five G F ∧ fiveClass G F = C

namespace State

/-- An exchange passes the vacancy through the left side. -/
private structure ExchangeLeft (s t : State G) (v w : V) : Prop where
  stored_vacant : v ∈ s.vacancies
  stored_occupied : w ∈ s.left
  stored_movable : s.MovableLeft v w
  stored_left_eq : t.left = (insert v s.left).erase w
  stored_right_eq : t.right = s.right
  stored_vacancies_eq : t.vacancies = insert w (s.vacancies.erase v)

private abbrev ExchangeLeft.vacant := @ExchangeLeft.stored_vacant
private abbrev ExchangeLeft.occupied := @ExchangeLeft.stored_occupied
private abbrev ExchangeLeft.movable := @ExchangeLeft.stored_movable
private abbrev ExchangeLeft.left_eq := @ExchangeLeft.stored_left_eq
private abbrev ExchangeLeft.right_eq := @ExchangeLeft.stored_right_eq
private abbrev ExchangeLeft.vacancies_eq := @ExchangeLeft.stored_vacancies_eq

/-- A state paired with the position of the designated vacancy. -/
private abbrev Position (G : SimpleGraph V) := State G × V

/-- The designated vacancy moves on a blocked side. -/
private inductive VacancyStep : Position G → Position G → Prop
  | left {a b : Position G} (h : a.1.ExchangeLeft b.1 a.2 b.2)
      (hb : ¬ a.1.OpenLeft a.2) : VacancyStep a b
  | right {a b : Position G} (h : a.1.swap.ExchangeLeft b.1.swap a.2 b.2)
      (hb : ¬ a.1.swap.OpenLeft a.2) : VacancyStep a b

/-- The side name can be kept fixed while its occupants change. -/
private def side (s : State G) (right : Bool) : Finset V := if right then s.right else s.left

end State

end

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

namespace PairSeparation

variable {S E D : Finset V} {u v : V}

end PairSeparation

end

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

end State

end

end BK

/- From B12.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

/-- A direct replacement is a release, an exchange on the other side,
and a filling on the releasing side. -/
private structure DirectReplacement (s t : State G) (x y : V) : Prop where
  stored_full : s.vacancies = ∅
  stored_occupied : x ∈ s.left
  stored_releasable : s.ReleasableLeft x
  stored_exchange : ∃ r : State G, (s.vacateLeft stored_occupied).swap.ExchangeLeft r x y ∧
    ∃ hv : y ∈ r.swap.vacancies, ∃ ho : r.swap.OpenLeft y,
      t = r.swap.fillLeft hv ho

private abbrev DirectReplacement.full := @DirectReplacement.stored_full
private abbrev DirectReplacement.occupied := @DirectReplacement.stored_occupied
private abbrev DirectReplacement.releasable := @DirectReplacement.stored_releasable
private abbrev DirectReplacement.exchange := @DirectReplacement.stored_exchange

/-- A vertex is universal in a specified finite vertex set. -/
private def UniversalIn (A : Finset V) (x : V) : Prop :=
  x ∈ A ∧ ∀ a ∈ A, a ≠ x → G.Adj x a

/-- An optional label has a partner six-clique present on the other side. -/
private def OptionalLeft (s : State G) (F : Finset V) : Prop :=
  ∃ D, SpecialPair G D F ∧ Present (G := G) s.right D

/-- A vertex is free on its side when it occupies no present required label there. -/
private def FreeLeft (s : State G) (x : V) : Prop :=
  ∀ C, Present (G := G) s.left C → ¬ s.OptionalLeft C → x ∉ C

/-- A swap restores the extendible pack and preserves the labels on both sides. -/
private structure SwapLeft (s t : State G) (x y : V) : Prop where
  stored_forward : s.DirectReplacement t x y
  stored_backward : t.DirectReplacement s y x
  stored_primary_bound : s.value = t.value
  stored_labels : ∀ C : Finset V,
    (Present (G := G) s.left C ↔ Present (G := G) t.left C) ∧
    (Present (G := G) s.right C ↔ Present (G := G) t.right C)
  stored_extension : ∃ R : Finset V, Pack G R ∧ R ⊆ s.left ∧ x ∈ R ∧ y ∉ R ∧ Five G (insert y R)

private abbrev SwapLeft.forward := @SwapLeft.stored_forward
private abbrev SwapLeft.backward := @SwapLeft.stored_backward
private abbrev SwapLeft.primary_bound := @SwapLeft.stored_primary_bound
private abbrev SwapLeft.labels := @SwapLeft.stored_labels
private abbrev SwapLeft.extension := @SwapLeft.stored_extension

/-- Directed steps for the first family, with the side reversals included. -/
private inductive FirstStep : State G → State G → Prop
  | releaseLeft {s : State G} {x : V} (hx : x ∈ s.left) (hfull : s.vacancies = ∅)
      (hf : s.FreeLeft x) (hr : s.ReleasableLeft x) : FirstStep s (s.vacateLeft hx)
  | releaseRight {s : State G} {x : V} (hx : x ∈ s.swap.left) (hfull : s.vacancies = ∅)
      (hf : s.swap.FreeLeft x) (hr : s.swap.ReleasableLeft x) :
      FirstStep s ((s.swap.vacateLeft hx).swap)
  | exchange {a b : Position G} (h : VacancyStep a b) : FirstStep a.1 b.1
  | fillLeft {s : State G} {v : V} (hv : v ∈ s.vacancies) (ho : s.OpenLeft v) :
      FirstStep s (s.fillLeft hv ho)
  | fillRight {s : State G} {v : V} (hv : v ∈ s.vacancies) (ho : s.swap.OpenLeft v) :
      FirstStep s ((s.swap.fillLeft hv ho).swap)
  | swapLeft {s t : State G} {x y : V} (h : s.SwapLeft t x y) : FirstStep s t
  | swapRight {s t : State G} {x y : V} (h : s.swap.SwapLeft t.swap x y) : FirstStep s t

private abbrev FirstReach := Relation.ReflTransGen (FirstStep (G := G))

/-- The closed strongly connected first family, with its fixed optional and required labels. -/
private structure FirstFamily (G : SimpleGraph V) [DecidableRel G.Adj] where
  stored_carrier : Set (State G)
  stored_full : ∃ s ∈ stored_carrier, s.vacancies = ∅
  stored_primary : ∀ s ∈ stored_carrier, s.Primary
  stored_one_vacancy : ∀ s ∈ stored_carrier, s.vacancies.card ≤ 1
  stored_closed : ∀ {s t}, s ∈ stored_carrier → FirstStep s t → t ∈ stored_carrier
  stored_connected : ∀ s ∈ stored_carrier, ∀ t ∈ stored_carrier, FirstReach s t
  stored_optional : ∀ s ∈ stored_carrier, ∀ t ∈ stored_carrier, ∀ (right : Bool) (C : Finset V),
    (if right then s.swap.OptionalLeft C else s.OptionalLeft C) ↔
      (if right then t.swap.OptionalLeft C else t.OptionalLeft C)
  stored_required : ∀ s ∈ stored_carrier, ∀ t ∈ stored_carrier, ∀ (right : Bool) (C : Finset V),
    ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C) →
    (Present (G := G) (s.side right) C ↔ Present (G := G) (t.side right) C)

private abbrev FirstFamily.carrier := @FirstFamily.stored_carrier
private abbrev FirstFamily.full := @FirstFamily.stored_full
private abbrev FirstFamily.primary := @FirstFamily.stored_primary
private abbrev FirstFamily.one_vacancy := @FirstFamily.stored_one_vacancy
private abbrev FirstFamily.closed := @FirstFamily.stored_closed
private abbrev FirstFamily.connected := @FirstFamily.stored_connected
private abbrev FirstFamily.optional := @FirstFamily.stored_optional
private abbrev FirstFamily.required := @FirstFamily.stored_required

/-- An active label supplies four contacts at some vacancy in the first family. -/
private def FirstFamily.Active (F : FirstFamily G) (right : Bool) (C : Finset V) : Prop :=
  ∃ s ∈ F.carrier, ∃ v ∈ s.vacancies, Incidence (G := G) (s.side right) v C ∧
    (nb G (s.side right) v).card = 4

/-- A witness for a paired index of present required labels on the two sides.
The witness is a swap whose classes exhaust the eight-set. -/
private def FirstFamily.Paired (F : FirstFamily G) (C D : Finset V) : Prop :=
  ∃ s ∈ F.carrier, ∃ R : Finset V, ∃ x ∈ R, ∃ y ∉ R,
    s.vacancies = ∅ ∧ s.ReleasableLeft x ∧
    Pack G R ∧ R ⊆ s.left ∧ Five G (insert y R) ∧ fiveClass G (insert y R) = C ∧
    fiveClass G (insert x (nb G s.right x)) = D ∧ ¬ s.OptionalLeft C ∧ ¬ s.swap.OptionalLeft D ∧
    insert x (nb G univ x) ≠ insert y (nb G univ y) ∧ C ∪ D = R ∪ nb G s.right x

/-- Anchors on either side, with their distinct active labels. -/
private structure FirstFamily.Anchors (F : FirstFamily G) (H : Bool → Finset V) where
  stored_label : Bool → V → Finset V
  stored_distinct : ∀ b, Set.InjOn (stored_label b) (H b : Set V)
  stored_active : ∀ b x, x ∈ H b → F.Active b (stored_label b x)
  stored_tip : ∀ b x, x ∈ H b → ∃ A T, stored_label b x = A ∪ T ∧ Core G A T ∧ x ∈ T ∧
    ∀ z, (∀ a ∈ A, G.Adj z a) → z ∈ T

private abbrev FirstFamily.Anchors.label := @FirstFamily.Anchors.stored_label
private abbrev FirstFamily.Anchors.distinct := @FirstFamily.Anchors.stored_distinct
private abbrev FirstFamily.Anchors.active := @FirstFamily.Anchors.stored_active
private abbrev FirstFamily.Anchors.tip := @FirstFamily.Anchors.stored_tip

/-- A state respects holds when every held vertex is on its specified side. -/
private def Holds (H : Bool → Finset V) (s : State G) : Prop :=
  ∀ b, H b ⊆ s.side b

/-- The maximal-tip condition retained by all states that respect the chosen holds. -/
private def FirstFamily.MaximalTips (F : FirstFamily G) (H : Bool → Finset V) : Prop :=
  ∀ t ∈ F.carrier, Holds H t → ∀ (right : Bool) {C A T : Finset V},
    F.Active right C → C = A ∪ T → Core G A T →
    (∀ z, (∀ a ∈ A, G.Adj z a) → z ∈ T) →
    ∀ x ∈ t.side right ∩ T, x ∈ H right

/-- A component of the first-family steps that respect specified holds. -/
private def HeldReach (H : Bool → Finset V) (s t : State G) : Prop :=
  Relation.ReflTransGen (fun a b => FirstStep (G := G) a b ∧ Holds H b) s t

end State

end

end BK

/- From B13.lean. -/
namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

private lemma swap_involutive (s : State G) : s.swap.swap = s := by
  cases s
  rfl

private lemma vacancyStep_swap {a b : Position G} (h : VacancyStep a b) :
    VacancyStep (a.1.swap, a.2) (b.1.swap, b.2) := by
  cases h with
  | left he hb =>
    refine .right (a := (a.1.swap, a.2)) (b := (b.1.swap, b.2)) ?_ ?_
    · change a.1.swap.swap.ExchangeLeft b.1.swap.swap a.2 b.2
      simpa only [swap_involutive] using he
    · change ¬ a.1.swap.swap.OpenLeft a.2
      simpa only [swap_involutive] using hb
  | right he hb => exact .left (a := (a.1.swap, a.2)) (b := (b.1.swap, b.2)) he hb

private lemma firstStep_swap {s t : State G} (h : FirstStep s t) :
    FirstStep s.swap t.swap := by
  cases h with
  | releaseLeft hx hf ho hr =>
    simpa only [swap_involutive] using
      (FirstStep.releaseRight (s := s.swap) (by simpa only [swap_involutive] using hx)
        hf (by simpa only [swap_involutive] using ho) (by simpa only [Function.onFun, swap_involutive] using hr))
  | releaseRight hx hf ho hr =>
    simpa only [swap_involutive] using FirstStep.releaseLeft hx hf ho hr
  | exchange h => exact .exchange (vacancyStep_swap h)
  | fillLeft hv ho =>
    simpa only [swap_involutive] using
      (FirstStep.fillRight (s := s.swap) hv (by simpa only [swap_involutive] using ho))
  | fillRight hv ho =>
    simpa only [swap_involutive] using FirstStep.fillLeft (s := s.swap) hv ho
  | swapLeft h =>
    exact FirstStep.swapRight (by simpa only [swap_involutive] using h)
  | swapRight h =>
    exact FirstStep.swapLeft h

/-- Reversing the two side names preserves the first family conditions. -/
private def FirstFamily.swap (F : FirstFamily G) : FirstFamily G where
  stored_carrier := {s | s.swap ∈ F.carrier}
  stored_full := by
    obtain ⟨s, hs, hf⟩ := F.full
    exact ⟨s.swap, by change s.swap.swap ∈ F.carrier; rwa [swap_involutive], hf⟩
  stored_primary := by
    intro s hs
    simpa only [swap_involutive] using primary_swap (F.primary s.swap hs)
  stored_one_vacancy := fun s hs => F.one_vacancy s.swap hs
  stored_closed := fun hs h => F.closed hs (firstStep_swap h)
  stored_connected := by
    intro s hs t ht
    have h := F.connected s.swap hs t.swap ht
    have hr := h.lift State.swap (fun _ _ hst => firstStep_swap hst)
    simpa only [Function.onFun, swap_involutive] using hr
  stored_optional := by
    intro s hs t ht right C
    cases right
    · simpa [swap_involutive] using F.optional s.swap hs t.swap ht true C
    · exact F.optional s.swap hs t.swap ht false C
  stored_required := by
    intro s hs t ht right C hno
    cases right
    · exact F.required s.swap hs t.swap ht true C
        (by simpa [swap_involutive] using hno)
    · exact F.required s.swap hs t.swap ht false C hno

/-- Name a required class by its occupant side and its vertex set. -/
private abbrev RequiredLabel (V : Type) := Bool × Finset V

private def RequiredAt (s : State G) (i : RequiredLabel V) : Prop :=
  Present (G := G) (s.side i.1) i.2 ∧ ¬ (if i.1 then s.swap.OptionalLeft i.2 else s.OptionalLeft i.2)

private def SoleRequiredAt (s : State G) (v : V) (i : RequiredLabel V) : Prop :=
  s.RequiredAt i ∧ v ∈ i.2 ∧ ∀ j, s.RequiredAt j → v ∈ j.2 → j = i

/-- The two slots of a split class include every special triple of that class. -/
private structure SpecialSplit (D : Finset V) where
  stored_first : Finset V
  stored_second : Finset V
  stored_disjoint : Disjoint stored_first stored_second
  stored_union_eq : stored_first ∪ stored_second = D
  stored_first_card : stored_first.card = 3
  stored_second_card : stored_second.card = 3
  stored_covers : ∀ K, SpecialPair G D K → D ∩ K = stored_first ∨ D ∩ K = stored_second

private abbrev SpecialSplit.first := @SpecialSplit.stored_first
private abbrev SpecialSplit.second := @SpecialSplit.stored_second
private abbrev SpecialSplit.disjoint := @SpecialSplit.stored_disjoint
private abbrev SpecialSplit.union_eq := @SpecialSplit.stored_union_eq
private abbrev SpecialSplit.first_card := @SpecialSplit.stored_first_card
private abbrev SpecialSplit.second_card := @SpecialSplit.stored_second_card
private abbrev SpecialSplit.covers := @SpecialSplit.stored_covers

/-- Edges are stored with their left end first and their right end second. -/
private structure MarkMatching (G : SimpleGraph V) [DecidableRel G.Adj] where
  stored_edges : Finset (V × V)
  stored_left_unique : Set.InjOn Prod.fst (stored_edges : Set (V × V))
  stored_right_unique : Set.InjOn Prod.snd (stored_edges : Set (V × V))
  stored_adj : ∀ e ∈ stored_edges, G.Adj e.1 e.2
  stored_no_five : ∀ e ∈ stored_edges, ¬ ∃ K, Five G K ∧ e.1 ∈ K ∧ e.2 ∈ K

private abbrev MarkMatching.edges := @MarkMatching.stored_edges
private abbrev MarkMatching.left_unique := @MarkMatching.stored_left_unique
private abbrev MarkMatching.right_unique := @MarkMatching.stored_right_unique
private abbrev MarkMatching.adj := @MarkMatching.stored_adj
private abbrev MarkMatching.no_five := @MarkMatching.stored_no_five

private def MarkMatching.marks (M : MarkMatching G) (right : Bool) : Finset V :=
  M.edges.image (if right then Prod.snd else Prod.fst)

/-- The per-index constraint (7), written as two inequalities on natural counts. -/
private def MarkMatching.Balanced {I : Type} [DecidableEq I] (M : MarkMatching G) (index : V → I) : Prop :=
  ∀ k, let l := ((M.marks false).filter (fun x => index x = k)).card
       let r := ((M.marks true).filter (fun x => index x = k)).card
       l ≤ r + 1 ∧ r ≤ l + 1

/-- Store a paired index in fixed side order, regardless of the
orientation in which its eight-set was witnessed. -/
private def FirstFamily.PairedIndex (F : FirstFamily G) (C D : Finset V) : Prop :=
  F.Paired C D ∨ F.swap.Paired D C

/-- An unsplit required index, a split slot, or a paired index.
Paired labels are stored in left-then-right order. -/
private inductive MarkIndex (V : Type)
  | required (label : RequiredLabel V) (slot : Option Bool)
  | paired (left right : Finset V)
  deriving DecidableEq

private def ValidSlot {D : Finset V} (v : V) (split : Option (SpecialSplit (G := G) D))
    (slot : Option Bool) : Prop :=
  match split, slot with
  | none, none => True
  | some p, some false => v ∈ p.first
  | some p, some true => v ∈ p.second
  | _, _ => False

/-- Index certificates depend on the first family and split choices,
so the same assignments can be used for all candidate matchings. -/
private def ValidMarkIndex (F : FirstFamily G) (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (v : V) (index : MarkIndex V) : Prop :=
  match index with
  | .required i slot =>
      (∀ s ∈ F.carrier, s.SoleRequiredAt v i) ∧ UniversalIn (G := G) i.2 v ∧
        ValidSlot v (split i.2) slot
  | .paired C D => F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) v

/-- Witness data for the assignments from Section 5.1. -/
private structure MarkIndexing (F : FirstFamily G) (M : MarkMatching G) where
  stored_split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)
  stored_split_iff : ∀ D, (stored_split D).isSome ↔ ∃ K, SpecialPair G D K
  stored_index : V → MarkIndex V
  stored_valid : ∀ v ∈ M.marks false ∪ M.marks true, ValidMarkIndex F stored_split v (stored_index v)

private abbrev MarkIndexing.split := @MarkIndexing.stored_split
private abbrev MarkIndexing.split_iff := @MarkIndexing.stored_split_iff
private abbrev MarkIndexing.index := @MarkIndexing.stored_index
private abbrev MarkIndexing.valid := @MarkIndexing.stored_valid

/-- The abstract holds condition used to select admissible marked families. -/
private def MarkIndexing.Admissible {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root : State G) : Prop :=
  M.Balanced I.index ∧
    Disjoint (M.marks false ∪ M.marks true) (H false ∪ H true) ∧
    ∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ Holds M.marks s

/-- The state component obtained by keeping both the marks and anchors
fixed along first-family steps. -/
private def MarkedReach (H : Bool → Finset V) (M : MarkMatching G) (s t : State G) : Prop :=
  Relation.ReflTransGen (fun a b => FirstStep (G := G) a b ∧ Holds H b ∧ Holds M.marks b) s t

end State

end

end BK


namespace BKMarkedModel
export BK (Clq Core Core.c4 Core.hC Core.hCT Core.hT Core.mk Core.s8 Core.t2 Five FiveFree FiveReach FiveStep Host Host.clq Host.deg Host.min Host.mk Host.nc Incidence LabelledPack PC Pack Packing Packing.blocks Packing.disjoint Packing.inside Packing.mk Present SpecialPair SpecialPair.commonCard SpecialPair.distinctClasses SpecialPair.fiveClique SpecialPair.mk SpecialPair.sixCard SpecialPair.sixClique State State.DirectReplacement.exchange State.DirectReplacement.full State.DirectReplacement.mk State.DirectReplacement.occupied State.DirectReplacement.releasable State.ExchangeLeft.left_eq State.ExchangeLeft.mk State.ExchangeLeft.movable State.ExchangeLeft.occupied State.ExchangeLeft.right_eq State.ExchangeLeft.vacancies_eq State.ExchangeLeft.vacant State.FirstFamily.Anchors.active State.FirstFamily.Anchors.distinct State.FirstFamily.Anchors.label State.FirstFamily.Anchors.mk State.FirstFamily.Anchors.tip State.FirstFamily.carrier State.FirstFamily.closed State.FirstFamily.connected State.FirstFamily.full State.FirstFamily.mk State.FirstFamily.one_vacancy State.FirstFamily.optional State.FirstFamily.primary State.FirstFamily.required State.MarkIndexing.index State.MarkIndexing.mk State.MarkIndexing.split State.MarkIndexing.split_iff State.MarkIndexing.valid State.MarkMatching.adj State.MarkMatching.edges State.MarkMatching.left_unique State.MarkMatching.mk State.MarkMatching.no_five State.MarkMatching.right_unique State.SpecialSplit.covers State.SpecialSplit.disjoint State.SpecialSplit.first State.SpecialSplit.first_card State.SpecialSplit.mk State.SpecialSplit.second State.SpecialSplit.second_card State.SpecialSplit.union_eq State.SwapLeft.backward State.SwapLeft.extension State.SwapLeft.forward State.SwapLeft.labels State.SwapLeft.mk State.SwapLeft.primary_bound State.cover State.freeLeft State.freeRight State.left State.mk State.right State.sepLeft State.sepRight State.sepSides State.vacancies alpha covered edgeCount fiveClass inducedEdges marginal nb packValue packings unpacked)
end BKMarkedModel

namespace BKMarkedModel.State
export BK.State (DirectReplacement ExchangeLeft FirstFamily FirstFamily.Active FirstFamily.Anchors FirstFamily.MaximalTips FirstFamily.Paired FirstFamily.PairedIndex FirstFamily.swap FirstReach FirstStep FirstStep.exchange FirstStep.fillLeft FirstStep.fillRight FirstStep.releaseLeft FirstStep.releaseRight FirstStep.swapLeft FirstStep.swapRight FreeLeft HeldReach Holds MarkIndex MarkIndex.paired MarkIndex.required MarkIndexing MarkIndexing.Admissible MarkMatching MarkMatching.Balanced MarkMatching.marks MarkedReach MovableLeft OpenLeft OptionalLeft Position Primary ReleasableLeft RequiredAt RequiredLabel SoleRequiredAt SpecialSplit SwapLeft UniversalIn VacancyStep VacancyStep.left VacancyStep.right ValidMarkIndex ValidSlot fillLeft firstStep_swap primary_swap side swap swap_involutive vacancyStep_swap vacateLeft value)
end BKMarkedModel.State

namespace BK
export BKMarkedModel (Clq Core Core.c4 Core.hC Core.hCT Core.hT Core.mk Core.s8 Core.t2 Five FiveFree FiveReach FiveStep Host Host.clq Host.deg Host.min Host.mk Host.nc Incidence LabelledPack PC Pack Packing Packing.blocks Packing.disjoint Packing.inside Packing.mk Present SpecialPair SpecialPair.commonCard SpecialPair.distinctClasses SpecialPair.fiveClique SpecialPair.mk SpecialPair.sixCard SpecialPair.sixClique State State.DirectReplacement.exchange State.DirectReplacement.full State.DirectReplacement.mk State.DirectReplacement.occupied State.DirectReplacement.releasable State.ExchangeLeft.left_eq State.ExchangeLeft.mk State.ExchangeLeft.movable State.ExchangeLeft.occupied State.ExchangeLeft.right_eq State.ExchangeLeft.vacancies_eq State.ExchangeLeft.vacant State.FirstFamily.Anchors.active State.FirstFamily.Anchors.distinct State.FirstFamily.Anchors.label State.FirstFamily.Anchors.mk State.FirstFamily.Anchors.tip State.FirstFamily.carrier State.FirstFamily.closed State.FirstFamily.connected State.FirstFamily.full State.FirstFamily.mk State.FirstFamily.one_vacancy State.FirstFamily.optional State.FirstFamily.primary State.FirstFamily.required State.MarkIndexing.index State.MarkIndexing.mk State.MarkIndexing.split State.MarkIndexing.split_iff State.MarkIndexing.valid State.MarkMatching.adj State.MarkMatching.edges State.MarkMatching.left_unique State.MarkMatching.mk State.MarkMatching.no_five State.MarkMatching.right_unique State.SpecialSplit.covers State.SpecialSplit.disjoint State.SpecialSplit.first State.SpecialSplit.first_card State.SpecialSplit.mk State.SpecialSplit.second State.SpecialSplit.second_card State.SpecialSplit.union_eq State.SwapLeft.backward State.SwapLeft.extension State.SwapLeft.forward State.SwapLeft.labels State.SwapLeft.mk State.SwapLeft.primary_bound State.cover State.freeLeft State.freeRight State.left State.mk State.right State.sepLeft State.sepRight State.sepSides State.vacancies alpha covered edgeCount fiveClass inducedEdges marginal nb packValue packings unpacked)
end BK

namespace BK.State
export BKMarkedModel.State (DirectReplacement ExchangeLeft FirstFamily FirstFamily.Active FirstFamily.Anchors FirstFamily.MaximalTips FirstFamily.Paired FirstFamily.PairedIndex FirstFamily.swap FirstReach FirstStep FirstStep.exchange FirstStep.fillLeft FirstStep.fillRight FirstStep.releaseLeft FirstStep.releaseRight FirstStep.swapLeft FirstStep.swapRight FreeLeft HeldReach Holds MarkIndex MarkIndex.paired MarkIndex.required MarkIndexing MarkIndexing.Admissible MarkMatching MarkMatching.Balanced MarkMatching.marks MarkedReach MovableLeft OpenLeft OptionalLeft Position Primary ReleasableLeft RequiredAt RequiredLabel SoleRequiredAt SpecialSplit SwapLeft UniversalIn VacancyStep VacancyStep.left VacancyStep.right ValidMarkIndex ValidSlot fillLeft firstStep_swap primary_swap side swap swap_involutive vacancyStep_swap vacateLeft value)
end BK.State

namespace BK
open Finset

private lemma clq_bound_of_cliqueFree {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (h : G.CliqueFree 9) (T : Finset W) (hT : Clq G T) : T.card ≤ 8 := by
  by_contra hn
  obtain ⟨S,hST,h9⟩ := exists_subset_card_eq (show 9 ≤ T.card by omega)
  exact h S ⟨fun _ hv _ hw e => hT _ (hST hv) _ (hST hw) e,h9⟩

private lemma cliqueFree_of_clq_bound {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (h : ∀ T : Finset W, Clq G T → T.card ≤ 8) : G.CliqueFree 9 := by
  intro T hT
  have hb := h T (fun _ hv _ hw e => hT.1 hv hw e)
  rw [hT.2] at hb
  omega

private lemma degree_count {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) :
    (G.neighborSet v).ncard = (nb G univ v).card := by
  rw [Set.ncard_eq_toFinset_card',show (G.neighborSet v).toFinset = nb G univ v by ext w; simp [nb]]

private lemma host_of_minimal {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hDeg : ∀ v, (G.neighborSet v).ncard ≤ 9) (hCl : G.CliqueFree 9)
    (hNo : ¬ G.Colorable 8)
    (hMin : ∀ (U : Type) [Fintype U] (K : SimpleGraph U), Fintype.card U < Fintype.card W →
      (∀ v, (K.neighborSet v).ncard ≤ 9) → K.CliqueFree 9 → K.Colorable 8) : Host G := by
  refine ⟨fun v => degree_count G v ▸ hDeg v, clq_bound_of_cliqueFree hCl,?_,?_⟩
  · intro c hc
    exact hNo ⟨SimpleGraph.Coloring.mk c fun {u v} he => hc u (mem_univ _) v (mem_univ _) he⟩
  · intro U _ _ K _ hCard hD hC
    obtain ⟨d⟩ := hMin U K hCard (fun v => (degree_count K v).symm ▸ hD v) (cliqueFree_of_clq_bound hC)
    exact ⟨d,fun u _ v _ h => d.valid h⟩

end BK

open Finset
open scoped Classical

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def MarkedFull {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : BK.State.FirstFamily G) {M : BK.State.MarkMatching G}
    (I : BK.State.MarkIndexing F M) {H : Bool → Finset V}
    (_ha : F.Anchors H) (_hm : F.MaximalTips H) {root : BK.State G},
    I.Admissible H root →
    ∃ s ∈ F.carrier, BK.State.HeldReach H root s ∧ BK.State.Holds H s ∧
      BK.State.Holds M.marks s ∧
      ∃ t ∈ F.carrier, BK.State.MarkedReach H M s t ∧ t.vacancies = ∅

private def AnchorRule {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  let F:=Finset V
  let k (Q:F):=G.IsClique (Q:Set V)
  let c (Q:F):=k Q∧Q.card=5
  let f (X:F):=∀ Q⊆X,¬ c Q
  let a (X:F):=(univ.filter fun B:Finset F=>
    (∀ Q∈B,k Q∧Q.card=4∧Q⊆X)∧(B:Set F).PairwiseDisjoint id).sup
    (fun B=> (G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
  let S:=F×F×F
  let u (s:S)(i:Bool):=if i then s.2.1 else s.1
  let o (s:S):=Disjoint s.1 s.2.1∧s.2.2=univ\(s.1∪s.2.1)∧f s.1∧f s.2.1
  let p (s:S):=a s.1+a s.2.1+5*s.2.2.card
  let R (s t:S):=o t∧∃ v∈s.2.2,∃ i,u t (!i)=u s (!i)∧
    (u t i=insert v (u s i)∨
     ¬f (insert v (u s i))∧∃ w∈u s i,u t i=(insert v (u s i)).erase w∧
        p t≤p s)
  let r:=Relation.ReflTransGen (fun A B:F=> c A∧c B∧4≤(A∩B).card)
  let d (Q:F)(C:F):=∀ x,x∈C↔∃ B,r Q B∧c B∧x∈B
  let q (C:F)(x:V):=x∈C∧∃ y∈C,y≠x∧¬G.Adj x y
  ∀ (D:Set S)(L:Bool→Set F),D.Nonempty→
  (∀ s∈D,o s∧s.2.2.card≤1∧∀ t,o t→p s≤p t)→
  (∀ s∈D,∀ t,R s t→t∈D)→
  (∀ s∈D,∀ i,∀ C∈L i,let Q:=u s i∩C; Q.card=4∧∃ B,c B∧Q⊆B∧d B C)→
  ∃ s∈D,s.2.2=∅∧∃ (H:Bool→F)(l:Bool→V→F),
    let h (t:S):=∀ i,H i⊆u t i
    h s∧(∀ i,Set.InjOn (l i) (H i:Set V)∧∀ x∈H i,l i x∈L i∧q (l i x) x)∧
    ∀ t∈D,h t→∀ i,∀ C∈L i,∀ x∈u t i,q C x→x∈H i

/-- Return to a full state while keeping the anchors and matched vertices on their shores. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], BK.Host G → MarkedFull G

/-- With the marked return available, the anchored family yields a coloring contradiction. -/
def H2 : Prop :=
  let SG:=SimpleGraph.{0}
  let O (W:Type)(K:SG W):=
  ∀ P:(W:Type)→SG W→Prop,(∀ W (K:SG W),Nonempty (K ≃g (⊤:SG (Fin 5)))→P W K)→(∀ M N W (A:SG M)(B:SG N)(K:SG W)(x y:M)(z:N)(S:Set N)(e:M ⊕ {n:N//n≠z} ≃ W),P M A→P N B→A.Adj x y→(∃ n∈S,B.Adj z n)→(∃ n∉S,B.Adj z n)→(∀ m m',K.Adj (e (.inl m)) (e (.inl m'))↔A.Adj m m'∧s(m,m')≠s(x,y))→(∀ n n',K.Adj (e (.inr n)) (e (.inr n'))↔B.Adj n n')→(∀ m n,K.Adj (e (.inl m)) (e (.inr n))↔B.Adj z n∧(m=x∧↑n∈S∨m=y∧↑n∉S))→P W K)→P W K;
  (∀ U [Fintype U](J:SG U),
  ¬ J.Colorable 4→(∀ T:J.Subgraph,T≠⊤→T.coe.Colorable 4)→
  ¬ O U J→18*Fintype.card U≤8*J.edgeSet.ncard+4)→
  ∀ V [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
  let g {W} (J : SimpleGraph W):=J.CliqueFree 9∧∀ v,(J.neighborSet v).ncard≤9
  g G→¬G.Colorable 8→
  (∀ W [Fintype W] (J : SimpleGraph W),Fintype.card W<Fintype.card V→ g J→J.Colorable 8)→
  AnchorRule G → MarkedFull G → False

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro marked coloring
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2]
  intro density V _ _ G _ good uncolorable minimal anchor
  have host : BK.Host G :=
    BK.host_of_minimal G good.2 good.1 uncolorable (fun W _ J smaller degree clique =>
      minimal W J smaller ⟨clique, degree⟩)
  exact coloring density V G good uncolorable minimal anchor (marked V G host)

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace BKMarkedModel
export OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 (AnchorRule MarkedFull)
end BKMarkedModel
