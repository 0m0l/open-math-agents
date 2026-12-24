import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R2
import Mathlib

namespace BK
instance (s : OreForm) : DecidableRel s.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (s.adjacent a b = true))
instance : DecidableRel o5Graph.Adj :=
  fun a b => inferInstanceAs (Decidable (OreForm.o5.adjacent a b = true))
end BK

namespace BK

open Finset

section defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

end defs

section basic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end basic

end BK

/- From B1.lean. -/
namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section single

variable {N C : Finset V} {p q : V}

end single

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

private lemma unpacked_anti {Y : Finset V} {P Q : Finset (Finset V)} (h : P ⊆ Q) :
    unpacked Y Q ⊆ unpacked Y P := fun _ hx =>
  mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hh => (mem_sdiff.mp hx).2 (covered_mono h hh)⟩

private lemma Feasible.drop_loss {Y : Finset V} {P S : Finset (Finset V)}
    (hP : Feasible G Y P) (hs : S ⊆ P) :
    (inducedEdges G (unpacked Y (P \ S)) \ inducedEdges G (unpacked Y P)).card ≤ 7 * S.card := by
  have h1 := hP.2 (P \ S) sdiff_subset
  have h2 := card_sdiff_add_card_eq_card (inducedEdges_mono (G := G)
    (unpacked_anti (Y := Y) (show P \ S ⊆ P from sdiff_subset)))
  change (inducedEdges G (unpacked Y (P \ S)) \ inducedEdges G (unpacked Y P)).card +
    (inducedEdges G (unpacked Y P)).card = (inducedEdges G (unpacked Y (P \ S))).card at h2
  have h3 := card_sdiff_add_card_eq_card hs
  unfold packValue edgeCount at h1
  omega

namespace State

end State

namespace Critical4

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

end Critical4

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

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

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]

namespace Detachable

variable {J} {S E D : Finset U} {u v : U}

end Detachable

/-- The high components of a finite graph are cliques. -/
def HighComponents {M : Type} [Fintype M] (A : SimpleGraph M) [DecidableRel A.Adj] : Prop :=
  ∀ a b c, A.degree a = 5 → A.degree b = 5 → A.degree c = 5 →
    a ≠ c → A.Adj a b → A.Adj b c → A.Adj a c

end

end BK

namespace BK

open Finset

namespace OreForm

end OreForm

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma o5_degree (i : Fin 9) :
    o5Graph.degree i = if i.val < 2 then 5 else 4 := by
  revert i
  decide

namespace O5Copy

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

lemma mem (h : O5Copy J S) (i : Fin 9) : (BK.O5Copy.vertices h) i ∈ S :=
  (congrArg ((BK.O5Copy.vertices h) i ∈ ·) (BK.O5Copy.vertexSet h)).mp (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

lemma exists_vertex (h : O5Copy J S) {v : V} (hv : v ∈ S) :
    ∃ i, (BK.O5Copy.vertices h) i = v := by
  obtain ⟨i,_,he⟩ := mem_map.mp ((BK.O5Copy.vertexSet h).symm ▸ hv)
  exact ⟨i,he⟩

lemma degree (h : O5Copy J S) (i : Fin 9) :
    (nb J S ((BK.O5Copy.vertices h) i)).card = if i.val < 2 then 5 else 4 := by
  have he : nb J S ((BK.O5Copy.vertices h) i) =
      (o5Graph.neighborFinset i).map (BK.O5Copy.vertices h) := by
    ext v
    rw [mem_nb, mem_map]
    constructor
    · rintro ⟨hv,hav⟩
      obtain ⟨j,rfl⟩ := h.exists_vertex hv
      exact ⟨j,(SimpleGraph.mem_neighborFinset _ _ _).mpr (((BK.O5Copy.adj h) _ _).mp hav),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨h.mem j,((BK.O5Copy.adj h) _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)⟩
  rw [he,card_map,SimpleGraph.card_neighborFinset_eq_degree]
  exact o5_degree i

end O5Copy

private lemma o5_triangle_contacts : ∀ i : Fin 9, 2 ≤ i.val → i.val < 5 →
    o5Graph.Adj 0 i ∧ o5Graph.Adj 1 i := by decide

private lemma o5_four_clique : ∀ i j : Fin 9, 5 ≤ i.val → 5 ≤ j.val → i ≠ j →
    o5Graph.Adj i j := by decide

theorem l64_induced {G : SimpleGraph V} [DecidableRel G.Adj] (hG : Host G)
    {s : State G} (hs : s.Primary) {J : SimpleGraph V} [DecidableRel J.Adj]
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (h : O5Copy J S)
    (hShare : ∀ x y, x ∈ s.left → y ∈ s.left →
      s.ReleasableLeft x → s.ReleasableLeft y → G.Adj x y →
      nb G s.right x = nb G s.right y) :
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ J.Adj u v := by
  classical
  let f := (BK.O5Copy.vertices h)
  have props (i : Fin 9) := s.critical_degrees hG hs hJ hJG hS (h.mem i)
  have high (i : Fin 9) (hi : i.val < 2) :
      s.ReleasableLeft (f i) ∧ nb J S (f i) = nb G s.left (f i) := by
    apply (props i).2.2.2.2.1
    rw [h.degree i,if_pos hi]
  have h0 := high 0 (by decide)
  have h1 := high 1 (by decide)
  have noJ : ¬ J.Adj (f 0) (f 1) := fun he =>
    (by decide : ¬ o5Graph.Adj 0 1) (((BK.O5Copy.adj h) 0 1).mp he)
  have noG : ¬ G.Adj (f 0) (f 1) := by
    intro ha
    exact noJ (mem_nb.mp (h0.2.symm ▸ mem_nb.mpr ⟨hS (h.mem 1),ha⟩)).2
  have lowT (i : Fin 9) (hi : 2 ≤ i.val) (hj : i.val < 5) : ¬ s.ReleasableLeft (f i) := by
    intro hr
    obtain ⟨e0,e1⟩ := o5_triangle_contacts i hi hj
    have a0 := hShare _ _ (hS (h.mem 0)) (hS (h.mem i)) h0.1 hr (hJG (((BK.O5Copy.adj h) _ _).mpr e0))
    have a1 := hShare _ _ (hS (h.mem 1)) (hS (h.mem i)) h1.1 hr (hJG (((BK.O5Copy.adj h) _ _).mpr e1))
    have hC := (State.l311 hG hs hJ hJG hS (h.mem 0) h0.1).1
    exact noG (hC _ (mem_filter.mpr ⟨hS (h.mem 0),h0.1,rfl⟩) _
      (mem_filter.mpr ⟨hS (h.mem 1),h1.1,a1.trans a0.symm⟩)
      (fun he => (by decide : (0 : Fin 9) ≠ 1) (f.injective he)))
  have small (i j : Fin 9) (hi : i.val < 5) (ha : G.Adj (f i) (f j)) : J.Adj (f i) (f j) := by
    by_cases he : i.val < 2
    · exact (mem_nb.mp ((high i he).2.symm ▸ mem_nb.mpr ⟨hS (h.mem j),ha⟩)).2
    · have hmem : f j ∈ nb G (ordinary G s.left) (f i) := mem_nb.mpr ⟨(props j).1,ha⟩
      exact (mem_nb.mp ((props i).2.2.2.2.2 (lowT i (by omega) hi) ▸ hmem)).2
  intro u hu v hv
  obtain ⟨i,rfl⟩ := h.exists_vertex hu
  obtain ⟨j,rfl⟩ := h.exists_vertex hv
  refine ⟨fun ha => ?_,fun he => hJG he⟩
  by_cases hi : i.val < 5
  · exact small i j hi ha
  by_cases hj : j.val < 5
  · exact (small j i hj ha.symm).symm
  exact ((BK.O5Copy.adj h) i j).mpr (o5_four_clique i j (by omega) (by omega) (fun he => ha.ne (congrArg f he)))

section Reduced

variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

end State

lemma l66_preserve {Y : Finset V} {x : V} (hx : x ∈ ordinary G Y) :
    red G (Y.erase x) = red G Y ∪ red G ((ordinary G Y).erase x) := by
  have h := (red_sdiff_ordinary (G := G) (show {x} ⊆ ordinary G Y from singleton_subset_iff.mpr hx)).1
  simpa only [sdiff_singleton_eq_erase] using h

end Reduced

end BK

namespace BK

open Finset

private def o5DeletionColor (i j : Fin 9) : Fin 9 → Fin 4 :=
  fun v => (match min i.val j.val, max i.val j.val with
     | 0, 2 => (![0, 1, 0, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 3 => (![0, 1, 2, 0, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 4 => (![0, 1, 2, 3, 0, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 5 => (![0, 0, 1, 2, 3, 0, 1, 2, 3] : Fin 9 → Fin 4)
     | 0, 6 => (![0, 0, 1, 2, 3, 1, 0, 2, 3] : Fin 9 → Fin 4)
     | 1, 2 => (![0, 1, 1, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 3 => (![0, 1, 2, 1, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 4 => (![0, 1, 2, 3, 1, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 7 => (![0, 0, 1, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 0] : Fin 9 → Fin 4)
     | 2, 3 => (![0, 1, 2, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 2, 4 => (![0, 1, 2, 3, 2, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 3, 4 => (![0, 1, 2, 3, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 5, 6 => (![0, 0, 1, 2, 3, 1, 1, 2, 3] : Fin 9 → Fin 4)
     | 5, 7 => (![0, 0, 1, 2, 3, 1, 2, 1, 3] : Fin 9 → Fin 4)
     | 5, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 1] : Fin 9 → Fin 4)
     | 6, 7 => (![0, 0, 1, 2, 3, 1, 2, 2, 3] : Fin 9 → Fin 4)
     | 6, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 2] : Fin 9 → Fin 4)
     | 7, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 3] : Fin 9 → Fin 4)
     | _, _ => fun _ => 0) v

private lemma o5DeletionValid :
    ∀ i j : Fin 9, o5Graph.Adj i j → ∀ u v : Fin 9,
      o5Graph.Adj u v → s(u,v) ≠ s(i,j) → o5DeletionColor i j u ≠ o5DeletionColor i j v := by
  decide +kernel

private lemma o5Contacts :
    (∀ i j : Fin 9, i.val < 5 → j.val < 5 → i ≠ j → s(i,j) ≠ s(0,1) → o5Graph.Adj i j) ∧
    (∀ j : Fin 9, 5 ≤ j.val → o5Graph.Adj 0 j ∨ o5Graph.Adj 1 j) ∧
    (∀ i : Fin 9, ∃ j : Fin 9, o5Graph.Adj i j) := by decide +kernel

private lemma colors_card_bound {C : Finset (Fin 9)} {d : Fin 9 → Fin 4}
    (hinj : Set.InjOn d C) : C.card ≤ 4 := by
  rw [← card_image_of_injOn hinj]
  exact (card_le_univ _).trans (Fintype.card_fin 4).le

private lemma o5_not_color (d : Fin 9 → Fin 4) : ¬ PC o5Graph univ d := by
  intro h
  have hcol {i j : Fin 9} (ha : o5Graph.Adj i j) : d i ≠ d j := h _ (mem_univ _) _ (mem_univ _) ha
  have he : d 0 = d 1 := by
    by_contra hne
    have hc : Set.InjOn d ({0,1,2,3,4} : Finset (Fin 9)) := by
      intro i hi j hj hd
      by_contra hij
      have hs : ∀ i : Fin 9, i ∈ ({0,1,2,3,4} : Finset (Fin 9)) → i.val < 5 := by decide
      have hi' := hs i hi
      have hj' := hs j hj
      by_cases e : s(i,j) = s((0 : Fin 9),1)
      · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hne hd
        · exact hne hd.symm
      · exact hcol (o5Contacts.1 i j hi' hj' hij e) hd
    have hc' := colors_card_bound hc
    exact (by decide : ¬ ({0,1,2,3,4} : Finset (Fin 9)).card ≤ 4) hc'
  have bad : Set.InjOn d ({0,5,6,7,8} : Finset (Fin 9)) := by
    intro i hi j hj hd
    have hFin : ∀ i : Fin 9, i ∈ ({0,5,6,7,8} : Finset (Fin 9)) → i = 0 ∨ 5 ≤ i.val := by decide
    have highColor (b : Fin 9) (hb : 5 ≤ b.val) : d 0 ≠ d b := by
      rcases o5Contacts.2.1 b hb with h0 | h1
      · exact hcol h0
      · rw [he]; exact hcol h1
    rcases hFin i hi with rfl | hi' <;> rcases hFin j hj with rfl | hj'
    · rfl
    · exact (highColor j hj' hd).elim
    · exact (highColor i hi' hd.symm).elim
    · by_contra hn
      exact hcol (by
        have hh : ∀ i j : Fin 9, 5 ≤ i.val → 5 ≤ j.val → i ≠ j → o5Graph.Adj i j := by decide
        exact hh _ _ hi' hj' hn) hd
  exact (by decide : ¬ ({0,5,6,7,8} : Finset (Fin 9)).card ≤ 4) (colors_card_bound bad)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}

/-- Every copy of `O₅` is 5-critical. -/
lemma O5Copy.critical (h : O5Copy G S) : Critical4 G S := by
  classical
  let e : Fin 9 ≃ (S : Set V) := Equiv.ofBijective (fun i => ⟨(BK.O5Copy.vertices h) i,h.mem i⟩)
    ⟨fun _ _ he => (BK.O5Copy.vertices h).injective (congrArg Subtype.val he),fun v => by
      obtain ⟨i,hi⟩ := h.exists_vertex v.property
      exact ⟨i,Subtype.ext hi⟩⟩
  let lift (c : Fin 9 → Fin 4) (v : V) : Fin 4 :=
    if hv : v ∈ S then c (e.symm ⟨v,hv⟩) else 0
  have lift_at (c : Fin 9 → Fin 4) (i : Fin 9) : lift c ((BK.O5Copy.vertices h) i) = c i := by
    change (if hv : (e i).val ∈ S then c (e.symm ⟨(e i).val,hv⟩) else 0) = c i
    rw [dif_pos (show (e i).val ∈ S from (e i).property)]
    change c (e.symm (e i)) = c i
    rw [e.symm_apply_apply]
  refine (BK.Critical4.mk (?_) (?_) (?_))
  · intro c hc
    exact o5_not_color (c ∘ (BK.O5Copy.vertices h)) fun i _ j _ ha =>
      hc _ (h.mem i) _ (h.mem j) (((BK.O5Copy.adj h) _ _).mpr ha)
  · intro A hA hne
    obtain ⟨a,ha,hna⟩ := not_subset.mp (fun he => hne (Subset.antisymm hA he))
    obtain ⟨i,rfl⟩ := h.exists_vertex ha
    obtain ⟨j,hij⟩ := o5Contacts.2.2 i
    refine ⟨lift (o5DeletionColor i j),?_⟩
    intro u hu v hv hadj
    obtain ⟨m,rfl⟩ := h.exists_vertex (hA hu)
    obtain ⟨n,rfl⟩ := h.exists_vertex (hA hv)
    rw [lift_at,lift_at]
    refine o5DeletionValid i j hij m n (((BK.O5Copy.adj h) _ _).mp hadj) ?_
    rintro hh
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hna hu
    · exact hna hv
  · rintro K hKG ⟨u,hu,v,hv,hadj,hnot⟩
    obtain ⟨i,rfl⟩ := h.exists_vertex hu
    obtain ⟨j,rfl⟩ := h.exists_vertex hv
    refine ⟨lift (o5DeletionColor i j),?_⟩
    intro u hu v hv hK
    obtain ⟨m,rfl⟩ := h.exists_vertex hu
    obtain ⟨n,rfl⟩ := h.exists_vertex hv
    rw [lift_at,lift_at]
    refine o5DeletionValid _ _ (((BK.O5Copy.adj h) _ _).mp hadj) _ _ (((BK.O5Copy.adj h) _ _).mp (hKG hK)) ?_
    intro hh
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hnot hK
    · exact hnot hK.symm

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

lemma Host.l64_equal_exterior_colors (hG : Host G) {F : Finset V} (hF : Five G F)
    {z x y : V} (hz : z ∉ F) (hx : x ∈ F) (hy : y ∈ F)
    (hzx : ¬ G.Adj z x) (hzy : ¬ G.Adj z y)
    (h3 : 3 ≤ (nb G F z).card) (h2 : 2 ≤ (F \ nb G F z).card)
    {c : V → Fin 8} (hc : PC G (univ.erase z) c) :
    let H := univ \ insert z F
    (nb G H x).image c = (nb G H y).image c ∧ ((nb G H x).image c).card = 5 := by
  intro H
  obtain ⟨_,hz2,_,hmiss⟩ := hG.l21 hF.1 hz h3 h2 hc
  let M := lst G H c
  have Mx : M x = F.image c \ M z := hmiss x hx hzx
  have My : M y = F.image c \ M z := hmiss y hy hzy
  have hzSub : M z ⊆ F.image c := by
    intro color hcZ
    by_contra hn
    apply hG.no_ext (W := {z}) (c := c) (d := fun _ => color)
    · simpa only [sdiff_singleton_eq_erase] using hc
    · intro a ha b hb hab
      rw [mem_singleton.mp ha,mem_singleton.mp hb] at hab
      exact (hab.ne rfl).elim
    · intro i hi
      rw [mem_singleton.mp hi]
      apply mem_lst.mpr
      intro w hw hzw he
      by_cases hwF : w ∈ F
      · exact hn (mem_image.mpr ⟨w,hwF,he⟩)
      · have hwZ : w ≠ z := fun he => (mem_sdiff.mp hw).2 (mem_singleton.mpr he)
        have hwH : w ∈ H := mem_sdiff.mpr ⟨mem_univ _,by simp [hwZ,hwF]⟩
        exact (mem_lst.mp hcZ) w hwH hzw he
  have hF5 : (F.image c).card = 5 := by
    rw [← hF.2]
    apply card_image_of_injOn
    intro u hu v hv he
    by_contra hn
    exact hc u (mem_erase.mpr ⟨fun e => hz (e ▸ hu),mem_univ _⟩)
      v (mem_erase.mpr ⟨fun e => hz (e ▸ hv),mem_univ _⟩) (hF.1 _ hu _ hv hn) he
  have hMx : (M x).card = 3 := by
    change (M z).card = 2 at hz2
    rw [Mx,card_sdiff_of_subset hzSub,hF5,hz2]
  have hcEq : (nb G H x).image c = (nb G H y).image c := by
    have he := Mx.trans My.symm
    change univ \ (nb G H x).image c = univ \ (nb G H y).image c at he
    ext a
    have hh := congrArg (fun (U : Finset (Fin 8)) => a ∈ U) he
    apply not_iff_not.mp
    simpa only [mem_sdiff,mem_univ,true_and] using Iff.of_eq hh
  have hcard := lst_card (G := G) H c x
  change (M x).card = _ at hcard
  have hh : ((nb G H x).image c).card ≤ 8 := by
    simpa using card_le_univ ((nb G H x).image c)
  exact ⟨hcEq,by omega⟩

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

end BK

namespace BK

open Finset
open scoped BigOperators Classical

variable {α : Type} [DecidableEq α]

private lemma orderedPairCount (B C : Finset α) :
    B.card * (C.card-1) ≤ ((B ×ˢ C).filter fun w => w.1 ≠ w.2).card := by
  let D := (B ×ˢ C).filter fun w => w.1 = w.2
  have hInj : Set.InjOn Prod.fst (D : Set (α × α)) := by
    intro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    obtain ⟨_,hab⟩ := mem_filter.mp ha
    obtain ⟨_,hcd⟩ := mem_filter.mp hc
    exact Prod.ext h (hab.symm.trans (h.trans hcd))
  have hSubset : D.image Prod.fst ⊆ B := by
    intro a ha
    obtain ⟨⟨b,c⟩,hv,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp (mem_filter.mp hv).1).1
  have hD := card_le_card hSubset
  rw [card_image_of_injOn hInj] at hD
  have hSum := card_filter_add_card_filter_not
    (s := B ×ˢ C) (p := fun w : α × α => w.1 = w.2)
  rw [card_product] at hSum
  change D.card + ((B ×ˢ C).filter fun w => w.1 ≠ w.2).card = _ at hSum
  by_cases hC : 0 < C.card
  · have hc : C.card-1+1 = C.card := by omega
    have hh := congrArg (B.card * ·) hc
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  · simp [show C.card-1 = 0 by omega]

private lemma chooseOrderedPair (D : Finset (Finset α)) (B C : Finset α)
    (hD : ∀ S ∈ D, S.card = 2) (h : 2 * D.card < B.card * (C.card-1)) :
    ∃ b ∈ B, ∃ c ∈ C, b ≠ c ∧ ({b,c} : Finset α) ∉ D := by
  let bad (S : Finset α) := (S ×ˢ S).filter fun w => w.1 ≠ w.2
  have hBad (S : Finset α) (hS : S ∈ D) : (bad S).card ≤ 2 := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hD S hS)
    have hSub : bad {a,b} ⊆ {(a,b),(b,a)} := by
      intro ⟨u,v⟩ hv
      simp only [bad,mem_filter,mem_product,mem_insert,mem_singleton] at hv ⊢
      obtain ⟨⟨rfl | rfl,rfl | rfl⟩,hNe⟩ := hv <;> simp_all
    exact (card_le_card hSub).trans (by simp [hab])
  by_contra hn
  push Not at hn
  have cover : ((B ×ˢ C).filter fun w => w.1 ≠ w.2) ⊆ D.biUnion bad := by
    intro ⟨b,c⟩ hm
    simp only [mem_filter,mem_product] at hm
    exact mem_biUnion.mpr ⟨{b,c},hn b hm.1.1 c hm.1.2 hm.2,by simp [bad,hm.2]⟩
  have a := card_le_card cover
  have b := card_biUnion_le (s := D) (t := bad)
  have c := sum_le_sum (fun S hS => hBad S hS)
  simp only [sum_const,smul_eq_mul] at c
  have d := orderedPairCount B C
  omega

section Representatives

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure RepConfiguration (G : SimpleGraph V) [DecidableRel G.Adj] (T I K U Z : Finset V) : Prop where
  triangle : T.card = 3
  pairI : I.card = 2
  pairK : K.card = 2
  four : (U ∪ Z).card = 4
  someI : U.Nonempty
  someK : Z.Nonempty
  disjIK : Disjoint I K
  disjUZ : Disjoint U Z
  disjTP : Disjoint T (I ∪ K)
  disjTR : Disjoint T (U ∪ Z)
  disjPR : Disjoint (I ∪ K) (U ∪ Z)
  adjT : ∀ t ∈ T, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) t = T.erase t ∪ (U ∪ Z)
  adjI : ∀ i ∈ I, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) i = (I ∪ K).erase i ∪ U
  adjK : ∀ k ∈ K, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) k = (I ∪ K).erase k ∪ Z
  adjU : ∀ u ∈ U, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) u = T ∪ I
  adjZ : ∀ z ∈ Z, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) z = T ∪ K

section TriangleListSupport
open scoped BigOperators
variable {α : Type} [DecidableEq α]

private lemma triangleFirst (A : Finset α) (F : Finset (Finset α))
    (hA : 5 ≤ A.card) (hSum : ∑ S ∈ F, S.card ≤ 9) :
    ∃ a ∈ A, (F.filter fun S => a ∈ S).card ≤ 1 := by
  by_contra hn
  push Not at hn
  have lower : ∑ a ∈ A, 2 ≤ ∑ a ∈ A, (F.filter fun S => a ∈ S).card :=
    sum_le_sum fun a ha => hn a ha
  have upper : ∑ a ∈ A, (F.filter fun S => a ∈ S).card ≤ ∑ S ∈ F, S.card := by
    simp_rw [card_filter, sum_comm (s := A) (t := F)]
    exact sum_le_sum fun S _ => by
      rw [← card_filter]
      exact card_le_card fun a ha => (mem_filter.mp ha).2
  simp only [sum_const,smul_eq_mul] at lower
  omega

/-- A triangle has a list coloring that omits at least one color from each forbidden set. -/
private lemma triangleAvoid (A B C : Finset α) (F : Finset (Finset α))
    (hA : 5 ≤ A.card) (hB : 5 ≤ B.card) (hC : 5 ≤ C.card)
    (hF : ∀ S ∈ F, 2 ≤ S.card) (hF4 : F.card ≤ 4)
    (hPairs : (F.filter fun S => S.card = 2).card ≤ 3)
    (hSum : ∑ S ∈ F, S.card ≤ 9) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ S ∈ F, ¬ S ⊆ ({a,b,c} : Finset α) := by
  obtain ⟨a,ha,hFirst⟩ := triangleFirst A F hA hSum
  have firstUnique {S T : Finset α} (hS : S ∈ F) (hT : T ∈ F) (haS : a ∈ S) (haT : a ∈ T) :
      S = T := by
    have hSub : {S,T} ⊆ F.filter (a ∈ ·) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_filter.mpr ⟨hS,haS⟩
      · rw [mem_singleton.mp hu]
        exact mem_filter.mpr ⟨hT,haT⟩
    by_contra hne
    have hc := card_le_card hSub
    simp [hne] at hc
    omega
  by_cases hPair : ∃ S ∈ F, a ∈ S ∧ S.card = 2
  · obtain ⟨S,hSF,haS,hS2⟩ := hPair
    obtain ⟨u,hu⟩ : (S.erase a).Nonempty := by
      rw [← card_pos, card_erase_of_mem haS, hS2]
      decide
    have hua := (mem_erase.mp hu).1
    have S_eq : S = {a,u} := by
      symm
      apply eq_of_subset_of_card_le
      · intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl | rfl; exact haS; exact (mem_erase.mp hu).2
      · simp [hS2,hua.symm]
    let D := (F.filter fun T => T.card = 2).erase S
    have hD : D.card ≤ 2 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hSF,hS2⟩)]
      omega
    have hB' : 3 ≤ ((B.erase a).erase u).card :=
      le_trans (by omega : 3 ≤ B.card - 1 - 1)
        (Nat.le_trans (Nat.sub_le_sub_right (pred_card_le_card_erase (s := B) (a := a)) 1) (pred_card_le_card_erase (s := B.erase a) (a := u)))
    have hC' : 3 ≤ ((C.erase a).erase u).card :=
      le_trans (by omega : 3 ≤ C.card - 1 - 1)
        (Nat.le_trans (Nat.sub_le_sub_right (pred_card_le_card_erase (s := C) (a := a)) 1) (pred_card_le_card_erase (s := C.erase a) (a := u)))
    obtain ⟨b,hb,c,hc,hbc,hnot⟩ := chooseOrderedPair D ((B.erase a).erase u) ((C.erase a).erase u)
      (fun _ hT => (mem_filter.mp (mem_erase.mp hT).2).2) (by
        have hLow := Nat.mul_le_mul hB' (show 2 ≤ ((C.erase a).erase u).card - 1 by omega)
        omega)
    have hb' := mem_erase.mp (mem_erase.mp hb).2
    have hc' := mem_erase.mp (mem_erase.mp hc).2
    refine ⟨a,ha,b,hb'.2,c,hc'.2,hb'.1.symm,hc'.1.symm,hbc, ?_⟩
    intro T hTF hSub
    by_cases haT : a ∈ T
    · have ht := firstUnique hTF hSF haT haS
      have hU := hSub (ht.symm ▸ S_eq.symm ▸ (by simp : u ∈ ({a,u} : Finset α)))
      simp [hua, (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm] at hU
    · have ht : T ⊆ {b,c} := by
        intro v hv
        simpa [show v ≠ a from fun e => haT (e ▸ hv)] using hSub hv
      have he : {b,c} = T := eq_of_subset_of_card_le ht (by have := hF T hTF; simp [hbc]; omega) |>.symm
      have hT2 : T.card = 2 := by rw [← he]; simp [hbc]
      exact hnot (he.symm ▸ mem_erase.mpr ⟨fun e => haT (e.symm ▸ haS),mem_filter.mpr ⟨hTF,hT2⟩⟩)
  · let D := (F.image fun S => S.erase a).filter fun S => S.card = 2
    have hD : D.card ≤ 4 := (card_filter_le _ _).trans (card_image_le.trans hF4)
    have hB' : 4 ≤ (B.erase a).card := (by omega : 4 ≤ B.card-1).trans (pred_card_le_card_erase (s := B) (a := a))
    have hC' : 4 ≤ (C.erase a).card := (by omega : 4 ≤ C.card-1).trans (pred_card_le_card_erase (s := C) (a := a))
    obtain ⟨b,hb,c,hc,hbc,hnot⟩ := chooseOrderedPair D (B.erase a) (C.erase a)
      (fun _ hT => (mem_filter.mp hT).2) (by
        have hLow := Nat.mul_le_mul hB' (show 3 ≤ (C.erase a).card - 1 by omega)
        omega)
    have hb' := mem_erase.mp hb
    have hc' := mem_erase.mp hc
    refine ⟨a,ha,b,hb'.2,c,hc'.2,hb'.1.symm,hc'.1.symm,hbc, ?_⟩
    intro S hSF hSub
    have hss : S.erase a ⊆ {b,c} := by
      intro v hv
      exact (mem_insert.mp (hSub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    have hmin : 2 ≤ (S.erase a).card := by
      by_cases haS : a ∈ S
      · have hne : S.card ≠ 2 := fun h => hPair ⟨S,hSF,haS,h⟩
        have := hF S hSF
        rw [card_erase_of_mem haS]
        omega
      · rw [erase_eq_of_notMem haS]
        exact hF S hSF
    have he : S.erase a = {b,c} := eq_of_subset_of_card_le hss (by simpa [hbc])
    apply hnot
    exact mem_filter.mpr ⟨mem_image.mpr ⟨S,hSF,he⟩, by simp [hbc]⟩

end TriangleListSupport

private lemma triangle_lists {α : Type} [DecidableEq α] {V : Type} [DecidableEq V] (T R : Finset V)
    (L : V → Finset α) (hT : T.card = 3) (hR : R.card = 4)
    (hLT : ∀ t ∈ T, 5 ≤ (L t).card) (hLR : ∀ r ∈ R, 2 ≤ (L r).card)
    (hChoice : (∃ r ∈ R, 3 ≤ (L r).card) ∨ (∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ L u = L v))
    (defaultColor : α) :
    ∃ d : V → α, (∀ t ∈ T, d t ∈ L t) ∧ Set.InjOn d T ∧
      ∀ r ∈ R, ∃ color ∈ L r, color ∉ T.image d := by
  classical
  have pairs (r : V) (hr : r ∈ R) : ∃ S ⊆ L r, S.card = 2 :=
    exists_subset_card_eq (hLR r hr)
  choose! E hE hE2 using pairs
  have families :
      ∃ F : Finset (Finset α), (∀ S ∈ F, 2 ≤ S.card) ∧ F.card ≤ 4 ∧
        (F.filter fun S => S.card = 2).card ≤ 3 ∧ (∑ S ∈ F, S.card ≤ 9) ∧
        ∀ r ∈ R, ∃ S ∈ F, S ⊆ L r := by
    rcases hChoice with ⟨r,hr,h3⟩ | ⟨u,hu,v,hv,huv,he⟩
    · obtain ⟨D,hD,hD3⟩ := exists_subset_card_eq h3
      let F := (R.erase r).image E
      have hF2 (S : Finset α) (hS : S ∈ F) : S.card = 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact hE2 x (erase_subset _ _ hx)
      have hF3 : F.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hr,hR])
      have hDn : D ∉ F := fun hh => by have := hF2 D hh; omega
      refine ⟨insert D F, ?_, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rcases mem_insert.mp hS with rfl | hS
        · omega
        · rw [hF2 S hS]
      · rw [card_insert_of_notMem hDn]; omega
      · have hb : (insert D F).filter (fun S => S.card = 2) ⊆ F := by
          intro S hS
          obtain ⟨h1,h2⟩ := mem_filter.mp hS
          rcases mem_insert.mp h1 with rfl | hh
          · omega
          · exact hh
        exact (card_le_card hb).trans hF3
      · rw [sum_insert hDn, hD3, sum_congr rfl hF2, sum_const, smul_eq_mul]
        omega
      · intro x hx
        by_cases e : x = r
        · exact ⟨D,mem_insert_self _ _,e.symm ▸ hD⟩
        · exact ⟨E x,mem_insert_of_mem (mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩),hE x hx⟩
    · let F := (R.erase u).image E
      have hF2 (S : Finset α) (hS : S ∈ F) : S.card = 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact hE2 x (erase_subset _ _ hx)
      have hF3 : F.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hu,hR])
      refine ⟨F, fun S hS => (hF2 S hS).ge, hF3.trans (by decide),
        (card_filter_le _ _).trans hF3, ?_, ?_⟩
      · rw [sum_congr rfl hF2, sum_const, smul_eq_mul]
        omega
      · intro x hx
        by_cases e : x = u
        · exact ⟨E v,mem_image.mpr ⟨v,mem_erase.mpr ⟨huv.symm,hv⟩,rfl⟩,
            by rw [e,he]; exact hE v hv⟩
        · exact ⟨E x,mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩,hE x hx⟩
  obtain ⟨F,hF,hF4,hF3,hFsum,hFR⟩ := families
  obtain ⟨t,u,v,htu,htv,huv,rfl⟩ := card_eq_three.mp hT
  have ht : t ∈ ({t,u,v} : Finset V) := by simp
  have hu : u ∈ ({t,u,v} : Finset V) := by simp
  have hv : v ∈ ({t,u,v} : Finset V) := by simp
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hAvoid⟩ :=
    triangleAvoid (L t) (L u) (L v) F (hLT t ht) (hLT u hu) (hLT v hv) hF hF4 hF3 hFsum
  let d := fun w => if w = t then a else if w = u then b else if w = v then c else defaultColor
  have dt : d t = a := by simp [d]
  have du : d u = b := by simp [d,htu.symm]
  have dv : d v = c := by simp [d,htv.symm,huv.symm]
  refine ⟨d, ?_, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rwa [dt]
    · rwa [du]
    · rwa [dv]
  · intro w hw w' hw' hd
    simp only [mem_coe,mem_insert,mem_singleton] at hw hw'
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;>
      simp_all only [dt,du,dv,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
  · intro r hr
    obtain ⟨S,hSF,hS⟩ := hFR r hr
    obtain ⟨color,hcolor,hnot⟩ := not_subset.mp (hAvoid S hSF)
    exact ⟨color,hS hcolor, by simpa [image_insert,dt,du,dv] using hnot⟩

private lemma pair_prescription {I K : Finset V} (hI : I.card = 2) (hK : K.card = 2)
    (hd : Disjoint I K) {L : V → Finset (Fin 8)}
    (hLI : ∀ i ∈ I, 4 ≤ (L i).card) (hLK : ∀ k ∈ K, 3 ≤ (L k).card)
    {i : V} (hi : i ∈ I) {color : Fin 8} (hcolor : color ∈ L i) :
    ∃ d : V → Fin 8, (∀ v ∈ I ∪ K, d v ∈ L v) ∧ Set.InjOn d ((I ∪ K : Finset V) : Set V) ∧ d i = color := by
  let P := I ∪ K
  let M := fun u => (L u).erase color
  have hP : P.card = 4 := by rw [card_union_of_disjoint hd,hI,hK]
  have hiP : i ∈ P := mem_union_left _ hi
  obtain ⟨d,hL,hInj⟩ := hall (P.erase i) M 0 (by
    intro X hX
    by_cases h0 : X = ∅
    · simp [h0]
    by_cases hXI : ∃ u ∈ X, u ∈ I
    · obtain ⟨u,huX,huI⟩ := hXI
      have hA := card_le_card hX
      rw [card_erase_of_mem hiP,hP] at hA
      have hB := card_le_card (subset_biUnion_of_mem M huX)
      have hC := pred_card_le_card_erase (s := L u) (a := color)
      have hD := hLI u huI
      change ((L u).erase color).card ≤ _ at hB
      omega
    · have hXK : X ⊆ K := by
        intro u hu
        exact (mem_union.mp (mem_erase.mp (hX hu)).2).resolve_left (fun huI => hXI ⟨u,hu,huI⟩)
      obtain ⟨u,huX⟩ := nonempty_iff_ne_empty.mpr h0
      have hA := card_le_card hXK
      have hB := card_le_card (subset_biUnion_of_mem M huX)
      have hC := pred_card_le_card_erase (s := L u) (a := color)
      have hD := hLK u (hXK huX)
      change ((L u).erase color).card ≤ _ at hB
      omega)
  let d' := Function.update d i color
  have old {v : V} (hv : v ∈ P) (hne : v ≠ i) :
      d' v = d v ∧ d v ≠ color ∧ d v ∈ L v :=
    ⟨Function.update_of_ne hne _ _, mem_erase.mp (hL _ (mem_erase.mpr ⟨hne,hv⟩))⟩
  refine ⟨d', ?_, ?_, Function.update_self _ _ _⟩
  · intro v hv
    by_cases he : v = i
    · subst v; simpa [d'] using hcolor
    · obtain ⟨hv',_,hL'⟩ := old hv he
      rwa [hv']
  · intro v hv w hw he
    change v ∈ P at hv
    change w ∈ P at hw
    by_cases eV : v = i <;> by_cases eW : w = i
    · exact eV.trans eW.symm
    · subst v
      obtain ⟨hw',hwne,_⟩ := old hw eW
      rw [show d' i = color from Function.update_self _ _ _,hw'] at he
      exact (hwne he.symm).elim
    · subst w
      obtain ⟨hv',hvne,_⟩ := old hv eV
      rw [hv',show d' i = color from Function.update_self _ _ _] at he
      exact (hvne he).elim
    · obtain ⟨hv',_,_⟩ := old hv eV
      obtain ⟨hw',_,_⟩ := old hw eW
      rw [hv',hw'] at he
      exact hInj _ (mem_erase.mpr ⟨eV,hv⟩) _ (mem_erase.mpr ⟨eW,hw⟩) he

private lemma RepConfiguration.impossible_major {T I K U Z : Finset V}
    (h : RepConfiguration G T I K U Z) (hG : Host G) (hu2 : 2 ≤ U.card) : False := by
  classical
  let P := I ∪ K
  let R := U ∪ Z
  let W := T ∪ P ∪ R
  have adjT (t : V) (ht : t ∈ T) : nb G W t = T.erase t ∪ R := h.adjT t ht
  have adjI (i : V) (hi : i ∈ I) : nb G W i = P.erase i ∪ U := h.adjI i hi
  have adjK (k : V) (hk : k ∈ K) : nb G W k = P.erase k ∪ Z := h.adjK k hk
  have hR4 : R.card = 4 := h.four
  have hP4 : P.card = 4 := by rw [card_union_of_disjoint h.disjIK,h.pairI,h.pairK]
  have hiP : I ⊆ P := subset_union_left
  have hkP : K ⊆ P := subset_union_right
  have huR : U ⊆ R := subset_union_left
  have hzR : Z ⊆ R := subset_union_right
  have htW : T ⊆ W := subset_union_left.trans subset_union_left
  have hpW : P ⊆ W := subset_union_right.trans subset_union_left
  have hrW : R ⊆ W := subset_union_right
  have hW : 0 < W.card := by
    have ht := card_le_card htW
    have := h.triangle
    omega
  obtain ⟨c,hc⟩ := hG.col (univ \ W) (by simpa using hW)
  let L := lst G (univ \ W) c
  have hL (v : V) : (nb G W v).card ≤ (L v).card + 1 := hG.lst_ge W c v
  have hLT (t : V) (ht : t ∈ T) : 5 ≤ (L t).card := by
    have ht' := hL t
    rw [adjT t ht, card_union_of_disjoint (h.disjTR.mono_left (erase_subset _ _)),
      card_erase_of_mem ht,h.triangle,hR4] at ht'
    omega
  have hLI (i : V) (hi : i ∈ I) : 4 ≤ (L i).card := by
    have hi' := hL i
    rw [adjI i hi, card_union_of_disjoint (h.disjPR.mono (erase_subset _ _) huR),
      card_erase_of_mem (hiP hi),hP4] at hi'
    omega
  have hLK (k : V) (hk : k ∈ K) : 3 ≤ (L k).card := by
    have hk' := hL k
    rw [adjK k hk,card_union_of_disjoint (h.disjPR.mono (erase_subset _ _) hzR),
      card_erase_of_mem (hkP hk),hP4] at hk'
    have := card_pos.mpr h.someK
    omega
  let side (r : V) := if r ∈ U then I else K
  have hrNb (r : V) (hr : r ∈ R) : nb G W r = T ∪ side r := by
    rcases mem_union.mp hr with hu | hz
    · rw [show side r = I by simp [side,hu]]
      exact h.adjU r hu
    · have hn : r ∉ U := fun hu => disjoint_left.mp h.disjUZ hu hz
      rw [show side r = K by simp [side,hn]]
      exact h.adjZ r hz
  have sideP (r : V) : side r ⊆ P := by unfold side; split <;> assumption
  have side2 (r : V) : (side r).card = 2 := by unfold side; split <;> [exact h.pairI; exact h.pairK]
  have hLR (r : V) (hr : r ∈ R) : 4 ≤ (L r).card := by
    have hr' := hL r
    rw [hrNb r hr,card_union_of_disjoint (h.disjTP.mono_right (sideP r)),h.triangle,side2] at hr'
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [h.pairI]; decide : 0 < I.card)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (by simp; omega : ({u} : Finset V).card < U.card)
  have huv : u ≠ v := fun e => hvu (by simp [e])
  let remain (d : V → Fin 8) (r : V) := L r \ (side r).image d
  have minus2 (d : V → Fin 8) (r : V) :
      (L r).card ≤ (remain d r).card + 2 := by
    have h₁ := card_sdiff_add_card_inter (L r) ((side r).image d)
    have h₂ := card_le_card (inter_subset_right (s₁ := L r) (s₂ := (side r).image d))
    have h₃ : ((side r).image d).card ≤ 2 := card_image_le.trans (side2 r).le
    change (remain d r).card + _ = _ at h₁
    omega
  have chooseP : ∃ d : V → Fin 8, (∀ w ∈ P, d w ∈ L w) ∧ Set.InjOn d P ∧
      ((∃ r ∈ R, 3 ≤ (remain d r).card) ∨
        (∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧ remain d r = remain d s)) := by
    have any : ∃ d : V → Fin 8, (∀ w ∈ P, d w ∈ L w) ∧ Set.InjOn d P := by
      obtain ⟨color,hcolor⟩ := card_pos.mp (by have := hLI i hi; omega : 0 < (L i).card)
      obtain ⟨d,hd1,hd2,_⟩ := pair_prescription h.pairI h.pairK h.disjIK hLI hLK hi hcolor
      exact ⟨d,hd1,hd2⟩
    by_cases hl : ∃ r ∈ R, 5 ≤ (L r).card
    · obtain ⟨r,hr,hr5⟩ := hl
      obtain ⟨d,hd1,hd2⟩ := any
      exact ⟨d,hd1,hd2,Or.inl ⟨r,hr,by have := minus2 d r; omega⟩⟩
    push Not at hl
    by_cases he : L u = L v
    · obtain ⟨d,hd1,hd2⟩ := any
      exact ⟨d,hd1,hd2,Or.inr ⟨u,huR hu,v,huR hv,huv,by simp [remain,side,hu,hv,he]⟩⟩
    have hu4 : (L u).card = 4 := by have := hl u (huR hu); have := hLR u (huR hu); omega
    have hv4 : (L v).card = 4 := by have := hl v (huR hv); have := hLR v (huR hv); omega
    have hInter : ((L u) ∩ (L v)).card < 4 := by
      have hSub : (L u) ∩ (L v) ⊆ L u := inter_subset_left
      apply (card_lt_card (hSub.ssubset_of_ne ?_)).trans_le hu4.le
      intro eq
      apply he
      exact eq_of_subset_of_card_le (eq ▸ inter_subset_right) (by rw [hu4,hv4])
    obtain ⟨color,hcolor,houtside⟩ := exists_mem_notMem_of_card_lt_card
      (hInter.trans_le (hLI i hi))
    obtain ⟨d,hd1,hd2,hdi⟩ := pair_prescription h.pairI h.pairK h.disjIK hLI hLK hi hcolor
    have retain (r : V) (hr : r ∈ U) (hn : color ∉ L r) : 3 ≤ (remain d r).card := by
      have hmem : color ∈ (side r).image d := mem_image.mpr ⟨i,by simpa [side,hr] using hi,hdi⟩
      have hSub : L r ∩ (side r).image d ⊆ ((side r).image d).erase color := by
        intro η hη
        exact mem_erase.mpr ⟨fun e => hn (e ▸ (mem_inter.mp hη).1),(mem_inter.mp hη).2⟩
      have h₁ := card_le_card hSub
      rw [card_erase_of_mem hmem] at h₁
      have h₂ := card_sdiff_add_card_inter (L r) ((side r).image d)
      have h₃ : ((side r).image d).card ≤ 2 := card_image_le.trans (side2 r).le
      have h₄ := hLR r (huR hr)
      change (remain d r).card + _ = _ at h₂
      omega
    refine ⟨d,hd1,hd2,Or.inl ?_⟩
    by_cases hcu : color ∈ L u
    · exact ⟨v,huR hv,retain v hv (fun hcv => houtside (mem_inter.mpr ⟨hcu,hcv⟩))⟩
    · exact ⟨u,huR hu,retain u hu hcu⟩
  obtain ⟨dP,hdP,hIP,hChoice⟩ := chooseP
  let M (w : V) := if w ∈ T then L w else remain dP w
  have MR (r : V) (hr : r ∈ R) : M r = remain dP r := by
    simp [M,show r ∉ T from fun ht => disjoint_left.mp h.disjTR ht hr]
  have hChoice' : (∃ r ∈ R, 3 ≤ (M r).card) ∨ (∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ M u = M v) := by
    rcases hChoice with ⟨r,hr,h3⟩ | ⟨r,hr,s,hs,hne,he⟩
    · exact Or.inl ⟨r,hr,by rwa [MR r hr]⟩
    · exact Or.inr ⟨r,hr,s,hs,hne,by rwa [MR r hr,MR s hs]⟩
  obtain ⟨dT,hdT,hIT,hdR⟩ := triangle_lists T R M h.triangle hR4
    (fun t ht => by simpa [M,ht] using hLT t ht)
    (fun r hr => by rw [MR r hr]; have := hLR r hr; have := minus2 dP r; omega)
    hChoice' (0 : Fin 8)
  choose! dR hRmem hRnot using hdR
  let d (w : V) := if w ∈ P then dP w else if w ∈ T then dT w else dR w
  have onP (w : V) (hw : w ∈ P) : d w = dP w := by simp [d,hw]
  have onT (w : V) (hw : w ∈ T) : d w = dT w := by
    simp [d,hw,show w ∉ P from fun hwp => disjoint_left.mp h.disjTP hw hwp]
  have onR (w : V) (hw : w ∈ R) : d w = dR w := by
    simp [d,show w ∉ P from fun hwp => disjoint_left.mp h.disjPR hwp hw,
      show w ∉ T from fun hwt => disjoint_left.mp h.disjTR hwt hw]
  have pcRT (r t : V) (hr : r ∈ R) (ht : t ∈ T) : d r ≠ d t := by
    rw [onR r hr,onT t ht]
    intro he
    exact hRnot r hr (mem_image.mpr ⟨t,ht,he.symm⟩)
  have pcRP (r w : V) (hr : r ∈ R) (hw : w ∈ side r) : d r ≠ d w := by
    rw [onR r hr,onP w (sideP r hw)]
    have hm := hRmem r hr
    rw [MR r hr] at hm
    intro he
    exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨w,hw,he.symm⟩)
  apply hG.no_ext hc (d := d)
  · intro w hw v hv hwv
    have hn := mem_nb.mpr ⟨hv,hwv⟩
    simp only [W,R,P,mem_union] at hw
    rcases hw with ((ht | hi | hk) | hu | hz)
    · rw [adjT _ ht,mem_union] at hn
      rcases hn with hn | hr
      · rw [onT w ht,onT v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIT ht (mem_erase.mp hn).2 he)
      · exact (pcRT v w hr ht).symm
    · rw [adjI _ hi,mem_union] at hn
      rcases hn with hn | hr
      · rw [onP w (hiP hi),onP v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIP (hiP hi) (mem_erase.mp hn).2 he)
      · exact (pcRP v w (huR hr) (by simpa [side,hr] using hi)).symm
    · rw [adjK _ hk,mem_union] at hn
      rcases hn with hn | hr
      · rw [onP w (hkP hk),onP v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIP (hkP hk) (mem_erase.mp hn).2 he)
      · have hnu : v ∉ U := fun hva => disjoint_left.mp h.disjUZ hva hr
        exact (pcRP v w (hzR hr) (by simpa [side,hnu] using hk)).symm
    · rw [hrNb w (huR hu),mem_union] at hn
      exact hn.elim (pcRT w v (huR hu)) (pcRP w v (huR hu))
    · rw [hrNb w (hzR hz),mem_union] at hn
      exact hn.elim (pcRT w v (hzR hz)) (pcRP w v (hzR hz))
  · intro w hw
    rcases mem_union.mp hw with hTP | hR
    · rcases mem_union.mp hTP with hT | hP
      · rw [onT w hT]
        simpa [M,hT] using hdT w hT
      · rw [onP w hP]
        exact hdP w hP
    · rw [onR w hR]
      have hm := hRmem w hR
      rw [MR w hR] at hm
      exact (mem_sdiff.mp hm).1

end Representatives
end BK

namespace BK

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma packing_sep {A B : Finset V} {P Q : Finset (Finset V)}
    (hd : Disjoint A B) (ha : Anticomplete G A B)
    (hP : Packing G A P) (hQ : Packing G B Q) :
    Packing G (A ∪ B) (P ∪ Q) ∧ packValue G (A ∪ B) (P ∪ Q) =
      packValue G A P + packValue G B Q := by
  have blocks (C : Finset V) (hc : C ∈ P) (D : Finset V) (hD : D ∈ Q) :
      Disjoint C D := hd.mono (hP.inside C hc) (hQ.inside D hD)
  have hdPQ : Disjoint P Q := disjoint_left.mpr fun C hc hC => by
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [(hP.blocks C hc).2]; decide : 0 < C.card)
    exact disjoint_left.mp (blocks C hc C hC) hv hv
  constructor
  · refine (BK.Packing.mk (fun C hc => (mem_union.mp hc).elim (hP.blocks C) (hQ.blocks C)) (
      fun C hc => (mem_union.mp hc).elim (fun hC => (hP.inside C hC).trans subset_union_left)
        (fun hC => (hQ.inside C hC).trans subset_union_right)) (?_))
    intro C hc D hD hne
    rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hD with hD | hD
    · exact hP.disjoint C hc D hD hne
    · exact blocks C hc D hD
    · exact (blocks D hD C hc).symm
    · exact hQ.disjoint C hc D hD hne
  · have he : unpacked (A ∪ B) (P ∪ Q) = unpacked A P ∪ unpacked B Q := by
      ext v
      simp only [unpacked,mem_sdiff,mem_union]
      have hc : v ∈ covered (P ∪ Q) ↔ v ∈ covered P ∨ v ∈ covered Q := by
        simp only [mem_covered,mem_union]
        constructor
        · rintro ⟨C,hC | hC,hv⟩
          · exact Or.inl ⟨C,hC,hv⟩
          · exact Or.inr ⟨C,hC,hv⟩
        · rintro (⟨C,hC,hv⟩ | ⟨C,hC,hv⟩)
          · exact ⟨C,Or.inl hC,hv⟩
          · exact ⟨C,Or.inr hC,hv⟩
      rw [hc]
      have h₁ (hv : v ∈ A) (hv' : v ∈ covered Q) : False :=
        disjoint_left.mp hd hv (hQ.covered_subset hv')
      have h₂ (hv : v ∈ B) (hv' : v ∈ covered P) : False :=
        disjoint_left.mp hd (hP.covered_subset hv') hv
      tauto
    unfold packValue
    rw [he,edgeCount_union_of_anticomplete
      (hd.mono (show unpacked A P ⊆ A from sdiff_subset) (show unpacked B Q ⊆ B from sdiff_subset))
      (ha.mono sdiff_subset sdiff_subset),card_union_of_disjoint hdPQ]
    omega

private lemma red_sep {A B : Finset V} (hd : Disjoint A B) (ha : Anticomplete G A B) :
    red G (A ∪ B) = red G A ∪ red G B := by
  have haα := alpha_union_of_anticomplete hd ha
  have hp := packing_sep hd ha (red_packing (G := G) A) (red_packing (G := G) B)
  have hEq : packValue G (A ∪ B) (red G A ∪ red G B) = alpha G (A ∪ B) :=
    hp.2.trans (by rw [red_maximizes,red_maximizes,haα])
  have hSub := (feasible_of_maximizing hp.1 hEq).subset_red
  let R := red G (A ∪ B)
  let P := R.filter fun C => C ⊆ A
  let Q := R.filter fun C => C ⊆ B
  have hR := red_packing (G := G) (A ∪ B)
  have hRP : Packing G A P := (BK.Packing.mk ((hR.sub (filter_subset _ _)).blocks) (
    fun _ hC => (mem_filter.mp hC).2) ((hR.sub (filter_subset _ _)).disjoint))
  have hRQ : Packing G B Q := (BK.Packing.mk ((hR.sub (filter_subset _ _)).blocks) (
    fun _ hC => (mem_filter.mp hC).2) ((hR.sub (filter_subset _ _)).disjoint))
  have hSplit : R = P ∪ Q := by
    apply Subset.antisymm _ (union_subset (filter_subset _ _) (filter_subset _ _))
    intro C hC
    by_cases hCA : C ⊆ A
    · exact mem_union_left _ (mem_filter.mpr ⟨hC,hCA⟩)
    · obtain ⟨v,hv,hvN⟩ := not_subset.mp hCA
      have hvB := (mem_union.mp (hR.inside C hC hv)).resolve_left hvN
      apply mem_union_right _
      refine mem_filter.mpr ⟨hC,fun u hu => (mem_union.mp (hR.inside C hC hu)).resolve_left ?_⟩
      intro huA
      exact ha u huA v hvB ((hR.blocks C hC).1 u hu v hv
        (fun h => disjoint_left.mp hd huA (h.symm ▸ hvB)))
  have he : packValue G A P + packValue G B Q = alpha G A + alpha G B := by
    rw [← (packing_sep hd ha hRP hRQ).2, ← hSplit, red_maximizes, haα]
  have hA := packValue_le_alpha hRP
  have hB := packValue_le_alpha hRQ
  have hmA : packValue G A P = alpha G A := by omega
  have hmB : packValue G B Q = alpha G B := by omega
  apply Subset.antisymm _ hSub
  change R ⊆ _
  rw [hSplit]
  exact union_subset_union (feasible_of_maximizing hRP hmA).subset_red
    (feasible_of_maximizing hRQ hmB).subset_red

private lemma O5Copy.mapEdges {S : Finset V} (h : O5Copy G S) (X : Finset (Fin 9)) :
    inducedEdges G (X.map (BK.O5Copy.vertices h)) = (inducedEdges o5Graph X).map (BK.O5Copy.vertices h).sym2Map := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    constructor
    · intro he
      obtain ⟨ha,hu,hv⟩ := mem_inducedEdges.mp he
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨s(i,j),mem_inducedEdges.mpr ⟨((BK.O5Copy.adj h) _ _).mp ha,hi,hj⟩,rfl⟩
    · intro he
      obtain ⟨e,he,heq⟩ := mem_map.mp he
      rw [← heq]
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨ha,hi,hj⟩ := mem_inducedEdges.mp he
        exact mem_inducedEdges.mpr ⟨((BK.O5Copy.adj h) _ _).mpr ha,mem_map.mpr ⟨i,hi,rfl⟩,
          mem_map.mpr ⟨j,hj,rfl⟩⟩

private lemma O5Copy.mapPackValue {S : Finset V} (h : O5Copy G S)
    (Y : Finset (Fin 9)) (P : Finset (Finset (Fin 9))) :
    packValue G (Y.map (BK.O5Copy.vertices h)) (P.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) =
      packValue o5Graph Y P := by
  have hCov : covered (P.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) = (covered P).map (BK.O5Copy.vertices h) := by
    ext v
    simp only [mem_covered,mem_map]
    constructor
    · rintro ⟨B,⟨C,hC,rfl⟩,hB⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hB
      exact ⟨i,⟨C,hC,hi⟩,rfl⟩
    · rintro ⟨i,⟨C,hC,hi⟩,rfl⟩
      exact ⟨C.map (BK.O5Copy.vertices h),⟨C,hC,rfl⟩,mem_map.mpr ⟨i,hi,rfl⟩⟩
  simp only [packValue,unpacked,hCov,← Finset.map_sdiff,edgeCount,h.mapEdges,card_map]

def o5LeftRemnant (i : Fin 9) : Finset (Fin 9) := ({0,1,2,3,4} : Finset (Fin 9)).erase i

def o5RightRemnant : Finset (Fin 9) := {5,6,7,8}

private lemma remnantCheck :
    ∀ i : Fin 9, i.val < 2 →
      o5LeftRemnant i ∪ o5RightRemnant = univ.erase i ∧
      Disjoint (o5LeftRemnant i) o5RightRemnant ∧
      Pack o5Graph (o5LeftRemnant i) ∧ Pack o5Graph o5RightRemnant ∧
      packValue o5Graph (univ.erase i) ∅ ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} ∧
      packValue o5Graph (univ.erase i) {o5LeftRemnant i} ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} ∧
      packValue o5Graph (univ.erase i) {o5RightRemnant} ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} := by
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by
    have h01 : i.val = 0 ∨ i.val = 1 := by omega
    exact h01.imp Fin.ext Fin.ext
  rcases hi' with rfl | rfl
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | (apply Finset.ext; decide +kernel)
    | (apply disjoint_left.mpr; decide +kernel)
    | (unfold Pack Clq; decide +kernel)
    | decide +kernel

set_option maxHeartbeats 1600000 in
private lemma O5Copy.red_erase {S : Finset V} (h : O5Copy G S) (i : Fin 9) (hi : i.val < 2) :
    red G (S.erase ((BK.O5Copy.vertices h) i)) =
      {(o5LeftRemnant i).map (BK.O5Copy.vertices h),o5RightRemnant.map (BK.O5Copy.vertices h)} := by
  obtain ⟨hr,hd,hPL,hPR,h0,h1,h2⟩ := remnantCheck i hi
  let L := (o5LeftRemnant i).map (BK.O5Copy.vertices h)
  let R := o5RightRemnant.map (BK.O5Copy.vertices h)
  let W := S.erase ((BK.O5Copy.vertices h) i)
  let P := ({L,R} : Finset (Finset V))
  have hW : W = (univ.erase i).map (BK.O5Copy.vertices h) := by
    unfold W
    exact (congrArg (fun X : Finset V => X.erase ((BK.O5Copy.vertices h) i)) (BK.O5Copy.vertexSet h)).symm.trans
      (map_erase _ _ _).symm
  have hUnion : L ∪ R = W := by rw [hW,← hr,map_union]
  have hDisj : Disjoint L R := (disjoint_map _).mpr hd
  have mapPack (U : Finset (Fin 9)) (hU : Pack o5Graph U) : Pack G (U.map (BK.O5Copy.vertices h)) := by
    refine ⟨?_, by rw [card_map,hU.2]⟩
    intro u hu v hv hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact ((BK.O5Copy.adj h) a b).mpr (hU.1 _ ha _ hb (fun he => hne (congrArg (BK.O5Copy.vertices h) he)))
  have pl := mapPack (o5LeftRemnant i) hPL
  have pr := mapPack o5RightRemnant hPR
  have pack : Packing G W P := by
    refine Packing.mk ?_ ?_ ?_
    · intro C hc
      rcases mem_insert.mp hc with rfl | hc
      · exact pl
      · rwa [mem_singleton.mp hc]
    · intro C hc
      rw [← hUnion]
      rcases mem_insert.mp hc with rfl | hc
      · exact subset_union_left
      · rw [mem_singleton.mp hc]; exact subset_union_right
    · intro C hc D hD hne
      simp only [P,mem_insert,mem_singleton] at hc hD
      rcases hc with rfl | rfl <;> rcases hD with rfl | rfl
      · exact (hne rfl).elim
      · exact hDisj
      · exact hDisj.symm
      · exact (hne rfl).elim
  have pv (T : Finset (Finset (Fin 9))) :
      packValue G W (T.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) =
        packValue o5Graph (univ.erase i) T := hW.symm ▸ h.mapPackValue (univ.erase i) T
  have hpv : packValue G W P =
      packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} := by
    simpa [map_insert,map_singleton,P,L,R] using pv {o5LeftRemnant i,o5RightRemnant}
  have feasible : Feasible G W P := by
    refine ⟨pack,?_⟩
    intro T hTP
    by_cases hl : L ∈ T <;> by_cases hr : R ∈ T
    · have he : T = P := Subset.antisymm hTP (by simp [P,insert_subset_iff,hl,hr])
      rw [he]
    · have he : T = {L} := by
        ext C
        have hsub := hTP (x := C)
        simp only [P,mem_insert,mem_singleton] at hsub ⊢
        aesop
      rw [he,hpv]
      simpa [L] using (pv {o5LeftRemnant i}).le.trans h1
    · have he : T = {R} := by
        ext C
        have hsub := hTP (x := C)
        simp only [P,mem_insert,mem_singleton] at hsub ⊢
        aesop
      rw [he,hpv]
      simpa [R] using (pv {o5RightRemnant}).le.trans h2
    · have he : T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro C hc
        rcases mem_insert.mp (hTP hc) with rfl | he
        · exact hl hc
        · exact hr (mem_singleton.mp he ▸ hc)
      rw [he,hpv]
      simpa using (pv ∅).le.trans h0
  have hSub := feasible.subset_red
  apply Subset.antisymm _ hSub
  intro C hC
  by_contra hNC
  have hRed := red_packing (G := G) W
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [(hRed.blocks C hC).2]; decide : 0 < C.card)
  have hvW := hRed.inside C hC hv
  rw [← hUnion] at hvW
  rcases mem_union.mp hvW with hvL | hvR
  · exact disjoint_left.mp (hRed.disjoint _ hC _ (hSub (mem_insert_self _ _))
      (fun e => hNC (e.symm ▸ mem_insert_self _ _))) hv hvL
  · have hm : R ∈ P := mem_insert_of_mem (mem_singleton_self _)
    exact disjoint_left.mp (hRed.disjoint _ hC _ (hSub hm)
      (fun e => hNC (e.symm ▸ hm))) hv hvR

lemma l66_of_isolated {Y S : Finset V} (h : IsolatedO5 G Y S)
    (e : O5Copy G S) (i : Fin 9) (hi : i.val < 2) :
    red G (Y.erase ((BK.O5Copy.vertices e) i)) =
      red G Y ∪ {(o5LeftRemnant i).map (BK.O5Copy.vertices e),o5RightRemnant.map (BK.O5Copy.vertices e)} := by
  have hx := h.1 (e.mem i)
  rw [l66_preserve hx]
  let W := ordinary G Y
  let R := W \ S
  let D := S.erase ((BK.O5Copy.vertices e) i)
  have dR : Disjoint D R := disjoint_left.mpr (fun _ hd hr => (mem_sdiff.mp hr).2 (mem_of_mem_erase hd))
  have hanti : Anticomplete G S R := h.2.2
  have he : W.erase ((BK.O5Copy.vertices e) i) = D ∪ R := by
    ext v
    simp only [D,R,mem_erase,mem_union,mem_sdiff]
    have hv : v ∈ S → v ∈ W := fun hv => h.1 hv
    have hv' : v = (BK.O5Copy.vertices e) i → v ∈ S := fun hh => hh.symm ▸ e.mem i
    tauto
  have noRed : red G R = ∅ := by
    by_contra hn
    have nonempty := nonempty_iff_ne_empty.mpr hn
    have pack := (red_packing (G := G) R).mono_set (show R ⊆ W from sdiff_subset)
    have hlt := ordinary_strict pack nonempty
    have hc : Disjoint S R := disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv').2 hv
    have hEmpty : Packing G S ∅ := by
      refine (BK.Packing.mk (?_) (?_) (?_)) <;> simp
    have hunion : S ∪ R = W := by
      ext v
      simp only [R,mem_union,mem_sdiff]
      have hh : v ∈ S → v ∈ W := fun hv => h.1 hv
      tauto
    have hv := (packing_sep hc hanti hEmpty (red_packing (G := G) R)).2
    have hedges := edgeCount_union_of_anticomplete hc hanti
    rw [hunion,empty_union,red_maximizes] at hv
    rw [hunion] at hedges
    have hf : packValue G S ∅ = edgeCount G S := by simp [packValue,unpacked,covered]
    rw [hf] at hv
    have ha := packValue_le_alpha (G := G) (P := ∅) (Y := R) (by
      refine (BK.Packing.mk (?_) (?_) (?_)) <;> simp)
    have hr : packValue G R ∅ = edgeCount G R := by simp [packValue,unpacked,covered]
    rw [hr] at ha
    change packValue G W (red G R) < edgeCount G W at hlt
    omega
  rw [he,red_sep dR (hanti.mono (erase_subset _ _) Subset.rfl),noRed,union_empty,e.red_erase i hi]

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The no-new-copy conclusion of Lemma 6.6 when the red packs are unchanged. -/
lemma l66_no_new_when_unchanged (hG : Host G) {s : State G} (hs : s.Primary)
    {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v)
    (hRed : red G (s.left.erase x) = red G s.left)
    {C : Finset V} (hC : IsolatedO5 G (s.left.erase x) C) :
    IsolatedO5 G s.left C := by
  classical
  let W := ordinary G s.left
  have hW : ordinary G (s.left.erase x) = W.erase x := by
    ext v
    simp only [ordinary,unpacked,hRed,W,mem_sdiff,mem_erase]
    tauto
  obtain ⟨hCsub,⟨e⟩,hanti⟩ := hC
  rw [hW] at hCsub hanti
  refine ⟨hCsub.trans (erase_subset _ _),⟨e⟩,?_⟩
  intro v hv w hw hvw
  obtain ⟨hwW,hwC⟩ := mem_sdiff.mp hw
  by_cases hwx : w = x
  swap
  · exact hanti v hv w (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwx,hwW⟩,hwC⟩) hvw
  subst w
  have hxC : x ∉ C := fun he => notMem_erase x W (hCsub he)
  have hSO := hJ.subset_ordinary hJG hS
  have props (a : V) (ha : a ∈ S) := s.critical_degrees hG hs hJ hJG hS ha
  obtain ⟨hrx,hcontacts⟩ := (props x hx).2.2.2.2.1 h5
  have hvN : v ∈ nb J S x := hcontacts.symm ▸
    mem_nb.mpr ⟨(hCsub.trans (erase_subset _ _)).trans sdiff_subset hv,hvw.symm⟩
  have hV : v ∈ S.erase x := mem_erase.mpr ⟨hvw.ne,(mem_nb.mp hvN).1⟩
  have hSS : S.erase x ⊆ C := by
    by_contra hn
    let A := S.erase x ∩ C
    have ha : A ⊆ S.erase x := inter_subset_left
    have haNe : A.Nonempty := ⟨v,mem_inter.mpr ⟨hV,hv⟩⟩
    have haP : A ≠ S.erase x := by
      intro hEq
      exact hn (hEq ▸ (inter_subset_right : A ⊆ C))
    apply (hJ.connected_erase hx).2 A ha haNe haP
    intro a ha' b hb hab
    obtain ⟨hbS,hbA⟩ := mem_sdiff.mp hb
    have hb' : b ∈ W.erase x \ C := mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨(mem_erase.mp hbS).1,hSO (mem_of_mem_erase hbS)⟩,
        fun hit => hbA (mem_inter.mpr ⟨hbS,hit⟩)⟩
    exact hanti a (mem_inter.mp ha').2 b hb' (hJG hab)
  have hN : ∀ a ∈ nb J S x, a ∈ C ∧ s.ReleasableLeft a := by
    intro a ha
    obtain ⟨haS,hxa⟩ := mem_nb.mp ha
    have haC := hSS (mem_erase.mpr ⟨hxa.ne.symm,haS⟩)
    obtain ⟨i,rfl⟩ := e.exists_vertex haC
    have hg4 : 4 ≤ (nb G C ((BK.O5Copy.vertices e) i)).card := by
      rw [e.degree i]
      split <;> decide
    have hxNB : x ∉ nb G C ((BK.O5Copy.vertices e) i) := fun he => hxC (mem_nb.mp he).1
    have hsub : insert x (nb G C ((BK.O5Copy.vertices e) i)) ⊆ nb G W ((BK.O5Copy.vertices e) i) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_nb.mpr ⟨hSO hx,(hJG hxa).symm⟩
      · exact mem_nb.mpr ⟨mem_of_mem_erase (hCsub (mem_nb.mp hu).1),(mem_nb.mp hu).2⟩
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hxNB] at hc
    change _ ≤ (nb G (ordinary G s.left) ((BK.O5Copy.vertices e) i)).card at hc
    have hmax := (props _ haS).2.1.2
    exact ⟨haC,(props _ haS).2.2.1 (by omega)⟩
  have hc := (State.l311 hG hs hJ hJG hS hx hrx).1
  have hfilter : nb J S x ⊆ s.left.filter
      (fun a => s.ReleasableLeft a ∧ nb G s.right a = nb G s.right x) := by
    intro a ha
    have haS := (mem_nb.mp ha).1
    have haL := hS haS
    have hr := (hN a ha).2
    exact mem_filter.mpr ⟨haL,hr,
      (hShare _ _ (hS hx) haL hrx hr (hJG (mem_nb.mp ha).2)).symm⟩
  exact s.freeLeft (nb J S x) (fun _ ha => hS (mem_nb.mp ha).1) ⟨hc.sub hfilter,h5⟩

end BK

namespace BK

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ExposureShape

variable {T I P R : Finset V} {x y z : V}

end ExposureShape

end BK

namespace BK

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma selectedCrossBound {W : Finset V} {P T : Finset (Finset V)}
    (hP : Feasible G W P) (hT : T ⊆ P) :
    (packingCrossEdges G (unpacked W (P \ T)) T).card ≤ T.card := by
  have he : P \ (P \ T) = T := by
    ext B
    simp only [mem_sdiff]
    exact ⟨by tauto,fun h => ⟨hT h,fun hn => hn.2 h⟩⟩
  have hR := hP.1.residual (show P \ T ⊆ P from sdiff_subset)
  rw [he] at hR
  have hval := hP.2 (P \ T) sdiff_subset
  have hsplit := packing_value_balance hR
  have hE : unpacked (unpacked W (P \ T)) T = unpacked W P := by
    ext v
    have hcovered : v ∈ covered P ↔ v ∈ covered (P \ T) ∨ v ∈ covered T := by
      simp only [mem_covered,mem_sdiff]
      constructor
      · rintro ⟨A,hA,hv⟩
        by_cases hAT : A ∈ T
        · exact Or.inr ⟨A,hAT,hv⟩
        · exact Or.inl ⟨A,⟨hA,hAT⟩,hv⟩
      · rintro (⟨A,hA,hv⟩ | ⟨A,hA,hv⟩)
        · exact ⟨A,hA.1,hv⟩
        · exact ⟨A,hT hA,hv⟩
    simp only [unpacked,mem_sdiff,hcovered]
    tauto
  have hcard := card_sdiff_add_card_eq_card hT
  unfold packValue at hval hsplit
  rw [hE] at hsplit
  omega

lemma crossMem {W : Finset V} {P : Finset (Finset V)} (hP : Packing G W P)
    {A : Finset V} (hA : A ∈ P) {u v : V}
    (hu : u ∈ A) (hv : v ∈ W) (hvA : v ∉ A) (he : G.Adj u v) :
    s(u,v) ∈ packingCrossEdges G W P := by
  refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨he,hP.inside A hA hu,hv⟩,?_⟩
  intro hf
  rcases mem_union.mp hf with hf | hf
  · exact (mem_sdiff.mp (mem_inducedEdges.mp hf).2.1).2 (mem_covered.mpr ⟨A,hA,hu⟩)
  · obtain ⟨B,hB,hE⟩ := mem_biUnion.mp hf
    obtain ⟨_,huB,hvB⟩ := mem_inducedEdges.mp hE
    have hne : A ≠ B := fun h => hvA (h.symm ▸ hvB)
    exact disjoint_left.mp (hP.disjoint A hA B hB hne) hu huB

private lemma crossMem_iff {W : Finset V} {P : Finset (Finset V)} (hP : Packing G W P)
    {u v : V} :
    s(u,v) ∈ packingCrossEdges G W P ↔ G.Adj u v ∧ u ∈ W ∧ v ∈ W ∧
      ∃ A ∈ P, (u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A) := by
  constructor
  · intro he
    obtain ⟨hEdge,hOut⟩ := mem_sdiff.mp he
    obtain ⟨hAdj,hu,hv⟩ := mem_inducedEdges.mp hEdge
    refine ⟨hAdj,hu,hv,?_⟩
    have hcovered : u ∈ covered P ∨ v ∈ covered P := by
      by_contra hn
      push Not at hn
      exact hOut (mem_union_left _ (mem_inducedEdges.mpr
        ⟨hAdj,mem_sdiff.mpr ⟨hu,hn.1⟩,mem_sdiff.mpr ⟨hv,hn.2⟩⟩))
    rcases hcovered with huP | hvP
    · obtain ⟨A,hA,huA⟩ := mem_covered.mp huP
      exact ⟨A,hA,Or.inl ⟨huA,fun hvA =>
        hOut (mem_union_right _ (mem_biUnion.mpr ⟨A,hA,mem_inducedEdges.mpr ⟨hAdj,huA,hvA⟩⟩))⟩⟩
    · obtain ⟨A,hA,hvA⟩ := mem_covered.mp hvP
      exact ⟨A,hA,Or.inr ⟨hvA,fun huA =>
        hOut (mem_union_right _ (mem_biUnion.mpr ⟨A,hA,mem_inducedEdges.mpr ⟨hAdj,huA,hvA⟩⟩))⟩⟩
  · rintro ⟨hAdj,hu,hv,A,hA,hside⟩
    rcases hside with ⟨huA,hvA⟩ | ⟨hvA,huA⟩
    · exact crossMem hP hA huA hv hvA hAdj
    · rw [Sym2.eq_swap]
      exact crossMem hP hA hvA hu huA hAdj.symm

private lemma sumCutCard {S : Finset V} {P : Finset (Finset V)}
    {E : Finset (Sym2 V)} (hE : ∀ A ∈ P, cutEdges J S A ⊆ E) :
    ∑ A ∈ P, (cutEdges J S A).card =
      ∑ e ∈ E, (P.filter fun A => e ∈ cutEdges J S A).card := by
  calc
    _ = ∑ A ∈ P, ∑ e ∈ E, if e ∈ cutEdges J S A then 1 else 0 := by
      apply sum_congr rfl
      intro A ha
      rw [← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_one,
        filter_mem_eq_inter,inter_eq_right.mpr (hE A ha)]
    _ = ∑ e ∈ E, ∑ A ∈ P, if e ∈ cutEdges J S A then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_one]

private lemma cutCountUpper {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) (e : Sym2 V) :
    (P.filter fun A => e ∈ cutEdges J S A).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have one (w : V) : (P.filter fun B => w ∈ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha,hwA⟩ := mem_filter.mp ha
      obtain ⟨hb,hwB⟩ := mem_filter.mp hb
      by_contra hne
      exact disjoint_left.mp (hP A ha B hb hne) hwA hwB
    have hsub : (P.filter fun A => s(u,v) ∈ cutEdges J S A) ⊆
        (P.filter fun A => u ∈ A) ∪ (P.filter fun A => v ∈ A) := by
      intro B hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      rcases (mem_cutEdges.mp he).2.2 with he | he
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,he.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,he.1⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hu := one u
    have hv := one v
    omega

private lemma cutStarCount {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    {x b : V} (hx : x ∉ covered P) :
    (P.filter fun A => s(x,b) ∈ cutEdges J S A).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  have hbA := ((mem_cutEdges.mp hea).2.2.resolve_left
    (fun he => hx (mem_covered.mpr ⟨A,ha,he.1⟩))).1
  have hbB := ((mem_cutEdges.mp heb).2.2.resolve_left
    (fun he => hx (mem_covered.mpr ⟨B,hb,he.1⟩))).1
  by_contra hn
  exact disjoint_left.mp (hP A ha B hb hn) hbA hbB

private lemma criticalCutSum {S : Finset V} {P : Finset (Finset V)}
    (hJ : Critical4 J S) (hn : ∀ A ∈ P, (S ∩ A).Nonempty ∧ S ∩ A ≠ S) :
    4 * P.card ≤ ∑ A ∈ P, (cutEdges J S A).card := by
  have hh := sum_le_sum (s := P) (fun A ha =>
    hJ.cut_ge_four inter_subset_left (hn A ha).1 (hn A ha).2)
  rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm] at hh
  refine hh.trans_eq (sum_congr rfl fun A _ => ?_)
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    simp only [mem_cutEdges,mem_inter]
    tauto

private lemma sumCutsWithHigh {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    {x : V} (hx : x ∉ covered P) {E : Finset (Sym2 V)}
    (hE : ∀ A ∈ P, cutEdges J S A ⊆ E ∪ (nb J S x).image (Sym2.mk x)) :
    ∑ A ∈ P, (cutEdges J S A).card ≤ 2 * E.card + (nb J S x).card := by
  let X := (nb J S x).image (Sym2.mk x)
  rw [sumCutCard hE, ← sdiff_union_self_eq_union]
  have hd : Disjoint (E \ X) X := disjoint_sdiff.symm
  rw [sum_union hd]
  have h1 := sum_le_sum (s := E \ X) (fun e _ => cutCountUpper (J := J) (S := S) hP e)
  have h2 : (∑ e ∈ X, (P.filter fun A => e ∈ cutEdges J S A).card) ≤
      ∑ _e ∈ X, (1 : Nat) := sum_le_sum (fun e he => by
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    exact cutStarCount (J := J) (S := S) hP hx (b := b))
  simp only [sum_const_nat, Nat.mul_one] at h1 h2
  have h3 := card_le_card (sdiff_subset : E \ X ⊆ E)
  have h4 : X.card ≤ (nb J S x).card := card_image_le
  omega

private lemma criticalDeletionPartition {Y S : Finset V} {x : V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ ordinary G Y)
    (hx : x ∈ S) (h5 : (nb J S x).card = 5) (hSize : 5 < S.card)
    (hNx : nb G (ordinary G Y) x = nb J S x)
    (hNew : (red G ((ordinary G Y).erase x)).Nonempty) :
    let T := (red G ((ordinary G Y).erase x)).filter fun A => (S ∩ A).Nonempty
    T.card = 2 ∧ S.erase x ⊆ covered T := by
  classical
  let W := ordinary G Y
  let Z := W.erase x
  let P := red G Z
  let T := P.filter fun A => (S ∩ A).Nonempty
  let B := S.erase x \ covered T
  let U := unpacked Z (P \ T)
  let E := packingCrossEdges G U T
  change T.card = 2 ∧ S.erase x ⊆ covered T
  have hT : T ⊆ P := filter_subset _ _
  have hp := feasible_of_maximizing (red_packing (G := G) Z) (red_maximizes (G := G) Z)
  have hET := selectedCrossBound hp hT
  have hPT : Packing G U T := by
    have he : P \ (P \ T) = T := by
      ext A
      simp only [mem_sdiff]
      exact ⟨by tauto,fun h => ⟨hT h, fun he => he.2 h⟩⟩
    rw [← he]
    exact hp.1.residual sdiff_subset
  have hSU : S.erase x ⊆ U := by
    intro v hv
    obtain ⟨hvx,hvS⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx,hS hvS⟩,?_⟩
    rintro he
    obtain ⟨A,hA,hvA⟩ := mem_covered.mp he
    exact (mem_sdiff.mp hA).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hA).1,⟨v,mem_inter.mpr ⟨hvS,hvA⟩⟩⟩)
  have hTne : T.Nonempty := by
    by_contra hn
    have hPack := hp.1.mono_set (erase_subset _ _)
    have hgt := ordinary_cross_gt hPack hNew
    have hle : packingCrossEdges G W P ⊆ packingCrossEdges G Z P := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,hu,hv,A,hA,hside⟩ := (crossMem_iff hPack).mp he
        have hh {a b : V} (ha : a ∈ A) (hb : b ∈ W) (hab : G.Adj a b) :
            b ≠ x := by
          intro eq
          have hnS := (mem_nb.mp (hNx ▸ mem_nb.mpr
            ⟨hPack.inside _ hA ha,(eq ▸ hab).symm⟩)).1
          exact hn ⟨A,mem_filter.mpr ⟨hA,⟨a,mem_inter.mpr ⟨hnS,ha⟩⟩⟩⟩
        apply (crossMem_iff hp.1).mpr
        refine ⟨hAdj,?_,?_,A,hA,hside⟩
        · exact hside.elim (fun h => hp.1.inside _ hA h.1)
            (fun h => mem_erase.mpr ⟨hh h.1 hu hAdj.symm,hu⟩)
        · exact hside.elim (fun h => mem_erase.mpr ⟨hh h.1 hv hAdj,hv⟩)
            (fun h => hp.1.inside _ hA h.1)
    have hPbound := packing_value_balance hp.1
    have hPmax := red_maximizes (G := G) Z
    have hbase := edgeCount_le_alpha (G := G) Z
    have hc := card_le_card hle
    change P.card < (packingCrossEdges G W P).card at hgt
    change packValue G Z P + (packingCrossEdges G Z P).card = edgeCount G Z + P.card at hPbound
    change packValue G Z P = alpha G Z at hPmax
    omega
  have hcutBase (A : Finset V) (ha : A ∈ T ∨ A = B) :
      cutEdges J S A ⊆ E ∪ (nb J S x).image (Sym2.mk x) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
      by_cases hux : u = x
      · subst u
        exact mem_union_right _ (mem_image.mpr ⟨v,mem_nb.mpr ⟨hv,hAdj⟩,rfl⟩)
      by_cases hvx : v = x
      · subst v
        exact mem_union_right _ (mem_image.mpr ⟨u,mem_nb.mpr ⟨hu,hAdj.symm⟩,Sym2.eq_swap⟩)
      have huS : u ∈ S.erase x := mem_erase.mpr ⟨hux,hu⟩
      have hvS : v ∈ S.erase x := mem_erase.mpr ⟨hvx,hv⟩
      apply mem_union_left
      rcases ha with ha | rfl
      · exact (crossMem_iff hPT).mpr ⟨hJG hAdj,hSU huS,hSU hvS,A,ha,hSep⟩
      · apply (crossMem_iff hPT).mpr
        refine ⟨hJG hAdj,hSU huS,hSU hvS,?_⟩
        rcases hSep with ⟨huB,hvB⟩ | ⟨hvB,huB⟩
        · obtain ⟨C,hC,hvC⟩ := mem_covered.mp
            (show v ∈ covered T from by by_contra hn; exact hvB (mem_sdiff.mpr ⟨hvS,hn⟩))
          exact ⟨C,hC,Or.inr ⟨hvC,fun huC =>
            (mem_sdiff.mp huB).2 (mem_covered.mpr ⟨C,hC,huC⟩)⟩⟩
        · obtain ⟨C,hC,huC⟩ := mem_covered.mp
            (show u ∈ covered T from by by_contra hn; exact huB (mem_sdiff.mpr ⟨huS,hn⟩))
          exact ⟨C,hC,Or.inl ⟨huC,fun hvC =>
            (mem_sdiff.mp hvB).2 (mem_covered.mpr ⟨C,hC,hvC⟩)⟩⟩
  have hTB (A : Finset V) (ha : A ∈ T) : Disjoint A B :=
    disjoint_left.mpr fun v hv hvB => (mem_sdiff.mp hvB).2 (mem_covered.mpr ⟨A,ha,hv⟩)
  have hxT : x ∉ covered T := fun he => by
    obtain ⟨A,hA,ha⟩ := mem_covered.mp he
    exact notMem_erase x W (hp.1.inside _ (hT hA) ha)
  have hSmall (A : Finset V) (ha : A ∈ T) : (S ∩ A).Nonempty ∧ S ∩ A ≠ S := by
    refine ⟨(mem_filter.mp ha).2,fun he => ?_⟩
    exact hxT (mem_covered.mpr ⟨A,ha,(mem_inter.mp (he.symm ▸ hx)).2⟩)
  have hBempty : B = ∅ := by
    by_contra hB
    obtain ⟨b,hb⟩ := nonempty_iff_ne_empty.mpr hB
    have hnBT : B ∉ T := fun he => disjoint_left.mp (hTB B he) hb hb
    let D := insert B T
    have hD : ∀ A ∈ D, ∀ C ∈ D, A ≠ C → Disjoint A C := by
      intro A ha C hc hne
      rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc
      · exact (hne rfl).elim
      · exact (hTB C hc).symm
      · exact hTB A ha
      · exact hPT.disjoint _ ha _ hc hne
    have hxD : x ∉ covered D := fun he => by
      obtain ⟨A,hA,hxA⟩ := mem_covered.mp he
      rcases mem_insert.mp hA with rfl | hA
      · exact notMem_erase _ _ (mem_sdiff.mp hxA).1
      · exact hxT (mem_covered.mpr ⟨A,hA,hxA⟩)
    have hlo := criticalCutSum hJ (P := D) (by
      intro A ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨⟨b,mem_inter.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hb).1,hb⟩⟩,
          fun eq => notMem_erase _ _ (mem_sdiff.mp (mem_inter.mp (eq.symm ▸ hx)).2).1⟩
      · exact hSmall A ha)
    have hhi := sumCutsWithHigh hD hxD (fun A ha =>
      hcutBase A ((mem_insert.mp ha).symm))
    change _ ≤ 2 * E.card + _ at hhi
    rw [h5] at hhi
    change 4 * (insert B T).card ≤ _ at hlo
    rw [card_insert_of_notMem hnBT] at hlo
    have hpos := card_pos.mpr hTne
    change E.card ≤ T.card at hET
    omega
  have hC : S.erase x ⊆ covered T := sdiff_eq_empty_iff_subset.mp hBempty
  have hlo := criticalCutSum hJ hSmall
  have hhi := sumCutsWithHigh hPT.disjoint hxT (fun A hA => hcutBase A (.inl hA))
  change _ ≤ 2 * E.card + _ at hhi
  rw [h5] at hhi
  change E.card ≤ T.card at hET
  have h2 : T.card ≤ 2 := by omega
  have hgt : 1 < T.card := by
    by_contra hh
    obtain ⟨A,hA⟩ := hTne
    have he : T = {A} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hA)
      (by rw [card_singleton]; omega) |>.symm
    rw [he] at hC
    have hCA : covered ({A} : Finset (Finset V)) = A := by simp [covered]
    rw [hCA] at hC
    have hc := card_le_card hC
    rw [card_erase_of_mem hx,(hPT.blocks _ hA).2] at hc
    omega
  exact ⟨by omega,hC⟩

private lemma criticalInduce {S : Finset V} (h : Critical4 J S) :
    let K := J.induce (S : Set V)
    ¬ K.Colorable 4 ∧ ∀ T : K.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := by
  classical
  let K := J.induce (S : Set V)
  refine ⟨?_,?_⟩
  · rintro ⟨c⟩
    let f (v : V) : Fin 4 := if hv : v ∈ S then c ⟨v,hv⟩ else 0
    exact h.noColor f fun v hv w hw hAdj => by
      have hc := c.valid (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) hAdj
      simpa [f,hv,hw] using hc
  · intro T hT
    by_cases hs : T.verts = Set.univ
    swap
    · let A := S.filter (fun v => ∃ h : v ∈ S, (⟨v,h⟩ : (S : Set V)) ∈ T.verts)
      have hsub : A ⊆ S := filter_subset _ _
      have hne : A ≠ S := by
        intro e
        apply hs
        ext v
        have h : v.val ∈ A := e.symm ▸ v.property
        simpa [A] using (mem_filter.mp h).2
      obtain ⟨c,hc⟩ := h.vertexMinimal A hsub hne
      refine ⟨⟨fun v => c v.val.val,?_⟩⟩
      intro v w hAdj
      exact hc v.val.val (mem_filter.mpr ⟨v.val.property,⟨v.val.property,v.property⟩⟩)
        w.val.val (mem_filter.mpr ⟨w.val.property,⟨w.val.property,w.property⟩⟩) (T.adj_sub hAdj)
    have hm : ∃ x y, K.Adj x y ∧ ¬ T.Adj x y := by
      by_contra hn
      push Not at hn
      apply hT
      apply SimpleGraph.Subgraph.ext hs
      funext x y
      exact propext ⟨T.adj_sub,hn x y⟩
    obtain ⟨x,y,hxy,hny⟩ := hm
    let L := J.deleteEdges {s(x.val,y.val)}
    obtain ⟨c,hc⟩ := h.edgeMinimal L (SimpleGraph.deleteEdges_le _)
      ⟨x.val,x.property,y.val,y.property,hxy,fun he => (SimpleGraph.deleteEdges_adj.mp he).2 rfl⟩
    refine ⟨⟨fun v => c v.val.val,?_⟩⟩
    intro v w hAdj
    apply hc v.val.val v.val.property w.val.val w.val.property
    refine SimpleGraph.deleteEdges_adj.mpr ⟨T.adj_sub hAdj,?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨hv,hw⟩ | ⟨hv,hw⟩
    · have h₁ : v.val = x := Subtype.ext hv
      have h₂ : w.val = y := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj)
    · have h₁ : v.val = y := Subtype.ext hv
      have h₂ : w.val = x := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj.symm)

private lemma inducedDegree (S : Finset V) (v : (S : Set V)) :
    (J.induce (S : Set V)).degree v = (nb J S v).card := by
  let f : (S : Set V) ↪ V := Function.Embedding.subtype _
  have he : ((J.induce (S : Set V)).neighborFinset v).map f = nb J S v := by
    ext w
    simp [f,mem_nb,and_comm]
  rw [← he,card_map]
  rfl

private lemma inducedEdgeCount (S : Finset V) :
    edgeCount J S = (J.induce (S : Set V)).edgeFinset.card := by
  have h := J.map_edgeFinset_induce (s := (S : Set V))
  have hc := congrArg Finset.card h
  rw [card_map] at hc
  rw [edgeCount,inducedEdges]
  have hCount (f g : Fintype (J.induce (S : Set V)).edgeSet) :
      (@SimpleGraph.edgeFinset _ (J.induce (S : Set V)) f).card =
        (@SimpleGraph.edgeFinset _ (J.induce (S : Set V)) g).card :=
    congrArg (fun e => (@SimpleGraph.edgeFinset _ (J.induce (S : Set V)) e).card)
      (Subsingleton.elim f g)
  simp only [Finset.toFinset_coe] at hc
  exact hc.symm.trans (hCount _ _)

private lemma o5_of_catalog
    (catalog : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
    (∀ P : (W : Type) → SimpleGraph W → Prop, (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) → (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) → (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) → (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') → (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) → P W K ) →
    (∀ v, K.degree v ≤ 5) →
    (∀ a b c, K.degree a = 5 → K.degree b = 5 → K.degree c = 5 →
      a ≠ c → K.Adj a b → K.Adj b c → K.Adj a c) →
    ∃ rows ∈ ([#[30,29,27,23,15],
      #[124,412,27,23,15,449,417,354,226],
      #[1140,6256,1921,7040,99,83,51,780,652,396,6149,5130,3082],
      #[1140,6256,2945,6016,99,83,51,780,652,396,6153,5126,3082],
      #[2164,4216,6529,7682,99,83,51,1796,1668,1416,904,4109,2062],
      #[33220,66016,69121,36368,94216,61442,387,323,195,3084,2572,1548,24624,20528,12336,65577,32790],
      #[33220,66016,36353,69136,94216,61442,387,323,195,3084,2572,1548,24624,20528,12336,65573,32794],
      #[468,98752,3601,101888,28677,126976,387,323,195,3084,2572,1548,24624,20528,12336,65578,32810]] : List (Array Nat)),
      ∃ e : W ≃ Fin rows.size,
        ∀ a b, K.Adj a b ↔ ((rows[(e a).val]?).getD 0).testBit (e b).val = true)
    {W : Type} [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : FiveOre K) (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K) (hCard : Fintype.card W = 9) : Nonempty (K ≃g o5Graph) := by
  have hOre := hK
  simp only [FiveOre, OreComposition, and_imp] at hOre
  obtain ⟨rows, hRows, e, adj⟩ := catalog W K hOre hMax hHigh
  have hSize : rows.size = 9 := by simpa using (Fintype.card_congr e).symm.trans hCard
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hRows
  rcases hRows with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((show ¬ (5 : Nat) = 9 by decide) hSize)
  · exact ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩
  · exact False.elim ((show ¬ (13 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (13 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (13 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (17 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (17 : Nat) = 9 by decide) hSize)
  · exact False.elim ((show ¬ (17 : Nat) = 9 by decide) hSize)

lemma critical_nine_is_o5 (h1 : DensityH1) (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (h9 : S.card = 9) (h19 : edgeCount J S ≤ 19)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v) : Nonempty (O5Copy J S) := by
  classical
  let K := J.induce (S : Set V)
  have hK9 : Fintype.card (S : Set V) = 9 := (Fintype.card_coe S).trans h9
  have hK19 : K.edgeSet.ncard ≤ 19 := by
    rw [← K.coe_edgeFinset,Set.ncard_coe_finset,← inducedEdgeCount]
    exact h19
  obtain ⟨hc,hm⟩ := criticalInduce hJ
  have hOre : FiveOre K := by
    by_contra hn
    have hh := h1 _ K hc hm hn
    omega
  have hD (v : (S : Set V)) : K.degree v ≤ 5 := by
    rw [inducedDegree]
    exact (s.critical_degrees hG hs hJ hJG hS v.property).2.2.2.1
  have hHigh : HighComponents K := by
    intro a b c ha hb hc hac hab hbc
    have a5 := (inducedDegree (J := J) S a).symm.trans ha
    have b5 := (inducedDegree (J := J) S b).symm.trans hb
    have c5 := (inducedDegree (J := J) S c).symm.trans hc
    obtain ⟨ar,an⟩ := (s.critical_degrees hG hs hJ hJG hS a.property).2.2.2.2.1 a5
    obtain ⟨br,_⟩ := (s.critical_degrees hG hs hJ hJG hS b.property).2.2.2.2.1 b5
    obtain ⟨cr,_⟩ := (s.critical_degrees hG hs hJ hJG hS c.property).2.2.2.2.1 c5
    have hab' : J.Adj a.val b.val := hab
    have hbc' : J.Adj b.val c.val := hbc
    have e1 := hShare _ _ (hS a.property) (hS b.property) ar br (hJG hab')
    have e2 := hShare _ _ (hS b.property) (hS c.property) br cr (hJG hbc')
    have cl := (State.l311 hG hs hJ hJG hS a.property ar).1
    have hg := cl _ (mem_filter.mpr ⟨hS a.property,ar,rfl⟩)
      _ (mem_filter.mpr ⟨hS c.property,cr,(e1.trans e2).symm⟩)
      (fun he => hac (Subtype.ext he))
    change J.Adj a.val c.val
    exact (mem_nb.mp (an.symm ▸ mem_nb.mpr ⟨hS c.property,hg⟩)).2
  obtain ⟨classify⟩ := (inferInstance : HasOreCatalog)
  obtain ⟨e⟩ := o5_of_catalog classify hOre hD hHigh hK9
  let f := e.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨BK.O5Copy.mk f ?_ (fun i j => e.symm.map_rel_iff)⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact (e.symm i).property
  · intro hv
    exact mem_map.mpr ⟨e ⟨v,hv⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)⟩

private lemma contactsCut {S A : Finset V} (hA : A ⊆ S) :
    (cutEdges J S A).card = contacts J A (S \ A) := by
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hA
  rw [← contact_edges_card (G := J) (disjoint_sdiff : Disjoint A (S \ A)),he]

private lemma crossingSymm {A B : Finset V} (hd : Disjoint A B) :
    cutEdges J (A ∪ B) A = cutEdges J (B ∪ A) B := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hu := fun a b => disjoint_left.mp hd (a : u ∈ A) (b : u ∈ B)
    have hv := fun a b => disjoint_left.mp hd (a : v ∈ A) (b : v ∈ B)
    simp only [mem_cutEdges,mem_union]
    tauto

private lemma cutContactLower {S A : Finset V} (hJ : Critical4 J S) (hA : A ⊆ S) :
    A.card * (5 - A.card) ≤ (cutEdges J S A).card := by
  rw [contactsCut hA,contacts]
  calc
    _ = ∑ _v ∈ A, (5 - A.card) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      have hd := hJ.min_degree (hA hv)
      rw [nb_split A S hA] at hd
      have hsub : nb J A v ⊆ A.erase v := fun _ hu =>
        mem_erase.mpr ⟨(mem_nb.mp hu).2.ne.symm,(mem_nb.mp hu).1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hv] at hc
      have hp := card_pos.mpr ⟨v,hv⟩
      omega

private lemma criticalPartFull {S A : Finset V} {x : V}
    (hJ : Critical4 J S) (hA : A ⊆ S) (hne : A.Nonempty) (hle : A.card ≤ 4)
    (hNx : (cutEdges J S A).card ≤ A.card + 2) :
    A.card = 4 := by
  have hh := cutContactLower hJ hA
  have hn := card_pos.mpr hne
  interval_cases h : A.card <;> omega

set_option maxHeartbeats 1000000 in
private lemma criticalTwoPacks {W S : Finset V} {x : V} {A B : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hSW : S.erase x ⊆ W) (hxW : x ∉ W) (hx : x ∈ S)
    (h5 : (nb J S x).card = 5)
    (hp : Packing G W {A,B}) (hAB : A ≠ B)
    (ha : (S ∩ A).Nonempty) (hb : (S ∩ B).Nonempty)
    (hcov : S.erase x ⊆ A ∪ B)
    (hE : (packingCrossEdges G W {A,B}).card ≤ 2) :
    S.erase x = A ∪ B ∧ S.card = 9 ∧ edgeCount J S ≤ 19 ∧
      (cutEdges J (A ∪ B) A).card = 2 := by
  let A' := S ∩ A
  let B' := S ∩ B
  have hAp : A ∈ ({A,B} : Finset (Finset V)) := mem_insert_self _ _
  have hBp : B ∈ ({A,B} : Finset (Finset V)) := mem_insert_of_mem (mem_singleton_self _)
  have hA4 := (hp.blocks A hAp).2
  have hB4 := (hp.blocks B hBp).2
  have hAW := hp.inside A hAp
  have hBW := hp.inside B hBp
  have hxA : x ∉ A := fun he => hxW (hAW he)
  have hxB : x ∉ B := fun he => hxW (hBW he)
  have hd := hp.disjoint A hAp B hBp hAB
  have hd' : Disjoint A' B' := hd.mono inter_subset_right inter_subset_right
  have hCov' : A' ∪ B' = S.erase x := by
    ext v
    simp only [A',B',mem_erase,mem_union,mem_inter]
    have hL := fun h => (mem_union.mp (hcov (mem_erase.mpr h)) : v ∈ A ∨ v ∈ B)
    have hLA : v ∈ A → v ≠ x := fun h e => hxA (e ▸ h)
    have hLB : v ∈ B → v ≠ x := fun h e => hxB (e ▸ h)
    tauto
  have cutBound {D : Finset V} (hDP : D ∈ ({A,B} : Finset (Finset V))) :
      (cutEdges J S (S ∩ D)).card ≤ (S ∩ D).card + 2 := by
    let E := packingCrossEdges G W {A,B}
    let X := (nb J (S ∩ D) x).image (Sym2.mk x)
    have hsub : cutEdges J S (S ∩ D) ⊆ E ∪ X := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
        have hxD : x ∉ S ∩ D := fun hxD =>
          hxW (hp.inside D hDP (mem_inter.mp hxD).2)
        by_cases hux : u = x
        · subst u
          exact mem_union_right _ (mem_image.mpr ⟨v,mem_nb.mpr
            ⟨(hSep.resolve_left (fun h => hxD h.1)).1,hAdj⟩,rfl⟩)
        by_cases hvx : v = x
        · subst v
          exact mem_union_right _ (mem_image.mpr ⟨u,mem_nb.mpr
            ⟨(hSep.resolve_right (fun h => hxD h.1)).1,hAdj.symm⟩,Sym2.eq_swap⟩)
        apply mem_union_left
        apply (crossMem_iff hp).mpr
        refine ⟨hJG hAdj,hSW (mem_erase.mpr ⟨hux,hu⟩),hSW (mem_erase.mpr ⟨hvx,hv⟩),D,hDP,?_⟩
        simp only [mem_inter] at hSep
        tauto
    have ht := (card_le_card hsub).trans (card_union_le _ _)
    have hxX : X.card ≤ (S ∩ D).card := card_image_le.trans (card_le_card (nb_sub _ _))
    change E.card ≤ 2 at hE
    omega
  have hA'4 : A'.card = 4 := criticalPartFull (x := x) hJ inter_subset_left ha
    ((card_le_card (inter_subset_right : A' ⊆ A)).trans hA4.le) (cutBound hAp)
  have hB'4 : B'.card = 4 := criticalPartFull (x := x) hJ inter_subset_left hb
    ((card_le_card (inter_subset_right : B' ⊆ B)).trans hB4.le) (cutBound hBp)
  have heA : A' = A := eq_of_subset_of_card_le inter_subset_right (hA4.trans hA'4.symm).le
  have heB : B' = B := eq_of_subset_of_card_le inter_subset_right (hB4.trans hB'4.symm).le
  rw [heA,heB] at hCov'
  have h9 : S.card = 9 := by
    have he := congrArg card hCov'
    rw [card_union_of_disjoint hd,hA4,hB4,card_erase_of_mem hx] at he
    omega
  have hcross : cutEdges J (A ∪ B) A ⊆ packingCrossEdges G W {A,B} := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
      exact (crossMem_iff hp).mpr ⟨hJG hAdj,union_subset hAW hBW hu,
        union_subset hAW hBW hv,A,hAp,hSep⟩
  have hCrossLe := (card_le_card hcross).trans hE
  have hCrossCnt : contacts J A B = (cutEdges J (A ∪ B) A).card :=
    (contact_edges_card hd).symm
  have hCrossCnt' : contacts J B A = (cutEdges J (A ∪ B) A).card :=
    (contact_edges_card hd.symm).symm.trans (congrArg card (crossingSymm hd).symm)
  have edgesLe (D : Finset V) (hDP : D ∈ ({A,B} : Finset (Finset V))) :
      edgeCount J D ≤ 6 := by
    have he := card_le_card (s := inducedEdges J D) (t := inducedEdges G D) (by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,hu,hv⟩ := mem_inducedEdges.mp he
        exact mem_inducedEdges.mpr ⟨hJG hAdj,hu,hv⟩)
    change edgeCount J D ≤ edgeCount G D at he
    rw [edgeCount_clique (hp.blocks D hDP).1,(hp.blocks D hDP).2] at he
    exact he
  have h19 : edgeCount J S ≤ 19 := by
    rw [edgeCount_erase (G := J) S x hx,← hCov',edgeCount_split hd,h5,hCrossCnt]
    have := edgesLe A hAp
    have := edgesLe B hBp
    omega
  have hAS : A ⊆ S := heA ▸ inter_subset_left
  have hBS : B ⊆ S := heB ▸ inter_subset_left
  have hAcut := hJ.cut_ge_four hAS (heA ▸ ha) (fun he => hxA (he.symm ▸ hx))
  have hBcut := hJ.cut_ge_four hBS (heB ▸ hb) (fun he => hxB (he.symm ▸ hx))
  have hSA : S \ A = insert x B := by
    ext v
    have he : v ∈ S.erase x ↔ v ∈ A ∪ B := hCov'.symm ▸ Iff.rfl
    simp only [mem_erase,mem_union] at he
    simp only [mem_sdiff,mem_insert]
    have := fun (hv : v = x) => hv.symm ▸ hx
    have := fun (hv : v = x) => fun (ha : v ∈ A) => hxA (hv ▸ ha)
    have := fun (hb : v ∈ B) => disjoint_left.mp hd.symm hb
    tauto
  have hSB : S \ B = insert x A := by
    ext v
    have he : v ∈ S.erase x ↔ v ∈ A ∪ B := hCov'.symm ▸ Iff.rfl
    simp only [mem_erase,mem_union] at he
    simp only [mem_sdiff,mem_insert]
    have := fun (hv : v = x) => hv.symm ▸ hx
    have := fun (hv : v = x) => fun (hb : v ∈ B) => hxB (hv ▸ hb)
    have := fun (ha : v ∈ A) => disjoint_left.mp hd ha
    tauto
  have contactsHigh {D E : Finset V} (hn : x ∉ E) :
      contacts J D (insert x E) = contacts J D E + (nb J D x).card := by
    unfold contacts
    -- Split the neighbor count at the one extra vertex.
    have eq (v : V) : (nb J (insert x E) v).card =
        (nb J E v).card + if J.Adj x v then 1 else 0 := by
      by_cases he : J.Adj x v
      · have hEq : nb J (insert x E) v = insert x (nb J E v) := by
          ext w
          simp only [mem_nb,mem_insert]
          constructor
          · rintro ⟨rfl | hw,ha⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw,ha⟩
          · rintro (rfl | ⟨hw,ha⟩)
            · exact ⟨Or.inl rfl,he.symm⟩
            · exact ⟨Or.inr hw,ha⟩
        rw [hEq,card_insert_of_notMem (fun hx => hn (mem_nb.mp hx).1),if_pos he]
      · have hEq : nb J (insert x E) v = nb J E v := by
          ext w
          simp only [mem_nb,mem_insert]
          constructor
          · rintro ⟨rfl | hw,ha⟩
            · exact (he ha.symm).elim
            · exact ⟨hw,ha⟩
          · exact fun ⟨hw,ha⟩ => ⟨Or.inr hw,ha⟩
        simp [hEq,he]
    simp_rw [eq]
    rw [sum_add_distrib]
    congr 1
    rw [← sum_filter, sum_const_nat (fun _ _ => rfl),Nat.mul_one]
    rfl
  rw [contactsCut hAS, hSA,contactsHigh hxB,hCrossCnt] at hAcut
  rw [contactsCut hBS, hSB,contactsHigh hxA,hCrossCnt'] at hBcut
  have hdeg : (nb J A x).card + (nb J B x).card = 5 := by
    rw [← card_union_of_disjoint (hd.mono (nb_sub _ _) (nb_sub _ _))]
    have hh : nb J A x ∪ nb J B x = nb J S x := by
      ext v
      simp only [mem_union,mem_nb]
      have hh : v ∈ A ∪ B ↔ v ∈ S.erase x := hCov' ▸ Iff.rfl
      simp only [mem_union,mem_erase] at hh
      exact ⟨fun he => ⟨(hh.mp (he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))).2,
        he.elim And.right And.right⟩,
        fun ⟨hv,hxv⟩ => (hh.mpr ⟨hxv.ne.symm,hv⟩).elim
          (fun ha => Or.inl ⟨ha,hxv⟩) (fun hb => Or.inr ⟨hb,hxv⟩)⟩
    rwa [hh]
  exact ⟨hCov'.symm,h9,h19,by omega⟩

set_option maxHeartbeats 1000000 in
private lemma saturatedRedPair {Y S : Finset V} {x : V} {A B : Finset V}
    (hJG : J ≤ G) (hS : S ⊆ ordinary G Y) (hx : x ∈ S)
    (hNx : nb G (ordinary G Y) x = nb J S x)
    (hCov : S.erase x = A ∪ B) (hAB : A ≠ B)
    (hA : A ∈ red G ((ordinary G Y).erase x))
    (hB : B ∈ red G ((ordinary G Y).erase x))
    (h2 : (cutEdges J (A ∪ B) A).card = 2) :
    red G ((ordinary G Y).erase x) = {A,B} ∧
      Anticomplete G S (ordinary G Y \ S) := by
  let W := ordinary G Y
  let Z := W.erase x
  let P := red G Z
  let E := packingCrossEdges G Z P
  let C := cutEdges J (A ∪ B) A
  let T : Finset (Finset V) := {A,B}
  let O := P \ T
  have hp := red_packing (G := G) Z
  have hTZ : T ⊆ P := by
    intro D hD
    rcases eq_or_of_mem_pair hD with rfl | rfl
    · exact hA
    · exact hB
  have hd := hp.disjoint _ hA _ hB hAB
  have hSub : A ∪ B ⊆ Z := union_subset (hp.inside A hA) (hp.inside B hB)
  have hC : C ⊆ E := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨he,⟨hu,hv⟩,hs⟩ := mem_cutEdges.mp he
      exact (crossMem_iff hp).mpr ⟨hJG he,hSub hu,hSub hv,A,hA,hs⟩
  have hE : E.card ≤ P.card := by
    have hval := packing_value_balance hp
    have hmax := red_maximizes (G := G) Z
    have hle := edgeCount_le_alpha (G := G) Z
    change packValue G Z P + E.card = edgeCount G Z + P.card at hval
    change packValue G Z P = alpha G Z at hmax
    omega
  have hOempty : O = ∅ := by
    by_contra hn
    have hOp := hp.sub (sdiff_subset : O ⊆ P)
    have hOw := hOp.mono_set (erase_subset _ _)
    let K := packingCrossEdges G W O
    have hgt : O.card < K.card := ordinary_cross_gt hOw (nonempty_iff_ne_empty.mpr hn)
    have hOC : Disjoint K C := by
      apply disjoint_left.mpr
      intro e he hc
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨_,_,_,D,hD,hs⟩ := (crossMem_iff hOw).mp he
        obtain ⟨_,⟨hu,hv⟩,_⟩ := mem_cutEdges.mp hc
        have hno (a : V) (ha : a ∈ A ∪ B) (haD : a ∈ D) : False := by
          rcases mem_union.mp ha with ha | ha
          · exact disjoint_left.mp (hp.disjoint _ (mem_sdiff.mp hD).1 _ hA
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_self _ _))) haD ha
          · exact disjoint_left.mp (hp.disjoint _ (mem_sdiff.mp hD).1 _ hB
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))) haD ha
        exact hs.elim (fun h => hno _ hu h.1) (fun h => hno _ hv h.1)
    have hK : K ⊆ E := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,hu,hv,D,hD,hSep⟩ := (crossMem_iff hOw).mp he
        have hD' := (mem_sdiff.mp hD).1
        have hnotX {a b : V} (ha : a ∈ D) (hEdge : G.Adj a b) : b ≠ x := by
          intro heq
          have hna : a ∈ S := (mem_nb.mp (hNx ▸
            mem_nb.mpr ⟨hOw.inside _ hD ha,(heq ▸ hEdge).symm⟩)).1
          have hna' : a ∈ A ∪ B := hCov ▸ mem_erase.mpr
            ⟨(mem_erase.mp (hOp.inside _ hD ha)).1,hna⟩
          rcases mem_union.mp hna' with ha' | ha'
          · exact disjoint_left.mp (hp.disjoint _ hD' _ hA
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_self _ _))) ha ha'
          · exact disjoint_left.mp (hp.disjoint _ hD' _ hB
              (fun eq => (mem_sdiff.mp hD).2 (eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)))) ha ha'
        refine (crossMem_iff hp).mpr ⟨hAdj,?_,?_,D,hD',hSep⟩
        · exact hSep.elim (fun h => hOp.inside _ hD h.1)
            (fun h => mem_erase.mpr ⟨hnotX h.1 hAdj.symm,hu⟩)
        · exact hSep.elim (fun h => mem_erase.mpr ⟨hnotX h.1 hAdj,hv⟩)
            (fun h => hOp.inside _ hD h.1)
    have htotal := card_le_card (union_subset hK hC)
    rw [card_union_of_disjoint hOC] at htotal
    have hparts := card_sdiff_add_card_eq_card hTZ
    change O.card + T.card = P.card at hparts
    have hTc : T.card = 2 := card_pair hAB
    change C.card = 2 at h2
    omega
  have hP : P = T := Subset.antisymm (sdiff_eq_empty_iff_subset.mp hOempty) hTZ
  have hCE : E = C := by
    apply (eq_of_subset_of_card_le hC _).symm
    rw [hP,show T.card = 2 from card_pair hAB] at hE
    exact hE.trans h2.ge
  refine ⟨hP,?_⟩
  intro u hu v hv huv
  obtain ⟨hvW,hvS⟩ := mem_sdiff.mp hv
  by_cases hux : u = x
  · subst u
    exact hvS (mem_nb.mp (hNx ▸ mem_nb.mpr ⟨hvW,huv⟩)).1
  have hu' : u ∈ A ∪ B := hCov ▸ mem_erase.mpr ⟨hux,hu⟩
  have hv' : v ∉ A ∪ B := fun he => hvS (mem_of_mem_erase (hCov.symm ▸ he))
  have hvZ : v ∈ Z := mem_erase.mpr ⟨fun he => hvS (he.symm ▸ hx),hvW⟩
  have he : s(u,v) ∈ E := by
    rcases mem_union.mp hu' with huA | huB
    · exact crossMem hp hA huA hvZ (fun he => hv' (mem_union_left _ he)) huv
    · exact crossMem hp hB huB hvZ (fun he => hv' (mem_union_right _ he)) huv
  have he' := hCE ▸ he
  exact hv' (mem_cutEdges.mp he').2.1.2

theorem l66_necessity (h1 : DensityH1) (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v)
    (hNew : red G (s.left.erase x) ≠ red G s.left) :
    IsolatedO5 G s.left S := by
  let W := ordinary G s.left
  let Z := W.erase x
  let P := red G Z
  let T := P.filter fun A => (S ∩ A).Nonempty
  have hOrd := hJ.subset_ordinary hJG hS
  have hxO := hOrd hx
  have hPne : P.Nonempty := by
    by_contra hn
    have hr := l66_preserve hxO
    change red G (s.left.erase x) = red G s.left ∪ P at hr
    rw [not_nonempty_iff_eq_empty.mp hn,union_empty] at hr
    exact hNew hr
  have hSize : 5 < S.card := by
    have he := card_le_card (s := nb J S x) (t := S.erase x)
      (fun _ hv => mem_erase.mpr ⟨(mem_nb.mp hv).2.ne.symm,(mem_nb.mp hv).1⟩)
    rw [h5,card_erase_of_mem hx] at he
    omega
  obtain ⟨rx,nh⟩ := (s.critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 h5
  have hNx := (State.releasable_support hG hs (hS hx) rx).2.1.symm.trans nh.symm
  obtain ⟨hT2,hCov⟩ := criticalDeletionPartition hJ hJG hOrd hx h5 hSize hNx hPne
  change T.card = 2 at hT2
  change S.erase x ⊆ covered T at hCov
  obtain ⟨A,B,hAB,hT⟩ := card_eq_two.mp hT2
  have hTA : A ∈ T := hT.symm ▸ mem_insert_self _ _
  have hTB : B ∈ T := hT.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hAP := (mem_filter.mp hTA).1
  have hBP := (mem_filter.mp hTB).1
  have htp : T ⊆ P := filter_subset _ _
  have hp := red_packing (G := G) Z
  have hPT := hp.sub htp
  let U := unpacked Z (P \ T)
  have hSZ : S.erase x ⊆ U := by
    intro v hv
    obtain ⟨hvx,hvS⟩ := mem_erase.mp hv
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hvx,hOrd hvS⟩,?_⟩
    rintro he
    obtain ⟨D,hD,hvD⟩ := mem_covered.mp he
    exact (mem_sdiff.mp hD).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp hD).1,⟨v,mem_inter.mpr ⟨hvS,hvD⟩⟩⟩)
  have hRes : P \ (P \ T) = T := by
    ext v
    simp only [mem_sdiff]
    exact ⟨by tauto,fun hv => ⟨htp hv,fun he => he.2 hv⟩⟩
  have hU : Packing G U T := by
    rw [← hRes]
    exact hp.residual sdiff_subset
  have hCross := selectedCrossBound (feasible_of_maximizing hp (red_maximizes (G := G) Z)) htp
  change (packingCrossEdges G U T).card ≤ T.card at hCross
  have hCover : S.erase x ⊆ A ∪ B := by
    rw [hT] at hCov
    simpa [covered] using hCov
  have hUn : x ∉ U := fun hn => notMem_erase _ _ (mem_sdiff.mp hn).1
  rw [hT] at hU hCross
  rw [card_pair hAB] at hCross
  obtain ⟨hSAB,h9,h19,h2⟩ := criticalTwoPacks hJ hJG hSZ hUn hx h5 hU hAB
    (mem_filter.mp hTA).2 (mem_filter.mp hTB).2 hCover hCross
  obtain ⟨e⟩ := critical_nine_is_o5 h1 hG hs hJ hJG hS h9 h19 hShare
  have hind := l64_induced hG hs hJ hJG hS e hShare
  have eG : O5Copy G S :=
    (BK.O5Copy.mk ((BK.O5Copy.vertices e)) ((BK.O5Copy.vertexSet e)) (fun i j => (hind _ (e.mem i) _ (e.mem j)).trans ((BK.O5Copy.adj e) i j)))
  exact ⟨hOrd,⟨eG⟩,(saturatedRedPair hJG hOrd hx hNx hSAB hAB hAP hBP h2).2⟩

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma replacementInfo (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (h : s.DirectReplacement t x y) :
    t.left = insert y (s.left.erase x) ∧ t.right = insert x (s.right.erase y) ∧
      y ∈ s.right ∧ t.Primary ∧ t.ReleasableLeft y ∧ y ∈ t.left := by
  obtain ⟨r, he, hv, ho, ht⟩ := h.exchange
  have hy : y ∈ s.right := he.occupied
  have hne : x ≠ y := fun e => disjoint_left.mp s.sepSides h.occupied (e.symm ▸ hy)
  have hl : t.left = insert y (s.left.erase x) := by
    rw [ht]
    change insert y r.right = _
    rw [he.right_eq]
    rfl
  have hr : t.right = insert x (s.right.erase y) := by
    rw [ht]
    change r.left = _
    rw [he.left_eq]
    change (insert x s.right).erase y = _
    ext a
    simp only [mem_insert,mem_erase]
    exact ⟨fun ⟨hn,ha⟩ => ha.imp id (fun ha => ⟨hn,ha⟩),
      fun h' => h'.elim (fun e => ⟨fun e' => hne (e.symm.trans e'),Or.inl e⟩)
        (fun ⟨hn,ha⟩ => ⟨hn,Or.inr ha⟩)⟩
  have hp := primary_swap (primary_vacate hs h.occupied h.releasable)
  have hprim := primary_swap (he.primary hp)
  have hfill := open_fill hG hprim hv ho
  have htp : t.Primary := ht.symm ▸ hfill.2.2
  have hn : y ∉ r.swap.left := fun h => disjoint_left.mp r.swap.sepLeft h hv
  have hval := le_antisymm (hprim t) (htp r.swap)
  conv at hval => rhs; rw [ht]
  change alpha G r.swap.left + alpha G r.swap.right + 5 * r.swap.vacancies.card =
    alpha G (insert y r.swap.left) + alpha G r.swap.right + 5 * (r.swap.vacancies.erase y).card at hval
  rw [card_erase_of_mem hv] at hval
  have hpos := card_pos.mpr ⟨y,hv⟩
  have hRel : t.ReleasableLeft y := by
    rw [ht]
    change (alpha G (insert y r.swap.left) : ℤ) - alpha G ((insert y r.swap.left).erase y) = 5
    rw [erase_insert hn]
    omega
  exact ⟨hl,hr,hy,htp,hRel,hl.symm ▸ mem_insert_self _ _⟩

private lemma redSupport (hG : Host G) {s : State G} (hs : s.Primary) {x : V}
    (hxX : x ∈ s.left) (hx : s.ReleasableLeft x) : nb G s.right x ∈ red G s.right := by
  let p := (s.vacateLeft hxX).swap
  have hp := primary_swap (primary_vacate hs hxX hx)
  have hxv : x ∈ p.vacancies := mem_insert_self _ _
  have hQ := (releasable_support hG hs hxX hx).2.2.2.1
  have hn : x ∉ nb G s.right x := fun h => (mem_nb.mp h).2.ne rfl
  have hf : Five G (insert x (nb G s.right x)) :=
    ⟨hQ.1.insert (fun _ hv _ => (mem_nb.mp hv).2),by rw [card_insert_of_notMem hn,hQ.2]⟩
  have ht := (l34_four hG hp hxv hf (insert_subset_insert _ (nb_sub _ _)) hQ.2).2.1
  rwa [erase_insert hn] at ht

private lemma redResidual {Y : Finset V} {Q : Finset (Finset V)} (hQ : Q ⊆ red G Y) :
    red G Y = Q ∪ red G (unpacked Y Q) := by
  let D := red G Y \ Q
  have hR := red_packing (G := G) Y
  have hD := hR.residual hQ
  have he : Q ∪ D = red G Y := union_sdiff_of_subset hQ
  have h1 := ((hR.sub hQ).union_residual hD).2
  rw [he,red_maximizes] at h1
  have h2 := (hR.sub hQ).union_residual (red_packing (G := G) (unpacked Y Q))
  rw [red_maximizes] at h2
  have hle := packValue_le_alpha h2.1
  rw [h2.2,h1] at hle
  change alpha G (unpacked Y Q) + 7 * Q.card ≤ packValue G (unpacked Y Q) D + 7 * Q.card at hle
  have heD : packValue G (unpacked Y Q) D = alpha G (unpacked Y Q) :=
    le_antisymm (packValue_le_alpha hD) (by omega)
  have heA : alpha G Y = alpha G (unpacked Y Q) + 7 * Q.card := by rw [h1,heD]
  have hh := (feasible_of_maximizing h2.1 (h2.2.trans heA.symm)).subset_red
  have hh' := (feasible_of_maximizing hD heD).subset_red
  exact Subset.antisymm (he ▸ union_subset_union Subset.rfl hh') hh

lemma replacement_opposite (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (h : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x) :
    ordinary G t.right = ordinary G s.right ∧
      (red G t.right).card = (red G s.right).card := by
  obtain ⟨hl,hr,hy,htp,hRel,hyL⟩ := replacementInfo hG hs h
  let Q := nb G s.right x
  let Q' := nb G t.right y
  have hQ := (releasable_support hG hs h.occupied h.releasable).2.2.2.1
  have hQ' := (releasable_support hG htp hyL hRel).2.2.2.1
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hQeq : Q' = insert x (Q.erase y) := by
    apply (eq_of_subset_of_card_le _ (show (nb G t.right y).card ≤
      (insert x (Q.erase y)).card by
      rw [hQ'.2,card_insert_of_notMem (fun h => hxQ (mem_of_mem_erase h)),
        card_erase_of_mem hyQ,hQ.2])).symm
    intro a ha
    rw [hr]
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_nb.mpr ⟨mem_insert_self _ _,(mem_nb.mp hyQ).2.symm⟩
    · obtain ⟨hay,haQ⟩ := mem_erase.mp ha
      exact mem_nb.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hay,(mem_nb.mp haQ).1⟩),
        hQ.1 _ hyQ _ haQ hay.symm⟩
  have hUn : t.right \ Q' = s.right \ Q := by
    rw [hr,hQeq]
    ext v
    simp only [mem_sdiff,mem_insert,mem_erase]
    have hh : v = y → v ∈ Q := fun e => e.symm ▸ hyQ
    have hxs : v ∈ s.right → v ≠ x :=
      fun hv he => disjoint_left.mp s.sepSides h.occupied (he ▸ hv)
    tauto
  have hOld : red G s.right = insert Q (red G (s.right \ Q)) := by
    simpa [unpacked,covered] using
      redResidual (singleton_subset_iff.mpr (redSupport hG hs h.occupied h.releasable))
  have hNew : red G t.right = insert Q' (red G (s.right \ Q)) := by
    rw [← hUn]
    simpa [unpacked,covered] using redResidual (singleton_subset_iff.mpr (redSupport hG htp hyL hRel))
  have hcov {P : Finset (Finset V)} {B : Finset V} {v : V} :
      v ∈ covered (insert B P) ↔ v ∈ B ∨ v ∈ covered P := by
    simp only [mem_covered,mem_insert]
    constructor
    · rintro ⟨D,rfl | hD,hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨D,hD,hv⟩
    · rintro (hv | ⟨D,hD,hv⟩)
      · exact ⟨B,Or.inl rfl,hv⟩
      · exact ⟨D,Or.inr hD,hv⟩
  have hNo {Y B : Finset V} (hB : Pack G B) : B ∉ red G (Y \ B) := by
    intro he
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by rw [hB.2]; decide)
    exact (mem_sdiff.mp ((red_packing (G := G) (Y \ B)).inside _ he hb)).2 hb
  constructor
  · unfold ordinary unpacked
    rw [hOld,hNew]
    ext v
    simp only [mem_sdiff,hcov]
    have he := congrArg (v ∈ ·) hUn
    simp only [mem_sdiff] at he
    tauto
  · rw [hOld,hNew,card_insert_of_notMem (hNo hQ),
      card_insert_of_notMem (show Q' ∉ red G (s.right \ Q) from hUn ▸ hNo hQ')]

lemma IsolatedO5.erase_of_notMem {Y S : Finset V} {y : V}
    (h : IsolatedO5 G Y S) (hy : y ∈ ordinary G Y) (hn : y ∉ S) :
    IsolatedO5 G (Y.erase y) S := by
  obtain ⟨hS,⟨e⟩,hAnt⟩ := h
  have hSY : S ⊆ Y.erase y := fun _ hv =>
    mem_erase.mpr ⟨fun he => hn (he ▸ hv),(mem_sdiff.mp (hS hv)).1⟩
  refine ⟨e.critical.subset_ordinary le_rfl hSY,⟨e⟩,?_⟩
  intro u hu v hv huv
  have hr := l66_preserve hy
  obtain ⟨hvO,hvS⟩ := mem_sdiff.mp hv
  obtain ⟨hvY,hvR⟩ := mem_sdiff.mp hvO
  rw [hr] at hvR
  exact hAnt u hu v (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_of_mem_erase hvY,fun he =>
      hvR (covered_mono (subset_union_left (s₂ := red G ((ordinary G Y).erase y))) he)⟩,hvS⟩) huv

private lemma isolatedCount_eq_zero {Y : Finset V} :
    isolatedO5Count G Y = 0 ↔ ∀ C, ¬ IsolatedO5 G Y C := by
  classical
  unfold isolatedO5Count
  rw [card_eq_zero]
  simp

private lemma ordinaryMap {Y Z : Finset V} (hZY : Z ⊆ Y) (hR : red G Y ⊆ red G Z) :
    ordinary G Z ⊆ ordinary G Y :=
  fun _ hv => mem_sdiff.mpr ⟨hZY (mem_sdiff.mp hv).1,fun hc =>
    (mem_sdiff.mp hv).2 (covered_mono hR hc)⟩

private lemma IsolatedO5.high_cover {Y C : Finset V} (hC : IsolatedO5 G Y C)
    (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2) :
    C.erase ((BK.O5Copy.vertices e) i) ⊆ covered (red G (Y.erase ((BK.O5Copy.vertices e) i))) := by
  have hRem : o5LeftRemnant i ∪ o5RightRemnant = univ.erase i := by
    have hh : ∀ j : Fin 9, j.val < 2 →
        o5LeftRemnant j ∪ o5RightRemnant = univ.erase j := by decide
    exact hh i hi
  have heq : (o5LeftRemnant i).map (BK.O5Copy.vertices e) ∪ o5RightRemnant.map (BK.O5Copy.vertices e) =
      C.erase ((BK.O5Copy.vertices e) i) := by
    rw [← map_union,hRem,map_erase,(BK.O5Copy.vertexSet e)]
  rw [l66_of_isolated hC e i hi,← heq]
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · exact mem_covered.mpr ⟨_,mem_union_right _ (mem_insert_self _ _),hv⟩
  · exact mem_covered.mpr ⟨_,mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)),hv⟩

theorem l67_preservation_of_zero (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (K : MarkIndexing F M)
    {H : Bool → Finset V} {root base s t : State G}
    (hs : K.ReducedState H root base s) (ht : K.BalancedState H root base t)
    (hzero : s.isolatedO5Total = 0)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x y : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v)
    (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hContact : ∃ v ∈ (ordinary G s.left).erase x, G.Adj y v) :
    K.ReducedState H root base t ∧ red G t.left = red G s.left := by
  have hP := F.primary s hs.1.1.1
  obtain ⟨htL,_,hyR,htP,hyRel,hyL⟩ := replacementInfo hG hP hd
  have ⟨hRO,hRR⟩ := replacement_opposite hG hP hd hyQ
  have hRCount : isolatedO5Count G t.right = isolatedO5Count G s.right := by
    unfold isolatedO5Count
    congr 1
    ext C
    simp only [mem_filter,mem_univ,true_and,IsolatedO5,hRO]
  have hSL : isolatedO5Count G s.left = 0 := by
    unfold State.isolatedO5Total at hzero
    omega
  have hSR : isolatedO5Count G s.right = 0 := by
    unfold State.isolatedO5Total at hzero
    omega
  have hNone := (isolatedCount_eq_zero (G := G)).mp hSL
  have hRold : red G (s.left.erase x) = red G s.left := by
    by_contra hne
    exact hNone S (l66_necessity h1 hG hP hJ hJG hS hx h5 hShare hne)
  have hOrdEq : ordinary G (s.left.erase x) = (ordinary G s.left).erase x := by
    ext v
    simp only [ordinary,unpacked,hRold,mem_sdiff,mem_erase]
    tauto
  have hyOld : y ∉ s.left.erase x := fun hm =>
    disjoint_left.mp s.sepSides (mem_of_mem_erase hm) hyR
  have hMid : t.left.erase y = s.left.erase x := by rw [htL,erase_insert hyOld]
  have hyOrd := (releasable_support hG htP hyL hyRel).1
  have hRA : red G t.left ⊆ red G (t.left.erase y) := by
    rw [l66_preserve hyOrd]
    exact subset_union_left
  have hTnone (C : Finset V) : ¬ IsolatedO5 G t.left C := by
    intro hC
    by_cases hyC : y ∈ C
    swap
    · have hIC := hC.erase_of_notMem hyOrd hyC
      rw [hMid] at hIC
      exact hNone C (l66_no_new_when_unchanged hG hP hJ hJG hS hx h5 hShare hRold hIC)
    obtain ⟨e⟩ := hC.2.1
    obtain ⟨i,hei⟩ := e.exists_vertex hyC
    have hNeighbors : nb G (ordinary G t.left) y ⊆ C := by
      intro v hv
      by_contra hn
      obtain ⟨hvO,hAdj⟩ := mem_nb.mp hv
      exact hC.2.2 y hyC v (mem_sdiff.mpr ⟨hvO,hn⟩) hAdj
    have hNbC : nb G C y = nb G (ordinary G t.left) y := by
      refine Subset.antisymm (nb_mono hC.1 y) ?_
      intro v hv
      exact mem_nb.mpr ⟨hNeighbors hv,(mem_nb.mp hv).2⟩
    have hi5 : (nb G C ((BK.O5Copy.vertices e) i)).card = 5 := by
      rw [hei,hNbC,← (releasable_support hG htP hyL hyRel).2.1]
      exact (releasable_support hG htP hyL hyRel).2.2.1
    have hi : i.val < 2 := by
      rw [e.degree] at hi5
      split at hi5 <;> omega
    have hCover := hC.high_cover e i hi
    rw [hei,hMid] at hCover
    obtain ⟨v,hv,hvAdj⟩ := hContact
    have hvMid : v ∈ ordinary G (t.left.erase y) := by rwa [hMid,hOrdEq]
    have hvOrd : v ∈ ordinary G t.left :=
      ordinaryMap (erase_subset _ _) hRA hvMid
    have hvC := hNeighbors (mem_nb.mpr ⟨hvOrd,hvAdj⟩)
    exact (mem_sdiff.mp (hMid ▸ hvMid)).2 (hCover (mem_erase.mpr ⟨hvAdj.ne.symm,hvC⟩))
  have hT0 := (isolatedCount_eq_zero (G := G)).mpr hTnone
  have he : t.isolatedO5Total = s.isolatedO5Total := by
    unfold State.isolatedO5Total
    rw [hT0,hRCount,hSL]
  rw [hMid,hRold] at hRA
  have hlt := hs.2.2 t ht he
  have hcard : (red G s.left).card ≤ (red G t.left).card := by
    unfold State.redTotal at hlt
    omega
  have heR := eq_of_subset_of_card_le hRA hcard
  refine ⟨⟨ht,fun u hu => he.symm ▸ hs.2.1 u hu,?_⟩,heR⟩
  intro u hu huEq
  have hEq : t.redTotal = s.redTotal := by unfold State.redTotal; rw [heR,hRR]
  exact hEq.symm ▸ hs.2.2 u hu (huEq.trans he)

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace DeletionPair

variable {Z C C' : Finset V} {x y : V}

end DeletionPair

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace O5Copy

end O5Copy

namespace O5Dynamics

end O5Dynamics

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK



end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R2.H2 := by
  intro V _ _ G _ catalog J _
  exact BK.l67_preservation_of_zero

