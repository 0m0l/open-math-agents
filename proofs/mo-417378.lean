import OMAStatements.S_mo_417378
import Mathlib

-- Assembled from reduction mo-417378.R2 (@bigdegenenergy) and its step proofs:
-- R2.H1 and R2.H3 (merged), R2.H2 (@apullin, PR #327677).

section PartR2

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_417378_R2

open OMA.S_mo_417378 (HasPlanarDrawing HasTriangularFaceList edges cutSize)
open scoped BigOperators

private theorem two_color_indicators (a b : Fin 3) : a ≠ b →
    (∑ i : Fin 3, if decide (a = i) ≠ decide (b = i) then (1 : ℕ) else 0) = 2 := by
  fin_cases a <;> fin_cases b <;> decide

/-- For three colors, the three cuts isolating one color count each edge twice. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Colorable 3 →
    ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side

/-- The remaining lower-bound case: planar graphs without a three-coloring. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G → ¬ G.Colorable 3 →
    ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side

/-- The upper bound from triangular face incidences, independent of the drawing. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasTriangularFaceList G →
    ∀ side : Fin n → Bool, 3 * cutSize G side ≤ 2 * (edges G).card

theorem threeColorable_lower : H1 := by
  classical
  intro n G hColor
  obtain ⟨c⟩ := hColor
  let s (i : Fin 3) (v : Fin n) : Bool := decide (c v = i)
  have hcount : (∑ i : Fin 3, cutSize G (s i)) = 2 * (edges G).card := by
    calc
      (∑ i : Fin 3, cutSize G (s i)) =
          ∑ i : Fin 3, ∑ e ∈ edges G, if s i e.1 ≠ s i e.2 then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_boole (R := ℕ) (fun e => s i e.1 ≠ s i e.2) (edges G)).symm
      _ = ∑ e ∈ edges G, ∑ i : Fin 3, if s i e.1 ≠ s i e.2 then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ _e ∈ edges G, (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e he
        have hAdj : G.Adj e.1 e.2 := ((Finset.mem_filter.mp he).2).2
        exact two_color_indicators (c e.1) (c e.2) (c.valid hAdj)
      _ = 2 * (edges G).card := by simp [mul_comm]
  by_contra! h
  rw [Fin.sum_univ_three] at hcount
  have h0 := h (s 0)
  have h1 := h (s 1)
  have h2 := h (s 2)
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_417378.main := by
  intro h₁ h₂ h₃ n G planar
  have lower : ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side := by
    by_cases hc : G.Colorable 3
    · exact h₁ n G hc
    · exact h₂ n G planar hc
  refine ⟨lower, ?_⟩
  intro faces
  have upper := h₃ n G faces
  refine ⟨upper, ?_⟩
  obtain ⟨side, hside⟩ := lower
  exact ⟨side, le_antisymm (upper side) hside⟩

end OMA.R_mo_417378_R2

end PartR2

section PartH1

theorem OMA.Assembled_mo_417378.sol_H1 : OMA.R_mo_417378_R2.H1 :=
  OMA.R_mo_417378_R2.threeColorable_lower

end PartH1

section PartH3

/-!
Double counting. Ordered adjacent pairs number `2|E|`, and ordered cut pairs `2 cut`. Count
(ordered adjacent pair, face containing it): each pair lies in exactly two faces, and each
triangular face contains its six ordered pairs, so `2 * 2|E| = 6 m`. A face has two vertices on
the same side, so at most four of its ordered pairs are cut, giving `2 * 2 cut <= 4 m`.
Hence `3 cut <= 3 m = 2|E|`.
-/

open Finset
open OMA.S_mo_417378 (HasTriangularFaceList edges cutSize)

namespace OMA.P_mo_417378_R2_H3

/-- Ordered pairs of a symmetric irreflexive relation are twice the increasing ones. -/
theorem cut_sym_card {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hsym : ∀ a b, R a b → R b a) (hne : ∀ a, ¬ R a a) :
    (univ.filter fun e : Fin n × Fin n => R e.1 e.2).card =
      2 * (univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ R e.1 e.2).card := by
  set L := univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ R e.1 e.2 with hL
  have hU : (univ.filter fun e : Fin n × Fin n => R e.1 e.2) = L ∪ L.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, hL]
    constructor
    · intro h
      rcases lt_trichotomy a b with hab | hab | hab
      · exact Or.inl ⟨hab, h⟩
      · subst hab
        exact absurd h (hne a)
      · exact Or.inr ⟨b, a, ⟨hab, hsym _ _ h⟩, rfl, rfl⟩
    · rintro (⟨_, h⟩ | ⟨x, y, ⟨_, h⟩, rfl, rfl⟩)
      · exact h
      · exact hsym _ _ h
  have hI : L ∩ L.image Prod.swap = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, hL, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨h1, _⟩ ⟨x, y, ⟨hxy, _⟩, rfl, rfl⟩
    exact absurd h1 (lt_asymm hxy)
  have hsum := Finset.card_union_add_card_inter L (L.image Prod.swap)
  rw [hI, Finset.card_empty, add_zero, Finset.card_image_of_injective _ Prod.swap_injective] at hsum
  rw [hU, hsum]
  ring

/-- In a triangle with two colors, at most four of the six ordered pairs are cut. -/
theorem cut_tri_le {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 3) (side : Fin n → Bool) :
    (S.offDiag.filter fun e => side e.1 ≠ side e.2).card ≤ 4 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have hpig : ∃ a b, a ∈ ({x, y, z} : Finset (Fin n)) ∧ b ∈ ({x, y, z} : Finset (Fin n)) ∧
      a ≠ b ∧ side a = side b := by
    by_cases h1 : side x = side y
    · exact ⟨x, y, by simp, by simp, hxy, h1⟩
    by_cases h2 : side x = side z
    · exact ⟨x, z, by simp, by simp, hxz, h2⟩
    refine ⟨y, z, by simp, by simp, hyz, ?_⟩
    cases hx : side x <;> cases hy : side y <;> cases hz : side z <;> simp_all
  obtain ⟨a, b, ha, hb, hab, hsame⟩ := hpig
  have hsub : ({x, y, z} : Finset (Fin n)).offDiag.filter (fun e => side e.1 ≠ side e.2) ⊆
      ({x, y, z} : Finset (Fin n)).offDiag \ {(a, b), (b, a)} := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_sdiff]
    refine ⟨he.1, fun hmem => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact he.2 hsame
    · exact he.2 hsame.symm
  have h2 : ({(a, b), (b, a)} : Finset (Fin n × Fin n)) ⊆ ({x, y, z} : Finset (Fin n)).offDiag := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    · exact Finset.mem_offDiag.mpr ⟨hb, ha, Ne.symm hab⟩
  have hcard2 : ({(a, b), (b, a)} : Finset (Fin n × Fin n)).card = 2 :=
    Finset.card_eq_two.mpr ⟨(a, b), (b, a), fun h => hab (Prod.mk.inj h).1, rfl⟩
  have hT : ({x, y, z} : Finset (Fin n)).offDiag.card = 6 := by
    rw [Finset.offDiag_card, hS]
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_sdiff_add_card_eq_card h2
  omega

theorem test_H3 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasTriangularFaceList G →
    ∀ side : Fin n → Bool, 3 * cutSize G side ≤ 2 * (edges G).card := by
  classical
  intro n G ⟨m, faces, hface, hcount⟩ side
  set P := univ.filter fun e : Fin n × Fin n => G.Adj e.1 e.2 with hPdef
  set Pc := univ.filter fun e : Fin n × Fin n => G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2
    with hPcdef
  have hP : P.card = 2 * (edges G).card := by
    rw [hPdef, cut_sym_card (fun a b => G.Adj a b) (fun a b h => h.symm) (fun a => G.irrefl)]
    congr 1
  have hPc : Pc.card = 2 * cutSize G side := by
    rw [hPcdef, cut_sym_card (fun a b => G.Adj a b ∧ side a ≠ side b)
      (fun a b h => ⟨h.1.symm, Ne.symm h.2⟩) (fun a h => G.irrefl h.1)]
    congr 1
    unfold cutSize
    congr 1
    ext e
    simp only [edges, mem_filter, mem_univ, true_and]
    tauto
  have hdc : ∀ Q : Finset (Fin n × Fin n),
      ∑ e ∈ Q, (univ.filter fun f => e.1 ∈ faces f ∧ e.2 ∈ faces f).card =
      ∑ f, (Q.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f).card := by
    intro Q
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q)
      (t := (univ : Finset (Fin m))) (r := fun e f => e.1 ∈ faces f ∧ e.2 ∈ faces f)
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using this
  have hleft : ∀ Q : Finset (Fin n × Fin n), Q ⊆ P →
      ∑ e ∈ Q, (univ.filter fun f => e.1 ∈ faces f ∧ e.2 ∈ faces f).card = Q.card * 2 := by
    intro Q hQ
    refine Finset.sum_const_nat fun e he => ?_
    have hadj : G.Adj e.1 e.2 := by
      have := hQ he
      rw [hPdef, mem_filter] at this
      exact this.2
    exact hcount e.1 e.2 hadj
  have hfaceP : ∀ f, (P.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f) = (faces f).offDiag := by
    intro f
    ext ⟨a, b⟩
    simp only [hPdef, mem_filter, mem_univ, true_and, Finset.mem_offDiag]
    constructor
    · rintro ⟨hab, ha, hb⟩
      exact ⟨ha, hb, G.ne_of_adj hab⟩
    · rintro ⟨ha, hb, hne⟩
      exact ⟨(hface f).2 a ha b hb hne, ha, hb⟩
  have hfacePc : ∀ f, (Pc.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f) ⊆
      (faces f).offDiag.filter (fun e => side e.1 ≠ side e.2) := by
    intro f e he
    simp only [hPcdef, mem_filter, mem_univ, true_and, Finset.mem_offDiag] at he ⊢
    exact ⟨⟨he.2.1, he.2.2, G.ne_of_adj he.1.1⟩, he.1.2⟩
  have hPsub : Pc ⊆ P := by
    intro e he
    simp only [hPcdef, hPdef, mem_filter, mem_univ, true_and] at he ⊢
    exact he.1
  have e1 : P.card * 2 = m * 6 := by
    rw [← hleft P (subset_refl _), hdc P]
    rw [Finset.sum_congr rfl fun f _ => by rw [hfaceP f, Finset.offDiag_card, (hface f).1]]
    simp
  have e2 : Pc.card * 2 ≤ m * 4 := by
    rw [← hleft Pc hPsub, hdc Pc]
    calc ∑ f, (Pc.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f).card
        ≤ ∑ _f : Fin m, 4 := Finset.sum_le_sum fun f _ =>
          (Finset.card_le_card (hfacePc f)).trans (cut_tri_le (faces f) (hface f).1 side)
      _ = m * 4 := by simp
  omega

end OMA.P_mo_417378_R2_H3

theorem OMA.Assembled_mo_417378.sol_H3 : OMA.R_mo_417378_R2.H3 := OMA.P_mo_417378_R2_H3.test_H3

end PartH3

section PartH2

-- Step mo-417378.R2.H2: hypothesis H2 of reduction mo-417378.R2
-- Credit: @apullin
--
-- Represent the arc drawing by connected clusters in a square grid.
-- On a large finite periodic grid, discard dual edges inside the clusters.
-- The perfect matching polytope produces an even set of dual edges that
-- retains at least two thirds of the original edge representatives.
-- Square parity gives a binary coloring constant on each cluster.


namespace OMA.Mo417378R2H2

open Set
open OMA.S_mo_417378 (Point HasPlanarDrawing edges cutSize)

abbrev Edge {n : ℕ} (G : SimpleGraph (Fin n)) := {e // e ∈ edges G}

theorem edge_ok {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) :
    e.1.1 < e.1.2 ∧ G.Adj e.1.1 e.1.2 := by
  classical
  exact (Finset.mem_filter.mp e.2).2

-- Use one copy of the middle third for each edge and one star of
-- endpoint thirds for each vertex. Distinct closed pieces meet
-- only where a middle third attaches to one of its endpoint stars.
def endVertex {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge G) (b : Bool) : Fin n :=
  if b then e.1.2 else e.1.1

def endInterval (b : Bool) : Set ℝ :=
  if b then Icc (2 / 3) 1 else Icc 0 (1 / 3)

def endParam (b : Bool) : ℝ := if b then 1 else 0

noncomputable def midParam (b : Bool) : ℝ := if b then 2 / 3 else 1 / 3

theorem endInterval_sub (b : Bool) : endInterval b ⊆ Icc 0 1 := by
  cases b <;> intro t ht <;> simp [endInterval] at ht ⊢ <;>
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem endParam_mem (b : Bool) : endParam b ∈ endInterval b := by
  cases b <;> norm_num [endParam, endInterval]

theorem midParam_mem (b : Bool) : midParam b ∈ endInterval b ∧ midParam b ∈ Icc (1/3 : ℝ) (2/3) := by
  cases b <;> norm_num [midParam, endInterval]

def starPiece {n : ℕ} {G : SimpleGraph (Fin n)}
    (pos : Fin n → Point) (arc : Edge G → ℝ → Point) (v : Fin n) : Set Point :=
  {pos v} ∪ ⋃ d : {d : Edge G × Bool // endVertex d.1 d.2 = v},
    arc d.1.1 '' endInterval d.1.2

def midPiece {n : ℕ} {G : SimpleGraph (Fin n)} (arc : Edge G → ℝ → Point) (e : Edge G) :
    Set Point := arc e '' Icc (1/3 : ℝ) (2/3)

structure ArcModel {n : ℕ} (G : SimpleGraph (Fin n)) where
  pos : Fin n → Point
  posInj : Function.Injective pos
  arc : Edge G → ℝ → Point
  cont : ∀ e, ContinuousOn (arc e) (Icc 0 1)
  inj : ∀ e, InjOn (arc e) (Icc 0 1)
  start : ∀ e, arc e 0 = pos e.1.1
  stop : ∀ e, arc e 1 = pos e.1.2
  avoid : ∀ e v, v ≠ e.1.1 → v ≠ e.1.2 → pos v ∉ arc e '' Icc 0 1
  noCross : ∀ e f, e ≠ f → Disjoint (arc e '' Ioo 0 1) (arc f '' Ioo 0 1)

theorem arcModel_of_drawing {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasPlanarDrawing G) :
    Nonempty (ArcModel G) := by
  obtain ⟨pos, ip, arc, ha, hd⟩ := h
  let a (e : Edge G) := arc e.1.1 e.1.2
  have spec (e : Edge G) := ha _ _ (edge_ok e).1 (edge_ok e).2
  exact ⟨⟨pos, ip, a, fun e => (spec e).1, fun e => (spec e).2.1,
    fun e => (spec e).2.2.1, fun e => (spec e).2.2.2.1, fun e => (spec e).2.2.2.2,
    fun e f hne => hd _ _ _ _ (edge_ok e).1 (edge_ok f).1 (edge_ok e).2 (edge_ok f).2
      (fun he => hne (Subtype.ext (by simpa using he)))⟩⟩

namespace ArcModel

variable {n : ℕ} {G : SimpleGraph (Fin n)} (D : ArcModel G)

theorem atEnd (e : Edge G) (b : Bool) :
    D.arc e (endParam b) = D.pos (endVertex e b) := by
  cases b
  · exact D.start e
  · exact D.stop e

theorem param_of_vertex {e : Edge G} {t : ℝ} {v : Fin n}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : D.arc e t = D.pos v) :
    ∃ b, t = endParam b ∧ v = endVertex e b := by
  by_cases h0 : v = e.1.1
  · refine ⟨false, D.inj e ht (by norm_num [endParam]) ?_, h0⟩
    rw [D.atEnd, h]
    exact congrArg D.pos h0
  by_cases h1 : v = e.1.2
  · refine ⟨true, D.inj e ht (by norm_num [endParam]) ?_, h1⟩
    rw [D.atEnd, h]
    exact congrArg D.pos h1
  exact False.elim (D.avoid e v h0 h1 ⟨t, ht, h⟩)

theorem noOtherVertex {e : Edge G} {t : ℝ} {v : Fin n}
    (ht : t ∈ Ioo (0 : ℝ) 1) : D.arc e t ≠ D.pos v := by
  intro h
  obtain ⟨b, hb, _⟩ := D.param_of_vertex ⟨ht.1.le, ht.2.le⟩ h
  cases b <;> simp [endParam] at hb <;> linarith [ht.1, ht.2]

theorem mid_avoids_arc {e f : Edge G} (hef : e ≠ f) :
    Disjoint (D.arc e '' Ioo 0 1) (D.arc f '' Icc 0 1) := by
  apply Set.disjoint_left.2
  rintro p ⟨t, ht, rfl⟩ ⟨s, hs, heq⟩
  rcases lt_or_eq_of_le hs.1 with h0 | rfl
  · rcases lt_or_eq_of_le hs.2 with h1 | rfl
    · exact Set.disjoint_left.1 (D.noCross e f hef) ⟨t, ht, rfl⟩ ⟨s, ⟨h0,h1⟩,heq⟩
    · exact D.noOtherVertex ht (heq.symm.trans (D.stop f))
  · exact D.noOtherVertex ht (heq.symm.trans (D.start f))

theorem star_mem {v : Fin n} {p : Point} :
    p ∈ starPiece D.pos D.arc v ↔ p = D.pos v ∨
      ∃ e b t, endVertex e b = v ∧ t ∈ endInterval b ∧ D.arc e t = p := by
  rw [starPiece, mem_union, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨⟨⟨e,b⟩, hv⟩, ht⟩ := mem_iUnion.mp h
      obtain ⟨t, ht, he⟩ := ht
      exact Or.inr ⟨e,b,t,hv,ht,he⟩
  · rintro (h | ⟨e,b,t,hv,ht,he⟩)
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.mpr ⟨⟨(e,b),hv⟩,⟨t,ht,he⟩⟩)

theorem vertex_of_stem {e : Edge G} {v : Fin n} {b : Bool} {t : ℝ} (ht : t ∈ endInterval b)
    (he : D.arc e t = D.pos v) : endVertex e b = v := by
  obtain ⟨b', h, hv⟩ := D.param_of_vertex (endInterval_sub b ht) he
  have hb : b' = b := by
    cases b <;> cases b' <;> norm_num [endParam, endInterval] at * <;> linarith [ht.1, ht.2]
  exact hb ▸ hv.symm

theorem vertex_of_stem_inter {e f : Edge G} {b c : Bool} {t s : ℝ}
    (ht : t ∈ endInterval b) (hs : s ∈ endInterval c)
    (h : D.arc e t = D.arc f s) : endVertex e b = endVertex f c := by
  by_cases hef : e = f
  · subst f
    have heq := D.inj e (endInterval_sub _ ht) (endInterval_sub _ hs) h
    subst s
    have hbc : b = c := by
      cases b <;> cases c <;> simp_all [endInterval] <;> linarith [ht.1, ht.2, hs.1, hs.2]
    rw [hbc]
  have ht' := endInterval_sub b ht
  rcases lt_or_eq_of_le ht'.1 with h0 | rfl
  · rcases lt_or_eq_of_le ht'.2 with h1 | rfl
    · exact False.elim (Set.disjoint_left.1 (D.mid_avoids_arc hef)
        ⟨t, ⟨h0, h1⟩, rfl⟩ ⟨s, endInterval_sub c hs, h.symm⟩)
    · have hh := D.stop e
      exact (D.vertex_of_stem ht hh).trans (D.vertex_of_stem hs (h.symm.trans hh)).symm
  · have hh := D.start e
    exact (D.vertex_of_stem ht hh).trans (D.vertex_of_stem hs (h.symm.trans hh)).symm

theorem stars_disjoint {v w : Fin n} (h : v ≠ w) :
    Disjoint (starPiece D.pos D.arc v) (starPiece D.pos D.arc w) := by
  apply Set.disjoint_left.2
  intro p hp hq
  rw [D.star_mem] at hp hq
  rcases hp with h1 | ⟨e,b,t,hv,ht,h1⟩ <;> rcases hq with h2 | ⟨f,c,s,hw,hs,h2⟩
  · exact h (D.posInj (h1.symm.trans h2))
  · exact h ((D.vertex_of_stem hs (h2.trans h1)).symm.trans hw)
  · exact h (hv.symm.trans (D.vertex_of_stem ht (h1.trans h2)))
  · exact h (hv.symm.trans ((D.vertex_of_stem_inter ht hs (h1.trans h2.symm)).trans hw))

theorem mid_subset_open (e : Edge G) : midPiece D.arc e ⊆ D.arc e '' Ioo 0 1 := by
  rintro p ⟨t, ht, rfl⟩
  exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

theorem mids_disjoint {e f : Edge G} (h : e ≠ f) :
    Disjoint (midPiece D.arc e) (midPiece D.arc f) :=
  (D.noCross e f h).mono (D.mid_subset_open e) (D.mid_subset_open f)

theorem mid_star_disjoint {e : Edge G} {v : Fin n} (h0 : v ≠ e.1.1) (h1 : v ≠ e.1.2) :
    Disjoint (midPiece D.arc e) (starPiece D.pos D.arc v) := by
  apply Set.disjoint_left.2
  intro p hp hq
  obtain ⟨t, ht, rfl⟩ := D.mid_subset_open e hp
  rw [D.star_mem] at hq
  rcases hq with h | ⟨f,b,s,he,hs,h⟩
  · exact D.noOtherVertex ht h
  · have hne : e ≠ f := by
      rintro rfl
      cases b
      · exact h0 he.symm
      · exact h1 he.symm
    exact Set.disjoint_left.1 (D.mid_avoids_arc hne) ⟨t, ht, rfl⟩ ⟨s,endInterval_sub b hs,h⟩

theorem mid_star_hit (e : Edge G) (b : Bool) :
    (midPiece D.arc e ∩ starPiece D.pos D.arc (endVertex e b)).Nonempty := by
  refine ⟨D.arc e (midParam b), ⟨midParam b, (midParam_mem b).2, rfl⟩, ?_⟩
  exact D.star_mem.2 (Or.inr ⟨e,b,_,rfl,(midParam_mem b).1,rfl⟩)

theorem star_compact (v : Fin n) : IsCompact (starPiece D.pos D.arc v) := by
  refine isCompact_singleton.union (isCompact_iUnion fun d => ?_)
  apply IsCompact.image_of_continuousOn _ ((D.cont _).mono (endInterval_sub _))
  cases d.1.2 <;> exact isCompact_Icc

theorem mid_compact (e : Edge G) : IsCompact (midPiece D.arc e) :=
  isCompact_Icc.image_of_continuousOn ((D.cont e).mono fun _ h =>
    ⟨by linarith [h.1],by linarith [h.2]⟩)

theorem star_connected (v : Fin n) : IsPreconnected (starPiece D.pos D.arc v) := by
  apply isPreconnected_of_forall (D.pos v)
  intro p hp
  rcases D.star_mem.1 hp with rfl | ⟨e,b,t,rfl,ht,he⟩
  · exact ⟨{D.pos v}, subset_union_left,rfl,rfl,isPreconnected_singleton⟩
  · refine ⟨D.arc e '' endInterval b, ?_, ⟨endParam b,endParam_mem b,D.atEnd e b⟩,
      ⟨t,ht,he⟩, ?_⟩
    · rintro q ⟨a, ha, rfl⟩
      exact D.star_mem.2 (Or.inr ⟨e,b,a,rfl,ha,rfl⟩)
    · refine IsPreconnected.image ?_ _ ((D.cont _).mono (endInterval_sub _))
      cases b <;> exact isPreconnected_Icc

theorem mid_connected (e : Edge G) : IsPreconnected (midPiece D.arc e) :=
  isPreconnected_Icc.image _ ((D.cont e).mono fun _ h =>
    ⟨by linarith [h.1],by linarith [h.2]⟩)

end ArcModel

end OMA.Mo417378R2H2

namespace OMA.Mo417378R2H2

open Finset

abbrev Bit := ZMod 2

theorem bit_neg (x : Bit) : -x = x := by revert x; decide

theorem bit_add_self (x : Bit) : x + x = 0 := by revert x; decide

theorem bit_sub_eq_one {a b : Bit} (h : a ≠ b) : a - b = 1 := by
  revert a b
  decide

theorem bit_eq_of_sub (a b c : Bit) (h : a - b = c) : a + c = b := by
  rw [← h, sub_eq_add_neg, bit_neg]
  rw [← add_assoc, bit_add_self, zero_add]

abbrev GridPoint (K : Type*) := K × K
abbrev GridEdge (K : Type*) := Bool × GridPoint K

def east {K : Type*} [Add K] [One K] (p : GridPoint K) : GridPoint K := (p.1+1,p.2)
def north {K : Type*} [Add K] [One K] (p : GridPoint K) : GridPoint K := (p.1,p.2+1)
def west {K : Type*} [Sub K] [One K] (p : GridPoint K) : GridPoint K := (p.1-1,p.2)
def south {K : Type*} [Sub K] [One K] (p : GridPoint K) : GridPoint K := (p.1,p.2-1)

def stepTo {K : Type*} [Add K] [One K] (e : GridEdge K) : GridPoint K :=
  if e.1 then north e.2 else east e.2

def dualTo {K : Type*} [Sub K] [One K] (e : GridEdge K) : GridPoint K :=
  if e.1 then west e.2 else south e.2

def dualSite {K : Type*} [Sub K] [One K] (e : GridEdge K) (b : Bool) : GridPoint K :=
  if b then dualTo e else e.2

def primalDiff {K : Type*} [Add K] [One K] (u : GridPoint K → Bit) (e : GridEdge K) : Bit :=
  u (stepTo e) - u e.2

def dualDiff {K : Type*} [Sub K] [One K] (v : GridPoint K → Bit) (e : GridEdge K) : Bit :=
  v e.2 - v (dualTo e)

section Torus

variable {K : Type*} [AddCommGroup K] [One K] [Fintype K]

theorem sum_east (f : GridPoint K → Bit) : (∑ p, f (east p)) = ∑ p, f p :=
  Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight (1 : K)) (Equiv.refl K)) _ _ fun _ => rfl

theorem sum_north (f : GridPoint K → Bit) : (∑ p, f (north p)) = ∑ p, f p :=
  Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl K) (Equiv.addRight (1 : K))) _ _ fun _ => rfl

theorem grid_orthogonality (u v : GridPoint K → Bit) :
    (∑ e : GridEdge K, primalDiff u e * dualDiff v e) = 0 := by
  classical
  have sh (f : GridPoint K → Bit) :
      (∑ p, f p * v (south p)) = ∑ p, f (north p) * v p := by
    rw [← sum_north (fun p => f p * v (south p))]
    simp [north, south]
  have sv (f : GridPoint K → Bit) :
      (∑ p, f p * v (west p)) = ∑ p, f (east p) * v p := by
    rw [← sum_east (fun p => f p * v (west p))]
    simp [east, west]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [primalDiff, dualDiff, stepTo, dualTo, Bool.false_eq_true, if_false, if_true]
  simp only [mul_sub, sum_sub_distrib]
  rw [sh, sv]
  simp only [sub_eq_add_neg, bit_neg, ← sum_add_distrib]
  apply sum_eq_zero
  intro p _
  have commute : north (east p) = east (north p) := rfl
  rw [commute]
  have t : (2 : Bit) = 0 := by decide
  calc
    _ = (2 : Bit) * (u (east p) + u (north p) + u p + u (east (north p))) * v p := by ring
    _ = _ := by rw [t]; simp

theorem dualSite_ne (hK : (1 : K) ≠ 0) (e : GridEdge K) :
    dualSite e false ≠ dualSite e true := by
  rcases e with ⟨b,x,y⟩
  cases b
  · intro h
    have := congrArg Prod.snd h
    change y = y - 1 at this
    exact hK (by rw [← sub_right_inj (a := y), ← this, sub_zero])
  · intro h
    have := congrArg Prod.fst h
    change x = x - 1 at this
    exact hK (by rw [← sub_right_inj (a := x), ← this, sub_zero])

theorem dual_no_singleton {A : Type*} [DecidableEq A] [DecidableEq K]
    (lab : GridPoint K → A) (S : Finset (GridPoint K)) :
    ((univ : Finset {e : GridEdge K // lab e.2 ≠ lab (stepTo e)}).filter
      (fun e => (e.1.2 ∈ S) ≠ (dualTo e.1 ∈ S))).card ≠ 1 := by
  classical
  intro h
  obtain ⟨e, he⟩ := card_eq_one.mp h
  have hm : e ∈ (univ : Finset {e : GridEdge K // lab e.2 ≠ lab (stepTo e)}).filter
      (fun e => (e.1.2 ∈ S) ≠ (dualTo e.1 ∈ S)) := by rw [he]; exact mem_singleton_self e
  have move := (mem_filter.mp hm).2
  let u (p : GridPoint K) : Bit := if lab p = lab e.1.2 then 1 else 0
  let v (p : GridPoint K) : Bit := if p ∈ S then 1 else 0
  have hu : primalDiff u e.1 = 1 := by
    simp [u, primalDiff, e.2.symm, bit_neg]
  have hv : dualDiff v e.1 = 1 := by
    apply bit_sub_eq_one
    unfold v
    by_cases h₀ : e.1.2 ∈ S <;> by_cases h₁ : dualTo e.1 ∈ S <;>
      simp_all
  have hz : ∀ f : GridEdge K, f ≠ e.1 → primalDiff u f * dualDiff v f = 0 := by
    intro f hne
    by_cases hl : lab f.2 = lab (stepTo f)
    · simp [primalDiff, u, hl]
    have hsame : (f.2 ∈ S) = (dualTo f ∈ S) := by
      by_contra hh
      have hm : (⟨f,hl⟩ : {e : GridEdge K // lab e.2 ≠ lab (stepTo e)}) ∈
          univ.filter (fun e => (e.1.2 ∈ S) ≠ (dualTo e.1 ∈ S)) := mem_filter.mpr ⟨mem_univ _, hh⟩
      rw [he, mem_singleton] at hm
      exact hne (congrArg Subtype.val hm)
    simp [dualDiff, v, hsame]
  have orth := grid_orthogonality u v
  rw [sum_eq_single e.1 (fun f _ hf => hz f hf) (by simp), hu, hv, mul_one] at orth
  exact one_ne_zero orth

end Torus

-- Integrate local square parity on the natural-number grid. There is
-- no periodicity requirement on the resulting vertex coloring.
def gridSide (w : GridEdge ℕ → Bit) (p : GridPoint ℕ) : Bit :=
  (∑ i ∈ range p.1, w (false,(i,0))) + ∑ j ∈ range p.2, w (true,(p.1,j))

theorem gridSide_north (w : GridEdge ℕ → Bit) (x y : ℕ) :
    gridSide w (x,y+1) = gridSide w (x,y) + w (true,(x,y)) := by
  simp [gridSide, sum_range_succ, add_assoc]

theorem gridSide_east (w : GridEdge ℕ → Bit)
    (h : ∀ x y, w (false,(x,y)) + w (false,(x,y+1)) +
      (w (true,(x,y)) + w (true,(x+1,y))) = 0)
    (x y : ℕ) :
    gridSide w (x+1,y) = gridSide w (x,y) + w (false,(x,y)) := by
  induction y with
  | zero => simp [gridSide, sum_range_succ]
  | succ y ih =>
    rw [gridSide_north, gridSide_north, ih]
    linear_combination h x y - bit_add_self (w (false,(x,y+1))) -
      bit_add_self (w (true,(x,y)))

end OMA.Mo417378R2H2

namespace OMA.Mo417378R2H2

open Set Relation
open OMA.S_mo_417378 (Point HasPlanarDrawing)

def gridAdj (p q : GridPoint ℕ) : Prop :=
  q = east p ∨ p = east q ∨ q = north p ∨ p = north q

theorem gridAdj_symm {p q : GridPoint ℕ} (h : gridAdj p q) : gridAdj q p := by
  unfold gridAdj at *
  tauto

abbrev GridPath (S : Set (GridPoint ℕ)) :=
  ReflTransGen (fun p q => p ∈ S ∧ q ∈ S ∧ gridAdj p q)

def GridConnected (S : Set (GridPoint ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, GridPath S p q

theorem GridPath.mono {S T : Set (GridPoint ℕ)} (h : S ⊆ T) {p q} (hpq : GridPath S p q) :
    GridPath T p q :=
  ReflTransGen.mono (p := fun a b => a ∈ T ∧ b ∈ T ∧ gridAdj a b)
    (r := fun a b => a ∈ S ∧ b ∈ S ∧ gridAdj a b)
    (fun _ _ ⟨hp,hq,ha⟩ => ⟨h hp,h hq,ha⟩) p q hpq

theorem GridPath.symm {S : Set (GridPoint ℕ)} {p q} (h : GridPath S p q) :
    GridPath S q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨h.2.1,h.1,gridAdj_symm h.2.2⟩

def gridCast (p : GridPoint ℕ) : Point := (p.1,p.2)

def near (S : Set Point) : Set (GridPoint ℕ) :=
  {p | (S ∩ Metric.ball (gridCast p) 1).Nonempty}

theorem floor_near (x : Point) (hx : 0 ≤ x.1) (hy : 0 ≤ x.2) :
    x ∈ Metric.ball (gridCast (⌊x.1⌋₊,⌊x.2⌋₊)) 1 := by
  simp only [Metric.mem_ball, Prod.dist_eq, gridCast, max_lt_iff, Real.dist_eq]
  constructor
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hx))]
    linarith [Nat.lt_floor_add_one x.1]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hy))]
    linarith [Nat.lt_floor_add_one x.2]

theorem close_coords {x : ℝ} {m k : ℕ} (hm : |x - (m : ℝ)| < 1) (hk : |x - (k : ℝ)| < 1) :
    m = k ∨ m + 1 = k ∨ k + 1 = m := by
  have hm' := abs_lt.mp hm
  have hk' := abs_lt.mp hk
  have h1 : (m : ℝ) < (k : ℝ) + 2 := by linarith
  have h2 : (k : ℝ) < (m : ℝ) + 2 := by linarith
  norm_cast at h1 h2
  omega

theorem near_local {S : Set Point} {x : Point} (hx : x ∈ S)
    {p q : GridPoint ℕ} (hp : x ∈ Metric.ball (gridCast p) 1)
    (hq : x ∈ Metric.ball (gridCast q) 1) : GridPath (near S) p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  have hm : x ∈ Metric.ball (gridCast (c,b)) 1 := by
    simp only [Metric.mem_ball, Prod.dist_eq, gridCast, max_lt_iff] at *
    exact ⟨hq.1,hp.2⟩
  suffices hhor : GridPath (near S) (a,b) (c,b) by
    apply hhor.trans
    have hcd : b = d ∨ b+1 = d ∨ d+1 = b := by
      simp only [Metric.mem_ball, Prod.dist_eq, gridCast, max_lt_iff, Real.dist_eq] at hp hq
      exact close_coords hp.2 hq.2
    rcases hcd with rfl | rfl | he
    · exact .refl
    · exact .single ⟨⟨x,hx,hm⟩,⟨x,hx,hq⟩,Or.inr (Or.inr (Or.inl rfl))⟩
    · exact .single ⟨⟨x,hx,hm⟩,⟨x,hx,hq⟩,Or.inr (Or.inr (Or.inr (Prod.ext rfl he.symm)))⟩
  have hac : a = c ∨ a+1 = c ∨ c+1 = a := by
    simp only [Metric.mem_ball, Prod.dist_eq, gridCast, max_lt_iff, Real.dist_eq] at hp hq
    exact close_coords hp.1 hq.1
  rcases hac with rfl | rfl | he
  · exact .refl
  · exact .single ⟨⟨x,hx,hp⟩,⟨x,hx,hm⟩,Or.inl rfl⟩
  · exact .single ⟨⟨x,hx,hp⟩,⟨x,hx,hm⟩,Or.inr (Or.inl (Prod.ext he.symm rfl))⟩

theorem near_connected {S : Set Point} (hS : IsPreconnected S)
    (hpos : ∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2) : GridConnected (near S) := by
  intro a ha
  let C (b : GridPoint ℕ) := GridPath (near S) a b
  let U : Set Point := ⋃ b : {b // C b}, Metric.ball (gridCast b.1) 1
  let V : Set Point := ⋃ b : {b // ¬ C b}, Metric.ball (gridCast b.1) 1
  have sub : S ⊆ U ∪ V := by
    intro x hx
    let b : GridPoint ℕ := (⌊x.1⌋₊,⌊x.2⌋₊)
    have hb : x ∈ Metric.ball (gridCast b) 1 := floor_near x (hpos x hx).1 (hpos x hx).2
    by_cases h : C b
    · exact Or.inl (mem_iUnion.mpr ⟨⟨b,h⟩,hb⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b,h⟩,hb⟩)
  have disj : S ∩ (U ∩ V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hu,hv⟩
    obtain ⟨⟨b,hb⟩,hbu⟩ := mem_iUnion.mp hu
    obtain ⟨⟨c,hc⟩,hcv⟩ := mem_iUnion.mp hv
    exact hc (hb.trans (near_local hx hbu hcv))
  have both := isPreconnected_iff_subset_of_disjoint.mp hS U V
    (isOpen_iUnion fun _ => Metric.isOpen_ball) (isOpen_iUnion fun _ => Metric.isOpen_ball) sub disj
  have allU : S ⊆ U := by
    rcases both with h | h
    · exact h
    · obtain ⟨x,hx,ha'⟩ := ha
      have hu : x ∈ U := mem_iUnion.mpr ⟨⟨a,.refl⟩,ha'⟩
      exact False.elim (show x ∈ (∅ : Set Point) by rw [← disj]; exact ⟨hx,hu,h hx⟩)
  intro b hb
  obtain ⟨x,hx,hb'⟩ := hb
  obtain ⟨⟨c,hc⟩,hcu⟩ := mem_iUnion.mp (allU hx)
  exact hc.trans (near_local hx hcu hb')

theorem finite_pieces_grid {I : Type*} [Finite I] (pieces : I → Set Point)
    (compact : ∀ i, IsCompact (pieces i)) (connected : ∀ i, IsPreconnected (pieces i)) :
    ∃ (N : ℕ) (S : I → Set (GridPoint ℕ)),
      (∀ i, GridConnected (S i)) ∧
      (∀ i p, p ∈ S i → p.1 < N ∧ p.2 < N) ∧
      (∀ i, (pieces i).Nonempty → (S i).Nonempty) ∧
      (∀ i j, Disjoint (pieces i) (pieces j) → Disjoint (S i) (S j)) ∧
      (∀ i j, (pieces i ∩ pieces j).Nonempty → (S i ∩ S j).Nonempty) := by
  classical
  letI := Fintype.ofFinite I
  let T : Set Point := ⋃ i, pieces i
  have hT : IsCompact T := isCompact_iUnion compact
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point)).mp hT.isBounded
  have spac (i j : I) : ∃ r : ℝ, 0 < r ∧ (Disjoint (pieces i) (pieces j) →
      ∀ x ∈ pieces i, ∀ y ∈ pieces j, r < dist x y) := by
    by_cases h : Disjoint (pieces i) (pieces j)
    · obtain ⟨r,hr,hs⟩ := Metric.exists_pos_forall_lt_edist (compact i) (compact j).isClosed h
      refine ⟨r, by exact_mod_cast hr, fun _ x hx y hy => ?_⟩
      have ht := hs x hx y hy
      rwa [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist] at ht
    · exact ⟨1, zero_lt_one, fun h' => False.elim (h h')⟩
  choose r rpos rsep using spac
  let rs := insert (1 : ℝ) (Finset.univ.image fun z : I × I => r z.1 z.2)
  let r₀ := rs.min' (Finset.insert_nonempty _ _)
  have hmin : r₀ ∈ rs := Finset.min'_mem _ _
  have r₀_pos : 0 < r₀ := by
    rcases Finset.mem_insert.mp hmin with h | h
    · rw [h]; norm_num
    · obtain ⟨⟨i,j⟩,_,h⟩ := Finset.mem_image.mp h
      rw [← h]; exact rpos i j
  have r₀_le (i j : I) : r₀ ≤ r i j :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))
  let a : ℝ := r₀ / 2
  have ha : 0 < a := by positivity
  let f (x : Point) : Point := ((x.1 + |R|) / a, (x.2 + |R|) / a)
  have hf : Continuous f := by fun_prop
  have nonneg (x : Point) (hx : x ∈ T) : 0 ≤ (f x).1 ∧ 0 ≤ (f x).2 := by
    have h := hR hx
    simp only [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq,
      sub_zero, max_le_iff] at h
    exact ⟨div_nonneg (by linarith [neg_abs_le x.1, le_abs_self R]) ha.le,
      div_nonneg (by linarith [neg_abs_le x.2, le_abs_self R]) ha.le⟩
  have fd (x y : Point) : dist (f x) (f y) = dist x y / a := by
    simp only [Prod.dist_eq, Real.dist_eq, f, ← sub_div, add_sub_add_right_eq_sub,
      abs_div, abs_of_pos ha, max_div_div_right ha.le]
  obtain ⟨R', hR'⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point)).mp (hT.image hf).isBounded
  obtain ⟨N,hN⟩ := exists_nat_gt (R' + 1)
  refine ⟨N, fun i => near (f '' pieces i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply near_connected ((connected i).image f hf.continuousOn)
    rintro _ ⟨x,hx,rfl⟩
    exact nonneg x (mem_iUnion.mpr ⟨i,hx⟩)
  · intro i p hp
    obtain ⟨_,⟨x,hx,rfl⟩,ht⟩ := hp
    have hx' : f x ∈ f '' T := ⟨x, mem_iUnion.mpr ⟨i,hx⟩,rfl⟩
    have ht' : dist (gridCast p) (f x) < 1 := by simpa [Metric.mem_ball, dist_comm] using ht
    have hb : dist (gridCast p) 0 < R' + 1 :=
      (dist_triangle _ (f x) _).trans_lt (by linarith [Metric.mem_closedBall.1 (hR' hx')])
    simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero,
      gridCast, max_lt_iff] at hb
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.1),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p.2)] at hb
    exact ⟨by exact_mod_cast hb.1.trans hN,by exact_mod_cast hb.2.trans hN⟩
  · rintro i ⟨x,hx⟩
    have hp := nonneg x (mem_iUnion.mpr ⟨i,hx⟩)
    exact ⟨_,f x,⟨x,hx,rfl⟩,floor_near (f x) hp.1 hp.2⟩
  · intro i j h
    apply Set.disjoint_left.2
    rintro p ⟨_,⟨x,hx,rfl⟩,hb⟩ ⟨_,⟨y,hy,rfl⟩,hc⟩
    have hc' : dist (gridCast p) (f y) < 1 := by simpa [Metric.mem_ball, dist_comm] using hc
    have zz : dist (f x) (f y) < 2 :=
      (dist_triangle _ (gridCast p) _).trans_lt (by linarith [Metric.mem_ball.1 hb])
    rw [fd, div_lt_iff₀ ha] at zz
    dsimp [a] at zz
    linarith [r₀_le i j, rsep i j h x hx y hy]
  · rintro i j ⟨x,hi,hj⟩
    have hp := nonneg x (mem_iUnion.mpr ⟨i,hi⟩)
    exact ⟨_,⟨f x, ⟨x,hi,rfl⟩, floor_near (f x) hp.1 hp.2⟩,
      ⟨f x,⟨x,hj,rfl⟩,floor_near (f x) hp.1 hp.2⟩⟩

end OMA.Mo417378R2H2

namespace OMA.Mo417378R2H2

open Set Relation
open OMA.S_mo_417378 (Point HasPlanarDrawing)

theorem path_stays_in_reach {S : Set (GridPoint ℕ)} {a b : GridPoint ℕ}
    (ha : a ∈ S) (h : GridPath S a b) :
    GridPath {p | p ∈ S ∧ GridPath S a p} a b := by
  induction h with
  | refl => exact .refl
  | tail h h' ih => exact ih.tail ⟨⟨h'.1,h⟩,⟨h'.2.1,h.tail h'⟩,h'.2.2⟩

theorem first_grid_contact {M T : Set (GridPoint ℕ)} {a b : GridPoint ℕ}
    (ha : a ∈ M \ T) (hb : b ∈ T) (h : GridPath M a b) :
    ∃ p ∈ M \ T, GridPath (M \ T) a p ∧ ∃ q ∈ M ∩ T, gridAdj p q := by
  suffices aux : (b ∈ M \ T ∧ GridPath (M \ T) a b) ∨
      ∃ p ∈ M \ T, GridPath (M \ T) a p ∧ ∃ q ∈ M ∩ T, gridAdj p q by
    exact aux.resolve_left (fun hh => hh.1.2 hb)
  clear hb
  induction h with
  | refl => exact Or.inl ⟨ha,.refl⟩
  | @tail p q _ hpq ih =>
    rcases ih with ⟨hp,hh⟩ | hh
    · by_cases hq : q ∈ T
      · exact Or.inr ⟨p,hp,hh,q,⟨hpq.2.1,hq⟩,hpq.2.2⟩
      · exact Or.inl ⟨⟨hpq.2.1,hq⟩,hh.tail ⟨hp,⟨hpq.2.1,hq⟩,hpq.2.2⟩⟩
    · exact Or.inr hh

structure GridModel {n : ℕ} (G : SimpleGraph (Fin n)) where
  limit : ℕ
  cluster : Fin n → Set (GridPoint ℕ)
  root : Fin n → GridPoint ℕ
  root_mem : ∀ i, root i ∈ cluster i
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (cluster i) (cluster j)
  connected : ∀ i, GridConnected (cluster i)
  bounded : ∀ i p, p ∈ cluster i → p.1 < limit ∧ p.2 < limit
  contact : ∀ e : Edge G, ∃ p ∈ cluster e.1.1, ∃ q ∈ cluster e.1.2, gridAdj p q

theorem gridModel_of_drawing {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasPlanarDrawing G) :
    Nonempty (GridModel G) := by
  classical
  obtain ⟨D⟩ := arcModel_of_drawing h
  let P : Fin n ⊕ Edge G → Set Point
    | .inl v => starPiece D.pos D.arc v
    | .inr e => midPiece D.arc e
  obtain ⟨N,S,hconn,hbound,hne,hdisj,hhit⟩ := finite_pieces_grid P
    (fun i => Sum.rec (D.star_compact) (D.mid_compact) i)
    (fun i => Sum.rec (D.star_connected) (D.mid_connected) i)
  let A (v : Fin n) := S (.inl v)
  let M (e : Edge G) := S (.inr e)
  have ha (v : Fin n) : (A v).Nonempty := hne (.inl v) ⟨D.pos v,Or.inl rfl⟩
  have hh (e : Edge G) (b : Bool) : (M e ∩ A (endVertex e b)).Nonempty :=
    hhit (.inr e) (.inl (endVertex e b)) (D.mid_star_hit e b)
  have adis {v w : Fin n} (hvw : v ≠ w) : Disjoint (A v) (A w) :=
    hdisj (.inl v) (.inl w) (D.stars_disjoint hvw)
  have mdis {e f : Edge G} (hef : e ≠ f) : Disjoint (M e) (M f) :=
    hdisj (.inr e) (.inr f) (D.mids_disjoint hef)
  have madis {v : Fin n} {e : Edge G} (hv : v ≠ e.1.1) (hw : v ≠ e.1.2) :
      Disjoint (M e) (A v) :=
    hdisj (.inr e) (.inl v) (D.mid_star_disjoint hv hw)
  have hh' (e : Edge G) : (M e ∩ A e.1.1).Nonempty ∧ (M e ∩ A e.1.2).Nonempty :=
    ⟨hh e false,hh e true⟩
  choose left hleft using fun e => (hh' e).1
  have hl (e : Edge G) : left e ∈ M e \ A e.1.2 :=
    ⟨(hleft e).1, fun he =>
      Set.disjoint_left.1 (adis (edge_ok e).1.ne) (hleft e).2 he⟩
  let B (e : Edge G) : Set (GridPoint ℕ) :=
    {p | p ∈ M e \ A e.1.2 ∧ GridPath (M e \ A e.1.2) (left e) p}
  have bdis {v : Fin n} {e : Edge G} (hv : v ≠ e.1.1) : Disjoint (A v) (B e) := by
    apply Set.disjoint_left.2
    intro p hp hq
    by_cases h : v = e.1.2
    · exact hq.1.2 (h ▸ hp)
    · exact Set.disjoint_left.1 (madis hv h) hq.1.1 hp
  let C (v : Fin n) : Set (GridPoint ℕ) :=
    A v ∪ ⋃ e : {e : Edge G // e.1.1 = v}, B e.1
  have cmem {v : Fin n} {p : GridPoint ℕ} :
      p ∈ C v ↔ p ∈ A v ∨ ∃ e : Edge G, e.1.1 = v ∧ p ∈ B e := by
    change p ∈ A v ∪ (⋃ e : {e : Edge G // e.1.1 = v}, B e.1) ↔ _
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h | ⟨⟨e,he⟩,hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e,he,hp⟩
    · rintro (h | ⟨e,he,hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨e,he⟩,hp⟩
  choose root hroot using ha
  have rootPath (v : Fin n) (p : GridPoint ℕ) (hp : p ∈ C v) : GridPath (C v) (root v) p := by
    rcases cmem.mp hp with hp | ⟨e,he,hp⟩
    · exact GridPath.mono (fun _ ha => cmem.mpr (Or.inl ha)) (hconn (.inl v) _ (hroot v) _ hp)
    · have h₁ : GridPath (C v) (root v) (left e) :=
        GridPath.mono (fun _ ha => cmem.mpr (Or.inl ha))
          (hconn (.inl v) _ (hroot v) _ (he ▸ (hleft e).2))
      have h₂ : GridPath (C v) (left e) p :=
        GridPath.mono (fun _ hb => cmem.mpr (Or.inr ⟨e,he,hb⟩))
          (path_stays_in_reach (hl e) hp.2)
      exact h₁.trans h₂
  refine ⟨⟨N,C,root,fun v => cmem.mpr (Or.inl (hroot v)),?_,?_,?_,?_⟩⟩
  · intro v w h
    apply Set.disjoint_left.2
    intro p hp hq
    rcases cmem.mp hp with hp | ⟨e,he,hp⟩ <;> rcases cmem.mp hq with hq | ⟨f,hf,hq⟩
    · exact Set.disjoint_left.1 (adis h) hp hq
    · exact Set.disjoint_left.1 (bdis (fun hv => h (hv.trans hf))) hp hq
    · exact Set.disjoint_left.1 (bdis (fun hw => h (he.symm.trans hw.symm))) hq hp
    · have hn : e ≠ f := fun eq => h (he.symm.trans (eq ▸ hf))
      exact Set.disjoint_left.1 (mdis hn) hp.1.1 hq.1.1
  · intro v p hp q hq
    exact (rootPath v p hp).symm.trans (rootPath v q hq)
  · intro v p hp
    rcases cmem.mp hp with h | ⟨e,_,h⟩
    · exact hbound (.inl v) _ h
    · exact hbound (.inr e) _ h.1.1
  · intro e
    obtain ⟨q,hq,hq'⟩ := (hh' e).2
    obtain ⟨a,ha',hreach,b,hb,hab⟩ := first_grid_contact (hl e) hq'
      (hconn (.inr e) _ (hl e).1 _ hq)
    exact ⟨a,cmem.mpr (Or.inr ⟨e,rfl,ha',hreach⟩),b,cmem.mpr (Or.inl hb.2),hab⟩

end OMA.Mo417378R2H2
-- Adapted from Juan Pablo Traverso Gianini, Edmonds matching polytopes in Lean 4.
-- https://github.com/jtraverso/edmonds-matching-polytope (Apache-2.0).
-- Mathematical proof: A. Schrijver, Short proofs on the matching polyhedron (1983).
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Perfect matchings in finite multigraphs: basic definitions

To run Schrijver's induction (which shrinks vertex sets and therefore creates parallel edges),
we work with a fixed vertex type `V` and a fixed finite edge type `E`, together with

* an endpoint map `ends : E → Sym2 V`,
* an active vertex set `W : Finset V`,
* an active edge set `F : Finset E`.

All edges of `F` are required to be non-loops with endpoints in `W` (`Valid`).
Shrinking a vertex set then only changes `ends`, `W` and `F`, never the types.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*}

open Classical in
/-- The edges of `F` with exactly one endpoint in `S`. -/
noncomputable def gcut (ends : E → Sym2 V) (F : Finset E) (S : Finset V) : Finset E :=
  F.filter fun e => (∃ u ∈ ends e, u ∈ S) ∧ ∃ u ∈ ends e, u ∉ S

open Classical in
/-- The edges of `F` with both endpoints in `S`. -/
noncomputable def inside (ends : E → Sym2 V) (F : Finset E) (S : Finset V) : Finset E :=
  F.filter fun e => ∀ u ∈ ends e, u ∈ S

/-- Well-formedness: active edges are non-loops with active endpoints. -/
structure Valid (ends : E → Sym2 V) (W : Finset V) (F : Finset E) : Prop where
  sub : ∀ e ∈ F, ∀ u ∈ ends e, u ∈ W
  nodiag : ∀ e ∈ F, ¬ (ends e).IsDiag

/-- The perfect matching polytope (Edmonds' description) of the multigraph `(W, F)`. -/
def Poly (ends : E → Sym2 V) (W : Finset V) (F : Finset E) : Set (E → ℝ) :=
  {x | (∀ e, e ∉ F → x e = 0) ∧ (∀ e, 0 ≤ x e) ∧ (∀ v ∈ W, ∑ e ∈ gcut ends F {v}, x e = 1) ∧
    ∀ S ⊆ W, Odd S.card → 1 ≤ ∑ e ∈ gcut ends F S, x e}

/-- `M` is a perfect matching of `(W, F)`. -/
def IsPM (ends : E → Sym2 V) (W : Finset V) (F : Finset E) (M : Finset E) : Prop :=
  M ⊆ F ∧ ∀ v ∈ W, (gcut ends M {v}).card = 1

open Classical in
/-- Incidence vector of an edge set. -/
noncomputable def chi (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

/-- `x` is a convex combination of incidence vectors of edge sets satisfying `Q`. -/
def InHull [Fintype E] (Q : Finset E → Prop) (x : E → ℝ) : Prop :=
  ∃ w : Finset E → ℝ, (∀ M, 0 ≤ w M) ∧ (∀ M, w M ≠ 0 → Q M) ∧ ∑ M, w M = 1 ∧
    ∑ M, w M • chi M = x

open Classical in
/-- Restriction of a vector to an edge set (zero elsewhere). -/
noncomputable def restr (F : Finset E) (x : E → ℝ) : E → ℝ := fun e => if e ∈ F then x e else 0

/-- The kernel of the degree map, restricted to vectors supported on `F`. -/
def Ker (ends : E → Sym2 V) (W : Finset V) (F : Finset E) (d : E → ℝ) : Prop :=
  (∀ e, e ∉ F → d e = 0) ∧ ∀ v ∈ W, ∑ e ∈ gcut ends F {v}, d e = 0

/-! ### Endpoints -/

lemma exists_pair (z : Sym2 V) : ∃ a b, z = s(a, b) := by
  induction z using Sym2.ind with
  | h a b => exact ⟨a, b, rfl⟩

lemma mem_gcut_of_pair {ends : E → Sym2 V} {F : Finset E} {S : Finset V} {e : E} {a b : V}
    (h : ends e = s(a, b)) :
    e ∈ gcut ends F S ↔ e ∈ F ∧ (a ∈ S ∨ b ∈ S) ∧ (a ∉ S ∨ b ∉ S) := by
  simp [gcut, h]

lemma mem_inside_of_pair {ends : E → Sym2 V} {F : Finset E} {S : Finset V} {e : E} {a b : V}
    (h : ends e = s(a, b)) :
    e ∈ inside ends F S ↔ e ∈ F ∧ a ∈ S ∧ b ∈ S := by
  simp [inside, h]

variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

lemma Valid.pair (hV : Valid ends W F) {e : E} (he : e ∈ F) :
    ∃ a b, a ≠ b ∧ a ∈ W ∧ b ∈ W ∧ ends e = s(a, b) := by
  obtain ⟨a, b, h⟩ := exists_pair (ends e)
  refine ⟨a, b, ?_, hV.sub e he a (by simp [h]), hV.sub e he b (by simp [h]), h⟩
  intro hab
  exact hV.nodiag e he (by simp [h, hab])

lemma Valid.mono {F' : Finset E} (hV : Valid ends W F) (h : F' ⊆ F) : Valid ends W F' :=
  ⟨fun e he => hV.sub e (h he), fun e he => hV.nodiag e (h he)⟩

lemma Valid.pair_of_mem (hV : Valid ends W F) {e : E} (he : e ∈ F) {v : V} (hv : v ∈ ends e) :
    ∃ b, b ≠ v ∧ b ∈ W ∧ ends e = s(v, b) := by
  obtain ⟨a, b, hab, ha, hb, h⟩ := hV.pair he
  rw [h, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, hab.symm, hb, h⟩
  · exact ⟨a, hab, ha, h.trans Sym2.eq_swap⟩

lemma mem_gcut_singleton_of_nodiag {D : Finset E} (hD : ∀ e ∈ D, ¬ (ends e).IsDiag) {e : E}
    {v : V} : e ∈ gcut ends D {v} ↔ e ∈ D ∧ v ∈ ends e := by
  classical
  constructor
  · intro h
    obtain ⟨hD', ⟨u, hu, hu'⟩, -⟩ := Finset.mem_filter.1 h
    rw [Finset.mem_singleton] at hu'
    exact ⟨hD', hu' ▸ hu⟩
  · rintro ⟨he, hv⟩
    obtain ⟨a, b, h⟩ := exists_pair (ends e)
    have hab : a ≠ b := fun hab => hD e he (by simp [h, hab])
    rw [mem_gcut_of_pair h]
    rw [h, Sym2.mem_iff] at hv
    refine ⟨he, ?_⟩
    rcases hv with rfl | rfl
    · simp [Ne.symm hab]
    · simp [hab]

lemma mem_gcut_singleton (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) {e : E} {v : V} :
    e ∈ gcut ends D {v} ↔ e ∈ D ∧ v ∈ ends e :=
  mem_gcut_singleton_of_nodiag fun e he => hV.nodiag e (hD he)

lemma gcut_subset (D : Finset E) (S : Finset V) : gcut ends D S ⊆ D := by
  classical exact Finset.filter_subset _ _

lemma inside_subset (D : Finset E) (S : Finset V) : inside ends D S ⊆ D := by
  classical exact Finset.filter_subset _ _

lemma gcut_mono {D D' : Finset E} (h : D ⊆ D') (S : Finset V) : gcut ends D S ⊆ gcut ends D' S := by
  classical exact Finset.filter_subset_filter _ h

lemma gcut_compl [DecidableEq V] (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) (S : Finset V) :
    gcut ends D (W \ S) = gcut ends D S := by
  ext e
  constructor
  · intro h
    have he := gcut_subset D _ h
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair hab] at h ⊢
    simp only [Finset.mem_sdiff] at h
    tauto
  · intro h
    have he := gcut_subset D _ h
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair hab] at h ⊢
    simp only [Finset.mem_sdiff]
    tauto

lemma gcut_self (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) : gcut ends D W = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro h
  have he := gcut_subset D _ h
  obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
  rw [mem_gcut_of_pair hab] at h
  tauto

lemma inside_self (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) : inside ends D W = D := by
  ext e
  constructor
  · exact fun h => inside_subset D W h
  · intro he
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_inside_of_pair hab]
    exact ⟨he, ha, hb⟩

/-- Double counting: summing degrees over `S` counts cut edges once and inner edges twice. -/
lemma sum_degree {β : Type*} [AddCommMonoid β] (hV : Valid ends W F) {D : Finset E}
    (hD : D ⊆ F) (S : Finset V) (x : E → β) :
    ∑ v ∈ S, ∑ e ∈ gcut ends D {v}, x e =
      ∑ e ∈ gcut ends D S, x e + 2 • ∑ e ∈ inside ends D S, x e := by
  classical
  have h1 : ∀ v, ∑ e ∈ gcut ends D {v}, x e = ∑ e ∈ D, if v ∈ ends e then x e else 0 := by
    intro v
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    rw [mem_gcut_singleton hV hD, Finset.mem_filter]
  simp_rw [h1]
  rw [Finset.sum_comm, gcut, inside, Finset.sum_filter, Finset.sum_filter, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  obtain ⟨a, b, hab, -, -, h⟩ := hV.pair (hD he)
  have h2 : ∀ v, (if v ∈ ends e then x e else 0) =
      (if v = a then x e else 0) + (if v = b then x e else 0) := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [h, hab]
    · simp [h, hva]
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [h, Sym2.mem_iff, forall_eq_or_imp, forall_eq, exists_eq_or_imp]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha, hb, two_smul]

lemma even_card_of_mem_poly (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F) :
    Even W.card := by
  by_contra h
  have := hx.2.2.2 W subset_rfl (Nat.not_even_iff_odd.1 h)
  rw [gcut_self hV subset_rfl] at this
  simp at this
  linarith

lemma sum_chi_gcut {M D : Finset E} (hM : M ⊆ D) (S : Finset V) :
    ∑ e ∈ gcut ends D S, chi M e = ((gcut ends M S).card : ℝ) := by
  classical
  simp only [chi]
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp only [gcut, Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, h⟩, hm⟩; exact ⟨hm, h⟩
  · rintro ⟨hm, h⟩; exact ⟨⟨hM hm, h⟩, hm⟩

lemma sum_chi_inside {M D : Finset E} (hM : M ⊆ D) (S : Finset V) :
    ∑ e ∈ inside ends D S, chi M e = ((inside ends M S).card : ℝ) := by
  classical
  simp only [chi]
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp only [inside, Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, h⟩, hm⟩; exact ⟨hm, h⟩
  · rintro ⟨hm, h⟩; exact ⟨⟨hM hm, h⟩, hm⟩

lemma card_gcut_odd (hV : Valid ends W F) {M : Finset E} (hM : IsPM ends W F M) {S : Finset V}
    (hS : S ⊆ W) (hodd : Odd S.card) : Odd (gcut ends M S).card := by
  have h := sum_degree (β := ℕ) hV hM.1 S (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [Finset.sum_congr rfl (fun v hv => hM.2 v (hS hv))] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [h] at hodd
  rcases Nat.even_or_odd (gcut ends M S).card with he | ho
  · exfalso
    rw [Nat.odd_iff] at hodd
    obtain ⟨k, hk⟩ := he
    omega
  · exact ho

lemma chi_mem_poly (hV : Valid ends W F) {M : Finset E} (hM : IsPM ends W F M) :
    chi M ∈ Poly ends W F := by
  refine ⟨fun e he => ?_, fun e => ?_, fun v hv => ?_, fun S hS hodd => ?_⟩
  · simp only [chi, ite_eq_right_iff]; exact fun h => absurd (hM.1 h) he
  · simp only [chi]; split_ifs <;> norm_num
  · rw [sum_chi_gcut hM.1, hM.2 v hv]; simp
  · rw [sum_chi_gcut hM.1]
    have := (card_gcut_odd hV hM hS hodd).pos
    exact_mod_cast this

/-! ### Convex combinations -/

section Hull

variable [Fintype E]

lemma InHull.of_mem {Q : Finset E → Prop} {M : Finset E} (hM : Q M) : InHull Q (chi M) := by
  classical
  refine ⟨fun N => if N = M then 1 else 0, fun N => by dsimp only; split_ifs <;> norm_num,
    fun N hN => ?_, by simp, by simp⟩
  dsimp only at hN
  split_ifs at hN with h
  · exact h ▸ hM
  · exact absurd rfl hN

lemma InHull.mono {Q Q' : Finset E → Prop} (hQ : ∀ M, Q M → Q' M) {x : E → ℝ}
    (h : InHull Q x) : InHull Q' x := by
  obtain ⟨w, h0, h1, h2, h3⟩ := h
  exact ⟨w, h0, fun M hM => hQ M (h1 M hM), h2, h3⟩

lemma InHull.convex {Q : Finset E → Prop} {x y : E → ℝ} (hx : InHull Q x) (hy : InHull Q y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : InHull Q (a • x + b • y) := by
  obtain ⟨w, h0, h1, h2, h3⟩ := hx
  obtain ⟨u, g0, g1, g2, g3⟩ := hy
  refine ⟨fun M => a * w M + b * u M, fun M => by have := h0 M; have := g0 M; positivity,
    fun M hM => ?_, ?_, ?_⟩
  · by_cases hw : w M = 0
    · have : u M ≠ 0 := by intro hu; apply hM; simp [hw, hu]
      exact g1 M this
    · exact h1 M hw
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, g2]; simpa using hab
  · rw [← h3, ← g3, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro M _
    rw [add_smul, mul_smul, mul_smul]

/-- Pushing forward a probability vector along a map to edge sets. -/
lemma InHull.push {ι : Type*} [Fintype ι] {Q : Finset E → Prop} (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i = 1) (φ : ι → Finset E) (hφ : ∀ i, c i ≠ 0 → Q (φ i)) :
    InHull Q (∑ i, c i • chi (φ i)) := by
  classical
  refine ⟨fun M => ∑ i ∈ univ.filter (fun i => φ i = M), c i,
    fun M => Finset.sum_nonneg (fun i _ => hc i), fun M hM => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
    rw [Finset.mem_filter] at hi
    exact hi.2 ▸ hφ i hci
  · rw [Finset.sum_fiberwise]; exact hc1
  · have : ∀ M, (∑ i ∈ univ.filter (fun i => φ i = M), c i) • chi M =
        ∑ i ∈ univ.filter (fun i => φ i = M), c i • chi (φ i) := by
      intro M
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    simp_rw [this]
    rw [Finset.sum_fiberwise]

lemma InHull.exists {Q : Finset E → Prop} {x : E → ℝ} (h : InHull Q x) : ∃ M, Q M := by
  obtain ⟨w, -, h1, h2, -⟩ := h
  have : ∑ M, w M ≠ 0 := by rw [h2]; norm_num
  obtain ⟨M, -, hM⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact ⟨M, h1 M hM⟩

end Hull

/-! ### Topology -/

lemma isClosed_poly (ends : E → Sym2 V) (W : Finset V) (F : Finset E) :
    IsClosed (Poly ends W F) := by
  have e1 : IsClosed {x : E → ℝ | ∀ e, e ∉ F → x e = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply e) continuous_const
  have e2 : IsClosed {x : E → ℝ | ∀ e, 0 ≤ x e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
  have e3 : IsClosed {x : E → ℝ | ∀ v ∈ W, ∑ e ∈ gcut ends F {v}, x e = 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_finsetSum _ fun e _ => continuous_apply e) continuous_const
  have e4 : IsClosed {x : E → ℝ | ∀ S ⊆ W, Odd S.card → 1 ≤ ∑ e ∈ gcut ends F S, x e} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_finsetSum _ fun e _ => continuous_apply e)
  have : Poly ends W F = {x : E → ℝ | ∀ e, e ∉ F → x e = 0} ∩ ({x | ∀ e, 0 ≤ x e} ∩
      ({x | ∀ v ∈ W, ∑ e ∈ gcut ends F {v}, x e = 1} ∩
        {x | ∀ S ⊆ W, Odd S.card → 1 ≤ ∑ e ∈ gcut ends F S, x e})) := by
    ext x; simp [Poly]
  rw [this]
  exact e1.inter (e2.inter (e3.inter e4))

end MatchingPolytope.Multi
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Shrinking a vertex set

Shrinking an active vertex set `R` to one of its vertices `r` collapses all endpoints in `R`
to `r`, deletes the edges inside `R` and keeps all other edges (possibly creating parallel
edges). If `x` lies in the polytope and the cut of `R` is tight, then the restriction of `x`
lies in the polytope of the shrunk multigraph.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*}

open Classical in
/-- Edges after shrinking `R`: those not inside `R`. -/
noncomputable def shrinkF (ends : E → Sym2 V) (F : Finset E) (R : Finset V) : Finset E :=
  F.filter fun e => ∃ u ∈ ends e, u ∉ R

section NoDec

variable {ends : E → Sym2 V} {F : Finset E}

lemma mem_shrinkF {R : Finset V} {e : E} :
    e ∈ shrinkF ends F R ↔ e ∈ F ∧ ∃ u ∈ ends e, u ∉ R := by
  classical
  simp [shrinkF]

lemma shrinkF_subset (R : Finset V) : shrinkF ends F R ⊆ F := fun _ h => (mem_shrinkF.1 h).1

lemma shrinkF_of_subset {R : Finset V} {M : Finset E} (hM : M ⊆ shrinkF ends F R) :
    shrinkF ends M R = M := by
  ext e
  rw [mem_shrinkF]
  exact ⟨fun h => h.1, fun h => ⟨h, (mem_shrinkF.1 (hM h)).2⟩⟩

end NoDec

variable [DecidableEq V]

/-- Collapse the vertices of `R` to `r`. -/
def collapse (R : Finset V) (r : V) (u : V) : V := if u ∈ R then r else u

/-- Endpoints after shrinking `R` to `r`. -/
def shrinkEnds (ends : E → Sym2 V) (R : Finset V) (r : V) : E → Sym2 V :=
  fun e => (ends e).map (collapse R r)

/-- Vertices after shrinking `R` to `r`. -/
def shrinkW (W R : Finset V) (r : V) : Finset V := insert r (W \ R)

variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

lemma shrinkEnds_pair {R : Finset V} {r : V} {e : E} {a b : V} (h : ends e = s(a, b)) :
    shrinkEnds ends R r e = s(collapse R r a, collapse R r b) := by
  simp [shrinkEnds, h]

lemma shrink_valid (hV : Valid ends W F) {R : Finset V} {r : V} (hr : r ∈ R) :
    Valid (shrinkEnds ends R r) (shrinkW W R r) (shrinkF ends F R) := by
  constructor
  · intro e he u hu
    obtain ⟨heF, -⟩ := mem_shrinkF.1 he
    obtain ⟨a, b, -, ha, hb, h⟩ := hV.pair heF
    rw [shrinkEnds_pair h, Sym2.mem_iff] at hu
    simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff]
    rcases hu with rfl | rfl <;> simp only [collapse] <;> split_ifs <;> simp [*]
  · intro e he
    obtain ⟨heF, u, hu, huR⟩ := mem_shrinkF.1 he
    obtain ⟨a, b, hab, -, -, h⟩ := hV.pair heF
    rw [shrinkEnds_pair h, Sym2.mk_isDiag_iff]
    rw [h, Sym2.mem_iff] at hu
    simp only [collapse]
    rcases hu with rfl | rfl
    · simp only [huR, ↓reduceIte]
      split_ifs with hb
      · rintro rfl; exact huR hr
      · exact hab
    · simp only [huR, ↓reduceIte]
      split_ifs with ha
      · rintro rfl; exact huR hr
      · exact hab

lemma card_shrinkW_lt {R : Finset V} (hRW : R ⊆ W) (hR : 1 < R.card) (r : V) :
    (shrinkW W R r).card < W.card := by
  have h1 := Finset.card_insert_le r (W \ R)
  have h2 := Finset.card_sdiff_of_subset hRW
  have h3 := Finset.card_le_card hRW
  unfold shrinkW
  omega

/-- The cut of `T` in the shrunk multigraph is the cut of the preimage of `T`. -/
lemma gcut_shrink (hV : Valid ends W F) {D : Finset E} (hD : D ⊆ F) (R : Finset V) (r : V)
    (T : Finset V) :
    gcut (shrinkEnds ends R r) (shrinkF ends D R) T =
      gcut ends D (W.filter fun u => collapse R r u ∈ T) := by
  ext e
  constructor
  · intro h
    have he := shrinkF_subset R (gcut_subset _ _ h)
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair (shrinkEnds_pair hab), mem_shrinkF] at h
    rw [mem_gcut_of_pair hab]
    simp only [Finset.mem_filter, ha, hb, true_and]
    exact ⟨he, h.2⟩
  · intro h
    have he := gcut_subset _ _ h
    obtain ⟨a, b, -, ha, hb, hab⟩ := hV.pair (hD he)
    rw [mem_gcut_of_pair hab] at h
    simp only [Finset.mem_filter, ha, hb, true_and] at h
    rw [mem_gcut_of_pair (shrinkEnds_pair hab), mem_shrinkF]
    refine ⟨⟨he, ?_⟩, h.2⟩
    rw [hab]
    by_contra hcon
    simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, not_or, not_not] at hcon
    simp only [collapse, hcon.1, hcon.2, ↓reduceIte] at h
    tauto

lemma filter_collapse_self {R : Finset V} {r : V} (hr : r ∈ R) (hRW : R ⊆ W) :
    W.filter (fun u => collapse R r u ∈ ({r} : Finset V)) = R := by
  ext u
  rw [Finset.mem_filter]
  simp only [Finset.mem_singleton, collapse]
  constructor
  · rintro ⟨-, h⟩
    split_ifs at h with hu
    · exact hu
    · exact h ▸ hr
  · intro hu
    exact ⟨hRW hu, by simp [hu]⟩

lemma filter_collapse_other {R : Finset V} {r : V} (hr : r ∈ R) {v : V} (hv : v ∈ W)
    (hvR : v ∉ R) : W.filter (fun u => collapse R r u ∈ ({v} : Finset V)) = {v} := by
  ext u
  rw [Finset.mem_filter]
  simp only [Finset.mem_singleton, collapse]
  constructor
  · rintro ⟨-, h⟩
    split_ifs at h with hu
    · subst h; exact absurd hr hvR
    · exact h
  · rintro rfl
    exact ⟨hv, by simp [hvR]⟩

lemma filter_collapse_odd {R : Finset V} {r : V} (hr : r ∈ R) (hRW : R ⊆ W)
    (hRodd : Odd R.card) {T : Finset V} (hT : T ⊆ shrinkW W R r) (hTodd : Odd T.card) :
    Odd (W.filter fun u => collapse R r u ∈ T).card := by
  by_cases hrT : r ∈ T
  · have hU : W.filter (fun u => collapse R r u ∈ T) = R ∪ T.erase r := by
      ext u
      rw [Finset.mem_filter]
      simp only [Finset.mem_union, Finset.mem_erase, collapse]
      constructor
      · rintro ⟨-, h⟩
        split_ifs at h with hu
        · exact Or.inl hu
        · exact Or.inr ⟨fun h' => hu (h' ▸ hr), h⟩
      · rintro (hu | ⟨hur, hu⟩)
        · exact ⟨hRW hu, by simp [hu, hrT]⟩
        · have := hT hu
          simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at this
          rcases this with h | ⟨huW, huR⟩
          · exact absurd h hur
          · exact ⟨huW, by simp [huR, hu]⟩
    have hdisj : Disjoint R (T.erase r) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      rw [Finset.mem_erase] at hu'
      have := hT hu'.2
      simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at this
      rcases this with h | ⟨-, huR⟩
      · exact hu'.1 h
      · exact huR hu
    rw [hU, Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hrT]
    obtain ⟨k, hk⟩ := hTodd
    rw [hk]
    simpa using hRodd.add_even (even_two_mul k)
  · have hU : W.filter (fun u => collapse R r u ∈ T) = T := by
      ext u
      rw [Finset.mem_filter]
      simp only [collapse]
      constructor
      · rintro ⟨-, h⟩
        split_ifs at h with hu
        · exact absurd h hrT
        · exact h
      · intro hu
        have := hT hu
        simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at this
        rcases this with h | ⟨huW, huR⟩
        · exact absurd (h ▸ hu) hrT
        · exact ⟨huW, by simp [huR, hu]⟩
    rw [hU]; exact hTodd

lemma sum_restr_gcut_shrink (hV : Valid ends W F) (R : Finset V) (r : V) (T : Finset V)
    (x : E → ℝ) :
    ∑ e ∈ gcut (shrinkEnds ends R r) (shrinkF ends F R) T, restr (shrinkF ends F R) x e =
      ∑ e ∈ gcut ends F (W.filter fun u => collapse R r u ∈ T), x e := by
  rw [← gcut_shrink hV subset_rfl R r T]
  apply Finset.sum_congr rfl
  intro e he
  simp [restr, gcut_subset _ _ he]

/-- The restriction of `x` to the shrunk multigraph lies in its polytope. -/
lemma restr_mem_poly_shrink (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    {R : Finset V} {r : V} (hRW : R ⊆ W) (hr : r ∈ R) (hRodd : Odd R.card)
    (htight : ∑ e ∈ gcut ends F R, x e = 1) :
    restr (shrinkF ends F R) x ∈ Poly (shrinkEnds ends R r) (shrinkW W R r) (shrinkF ends F R) := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  refine ⟨fun e he => by simp [restr, he], fun e => ?_, fun v hv => ?_, fun T hT hTodd => ?_⟩
  · simp only [restr]; split_ifs
    · exact hx1 e
    · exact le_rfl
  · rw [sum_restr_gcut_shrink hV]
    simp only [shrinkW, Finset.mem_insert, Finset.mem_sdiff] at hv
    rcases hv with rfl | ⟨hvW, hvR⟩
    · rw [filter_collapse_self hr hRW]; exact htight
    · rw [filter_collapse_other hr hvW hvR]; exact hx2 v hvW
  · rw [sum_restr_gcut_shrink hV]
    exact hx3 _ (Finset.filter_subset _ _) (filter_collapse_odd hr hRW hRodd hT hTodd)

/-- A perfect matching of the shrunk multigraph, seen in the original multigraph. -/
lemma IsPM.of_shrink (hV : Valid ends W F) {R : Finset V} {r : V} (hRW : R ⊆ W) (hr : r ∈ R)
    {M : Finset E} (hM : IsPM (shrinkEnds ends R r) (shrinkW W R r) (shrinkF ends F R) M) :
    M ⊆ shrinkF ends F R ∧ (gcut ends M R).card = 1 ∧
      ∀ v ∈ W, v ∉ R → (gcut ends M {v}).card = 1 := by
  have hMF : M ⊆ F := hM.1.trans (shrinkF_subset R)
  have key : ∀ T, gcut (shrinkEnds ends R r) M T =
      gcut ends M (W.filter fun u => collapse R r u ∈ T) := by
    intro T
    rw [← gcut_shrink hV hMF R r T, shrinkF_of_subset hM.1]
  refine ⟨hM.1, ?_, fun v hv hvR => ?_⟩
  · have := hM.2 r (Finset.mem_insert_self _ _)
    rwa [key, filter_collapse_self hr hRW] at this
  · have := hM.2 v (by simp [shrinkW, hv, hvR])
    rwa [key, filter_collapse_other hr hv hvR] at this

end MatchingPolytope.Multi
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Gluing convex combinations along a tight odd cut

If `x` lies in the polytope, the odd set `S` is tight, and the restrictions of `x` to the two
multigraphs obtained by shrinking `S` and its complement are convex combinations of perfect
matchings, then so is `x`: matchings on both sides are paired up along the cut edges.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*}

/-- Weights of the glued pairs of matchings. -/
noncomputable def gw (C : Finset E) (x : E → ℝ) (w1 w2 : Finset E → ℝ)
    (p : Finset E × Finset E) : ℝ :=
  ∑ g ∈ C, chi p.1 g * chi p.2 g * w1 p.1 * w2 p.2 / x g

lemma chi_nonneg (M : Finset E) (e : E) : 0 ≤ chi M e := by
  unfold chi; split_ifs <;> norm_num

lemma chi_ne_zero {M : Finset E} {e : E} (h : chi M e ≠ 0) : e ∈ M := by
  unfold chi at h; split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

lemma gw_nonneg {C : Finset E} {x : E → ℝ} (hx : ∀ g ∈ C, 0 < x g) {w1 w2 : Finset E → ℝ}
    (h1 : ∀ M, 0 ≤ w1 M) (h2 : ∀ M, 0 ≤ w2 M) (p : Finset E × Finset E) :
    0 ≤ gw C x w1 w2 p := by
  unfold gw
  apply Finset.sum_nonneg
  intro g hg
  have := hx g hg
  have := chi_nonneg p.1 g
  have := chi_nonneg p.2 g
  have := h1 p.1
  have := h2 p.2
  positivity

lemma gw_ne_zero {C : Finset E} {x : E → ℝ} {w1 w2 : Finset E → ℝ} {p : Finset E × Finset E}
    (h : gw C x w1 w2 p ≠ 0) :
    ∃ g ∈ C, g ∈ p.1 ∧ g ∈ p.2 ∧ w1 p.1 ≠ 0 ∧ w2 p.2 ≠ 0 := by
  obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨g, hg, chi_ne_zero ?_, chi_ne_zero ?_, ?_, ?_⟩ <;> intro h0 <;> apply hne <;>
    simp [h0]

lemma gw_left [Fintype E] {C : Finset E} {x : E → ℝ} (hx : ∀ g ∈ C, x g ≠ 0) {w1 w2 : Finset E → ℝ}
    (h2 : ∀ g ∈ C, ∑ N, w2 N * chi N g = x g)
    (h1' : ∀ M, w1 M ≠ 0 → ∑ g ∈ C, chi M g = 1) (φ : Finset E → ℝ) :
    ∑ p, gw C x w1 w2 p * φ p.1 = ∑ M, w1 M * φ M := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro M _
  simp only [gw, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ g ∈ C, ∑ N, chi M g * chi N g * w1 M * w2 N / x g * φ M =
      chi M g * w1 M * φ M := by
    intro g hg
    have e1 : ∀ N, chi M g * chi N g * w1 M * w2 N / x g * φ M =
        (chi M g * w1 M * φ M / x g) * (w2 N * chi N g) := by
      intro N; field_simp
    simp_rw [e1]
    rw [← Finset.mul_sum, h2 g hg]
    field_simp [hx g hg]
  rw [Finset.sum_congr rfl this]
  by_cases hw : w1 M = 0
  · simp [hw]
  · rw [← Finset.sum_mul, ← Finset.sum_mul, h1' M hw]
    ring

lemma gw_swap (C : Finset E) (x : E → ℝ) (w1 w2 : Finset E → ℝ) (p : Finset E × Finset E) :
    gw C x w1 w2 p = gw C x w2 w1 p.swap := by
  unfold gw
  apply Finset.sum_congr rfl
  intro g _
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

lemma gw_right [Fintype E] {C : Finset E} {x : E → ℝ} (hx : ∀ g ∈ C, x g ≠ 0) {w1 w2 : Finset E → ℝ}
    (h1 : ∀ g ∈ C, ∑ M, w1 M * chi M g = x g)
    (h2' : ∀ N, w2 N ≠ 0 → ∑ g ∈ C, chi N g = 1) (ψ : Finset E → ℝ) :
    ∑ p, gw C x w1 w2 p * ψ p.2 = ∑ N, w2 N * ψ N := by
  rw [← gw_left hx h1 h2' ψ]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => by rw [gw_swap]; rfl)

variable {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

lemma gcut_union [DecidableEq E] (M N : Finset E) (T : Finset V) :
    gcut ends (M ∪ N) T = gcut ends M T ∪ gcut ends N T := by
  classical
  ext e
  simp [gcut, or_and_right]

lemma gcut_subset_shrinkF {S R : Finset V} (h : ∀ u, u ∉ S → u ∉ R) :
    gcut ends F S ⊆ shrinkF ends F R := by
  intro e he
  simp only [gcut, Finset.mem_filter] at he
  obtain ⟨heF, -, u, hu, huS⟩ := he
  exact mem_shrinkF.2 ⟨heF, u, hu, h u huS⟩

variable [DecidableEq V]

/-- Gluing two matchings that agree on the cut of `S`. -/
lemma isPM_union [DecidableEq E] (hV : Valid ends W F) {S : Finset V} {M N : Finset E}
    (hM : M ⊆ shrinkF ends F S) (hN : N ⊆ shrinkF ends F (W \ S))
    (hcut : gcut ends M S = gcut ends N S)
    (hMdeg : ∀ v ∈ W, v ∉ S → (gcut ends M {v}).card = 1)
    (hNdeg : ∀ v ∈ W, v ∈ S → (gcut ends N {v}).card = 1) :
    IsPM ends W F (M ∪ N) := by
  have hMF : M ⊆ F := hM.trans (shrinkF_subset _)
  have hNF : N ⊆ F := hN.trans (shrinkF_subset _)
  refine ⟨Finset.union_subset hMF hNF, fun v hv => ?_⟩
  rw [gcut_union]
  by_cases hvS : v ∈ S
  · have : gcut ends M {v} ⊆ gcut ends N {v} := by
      intro e he
      rw [mem_gcut_singleton hV hMF] at he
      obtain ⟨heM, hve⟩ := he
      obtain ⟨-, u, hu, huS⟩ := mem_shrinkF.1 (hM heM)
      have : e ∈ gcut ends M S := by
        simp only [gcut, Finset.mem_filter]
        exact ⟨heM, ⟨v, hve, hvS⟩, ⟨u, hu, huS⟩⟩
      rw [hcut] at this
      rw [mem_gcut_singleton hV hNF]
      exact ⟨gcut_subset _ _ this, hve⟩
    rw [Finset.union_eq_right.2 this]
    exact hNdeg v hv hvS
  · have : gcut ends N {v} ⊆ gcut ends M {v} := by
      intro e he
      rw [mem_gcut_singleton hV hNF] at he
      obtain ⟨heN, hve⟩ := he
      obtain ⟨-, u, hu, huS⟩ := mem_shrinkF.1 (hN heN)
      have huS' : u ∈ S := by
        by_contra h
        exact huS (Finset.mem_sdiff.2 ⟨hV.sub e (hNF heN) u hu, h⟩)
      have : e ∈ gcut ends N S := by
        simp only [gcut, Finset.mem_filter]
        exact ⟨heN, ⟨u, hu, huS'⟩, ⟨v, hve, hvS⟩⟩
      rw [← hcut] at this
      rw [mem_gcut_singleton hV hMF]
      exact ⟨gcut_subset _ _ this, hve⟩
    rw [Finset.union_eq_left.2 this]
    exact hMdeg v hv hvS

lemma mem_gcut_of_mem_both (hV : Valid ends W F) {S : Finset V} {e : E}
    (h1 : e ∈ shrinkF ends F S) (h2 : e ∈ shrinkF ends F (W \ S)) : e ∈ gcut ends F S := by
  obtain ⟨heF, u, hu, huS⟩ := mem_shrinkF.1 h1
  obtain ⟨-, u', hu', hu'S⟩ := mem_shrinkF.1 h2
  have : u' ∈ S := by
    by_contra h
    exact hu'S (Finset.mem_sdiff.2 ⟨hV.sub e heF u' hu', h⟩)
  simp only [gcut, Finset.mem_filter]
  exact ⟨heF, ⟨u', hu', this⟩, ⟨u, hu, huS⟩⟩

lemma gcut_subset_shrinkF' (S : Finset V) :
    gcut ends F S ⊆ shrinkF ends F (W \ S) := by
  intro e he
  simp only [gcut, Finset.mem_filter] at he
  obtain ⟨heF, ⟨u, hu, huS⟩, -⟩ := he
  exact mem_shrinkF.2 ⟨heF, u, hu, fun h => (Finset.mem_sdiff.1 h).2 huS⟩

lemma mem_shrinkF_or (hV : Valid ends W F) {S : Finset V} {e : E} (he : e ∈ F) :
    e ∈ shrinkF ends F S ∨ e ∈ shrinkF ends F (W \ S) := by
  obtain ⟨a, b, -, ha, -, h⟩ := hV.pair he
  by_cases haS : a ∈ S
  · right; exact mem_shrinkF.2 ⟨he, a, by simp [h], fun h' => (Finset.mem_sdiff.1 h').2 haS⟩
  · left; exact mem_shrinkF.2 ⟨he, a, by simp [h], haS⟩

lemma eval_sum_smul_chi [Fintype E] (w : Finset E → ℝ) (e : E) :
    (∑ M, w M • chi M) e = ∑ M, w M * chi M e := by
  simp [Finset.sum_apply]

/-- The gluing step of Schrijver's proof. -/
theorem inHull_glue [Fintype E] (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    (hpos : ∀ e ∈ F, 0 < x e) {S : Finset V} (hSW : S ⊆ W) {s t : V} (hs : s ∈ S)
    (ht : t ∈ W \ S)
    (h1 : InHull (IsPM (shrinkEnds ends S s) (shrinkW W S s) (shrinkF ends F S))
      (restr (shrinkF ends F S) x))
    (h2 : InHull (IsPM (shrinkEnds ends (W \ S) t) (shrinkW W (W \ S) t)
      (shrinkF ends F (W \ S))) (restr (shrinkF ends F (W \ S)) x)) :
    InHull (IsPM ends W F) x := by
  classical
  set F1 := shrinkF ends F S with hF1
  set F2 := shrinkF ends F (W \ S) with hF2
  set C := gcut ends F S with hC
  obtain ⟨w1, h10, h11, h12, h13⟩ := h1
  obtain ⟨w2, h20, h21, h22, h23⟩ := h2
  have hS' : W \ S ⊆ W := Finset.sdiff_subset
  have hWS : W \ (W \ S) = S := Finset.sdiff_sdiff_eq_self hSW
  -- properties of the matchings on each side
  have pm1 : ∀ M, w1 M ≠ 0 → M ⊆ F1 ∧ (gcut ends M S).card = 1 ∧
      ∀ v ∈ W, v ∉ S → (gcut ends M {v}).card = 1 :=
    fun M hM => (h11 M hM).of_shrink hV hSW hs
  have pm2 : ∀ N, w2 N ≠ 0 → N ⊆ F2 ∧ (gcut ends N S).card = 1 ∧
      ∀ v ∈ W, v ∈ S → (gcut ends N {v}).card = 1 := by
    intro N hN
    obtain ⟨a, b, c⟩ := (h21 N hN).of_shrink hV hS' ht
    refine ⟨a, ?_, fun v hv hvS => c v hv (fun h => (Finset.mem_sdiff.1 h).2 hvS)⟩
    rwa [gcut_compl hV (a.trans (shrinkF_subset _))] at b
  have hCF1 : C ⊆ F1 := gcut_subset_shrinkF (fun u hu => hu)
  have hCF2 : C ⊆ F2 := gcut_subset_shrinkF' S
  have hxC : ∀ g ∈ C, x g ≠ 0 := fun g hg => (hpos g (gcut_subset _ _ hg)).ne'
  have ev1 : ∀ e, ∑ M, w1 M * chi M e = restr F1 x e := fun e => by
    rw [← h13, eval_sum_smul_chi]
  have ev2 : ∀ e, ∑ N, w2 N * chi N e = restr F2 x e := fun e => by
    rw [← h23, eval_sum_smul_chi]
  have hc1 : ∀ g ∈ C, ∑ M, w1 M * chi M g = x g := fun g hg => by
    rw [ev1]; simp [restr, hCF1 hg]
  have hc2 : ∀ g ∈ C, ∑ N, w2 N * chi N g = x g := fun g hg => by
    rw [ev2]; simp [restr, hCF2 hg]
  have hd1 : ∀ M, w1 M ≠ 0 → ∑ g ∈ C, chi M g = 1 := fun M hM => by
    obtain ⟨a, b, -⟩ := pm1 M hM
    rw [hC, sum_chi_gcut (a.trans (shrinkF_subset _)), b]; simp
  have hd2 : ∀ N, w2 N ≠ 0 → ∑ g ∈ C, chi N g = 1 := fun N hN => by
    obtain ⟨a, b, -⟩ := pm2 N hN
    rw [hC, sum_chi_gcut (a.trans (shrinkF_subset _)), b]; simp
  -- a nonzero glued weight gives two matchings with the same cut edge
  have hpair : ∀ p : Finset E × Finset E, gw C x w1 w2 p ≠ 0 →
      gcut ends p.1 S = gcut ends p.2 S ∧ w1 p.1 ≠ 0 ∧ w2 p.2 ≠ 0 := by
    intro p hp
    obtain ⟨g, hgC, hg1, hg2, hw1, hw2⟩ := gw_ne_zero hp
    obtain ⟨a1, b1, -⟩ := pm1 _ hw1
    obtain ⟨a2, b2, -⟩ := pm2 _ hw2
    have hgC' := hgC
    simp only [hC, gcut, Finset.mem_filter] at hgC'
    have m1 : g ∈ gcut ends p.1 S := by
      simp only [gcut, Finset.mem_filter]; exact ⟨hg1, hgC'.2⟩
    have m2 : g ∈ gcut ends p.2 S := by
      simp only [gcut, Finset.mem_filter]; exact ⟨hg2, hgC'.2⟩
    obtain ⟨g1, hg1'⟩ := Finset.card_eq_one.1 b1
    obtain ⟨g2, hg2'⟩ := Finset.card_eq_one.1 b2
    rw [hg1'] at m1 ⊢
    rw [hg2'] at m2 ⊢
    rw [Finset.mem_singleton] at m1 m2
    exact ⟨by rw [← m1, ← m2], hw1, hw2⟩
  have hsum : ∑ p, gw C x w1 w2 p = 1 := by
    have := gw_left hxC hc2 hd1 (fun _ => 1)
    simp only [mul_one] at this
    rw [this, h12]
  have key := InHull.push (Q := IsPM ends W F) (gw C x w1 w2) (gw_nonneg
    (fun g hg => hpos g (gcut_subset _ _ hg)) h10 h20) hsum (fun p => p.1 ∪ p.2) (by
      intro p hp
      obtain ⟨hcut, hw1, hw2⟩ := hpair p hp
      obtain ⟨a1, -, c1⟩ := pm1 _ hw1
      obtain ⟨a2, -, c2⟩ := pm2 _ hw2
      exact isPM_union hV a1 a2 hcut c1 c2)
  convert key using 1
  funext e
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases he : e ∈ F1 ∨ e ∉ F2
  · have hterm : ∀ p : Finset E × Finset E,
        gw C x w1 w2 p * chi (p.1 ∪ p.2) e = gw C x w1 w2 p * chi p.1 e := by
      intro p
      by_cases hp : gw C x w1 w2 p = 0
      · simp [hp]
      obtain ⟨hcut, hw1, hw2⟩ := hpair p hp
      obtain ⟨a2, -, -⟩ := pm2 _ hw2
      congr 1
      have : e ∈ p.2 → e ∈ p.1 := by
        intro he2
        have heF2 : e ∈ F2 := a2 he2
        have heF1 : e ∈ F1 := he.resolve_right (not_not.2 heF2)
        have heC : e ∈ gcut ends p.2 S := by
          have := mem_gcut_of_mem_both hV heF1 heF2
          simp only [gcut, Finset.mem_filter] at this ⊢
          exact ⟨he2, this.2⟩
        rw [← hcut] at heC
        exact gcut_subset _ _ heC
      simp only [chi, Finset.mem_union]
      by_cases h1 : e ∈ p.1
      · simp [h1]
      · simp [h1, show e ∉ p.2 from fun h => h1 (this h)]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), gw_left hxC hc2 hd1 (fun M => chi M e), ev1]
    simp only [restr]
    split_ifs with h
    · rfl
    · have heF : e ∉ F := by
        intro heF
        rcases mem_shrinkF_or hV (S := S) heF with h' | h'
        · exact h h'
        · exact (he.resolve_left h) h'
      exact hx.1 e heF
  · push Not at he
    obtain ⟨he1, he2⟩ := he
    have hterm : ∀ p : Finset E × Finset E,
        gw C x w1 w2 p * chi (p.1 ∪ p.2) e = gw C x w1 w2 p * chi p.2 e := by
      intro p
      by_cases hp : gw C x w1 w2 p = 0
      · simp [hp]
      obtain ⟨-, hw1, -⟩ := hpair p hp
      obtain ⟨a1, -, -⟩ := pm1 _ hw1
      congr 1
      have : e ∉ p.1 := fun h => he1 (a1 h)
      simp [chi, this]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), gw_right hxC hc1 hd2 (fun N => chi N e), ev2]
    simp [restr, he2]

end MatchingPolytope.Multi
/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/


/-!
# Schrijver's induction for the perfect matching polytope of a multigraph

We prove by strong induction on `|W| + |F|` that every point of `Poly ends W F` is a convex
combination of incidence vectors of perfect matchings.

A point `y` is *reducible* if some edge has `y e = 0` (delete the edge) or some odd set `S`
with `|S| ≥ 2` and `|W \ S| ≥ 2` is tight (shrink `S` and its complement and glue).
Reducible points are handled by the induction hypothesis. For an irreducible point `x`:

* if the degree map has a nonzero kernel vector `d` (supported on `F`), we move from `x` in the
  directions `±d` until a new constraint becomes tight; both endpoints are reducible and `x`
  is a convex combination of them;
* otherwise `|F| ≤ |W|`; if `|W| ≥ 5` every vertex has degree at least `3` (a vertex of degree
  at most `2` gives a tight odd set of size `3`), which is impossible; if `|W| ≤ 4` a perfect
  matching `M` exists and `x = χ_M` by injectivity of the degree map.
-/


namespace MatchingPolytope.Multi

open Finset

variable {V E : Type*} {ends : E → Sym2 V} {W : Finset V} {F : Finset E}

/-- A point is reducible if an edge has value zero or a nontrivial odd cut is tight. -/
def Reducible [DecidableEq V] (ends : E → Sym2 V) (W : Finset V) (F : Finset E)
    (y : E → ℝ) : Prop :=
  (∃ e ∈ F, y e = 0) ∨
    ∃ S ⊆ W, Odd S.card ∧ 1 < S.card ∧ 1 < (W \ S).card ∧ ∑ e ∈ gcut ends F S, y e = 1

lemma odd_card_sdiff [DecidableEq V] {S : Finset V} (hSW : S ⊆ W) (hW : Even W.card)
    (hS : Odd S.card) :
    Odd (W \ S).card := by
  have h := Finset.card_sdiff_add_card_eq_card hSW
  obtain ⟨a, ha⟩ := hW
  obtain ⟨b, hb⟩ := hS
  exact ⟨a - b - 1, by omega⟩

/-! ### Reducible points -/

section Reducible

lemma gcut_erase [DecidableEq E] (e : E) (T : Finset V) :
    gcut ends (F.erase e) T = (gcut ends F T).erase e := by
  classical
  ext e'
  simp only [gcut, Finset.mem_filter, Finset.mem_erase]
  tauto

lemma mem_poly_erase [DecidableEq E] {y : E → ℝ} (hy : y ∈ Poly ends W F) {e : E} (he0 : y e = 0) :
    y ∈ Poly ends W (F.erase e) := by
  obtain ⟨h0, h1, h2, h3⟩ := hy
  refine ⟨fun e' he' => ?_, h1, fun v hv => ?_, fun S hS hodd => ?_⟩
  · by_cases h : e' = e
    · rw [h, he0]
    · exact h0 e' (fun h' => he' (Finset.mem_erase.2 ⟨h, h'⟩))
  · rw [gcut_erase, Finset.sum_erase _ he0]; exact h2 v hv
  · rw [gcut_erase, Finset.sum_erase _ he0]; exact h3 S hS hodd

/-- Reducible points are in the hull, assuming the theorem for smaller multigraphs. -/
theorem inHull_of_reducible [DecidableEq V] [Fintype E]
    (IH : ∀ (ends' : E → Sym2 V) (W' : Finset V) (F' : Finset E),
      W'.card + F'.card < W.card + F.card → Valid ends' W' F' →
        ∀ x ∈ Poly ends' W' F', InHull (IsPM ends' W' F') x)
    (hV : Valid ends W F) {y : E → ℝ} (hy : y ∈ Poly ends W F) (hr : Reducible ends W F y) :
    InHull (IsPM ends W F) y := by
  classical
  by_cases h0 : ∃ e ∈ F, y e = 0
  · obtain ⟨e, he, he0⟩ := h0
    have hlt : W.card + (F.erase e).card < W.card + F.card := by
      have := Finset.card_erase_lt_of_mem he
      omega
    have := IH ends W (F.erase e) hlt (hV.mono (Finset.erase_subset _ _)) y
      (mem_poly_erase hy he0)
    exact this.mono fun M hM => ⟨hM.1.trans (Finset.erase_subset _ _), hM.2⟩
  · have hpos : ∀ e ∈ F, 0 < y e := by
      intro e he
      refine lt_of_le_of_ne (hy.2.1 e) ?_
      intro h
      exact h0 ⟨e, he, h.symm⟩
    obtain ⟨S, hSW, hSodd, hS1, hWS1, htight⟩ := hr.resolve_left h0
    have hW := even_card_of_mem_poly hV hy
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨t, ht⟩ : (W \ S).Nonempty := Finset.card_pos.1 (by omega)
    have hWSodd := odd_card_sdiff hSW hW hSodd
    have hS' : W \ S ⊆ W := Finset.sdiff_subset
    apply inHull_glue hV hy hpos hSW hs ht
    · apply IH _ _ _ _ (shrink_valid hV hs) _ (restr_mem_poly_shrink hV hy hSW hs hSodd htight)
      have := card_shrinkW_lt hSW hS1 s
      have := Finset.card_le_card (shrinkF_subset (ends := ends) (F := F) S)
      omega
    · apply IH _ _ _ _ (shrink_valid hV ht) _
        (restr_mem_poly_shrink hV hy hS' ht hWSodd (by rwa [gcut_compl hV subset_rfl]))
      have := card_shrinkW_lt hS' hWS1 t
      have := Finset.card_le_card (shrinkF_subset (ends := ends) (F := F) (W \ S))
      omega

end Reducible

/-! ### Moving along kernel directions -/

lemma sum_add_smul (s : Finset E) (y d : E → ℝ) (ε : ℝ) :
    ∑ e ∈ s, (y + ε • d) e = ∑ e ∈ s, y e + ε * ∑ e ∈ s, d e := by
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- From an irreducible point one can move a little in any kernel direction. -/
lemma exists_pos_add_mem [DecidableEq V] (hV : Valid ends W F) {y d : E → ℝ}
    (hy : y ∈ Poly ends W F)
    (hirr : ¬ Reducible ends W F y) (hd : Ker ends W F d) :
    ∃ ε : ℝ, 0 < ε ∧ y + ε • d ∈ Poly ends W F := by
  have hW := even_card_of_mem_poly hV hy
  have hpos : ∀ e ∈ F, 0 < y e := by
    intro e he
    refine lt_of_le_of_ne (hy.2.1 e) ?_
    intro h
    exact hirr (Or.inl ⟨e, he, h.symm⟩)
  have hnt : ∀ S ∈ W.powerset.filter (fun S => Odd S.card ∧ 1 < S.card ∧ 1 < (W \ S).card),
      1 < ∑ e ∈ gcut ends F S, y e := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    refine lt_of_le_of_ne (hy.2.2.2 S hS.1 hS.2.1) ?_
    intro h
    exact hirr (Or.inr ⟨S, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, h.symm⟩)
  have hev : ∀ᶠ ε in nhds (0 : ℝ), (∀ e ∈ F, 0 < y e + ε * d e) ∧
      (∀ S ∈ W.powerset.filter (fun S => Odd S.card ∧ 1 < S.card ∧ 1 < (W \ S).card),
        1 < ∑ e ∈ gcut ends F S, y e + ε * ∑ e ∈ gcut ends F S, d e) := by
    refine Filter.Eventually.and ?_ ?_
    · rw [Filter.eventually_all_finset]
      intro e he
      have hc : Continuous fun ε : ℝ => y e + ε * d e := by fun_prop
      exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using hpos e he)
    · rw [Filter.eventually_all_finset]
      intro S hS
      have hc : Continuous fun ε : ℝ =>
          ∑ e ∈ gcut ends F S, y e + ε * ∑ e ∈ gcut ends F S, d e := by fun_prop
      exact continuousAt_const.eventually_lt hc.continuousAt (by simpa using hnt S hS)
  obtain ⟨ε, hε, hε1, hε2⟩ := hev.exists_gt
  refine ⟨ε, hε, fun e he => ?_, fun e => ?_, fun v hv => ?_, fun S hS hodd => ?_⟩
  · simp [hy.1 e he, hd.1 e he]
  · by_cases he : e ∈ F
    · exact (hε1 e he).le
    · simp [hy.1 e he, hd.1 e he]
  · rw [sum_add_smul, hy.2.2.1 v hv, hd.2 v hv]; ring
  · rw [sum_add_smul]
    by_cases h1 : S.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      have hv : v ∈ W := hS (Finset.mem_singleton_self v)
      rw [hy.2.2.1 v hv, hd.2 v hv]; norm_num
    by_cases h2 : (W \ S).card = 1
    · obtain ⟨v, hv'⟩ := Finset.card_eq_one.1 h2
      have hv : v ∈ W := Finset.sdiff_subset (hv' ▸ Finset.mem_singleton_self v)
      rw [← gcut_compl hV subset_rfl, hv', hy.2.2.1 v hv, hd.2 v hv]; norm_num
    have hodd' := odd_card_sdiff hS hW hodd
    have hS1 : 1 < S.card := by
      obtain ⟨k, hk⟩ := hodd; omega
    have hS2 : 1 < (W \ S).card := by
      obtain ⟨k, hk⟩ := hodd'; omega
    have := hε2 S (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hS, hodd, hS1, hS2⟩)
    exact this.le

lemma exists_neg_of_ker (hV : Valid ends W F) {d : E → ℝ} (hd : Ker ends W F d) (hd0 : d ≠ 0) :
    ∃ e, d e < 0 := by
  by_contra h
  push Not at h
  apply hd0
  funext e
  by_cases he : e ∈ F
  · obtain ⟨a, b, -, ha, -, hab⟩ := hV.pair he
    have hsum := hd.2 a ha
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => h e)] at hsum
    exact hsum e ((mem_gcut_singleton hV subset_rfl).2 ⟨he, by simp [hab]⟩)
  · exact hd.1 e he

/-- Moving from an irreducible point along a nonzero kernel direction reaches a reducible
point. -/
lemma exists_reducible_along [DecidableEq V] (hV : Valid ends W F) {x d : E → ℝ}
    (hx : x ∈ Poly ends W F)
    (hirr : ¬ Reducible ends W F x) (hd : Ker ends W F d) (hd0 : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ Poly ends W F ∧ Reducible ends W F (x + t • d) := by
  obtain ⟨e₀, he₀⟩ := exists_neg_of_ker hV hd hd0
  set T : Set ℝ := {t | 0 ≤ t ∧ x + t • d ∈ Poly ends W F} with hT
  have hbdd : BddAbove T := by
    refine ⟨x e₀ / -d e₀, fun t ht => ?_⟩
    have h := ht.2.2.1 e₀
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcl : IsClosed T := by
    have : T = Set.Ici 0 ∩ (fun t : ℝ => x + t • d) ⁻¹' Poly ends W F := rfl
    rw [this]
    exact isClosed_Ici.inter ((isClosed_poly ends W F).preimage (by fun_prop))
  have hne : T.Nonempty := ⟨0, le_rfl, by simpa using hx⟩
  have hmem := hcl.csSup_mem hne hbdd
  obtain ⟨ε, hε, hεmem⟩ := exists_pos_add_mem hV hx hirr hd
  have hpos : 0 < sSup T := lt_of_lt_of_le hε (le_csSup hbdd ⟨hε.le, hεmem⟩)
  refine ⟨sSup T, hpos, hmem.2, ?_⟩
  by_contra hred
  obtain ⟨ε', hε', hmem'⟩ := exists_pos_add_mem hV hmem.2 hred hd
  have : sSup T + ε' ∈ T := by
    refine ⟨by linarith, ?_⟩
    have heq : x + (sSup T + ε') • d = x + sSup T • d + ε' • d := by
      rw [add_smul, add_assoc]
    rw [heq]; exact hmem'
  have := le_csSup hbdd this
  linarith

/-! ### The injective case -/

lemma exists_ker_of_card_lt [Finite E] (hlt : W.card < F.card) :
    ∃ d, Ker ends W F d ∧ d ≠ 0 := by
  classical
  have := Fintype.ofFinite E
  let L : (E → ℝ) →ₗ[ℝ] (W → ℝ) × ((univ \ F : Finset E) → ℝ) :=
    (LinearMap.pi fun v : W => ∑ e ∈ gcut ends F {(v : V)}, LinearMap.proj e).prod
      (LinearMap.pi fun e : (univ \ F : Finset E) => LinearMap.proj (e : E))
  have hrank : Module.finrank ℝ ((W → ℝ) × ((univ \ F : Finset E) → ℝ)) <
      Module.finrank ℝ (E → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
    have := Finset.card_le_univ F
    omega
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hrank
    (f := L))
  rw [LinearMap.mem_ker] at hd
  refine ⟨d, ⟨fun e he => ?_, fun v hv => ?_⟩, hd0⟩
  · have := congrArg (fun p => p.2 ⟨e, by simp [he]⟩) hd
    simpa [L] using this
  · have := congrArg (fun p => p.1 ⟨v, hv⟩) hd
    simpa [L] using this

lemma exists_pm_small (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    (hW4 : W.card ≤ 4) : ∃ M, IsPM ends W F M := by
  classical
  have hW := even_card_of_mem_poly hV hx
  rcases Nat.eq_zero_or_pos W.card with h0 | hpos
  · refine ⟨∅, Finset.empty_subset _, fun v hv => ?_⟩
    rw [Finset.card_eq_zero.1 h0] at hv
    simp at hv
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  have hsa := hx.2.2.1 a ha
  obtain ⟨e, he, hxe⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsa]; norm_num :
    ∑ e ∈ gcut ends F {a}, x e ≠ 0)
  rw [mem_gcut_singleton hV subset_rfl] at he
  obtain ⟨heF, hae⟩ := he
  obtain ⟨b, hba, hbW, hab⟩ := hV.pair_of_mem heF hae
  have hxe' : 0 < x e := lt_of_le_of_ne (hx.2.1 e) (Ne.symm hxe)
  set A : Finset V := {a, b} with hA
  have hAW : A ⊆ W := by
    intro u hu; simp only [hA, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hAcard : A.card = 2 := Finset.card_pair (Ne.symm hba)
  have hmemA : ∀ v, v ∈ ends e ↔ v ∈ A := by
    intro v; rw [hab]; simp [hA]
  obtain ⟨k, hk⟩ := hW
  have hcases : W.card = 2 ∨ W.card = 4 := by omega
  rcases hcases with h2 | h4
  · -- `W = {a, b}` and `{e}` is a perfect matching
    have hWA : W = A := (Finset.eq_of_subset_of_card_le hAW (by omega)).symm
    refine ⟨{e}, Finset.singleton_subset_iff.2 heF, fun v hv => ?_⟩
    rw [Finset.card_eq_one]
    refine ⟨e, ?_⟩
    ext e'
    rw [mem_gcut_singleton hV (Finset.singleton_subset_iff.2 heF), Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, (hmemA v).2 (hWA ▸ hv)⟩
  · set B := W \ A with hB
    have hBcard : B.card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hAW
      rw [← hB] at this
      omega
    have hBW : B ⊆ W := Finset.sdiff_subset
    -- the inner weights of `A` and `B` agree
    have hA2 := sum_degree hV subset_rfl A x
    have hB2 := sum_degree hV subset_rfl B x
    rw [Finset.sum_congr rfl (fun v hv => hx.2.2.1 v (hAW hv))] at hA2
    rw [Finset.sum_congr rfl (fun v hv => hx.2.2.1 v (hBW hv))] at hB2
    rw [hB, gcut_compl hV subset_rfl] at hB2
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hA2 hB2
    rw [hAcard] at hA2
    rw [← hB, hBcard] at hB2
    have heA : e ∈ inside ends F A := by
      rw [mem_inside_of_pair hab]
      exact ⟨heF, by simp [hA], by simp [hA]⟩
    have hinA : x e ≤ ∑ e ∈ inside ends F A, x e :=
      Finset.single_le_sum (fun e _ => hx.2.1 e) heA
    have hinB : ∑ e ∈ inside ends F B, x e ≠ 0 := by
      push_cast at hA2 hB2
      linarith
    obtain ⟨g, hg, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hinB
    simp only [inside, Finset.mem_filter] at hg
    obtain ⟨hgF, hgB⟩ := hg
    obtain ⟨c, c', hcc', -, -, hgc⟩ := hV.pair hgF
    have hcB : c ∈ B := hgB c (by simp [hgc])
    have hc'B : c' ∈ B := hgB c' (by simp [hgc])
    have hmemB : ∀ v, v ∈ ends g ↔ v ∈ B := by
      intro v
      constructor
      · exact hgB v
      · intro hv
        by_contra hvg
        rw [hgc, Sym2.mem_iff, not_or] at hvg
        have hsub : ({v, c, c'} : Finset V) ⊆ B := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hvg.1, hvg.2]),
          Finset.card_pair hcc'] at this
        omega
    have hdisj : ∀ v, v ∈ A → v ∉ B := fun v hv hvB => (Finset.mem_sdiff.1 hvB).2 hv
    have heg : e ≠ g := by
      rintro rfl
      exact hdisj a (by simp [hA]) ((hmemB a).1 hae)
    have hMF : ({e, g} : Finset E) ⊆ F := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    refine ⟨{e, g}, hMF, fun v hv => ?_⟩
    rw [Finset.card_eq_one]
    by_cases hvA : v ∈ A
    · refine ⟨e, ?_⟩
      ext e'
      rw [mem_gcut_singleton hV hMF, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd ((hmemB v).1 h) (hdisj v hvA)
      · rintro rfl; exact ⟨Or.inl rfl, (hmemA v).2 hvA⟩
    · have hvB : v ∈ B := Finset.mem_sdiff.2 ⟨hv, hvA⟩
      refine ⟨g, ?_⟩
      ext e'
      rw [mem_gcut_singleton hV hMF, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd ((hmemA v).1 h) hvA
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, (hmemB v).2 hvB⟩

/-- In an irreducible point of a multigraph with at least five vertices, every vertex has
degree at least three. -/
lemma three_le_card_gcut [DecidableEq V] (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F)
    (hirr : ¬ Reducible ends W F x) (hW5 : 5 ≤ W.card) {v : V} (hv : v ∈ W) :
    3 ≤ (gcut ends F {v}).card := by
  classical
  by_contra hlt
  push Not at hlt
  set N : Finset V := insert v ((gcut ends F {v}).biUnion
    fun e => W.filter fun u => u ∈ ends e ∧ u ≠ v) with hN
  have hinner : ∀ e ∈ gcut ends F {v}, (W.filter fun u => u ∈ ends e ∧ u ≠ v).card ≤ 1 := by
    intro e he
    rw [mem_gcut_singleton hV subset_rfl] at he
    obtain ⟨b, -, -, hb⟩ := hV.pair_of_mem he.1 he.2
    apply Finset.card_le_one.2
    intro u hu u' hu'
    simp only [Finset.mem_filter, hb, Sym2.mem_iff] at hu hu'
    rcases hu.2.1 with h | h
    · exact absurd h hu.2.2
    rcases hu'.2.1 with h' | h'
    · exact absurd h' hu'.2.2
    rw [h, h']
  have hNcard : N.card ≤ 3 := by
    have h1 := Finset.card_insert_le v ((gcut ends F {v}).biUnion
      fun e => W.filter fun u => u ∈ ends e ∧ u ≠ v)
    have h2 := Finset.card_biUnion_le (s := gcut ends F {v})
      (t := fun e => W.filter fun u => u ∈ ends e ∧ u ≠ v)
    have h3 : ∑ e ∈ gcut ends F {v}, (W.filter fun u => u ∈ ends e ∧ u ≠ v).card ≤
        ∑ e ∈ gcut ends F {v}, 1 := Finset.sum_le_sum hinner
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h3
    rw [← hN] at h1
    omega
  have hNW : N ⊆ W := by
    intro u hu
    rw [hN, Finset.mem_insert, Finset.mem_biUnion] at hu
    rcases hu with rfl | ⟨e, -, hu⟩
    · exact hv
    · exact (Finset.mem_filter.1 hu).1
  obtain ⟨S, hNS, hSW, hS3⟩ := Finset.exists_subsuperset_card_eq hNW hNcard (by omega)
  have hsub : gcut ends F {v} ⊆ inside ends F S := by
    intro e he
    have he' := (mem_gcut_singleton hV subset_rfl).1 he
    simp only [inside, Finset.mem_filter]
    refine ⟨he'.1, fun u hu => hNS ?_⟩
    by_cases huv : u = v
    · rw [huv, hN]; exact Finset.mem_insert_self _ _
    · rw [hN, Finset.mem_insert, Finset.mem_biUnion]
      exact Or.inr ⟨e, he, Finset.mem_filter.2 ⟨hV.sub e he'.1 u hu, hu, huv⟩⟩
  have hdeg := sum_degree hV subset_rfl S x
  rw [Finset.sum_congr rfl (fun u hu => hx.2.2.1 u (hSW hu))] at hdeg
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hS3] at hdeg
  have hin : 1 ≤ ∑ e ∈ inside ends F S, x e := by
    rw [← hx.2.2.1 v hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hx.2.1 e)
  have hodd : Odd S.card := by rw [hS3]; decide
  have hge := hx.2.2.2 S hSW hodd
  apply hirr
  refine Or.inr ⟨S, hSW, hodd, by omega, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hSW
    omega
  · push_cast at hdeg
    linarith

/-! ### The main induction -/

lemma inHull_step [Fintype E]
    (IH : ∀ (ends' : E → Sym2 V) (W' : Finset V) (F' : Finset E),
      W'.card + F'.card < W.card + F.card → Valid ends' W' F' →
        ∀ x ∈ Poly ends' W' F', InHull (IsPM ends' W' F') x)
    (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F) :
    InHull (IsPM ends W F) x := by
  classical
  by_cases hred : Reducible ends W F x
  · exact inHull_of_reducible IH hV hx hred
  by_cases hk : ∃ d, Ker ends W F d ∧ d ≠ 0
  · obtain ⟨d, hd, hd0⟩ := hk
    have hd' : Ker ends W F (-d) :=
      ⟨fun e he => by simp [hd.1 e he], fun v hv => by simp [hd.2 v hv]⟩
    obtain ⟨t1, ht1, hm1, hr1⟩ := exists_reducible_along hV hx hred hd hd0
    obtain ⟨t2, ht2, hm2, hr2⟩ := exists_reducible_along hV hx hred hd' (neg_ne_zero.2 hd0)
    have h1 := inHull_of_reducible IH hV hm1 hr1
    have h2 := inHull_of_reducible IH hV hm2 hr2
    have hconv := h1.convex h2 (a := t2 / (t1 + t2)) (b := t1 / (t1 + t2)) (by positivity)
      (by positivity) (by field_simp; ring)
    convert hconv using 1
    funext e
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    field_simp
    ring
  push Not at hk
  have hFW : F.card ≤ W.card := by
    by_contra h
    obtain ⟨d, hd, hd0⟩ := exists_ker_of_card_lt (ends := ends) (lt_of_not_ge h)
    exact hd0 (hk d hd)
  by_cases hW4 : W.card ≤ 4
  · obtain ⟨M, hM⟩ := exists_pm_small hV hx hW4
    have hchi := chi_mem_poly hV hM
    have hker : Ker ends W F (chi M - x) := by
      refine ⟨fun e he => by simp [hchi.1 e he, hx.1 e he], fun v hv => ?_⟩
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hchi.2.2.1 v hv, hx.2.2.1 v hv, sub_self]
    have := hk _ hker
    rw [sub_eq_zero] at this
    rw [← this]
    exact InHull.of_mem hM
  · exfalso
    have hdeg := sum_degree (β := ℕ) hV subset_rfl W (fun _ => 1)
    rw [gcut_self hV subset_rfl, inside_self hV subset_rfl] at hdeg
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_empty, zero_add] at hdeg
    have h3 : ∑ v ∈ W, 3 ≤ ∑ v ∈ W, (gcut ends F {v}).card :=
      Finset.sum_le_sum fun v hv => three_le_card_gcut hV hx hred (by omega) hv
    simp only [Finset.sum_const, smul_eq_mul] at h3
    omega

/-- **Edmonds' theorem for multigraphs**: every point of the polytope is a convex combination
of perfect matchings. -/
theorem inHull_of_mem_poly [Fintype E] (ends : E → Sym2 V) (W : Finset V) (F : Finset E)
    (hV : Valid ends W F) {x : E → ℝ} (hx : x ∈ Poly ends W F) :
    InHull (IsPM ends W F) x := by
  suffices h : ∀ n : ℕ, ∀ (ends : E → Sym2 V) (W : Finset V) (F : Finset E),
      W.card + F.card = n → Valid ends W F → ∀ x ∈ Poly ends W F, InHull (IsPM ends W F) x from
    h _ ends W F rfl hV x hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ends W F hn hV x hx
    exact inHull_step (fun ends' W' F' hlt hV' y hy => ih _ (hn ▸ hlt) ends' W' F' rfl hV' y hy)
      hV hx

end MatchingPolytope.Multi

namespace OMA.Mo417378R2H2.EvenDual

open Finset MatchingPolytope.Multi

noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]

abbrev Dart (E : Type*) := E × Bool
abbrev Aux (E : Type*) := E ⊕ (Dart E × Dart E)

def extEmb : E ↪ Aux E := ⟨Sum.inl, Sum.inl_injective⟩
def pairEmb : (Dart E × Dart E) ↪ Aux E := ⟨Sum.inr, Sum.inr_injective⟩
def revEmb : (Dart E × Dart E) ↪ Aux E :=
  (Equiv.prodComm _ _).toEmbedding.trans pairEmb

def ends : Aux E → Sym2 (Dart E)
  | .inl e => s((e,false),(e,true))
  | .inr (a,b) => s(a,b)

def allExt : Finset (Aux E) := univ.map extEmb

def block (site : Dart E → V) (v : V) : Finset (Dart E) :=
  univ.filter (fun d => site d = v)

def permitted (site : Dart E → V) : Aux E → Prop
  | .inl _ => True
  | .inr (a,b) => a ≠ b ∧ site a = site b

instance (site : Dart E → V) : DecidablePred (permitted site) := fun j => by
  rcases j with e | ⟨a,b⟩
  · exact isTrue trivial
  · change Decidable (a ≠ b ∧ site a = site b)
    infer_instance

def allEdges (site : Dart E → V) : Finset (Aux E) :=
  univ.filter (permitted site)

def localW (site : Dart E → V) (a : Dart E) : ℝ :=
  1 / (3 * ((block site (site a)).card - 1))

def wgt (site : Dart E → V) (j : Aux E) : ℝ :=
  if j ∈ allEdges site then
    match j with
    | .inl _ => 1 / 3
    | .inr (a,_) => localW site a
  else 0

def extCut (S : Finset (Dart E)) : Finset E :=
  univ.filter fun e => (e,false) ∈ S ↔ (e,true) ∉ S

def crossPairs (site : Dart E → V) (S : Finset (Dart E)) : Finset (Dart E × Dart E) :=
  (S ×ˢ (univ \ S)).filter fun p => site p.1 = site p.2

theorem valid (site : Dart E → V) : Valid (ends : Aux E → _) univ (allEdges site) := by
  refine ⟨fun _ _ _ _ => mem_univ _, ?_⟩
  rintro (e | ⟨a,b⟩) he
  · simp [ends]
  · have hh := (mem_filter.mp he).2.1
    simpa [ends] using hh

theorem allExt_sub (site : Dart E → V) : (allExt : Finset (Aux E)) ⊆ allEdges site := by
  intro e he
  obtain ⟨a,_,rfl⟩ := mem_map.mp he
  simp [allEdges, permitted, extEmb]

theorem allExt_PM (site : Dart E → V) :
    IsPM (ends : Aux E → _) univ (allEdges site) allExt := by
  refine ⟨allExt_sub site, ?_⟩
  rintro ⟨e,b⟩ _
  suffices eq : gcut ends allExt {(e,b)} = {Sum.inl e} by simp [eq]
  ext j
  rw [mem_gcut_singleton (valid site) (allExt_sub site)]
  rcases j with f | ⟨a,c⟩
  · cases b <;> simp [allExt, extEmb, ends, eq_comm]
  · simp [allExt, extEmb]

theorem ext_eq (S : Finset (Dart E)) : gcut ends allExt S = (extCut S).map extEmb := by
  ext j
  rcases j with e | ⟨a,b⟩
  · rw [mem_gcut_of_pair (show ends (Sum.inl e) = s((e,false),(e,true)) from rfl)]
    simp only [allExt, extEmb, mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
      exists_eq_right, mem_univ, true_and, extCut, mem_filter]
    by_cases h₀ : (e,false) ∈ S <;> by_cases h₁ : (e,true) ∈ S <;> simp [h₀,h₁]
  · simp [gcut, allExt, extEmb]

theorem extCut_odd (site : Dart E → V) {S : Finset (Dart E)} (hS : Odd S.card) :
    Odd (extCut S).card := by
  have hp := card_gcut_odd (valid site) (allExt_PM site) (subset_univ S) hS
  rwa [ext_eq, card_map] at hp

theorem cut_eq (site : Dart E → V) (S : Finset (Dart E)) :
    gcut ends (allEdges site) S =
      (extCut S).map extEmb ∪ ((crossPairs site S).map pairEmb ∪ (crossPairs site S).map revEmb) := by
  ext j
  rcases j with e | ⟨a,b⟩
  · rw [mem_gcut_of_pair (show ends (Sum.inl e) = s((e,false),(e,true)) from rfl)]
    simp only [mem_union, allEdges, permitted, mem_filter, mem_univ, true_and, extEmb, pairEmb, revEmb,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Equiv.coe_toEmbedding,
      Equiv.prodComm_apply, mem_map, Sum.inl.injEq, exists_eq_right, Sum.inr_ne_inl,
      and_false, exists_false, or_false, extCut]
    by_cases h₀ : (e,false) ∈ S <;> by_cases h₁ : (e,true) ∈ S <;> simp [h₀,h₁]
  · rw [mem_gcut_of_pair (show ends (Sum.inr (a,b)) = s(a,b) from rfl)]
    have hm (s t : Dart E) : (s,t) ∈ crossPairs site S ↔ s ∈ S ∧ t ∉ S ∧ site s = site t := by
      simp [crossPairs, and_assoc]
    simp only [mem_union, allEdges, permitted, mem_filter, mem_univ, true_and, extEmb, pairEmb,
      Function.Embedding.coeFn_mk, mem_map, Sum.inr.injEq, Sum.inl_ne_inr,
      and_false, exists_false, false_or, exists_eq_right]
    have hre : (∃ x ∈ crossPairs site S, revEmb x = Sum.inr (a,b)) ↔ (b,a) ∈ crossPairs site S := by
      constructor
      · rintro ⟨⟨x,y⟩,hx,hxy⟩
        change Sum.inr (y,x) = (Sum.inr (a,b) : Aux E) at hxy
        injection hxy with hxy
        cases hxy
        exact hx
      · intro h
        exact ⟨(b,a),h,rfl⟩
    rw [hre, hm, hm]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [ha,hb]
    · have hn : a ≠ b := fun h => hb (h ▸ ha)
      simp [ha,hb,hn]
    · have hn : a ≠ b := fun h => ha (h.symm ▸ hb)
      simp [ha,hb,hn,eq_comm]
    · simp [ha,hb]

theorem int_disj (site : Dart E → V) (S : Finset (Dart E)) :
    Disjoint ((crossPairs site S).map pairEmb) ((crossPairs site S).map revEmb) := by
  rw [Finset.disjoint_left]
  intro j h₁ h₂
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_map.mp h₁
  obtain ⟨⟨c,d⟩,hc,hd⟩ := mem_map.mp h₂
  change (Sum.inr (d,c) : Aux E) = Sum.inr (a,b) at hd
  injection hd with he
  cases he
  simp only [crossPairs,mem_filter,mem_product,mem_sdiff,mem_univ,true_and] at ha hc
  exact hc.1.2 ha.1.1

theorem ext_disj (site : Dart E → V) (S : Finset (Dart E)) :
    Disjoint ((extCut S).map extEmb)
      ((crossPairs site S).map pairEmb ∪ (crossPairs site S).map revEmb) := by
  rw [Finset.disjoint_left]
  intro j hj hk
  obtain ⟨e,_,rfl⟩ := mem_map.mp hj
  rcases mem_union.mp hk with h | h <;> obtain ⟨⟨a,b⟩,_,hh⟩ := mem_map.mp h <;> cases hh

theorem ext_weight (site : Dart E → V) (e : E) : wgt site (Sum.inl e) = 1 / 3 := by
  simp [wgt, allEdges, permitted]

theorem intr_weight (site : Dart E → V) {a b : Dart E} (hn : a ≠ b) (h : site a = site b) :
    wgt site (Sum.inr (a,b)) = localW site a := by
  simp [wgt,allEdges,permitted,hn,h]

theorem cut_sum (site : Dart E → V) (S : Finset (Dart E)) :
    (∑ e ∈ gcut ends (allEdges site) S, wgt site e) =
      (extCut S).card / 3 + ∑ p ∈ crossPairs site S, (2 * localW site p.1) := by
  rw [cut_eq, sum_union (ext_disj _ _), sum_union (int_disj _ _)]
  simp only [sum_map]
  congr 1
  · simp [extEmb,ext_weight,div_eq_mul_inv]
  · rw [← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨a,b⟩ h
    simp only [crossPairs,mem_filter,mem_product,mem_sdiff,mem_univ,true_and] at h
    have hn : a ≠ b := fun hab => h.1.2 (hab ▸ h.1.1)
    change wgt site (Sum.inr (a,b)) + wgt site (Sum.inr (b,a)) = _
    rw [intr_weight _ hn h.2, intr_weight _ hn.symm h.2.symm]
    have he : localW site a = localW site b := by unfold localW; rw [h.2]
    rw [← he, two_mul]

variable (site : Dart E → V)
variable (nonloop : ∀ e : E, site (e,false) ≠ site (e,true))

include nonloop in
theorem same_edge_eq {a b : Dart E} (h : a.1 = b.1) (hs : site a = site b) : a = b := by
  obtain ⟨e,i⟩ := a
  obtain ⟨f,j⟩ := b
  simp only at h
  subst f
  cases i <;> cases j
  · rfl
  · exact False.elim (nonloop e hs)
  · exact False.elim (nonloop e hs.symm)
  · rfl

include nonloop in
theorem block_eq_cut (v : V) :
    (block site v).card =
      ((univ : Finset E).filter (fun e => (site (e,false) ∈ ({v} : Finset V)) ≠
        (site (e,true) ∈ ({v} : Finset V)))).card := by
  apply card_bij (fun d _ => d.1)
  · rintro ⟨e,b⟩ he
    have h : site (e,b) = v := (mem_filter.mp he).2
    cases b
    · have h' : site (e,true) ≠ v := by simpa [h] using (nonloop e).symm
      simp [h,h']
    · have h' : site (e,false) ≠ v := by simpa [h] using nonloop e
      simp [h,h']
  · intro a ha b hb h
    exact same_edge_eq site nonloop h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · intro e he
    have hh := (mem_filter.mp he).2
    simp only [mem_singleton] at hh
    by_cases h : site (e,false) = v
    · exact ⟨(e,false),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    · have ht : site (e,true) = v := by by_contra hh'; simp_all
      exact ⟨(e,true),mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩

include nonloop in
theorem block_size
    (hcut : ∀ S : Finset V, ((univ : Finset E).filter
      (fun e => (site (e,false) ∈ S) ≠ (site (e,true) ∈ S))).card ≠ 1)
    (a : Dart E) : 2 ≤ (block site (site a)).card := by
  have hne : (block site (site a)).Nonempty := ⟨a,by simp [block]⟩
  have hp := card_pos.mpr hne
  have h := hcut {site a}
  rw [← block_eq_cut site nonloop] at h
  omega

theorem singleton_ext (a : Dart E) : extCut {a} = {a.1} := by
  rcases a with ⟨e,b⟩
  cases b <;> ext f <;> (by_cases h : f = e <;> simp [extCut,h])

theorem singleton_pairs (a : Dart E) :
    crossPairs site {a} = ({a} : Finset (Dart E)) ×ˢ ((block site (site a)).erase a) := by
  ext p
  obtain ⟨b,c⟩ := p
  simp only [crossPairs,mem_filter,mem_product,mem_singleton,mem_sdiff,mem_univ,true_and,
    mem_erase,block]
  constructor
  · rintro ⟨⟨rfl,h⟩,h'⟩
    exact ⟨rfl,h,h'.symm⟩
  · rintro ⟨rfl,h,h'⟩
    exact ⟨⟨rfl,h⟩,h'.symm⟩

theorem cut_degree (a : Dart E) (ha : 2 ≤ (block site (site a)).card) :
    (∑ j ∈ gcut ends (allEdges site) {a}, wgt site j) = 1 := by
  rw [cut_sum, singleton_ext, singleton_pairs, card_singleton, sum_product, sum_singleton]
  simp only [sum_const, nsmul_eq_mul, localW, Nat.cast_one]
  rw [card_erase_of_mem (by simp [block])]
  have hh : 1 ≤ (block site (site a)).card := by omega
  rw [Nat.cast_sub hh, Nat.cast_one]
  have hp : (1 : ℝ) < ((block site (site a)).card : ℝ) := by exact_mod_cast (show 1 < _ from ha)
  field_simp [sub_ne_zero.mpr hp.ne']
  <;> ring

end

end OMA.Mo417378R2H2.EvenDual

namespace OMA.Mo417378R2H2.EvenDual

open Finset MatchingPolytope.Multi

noncomputable section

variable {E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
variable (site : Dart E → V)
variable (nonloop : ∀ e : E, site (e,false) ≠ site (e,true))
variable (hcut : ∀ S : Finset V, ((univ : Finset E).filter
  (fun e => (site (e,false) ∈ S) ≠ (site (e,true) ∈ S))).card ≠ 1)

theorem localW_nonneg (a : Dart E) : 0 ≤ localW site a := by
  have hb : (1 : ℝ) ≤ (block site (site a)).card := by
    exact_mod_cast (card_pos.mpr (show (block site (site a)).Nonempty from ⟨a,by simp [block]⟩))
  unfold localW
  exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (sub_nonneg.mpr hb))

theorem cutGe_of_split {S : Finset (Dart E)} (hn : (crossPairs site S).Nonempty)
    (hdeg : ∀ a, 2 ≤ (block site (site a)).card) :
    (2 / 3 : ℝ) ≤ ∑ p ∈ crossPairs site S, (2 * localW site p.1) := by
  obtain ⟨⟨a,b⟩,hab⟩ := hn
  simp only [crossPairs,mem_filter,mem_product,mem_sdiff,mem_univ,true_and] at hab
  let K := block site (site a)
  let I := K ∩ S
  let J := K \ S
  have aI : a ∈ I := by simp [I,K,block,hab.1.1]
  have bJ : b ∈ J := by simp [J,K,block,hab.1.2,hab.2.symm]
  have hIJ : (I ×ˢ J) ⊆ crossPairs site S := by
    rintro ⟨x,y⟩ h
    simp only [I,J,K,block,mem_product,mem_inter,mem_sdiff,mem_filter,mem_univ,true_and] at h
    simp [crossPairs,h.1.2,h.2.2,h.1.1.trans h.2.1.symm]
  have hwt : ∑ p ∈ I ×ˢ J, 2 * localW site p.1 =
      (I.card : ℝ) * (J.card : ℝ) * (2 * localW site a) := by
    calc
      _ = ∑ _p ∈ I ×ˢ J, 2 * localW site a := by
        apply sum_congr rfl
        rintro ⟨x,y⟩ hp
        have hx := (mem_inter.mp (mem_product.mp hp).1).1
        have hx' : site x = site a := (mem_filter.mp hx).2
        unfold localW
        rw [hx']
      _ = _ := by simp [card_product, Nat.cast_mul, mul_assoc]
  have hposI : (1 : ℝ) ≤ I.card := by exact_mod_cast (card_pos.mpr ⟨a,aI⟩)
  have hposJ : (1 : ℝ) ≤ J.card := by exact_mod_cast (card_pos.mpr ⟨b,bJ⟩)
  have hIJ' : (I.card : ℝ) + (J.card : ℝ) = K.card := by
    exact_mod_cast (card_inter_add_card_sdiff K S)
  have hK : (1 : ℝ) < K.card := by exact_mod_cast (show 1 < K.card from hdeg a)
  have hD : (0 : ℝ) < (K.card : ℝ) - 1 := by linarith
  have hmul : (K.card : ℝ) - 1 ≤ (I.card : ℝ) * (J.card : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hposI) (sub_nonneg.mpr hposJ)]
  calc
    (2 / 3 : ℝ) = ((K.card : ℝ) - 1) * (2 * localW site a) := by
      change (2 / 3 : ℝ) = ((K.card : ℝ) - 1) * (2 * (1 / (3 * ((K.card : ℝ) - 1))))
      field_simp [hD.ne']
      <;> ring
    _ ≤ (I.card : ℝ) * (J.card : ℝ) * (2 * localW site a) :=
      mul_le_mul_of_nonneg_right hmul (mul_nonneg (by norm_num) (localW_nonneg site a))
    _ ≤ _ := hwt.symm.le.trans (sum_le_sum_of_subset_of_nonneg hIJ
      (fun p _ _ => mul_nonneg (by norm_num) (localW_nonneg site p.1)))

theorem extCut_ge_of_no_split {S : Finset (Dart E)} (hS : Odd S.card)
    (hsplit : ¬ (crossPairs site S).Nonempty)
    (hcut : ∀ T : Finset V, ((univ : Finset E).filter
      (fun e => (site (e,false) ∈ T) ≠ (site (e,true) ∈ T))).card ≠ 1) :
    3 ≤ (extCut S).card := by
  let T := S.image site
  have iffM (a : Dart E) : site a ∈ T ↔ a ∈ S := by
    constructor
    · intro ha
      obtain ⟨b,hb,he⟩ := mem_image.mp ha
      by_contra hh
      apply hsplit
      refine ⟨(b,a),?_⟩
      simp [crossPairs,hb,hh,he]
    · exact fun h => mem_image.mpr ⟨a,h,rfl⟩
  have heq : extCut S = (univ : Finset E).filter
      (fun e => (site (e,false) ∈ T) ≠ (site (e,true) ∈ T)) := by
    ext e
    simp only [extCut,mem_filter,mem_univ,true_and,iffM]
    by_cases hf : (e,false) ∈ S <;> by_cases ht : (e,true) ∈ S <;> simp [hf,ht]
  have hne : (extCut S).card ≠ 1 := heq ▸ hcut T
  have hod := extCut_odd site hS
  rw [Nat.odd_iff] at hod
  omega

-- Give each external edge weight 1/3. The two orientations of each
-- internal pair share the remaining 2/3 of the weight at each dart.
-- An odd set either splits a block or crosses at least three external edges.
include nonloop hcut in
theorem wgt_in_poly :
    wgt site ∈ Poly (ends : Aux E → _) univ (allEdges site) := by
  refine ⟨fun e he => if_neg he, ?_, ?_, ?_⟩
  · intro e
    rcases e with e | ⟨a,b⟩
    · rw [ext_weight]
      norm_num
    · by_cases he : Sum.inr (a,b) ∈ allEdges site
      · rw [wgt, if_pos he]
        exact localW_nonneg site a
      · rw [wgt, if_neg he]
  · intro a _
    exact cut_degree site a (block_size site nonloop hcut a)
  · intro S _ hS
    rw [cut_sum]
    by_cases h : (crossPairs site S).Nonempty
    · have hp : 1 ≤ (extCut S).card := by
        have hd := extCut_odd site hS
        rw [Nat.odd_iff] at hd
        omega
      have hp' : (1 : ℝ) ≤ (extCut S).card := by exact_mod_cast hp
      linarith [cutGe_of_split site h (block_size site nonloop hcut)]
    · have hp := extCut_ge_of_no_split site hS h hcut
      have hp' : (3 : ℝ) ≤ (extCut S).card := by exact_mod_cast hp
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      linarith

theorem matching_bound (W : Finset E)
    (hf : InHull (IsPM (ends : Aux E → _) univ (allEdges site)) (wgt site)) :
    ∃ M, IsPM ends univ (allEdges site) M ∧
      (∑ e ∈ W, chi M (Sum.inl e)) ≤ (W.card : ℝ) / 3 := by
  classical
  obtain ⟨a, ha, haM, hsum, hvec⟩ := hf
  let pw (M : Finset (Aux E)) := ∑ e ∈ W, chi M (Sum.inl e)
  let b : ℝ := (W.card : ℝ) / 3
  have hs : (∑ M, a M * pw M) = b := by
    simp only [pw, mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ e ∈ W, wgt site (Sum.inl e) := by
        apply sum_congr rfl
        intro e _
        have h := congrFun hvec (Sum.inl e)
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
      _ = _ := by simp [ext_weight,b,div_eq_mul_inv]
  by_contra! hn
  have one : ∃ M : Finset (Aux E), 0 < a M := by
    by_contra! he
    have hz : ∀ M, a M = 0 := fun M => le_antisymm (he M) (ha M)
    simp [hz] at hsum
  obtain ⟨M,hM⟩ := one
  have hlt : (∑ _K : Finset (Aux E), a _K * b) < ∑ K, a K * pw K := by
    apply sum_lt_sum
    · intro K _
      by_cases hk : a K = 0
      · simp [hk]
      · exact mul_le_mul_of_nonneg_left (hn K (haM K hk)).le (ha K)
    · exact ⟨M,mem_univ _,mul_lt_mul_of_pos_left (hn M (haM M hM.ne')) hM⟩
  rw [← sum_mul, hsum, one_mul, hs] at hlt
  exact (lt_irrefl _ hlt)

include nonloop in
theorem matched_block_count {M : Finset (Aux E)}
    (hM : IsPM ends univ (allEdges site) M) (v : V) :
    (gcut ends M (block site v)).card =
      ((block site v).filter (fun d => Sum.inl d.1 ∈ M)).card := by
  symm
  apply card_bij (fun d _ => Sum.inl d.1)
  · rintro ⟨e,b⟩ hd
    have hv : site (e,b) = v := (mem_filter.mp (mem_filter.mp hd).1).2
    have he := (mem_filter.mp hd).2
    rw [mem_gcut_of_pair (show ends (Sum.inl e) = s((e,false),(e,true)) from rfl)]
    cases b
    · have hn : site (e,true) ≠ v := by simpa [hv] using (nonloop e).symm
      simp [block,he,hv,hn]
    · have hn : site (e,false) ≠ v := by simpa [hv] using nonloop e
      simp [block,he,hv,hn]
  · intro a ha b hb hab
    exact same_edge_eq site nonloop (Sum.inl_injective hab)
      ((mem_filter.mp (mem_filter.mp ha).1).2.trans (mem_filter.mp (mem_filter.mp hb).1).2.symm)
  · rintro (e | ⟨a,b⟩) he
    · rw [mem_gcut_of_pair (show ends (Sum.inl e) = s((e,false),(e,true)) from rfl)] at he
      rcases he.2.1 with hl | hr
      · exact ⟨(e,false),mem_filter.mpr ⟨hl,he.1⟩,rfl⟩
      · exact ⟨(e,true),mem_filter.mpr ⟨hr,he.1⟩,rfl⟩
    · rw [mem_gcut_of_pair (show ends (Sum.inr (a,b)) = s(a,b) from rfl)] at he
      have h : site a = site b := (mem_filter.mp (hM.1 he.1)).2.2
      simp only [block,mem_filter,mem_univ,true_and,h] at he
      tauto

-- Each dual edge contributes two darts, one to each of its distinct ends.
-- A perfect matching on the darts leaves an even number of nonexternal
-- matches at every site. The chosen dual edges are the unused external edges.
include nonloop hcut in
theorem choose_even (W : Finset E) :
    ∃ T : Finset E, (∀ v : V, Even (((block site v).filter (fun d => d.1 ∈ T)).card)) ∧
      2 * W.card ≤ 3 * (W ∩ T).card := by
  classical
  obtain ⟨M,hM,hbound⟩ := matching_bound site W
    (inHull_of_mem_poly ends univ (allEdges site) (valid site) (wgt_in_poly site nonloop hcut))
  let T := (univ : Finset E).filter (fun e => Sum.inl e ∉ M)
  refine ⟨T, ?_, ?_⟩
  · intro v
    have hD := sum_degree (β := ℕ) (valid site) hM.1 (block site v) (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at hD
    rw [sum_congr rfl (fun a _ => hM.2 a (mem_univ a))] at hD
    simp only [sum_const,smul_eq_mul,mul_one] at hD
    rw [matched_block_count site nonloop hM v] at hD
    refine ⟨(inside ends M (block site v)).card, ?_⟩
    have hp := card_filter_add_card_filter_not (s := block site v) (fun d => Sum.inl d.1 ∈ M)
    have ht : ((block site v).filter (fun d => d.1 ∈ T)) =
        ((block site v).filter (fun d => Sum.inl d.1 ∉ M)) := by
      ext d
      simp [T]
    rw [ht]
    omega
  · have count : (∑ e ∈ W, chi M (Sum.inl e)) =
        ((W.filter (fun e => Sum.inl e ∈ M)).card : ℝ) := calc
      _ = ∑ e ∈ W, if (Sum.inl e : Aux E) ∈ M then (1 : ℝ) else 0 := by
        refine sum_congr rfl (fun e _ => ?_)
        by_cases h : (Sum.inl e : Aux E) ∈ M <;> simp [chi,h]
      _ = _ := sum_boole (R := ℝ) (fun e : E => (Sum.inl e : Aux E) ∈ M) W
    rw [count] at hbound
    have hN : 3 * (W.filter (fun e => Sum.inl e ∈ M)).card ≤ W.card := by
      have h' : (3 : ℝ) * ((W.filter (fun e => Sum.inl e ∈ M)).card : ℝ) ≤ W.card := by linarith
      exact_mod_cast h'
    have hp := card_filter_add_card_filter_not (s := W) (fun e => Sum.inl e ∈ M)
    have ht : W ∩ T = W.filter (fun e => Sum.inl e ∉ M) := by ext e; simp [T]
    rw [ht]
    omega

end

end OMA.Mo417378R2H2.EvenDual

namespace OMA.Mo417378R2H2

open Finset
open OMA.S_mo_417378 (HasPlanarDrawing edges cutSize)

section Square

variable {K : Type*} [AddCommGroup K] [One K] [Fintype K] [DecidableEq K]

theorem sum_square (w : GridEdge K → Bit) (p : GridPoint K) :
    (∑ e : GridEdge K, ((if e.2 = p then w e else 0) + (if dualTo e = p then w e else 0))) =
    w (false,p) + w (false,north p) + (w (true,p) + w (true,east p)) := by
  have hS (q : GridPoint K) : south q = p ↔ q = north p := by
    constructor
    · intro h
      rw [← h]; simp [south,north]
    · rintro rfl
      simp [south,north]
  have hW (q : GridPoint K) : west q = p ↔ q = east p := by
    constructor
    · intro h
      rw [← h]; simp [west,east]
    · rintro rfl
      simp [west,east]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [dualTo,hS,hW,sum_add_distrib,add_comm]

variable (A : GridEdge K → Prop) [DecidablePred A]

def selectedValue (T : Finset (Subtype A)) (e : GridEdge K) : Bit :=
  if h : A e then if ⟨e,h⟩ ∈ T then 1 else 0 else 0

theorem four_sides_even (T : Finset (Subtype A))
    (hT : ∀ p : GridPoint K,
      Even (((EvenDual.block (fun (d : Subtype A × Bool) => dualSite d.1.1 d.2) p).filter
        fun d => d.1 ∈ T).card))
    (p : GridPoint K) :
    selectedValue A T (false,p) + selectedValue A T (false,north p) +
      (selectedValue A T (true,p) + selectedValue A T (true,east p)) = 0 := by
  classical
  let w := selectedValue A T
  let site (d : Subtype A × Bool) := dualSite d.1.1 d.2
  have hzero : ((((EvenDual.block site p).filter (fun d => d.1 ∈ T)).card : ℕ) : Bit) = 0 := by
    obtain ⟨k,hk⟩ := hT p
    change ((EvenDual.block site p).filter (fun d => d.1 ∈ T)).card = k + k at hk
    rw [hk,Nat.cast_add,bit_add_self]
  rw [EvenDual.block, filter_filter, ← sum_boole (R := Bit)] at hzero
  let g (e : GridEdge K) : Bit :=
    (if e.2 = p then w e else 0) + (if dualTo e = p then w e else 0)
  have he : ∑ e : GridEdge K, g e = ∑ e : Subtype A, g e.1 := by
    rw [← Finset.sum_subtype (univ.filter A) (fun e => by simp)]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro e _ he
    have hf : ¬A e := by simpa using he
    simp [g,w,selectedValue,hf]
  rw [Fintype.sum_prod_type] at hzero
  change (∑ e : Subtype A, ∑ b : Bool,
    if site (e,b) = p ∧ e ∈ T then (1 : Bit) else 0) = 0 at hzero
  have hh :
      (∑ e : Subtype A, (∑ b : Bool, if site (e,b) = p ∧ e ∈ T then (1 : Bit) else 0)) =
      ∑ e : Subtype A, g e.1 := by
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    by_cases hm : e ∈ T <;> simp [g,w,site,dualSite,selectedValue,e.2,hm,add_comm]
  calc
    _ = ∑ e : GridEdge K, g e := (sum_square w p).symm
    _ = ∑ e : Subtype A, g e.1 := he
    _ = 0 := hh.symm.trans hzero

end Square

def wrap (k : ℕ) (p : GridPoint ℕ) : GridPoint (ZMod k) := (p.1,p.2)

def wrapEdge (k : ℕ) (e : GridEdge ℕ) : GridEdge (ZMod k) := (e.1,wrap k e.2)

theorem wrap_east (k : ℕ) (p : GridPoint ℕ) : wrap k (east p) = east (wrap k p) := by
  simp [wrap,east]

theorem wrap_north (k : ℕ) (p : GridPoint ℕ) : wrap k (north p) = north (wrap k p) := by
  simp [wrap,north]

theorem wrap_step (k : ℕ) (e : GridEdge ℕ) : wrap k (stepTo e) = stepTo (wrapEdge k e) := by
  obtain ⟨b,p⟩ := e
  cases b <;> simp [stepTo,wrapEdge,wrap_east,wrap_north]

theorem wrap_inj {k : ℕ} {p q : GridPoint ℕ}
    (hp : p.1 < k ∧ p.2 < k) (hq : q.1 < k ∧ q.2 < k) (h : wrap k p = wrap k q) :
    p = q := by
  have h1 := congrArg (fun x : GridPoint (ZMod k) => x.1.val) h
  have h2 := congrArg (fun x : GridPoint (ZMod k) => x.2.val) h
  simp [wrap,ZMod.val_natCast,Nat.mod_eq_of_lt,hp.1,hp.2,hq.1,hq.2] at h1 h2
  exact Prod.ext h1 h2

theorem side_flip (b : Bit) : decide (b = 1) ≠ decide (b + 1 = 1) := by
  revert b
  decide

theorem gridmodel_two_thirds {n : ℕ} {G : SimpleGraph (Fin n)} (D : GridModel G) :
    ∃ s : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G s := by
  classical
  let k := D.limit + 2
  let K := ZMod k
  letI : NeZero k := ⟨by dsimp [k]; omega⟩
  letI : Fact (1 < k) := ⟨by dsimp [k]; omega⟩
  have nz : (1 : K) ≠ 0 := by
    intro h
    have hh := congrArg (ZMod.val (n := k)) h
    rw [ZMod.val_one,ZMod.val_zero] at hh
    exact Nat.one_ne_zero hh
  let lab (x : GridPoint K) : Option (Fin n) :=
    if h : ∃ v, ∃ p ∈ D.cluster v, wrap k p = x then some h.choose else none
  have owns (v : Fin n) (p : GridPoint ℕ) (hp : p ∈ D.cluster v) : lab (wrap k p) = some v := by
    have h : ∃ v, ∃ q ∈ D.cluster v, wrap k q = wrap k p := ⟨v,p,hp,rfl⟩
    dsimp only [lab]
    rw [dif_pos h]
    obtain ⟨q,hq,he⟩ := h.choose_spec
    have bnd (v : Fin n) (q : GridPoint ℕ) (hq : q ∈ D.cluster v) : q.1 < k ∧ q.2 < k :=
      ⟨(D.bounded v q hq).1.trans (by simp [k]),(D.bounded v q hq).2.trans (by simp [k])⟩
    have pq := wrap_inj (bnd _ _ hq) (bnd _ _ hp) he
    subst q
    congr 1
    by_contra hn
    exact Set.disjoint_left.1 (D.disjoint hn) hq hp
  let allowed (e : GridEdge K) := lab e.2 ≠ lab (stepTo e)
  let R := Subtype allowed
  let site (d : R × Bool) : GridPoint K := dualSite d.1.1 d.2
  have nonloop (e : R) : site (e,false) ≠ site (e,true) := dualSite_ne nz e.1
  have hcut (U : Finset (GridPoint K)) :
      ((univ : Finset R).filter (fun e => (site (e,false) ∈ U) ≠ (site (e,true) ∈ U))).card ≠ 1 :=
    dual_no_singleton lab U
  have rep_exists (e : Edge G) : ∃ a : GridEdge ℕ,
      (a.2 ∈ D.cluster e.1.1 ∧ stepTo a ∈ D.cluster e.1.2) ∨
      (a.2 ∈ D.cluster e.1.2 ∧ stepTo a ∈ D.cluster e.1.1) := by
    obtain ⟨p,hp,q,hq,h⟩ := D.contact e
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨(false,p),Or.inl ⟨hp,hq⟩⟩
    · exact ⟨(false,q),Or.inr ⟨hq,hp⟩⟩
    · exact ⟨(true,p),Or.inl ⟨hp,hq⟩⟩
    · exact ⟨(true,q),Or.inr ⟨hq,hp⟩⟩
  choose rep hrep using rep_exists
  have labels (e : Edge G) :
      (lab (wrapEdge k (rep e)).2 = some e.1.1 ∧ lab (stepTo (wrapEdge k (rep e))) = some e.1.2) ∨
      (lab (wrapEdge k (rep e)).2 = some e.1.2 ∧ lab (stepTo (wrapEdge k (rep e))) = some e.1.1) := by
    rw [← wrap_step]
    rcases hrep e with ⟨a,b⟩ | ⟨a,b⟩
    · exact Or.inl ⟨owns _ _ a,owns _ _ b⟩
    · exact Or.inr ⟨owns _ _ a,owns _ _ b⟩
  have allowed_rep (e : Edge G) : allowed (wrapEdge k (rep e)) := by
    change lab (wrapEdge k (rep e)).2 ≠ lab (stepTo (wrapEdge k (rep e)))
    rcases labels e with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] <;>
      simp [(edge_ok e).1.ne, (edge_ok e).1.ne.symm]
  let pick (e : Edge G) : R := ⟨wrapEdge k (rep e),allowed_rep e⟩
  have pick_inj : Function.Injective pick := by
    intro e f h
    have hv : wrapEdge k (rep e) = wrapEdge k (rep f) := congrArg Subtype.val h
    have hl := labels e
    rw [hv] at hl
    have eo := (edge_ok e).1
    have fo := (edge_ok f).1
    rcases hl with ⟨le,re⟩ | ⟨le,re⟩ <;> rcases labels f with ⟨lf,rf⟩ | ⟨lf,rf⟩
    · exact Subtype.ext (Prod.ext (Option.some.inj (le.symm.trans lf)) (Option.some.inj (re.symm.trans rf)))
    · have h1 := Option.some.inj (le.symm.trans lf)
      have h2 := Option.some.inj (re.symm.trans rf)
      omega
    · have h1 := Option.some.inj (le.symm.trans lf)
      have h2 := Option.some.inj (re.symm.trans rf)
      omega
    · exact Subtype.ext (Prod.ext (Option.some.inj (re.symm.trans rf)) (Option.some.inj (le.symm.trans lf)))
  let emb : Edge G ↪ R := ⟨pick,pick_inj⟩
  let W := (univ : Finset (Edge G)).map emb
  obtain ⟨T,hT,ht⟩ := EvenDual.choose_even site nonloop hcut W
  let w (e : GridEdge ℕ) : Bit := selectedValue allowed T (wrapEdge k e)
  have parity (x y : ℕ) :
      w (false,(x,y)) + w (false,(x,y+1)) + (w (true,(x,y)) + w (true,(x+1,y))) = 0 := by
    have h := four_sides_even allowed T hT (wrap k (x,y))
    rw [← wrap_north, ← wrap_east] at h
    exact h
  let c := gridSide w
  have step (e : GridEdge ℕ) : c (stepTo e) = c e.2 + w e := by
    obtain ⟨b,x,y⟩ := e
    cases b
    · exact gridSide_east w parity x y
    · exact gridSide_north w x y
  have step_mono (v : Fin n) (e : GridEdge ℕ) (hp : e.2 ∈ D.cluster v)
      (hq : stepTo e ∈ D.cluster v) : c (stepTo e) = c e.2 := by
    have hd : ¬allowed (wrapEdge k e) := by
      change ¬(lab (wrap k e.2) ≠ lab (stepTo (wrapEdge k e)))
      rw [← wrap_step,owns _ _ hp,owns _ _ hq]
      simp
    rw [step]
    simp [w,selectedValue,hd]
  have same (v : Fin n) {p q : GridPoint ℕ} (h : GridPath (D.cluster v) p q) : c p = c q := by
    induction h with
    | refl => rfl
    | @tail a b _ he ih =>
      obtain ⟨ha,hb,h⟩ := he
      apply ih.trans
      rcases h with rfl | rfl | rfl | rfl
      · exact (step_mono v (false,a) ha hb).symm
      · exact step_mono v (false,b) hb ha
      · exact (step_mono v (true,a) ha hb).symm
      · exact step_mono v (true,b) hb ha
  have atRoot (v : Fin n) (p : GridPoint ℕ) (hp : p ∈ D.cluster v) :
      c p = c (D.root v) := same v (D.connected v p hp _ (D.root_mem v))
  let s (v : Fin n) := decide (c (D.root v) = 1)
  have gained (e : Edge G) (he : pick e ∈ T) : s e.1.1 ≠ s e.1.2 := by
    have hw : w (rep e) = 1 := by
      change selectedValue allowed T (wrapEdge k (rep e)) = 1
      rw [selectedValue,dif_pos (allowed_rep e)]
      exact if_pos he
    have hc := step (rep e)
    rw [hw] at hc
    rcases hrep e with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [atRoot _ _ ha, atRoot _ _ hb] at hc
      unfold s
      rw [hc]
      exact side_flip _
    · rw [atRoot _ _ ha, atRoot _ _ hb] at hc
      unfold s
      rw [hc]
      exact (side_flip _).symm
  let S := (univ : Finset (Edge G)).filter fun e => pick e ∈ T
  have hW : W.card = (edges G).card := by simp [W,Edge,Fintype.card_coe]
  have hS : W ∩ T = S.map emb := by
    ext a
    constructor
    · intro ha
      obtain ⟨e,_,rfl⟩ := mem_map.mp (mem_inter.mp ha).1
      exact mem_map.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp ha).2⟩,rfl⟩
    · intro ha
      obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      exact mem_inter.mpr ⟨mem_map.mpr ⟨e,mem_univ _,rfl⟩,(mem_filter.mp he).2⟩
  have hcard : S.card ≤ cutSize G s := by
    apply card_le_card_of_injOn (f := Subtype.val)
    · intro e he
      exact mem_filter.mpr ⟨e.2,gained e (mem_filter.mp he).2⟩
    · exact Subtype.val_injective.injOn
  rw [hW,hS,card_map] at ht
  exact ⟨s,by omega⟩

end OMA.Mo417378R2H2

theorem OMA.Assembled_mo_417378.sol_H2 : OMA.R_mo_417378_R2.H2 := by
  intro n G drawing _
  obtain ⟨D⟩ := OMA.Mo417378R2H2.gridModel_of_drawing drawing
  exact OMA.Mo417378R2H2.gridmodel_two_thirds D

end PartH2

theorem OMA.solution : type_of% @OMA.S_mo_417378.main :=
  OMA.R_mo_417378_R2.main OMA.Assembled_mo_417378.sol_H1 OMA.Assembled_mo_417378.sol_H2
    OMA.Assembled_mo_417378.sol_H3
