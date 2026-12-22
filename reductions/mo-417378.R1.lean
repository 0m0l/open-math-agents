-- Credit: @MBimrose
import OMAStatements.S_mo_417378
import Mathlib

/-!
# MO 417378 - reduction R1: maximum cuts in planar graphs, split at the Four Colour Theorem

Source: https://mathoverflow.net/questions/417378 (Licheng Zhang).

The target `OMA.S_mo_417378.main` asks two things about a graph with a planar drawing: clause 1,
that some cut carries at least two thirds of the edges; and clause 2, that a triangular face list
bounds every cut by two thirds and that the bound is attained.

The source's own argument has exactly one non-elementary input: a planar drawing admits a proper
four-colouring. Pairing the four colour classes into the three pairs `{0,1}, {0,2}, {0,3}` and
taking the corresponding cuts, every edge crosses exactly two of the three, so one cut carries
`>= 2/3` of the edges - this is `four_color_cut` below, proved here. The other direction is a pure
face-edge double count, `cutSize_le_two_thirds`, also proved here. The two bounds meet on a
triangulation, which is the attainment clause, `exists_cutSize_eq_two_thirds`, again proved here.

This reduction isolates that single input as `H1` (plain four-colourability of a graph that has a
planar drawing, i.e. the Four Colour Theorem, absent from Mathlib; the drawing is consumed nowhere
else in the argument). Everything else is proved in this file. `main` is therefore not a case split
on paper: it is an assembly of four theorems proved here.

Builds on `proofs/mo-417378.lean`, the same problem’s working file, brief.txt notes dated 2026-12-07, from which
the face-counting lemmas and `four_color_cut` are re-derived here and assembled into a reduction.
-/

namespace OMA.R_mo_417378_R1

open Finset
open OMA.S_mo_417378

variable {n : ℕ}

/-- `H1`: four-colourability of a graph drawn in the plane - the Four Colour Theorem. This is the
single residual literature input; nothing else in the argument uses the drawing. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasPlanarDrawing G →
    ∃ col : Fin n → Fin 4, ∀ ⦃a b⦄, G.Adj a b → col a ≠ col b

/-- `H2`: the pure face-edge double count, independent of `H1` and of any planarity input — in a
vertex set with a triangular face list (every edge in exactly two faces), no cut meets more than
two of the three edges of any face, so no cut carries more than two thirds of the edges. This is
proved below as `H2_closed`; it is carried as a hypothesis only to exhibit the reduction. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasTriangularFaceList G →
    ∀ side : Fin n → Bool, 3 * cutSize G side ≤ 2 * (edges G).card

/-- Swapping coordinates is a bijection between the ordered pairs `u < v` and the pairs `u > v`,
and together they are exactly the off-diagonal pairs, so the former number `choose 2`. -/
theorem card_lt_pairs_of_card_three {s : Finset (Fin n)} (h : s.card = 3) :
    ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)).card = 3 := by
  classical
  have hoff : s.offDiag.card = 6 := by
    rw [Finset.offDiag_card, h]
  have hdisj : Disjoint ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2))
      ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    omega
  have hunion : ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
      ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.2 < p.1)) = s.offDiag := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, hlt⟩ | ⟨⟨h1, h2⟩, hlt⟩)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl ⟨⟨h1, h2⟩, hlt⟩
      · exact Or.inr ⟨⟨h1, h2⟩, hlt⟩
  have hswap : ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
      ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.2 < p.1)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ hxy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.2 hxy.1
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(y, x), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  have hun : ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)).card +
      ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.2 < p.1)).card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hoff]
  omega


/-- Crossing ordered pairs `u < v` of a three-element set with distinct sides number at most two:
they inject into `A × B` (`A` = true-side elements, `B` = false-side elements) and `#A + #B = 3`
forces `#A * #B ≤ 2`. -/
theorem card_crossing_le_two {s : Finset (Fin n)} (h : s.card = 3) (side : Fin n → Bool) :
    (((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)).filter
      (fun p => side p.1 ≠ side p.2)).card ≤ 2 := by
  classical
  set A := s.filter (fun x => side x = true) with hA
  set B := s.filter (fun x => side x = false) with hB
  have hsum : A.card + B.card = 3 := by
    have hnot : s.filter (fun x => ¬ side x = true) = B := by
      rw [hB]
      refine Finset.filter_congr ?_
      intro x _
      cases side x <;> simp
    have hc := Finset.card_filter_add_card_filter_not (s := s) (fun x => side x = true)
    rw [hnot, ← hA] at hc
    omega
  have key : (((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)).filter
      (fun p => side p.1 ≠ side p.2)).card ≤ (A ×ˢ B).card := by
    set f : Fin n × Fin n → Fin n × Fin n :=
      fun p => if side p.1 = true then (p.1, p.2) else (p.2, p.1) with hf
    refine Finset.card_le_card_of_injOn (f := f) ?_ ?_
    · intro p hp
      obtain ⟨hp', hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpm, hlt⟩ := Finset.mem_filter.mp hp'
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
      show f p ∈ A ×ˢ B
      simp only [hf]
      by_cases hs : side p.1 = true
      · rw [if_pos hs]
        have hb : side p.2 = false := by cases hh : side p.2 <;> simp_all
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h1, hs⟩, Finset.mem_filter.mpr ⟨h2, hb⟩⟩
      · rw [if_neg hs]
        have hb : side p.2 = true := by cases hh : side p.2 <;> simp_all
        have hpf : side p.1 = false := by cases hh : side p.1 <;> simp_all
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨h2, hb⟩, Finset.mem_filter.mpr ⟨h1, hpf⟩⟩
    · intro p hp q hq heq
      obtain ⟨hp', hpne⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hplt⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hq', hqne⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hqlt⟩ := Finset.mem_filter.mp hq'
      simp only [hf] at heq
      by_cases he1 : side p.1 = true <;> by_cases he2 : side q.1 = true
      · rw [if_pos he1, if_pos he2, Prod.mk.injEq] at heq
        exact Prod.ext heq.1 heq.2
      · rw [if_pos he1, if_neg he2, Prod.mk.injEq] at heq
        omega
      · rw [if_neg he1, if_pos he2, Prod.mk.injEq] at heq
        omega
      · rw [if_neg he1, if_neg he2, Prod.mk.injEq] at heq
        exact Prod.ext heq.2 heq.1
  calc (((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)).filter
        (fun p => side p.1 ≠ side p.2)).card
      ≤ (A ×ˢ B).card := key
    _ = A.card * B.card := Finset.card_product A B
    _ ≤ 2 := by
        rcases Nat.eq_zero_or_pos A.card with h0 | h0 <;>
          rcases Nat.eq_zero_or_pos B.card with h0' | h0' <;> nlinarith

/-- Edges of `G` with both ends in a face are exactly the ordered pairs `u < v` inside the face. -/
theorem face_edges_eq {m : ℕ} {G : SimpleGraph (Fin n)} {faces : Fin m → Finset (Fin n)}
    (h3 : ∀ f, (faces f).card = 3 ∧ ∀ u ∈ faces f, ∀ v ∈ faces f, u ≠ v → G.Adj u v)
    (f : Fin m) :
    (edges G).filter (fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f) =
      ((faces f ×ˢ faces f).filter (fun p : Fin n × Fin n => p.1 < p.2)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_product, edges]
  constructor
  · rintro ⟨⟨-, hlt, -⟩, h1, h2⟩
    exact ⟨⟨h1, h2⟩, hlt⟩
  · rintro ⟨⟨h1, h2⟩, hlt⟩
    have hne : e.1 ≠ e.2 := by omega
    exact ⟨⟨Finset.mem_univ _, hlt, (h3 f).2 e.1 h1 e.2 h2 hne⟩, h1, h2⟩

/-- Upper bound of clause 2: in a triangulation no two-colouring cuts more than two thirds of the
edges. Double counting over the face-edge incidences. -/
theorem cutSize_le_two_thirds (G : SimpleGraph (Fin n))
    (hfaces : HasTriangularFaceList G) (side : Fin n → Bool) :
    3 * cutSize G side ≤ 2 * (edges G).card := by
  classical
  obtain ⟨m, faces, h3, hfib⟩ := hfaces
  -- the incidence set, indexed by faces
  set Inc : Finset (Sigma fun _ : Fin m => Fin n × Fin n) :=
    univ.sigma (fun f => (edges G).filter (fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f)) with hInc
  have hface3 : ∀ f : Fin m,
      ((edges G).filter (fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f)).card = 3 := by
    intro f
    rw [face_edges_eq h3 f]
    exact card_lt_pairs_of_card_three (h3 f).1
  have hedge2 : ∀ e ∈ edges G,
      (univ.filter (fun f : Fin m => e.1 ∈ faces f ∧ e.2 ∈ faces f)).card = 2 := by
    intro e he
    rw [edges, Finset.mem_filter] at he
    exact hfib e.1 e.2 he.2.2
  -- total incidences, two ways
  have hInc3 : Inc.card = 3 * m := by
    rw [hInc, Finset.card_sigma]
    simp only [hface3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hInc2 : Inc.card = 2 * (edges G).card := by
    rw [hInc, Finset.card_sigma]
    have hstep : ∀ f : Fin m,
        ((edges G).filter (fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f)).card
          = ∑ e ∈ edges G, (if e.1 ∈ faces f ∧ e.2 ∈ faces f then 1 else 0) := by
      intro f
      rw [Finset.card_filter]
    simp only [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ e ∈ edges G,
        (∑ f : Fin m, (if e.1 ∈ faces f ∧ e.2 ∈ faces f then 1 else 0)) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      exact hedge2 e he
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  -- crossing incidences
  set IncX : Finset (Sigma fun _ : Fin m => Fin n × Fin n) :=
    Inc.filter (fun x => side x.2.1 ≠ side x.2.2) with hIncX
  have hXface : IncX.card ≤ 2 * m := by
    rw [hIncX, hInc, Finset.card_filter]
    rw [Finset.sum_sigma]
    -- per face at most 2 crossing edges
    have hface2 : ∀ f : Fin m,
        (((edges G).filter (fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f)).filter
          (fun e => side e.1 ≠ side e.2)).card ≤ 2 := by
      intro f
      rw [face_edges_eq h3 f]
      exact card_crossing_le_two (h3 f).1 side
    calc ∑ x ∈ univ, ∑ y ∈ (edges G).filter (fun e => e.1 ∈ faces x ∧ e.2 ∈ faces x),
            (if side y.1 ≠ side y.2 then 1 else 0)
        = ∑ x : Fin m, (((edges G).filter (fun e => e.1 ∈ faces x ∧ e.2 ∈ faces x)).filter
            (fun e => side e.1 ≠ side e.2)).card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _x : Fin m, 2 := Finset.sum_le_sum fun x _ => hface2 x
      _ = 2 * m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
  have hXedge : IncX.card = 2 * cutSize G side := by
    rw [hIncX, hInc, Finset.card_filter, Finset.sum_sigma]
    have hstep : ∀ a : Fin m,
        (∑ s ∈ (edges G).filter (fun e => e.1 ∈ faces a ∧ e.2 ∈ faces a),
            (if side s.1 ≠ side s.2 then 1 else 0))
          = ∑ s ∈ edges G,
              (if s.1 ∈ faces a ∧ s.2 ∈ faces a then (if side s.1 ≠ side s.2 then 1 else 0)
                else 0) := by
      intro a
      rw [Finset.sum_filter]
    simp only [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ s ∈ edges G,
        (∑ a : Fin m,
          (if s.1 ∈ faces a ∧ s.2 ∈ faces a then (if side s.1 ≠ side s.2 then 1 else 0)
            else 0)) = (if side s.1 ≠ side s.2 then 2 else 0) := by
      intro s hs
      by_cases hsc : side s.1 ≠ side s.2
      · simp only [if_pos hsc, if_pos hsc]
        rw [← Finset.card_filter]
        exact hedge2 s hs
      · simp only [if_neg hsc, if_neg hsc]
        simp
    rw [Finset.sum_congr rfl hinner]
    have hcut' : cutSize G side = ((edges G).filter (fun e => side e.1 ≠ side e.2)).card := rfl
    rw [hcut', Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsc : side s.1 ≠ side s.2 <;> simp [hsc]
  have hcut : cutSize G side = ((edges G).filter (fun e => side e.1 ≠ side e.2)).card := rfl
  rw [hcut]
  omega

/-- The three colour pairs `{0,1}, {0,2}, {0,3}` of a four-colouring. -/
private def pairOf : Fin 3 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | _ => (0, 3)

/-- The `Bool` side of colour `c` for the `i`-th colour pair. -/
private def sideOf (i : Fin 3) (c : Fin 4) : Bool :=
  decide (c = (pairOf i).1) || decide (c = (pairOf i).2)

/-- Two distinct colours are separated by exactly two of the three pairs. -/
lemma sep_count {a b : Fin 4} (h : a ≠ b) :
    (univ.filter (fun i : Fin 3 => sideOf i a ≠ sideOf i b)).card = 2 := by
  revert h
  fin_cases a <;> fin_cases b <;> decide

/-- For a fixed side, the cut size is the sum over edges of the indicator. -/
lemma cutSize_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Bool) :
    cutSize G s = ∑ e ∈ edges G, (if s e.1 ≠ s e.2 then 1 else 0) := by
  classical
  unfold cutSize
  rw [Finset.card_filter]

/-- The three colour-pair cuts of a proper four-colouring cover every edge exactly twice, so one of
them carries at least two thirds of the edges. Pure double counting. -/
theorem four_color_cut {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Fin 4)
    (hproper : ∀ ⦃a b⦄, G.Adj a b → col a ≠ col b) :
    ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side := by
  classical
  have hper : ∀ e ∈ edges G,
      (∑ i : Fin 3,
        (if sideOf i (col e.1) ≠ sideOf i (col e.2) then 1 else 0)) = 2 := by
    intro e he
    rw [edges, Finset.mem_filter] at he
    obtain ⟨-, hlt, hadj⟩ := he
    have hne : col e.1 ≠ col e.2 := hproper hadj
    rw [← Finset.card_filter (fun i : Fin 3 => sideOf i (col e.1) ≠ sideOf i (col e.2))]
    exact sep_count hne
  have hsum : (∑ i : Fin 3, cutSize G (fun x => sideOf i (col x)))
      = 2 * (edges G).card := by
    simp only [cutSize_eq_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hper]
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  by_contra hcon
  push Not at hcon
  have h0 := hcon (fun x => sideOf (0 : Fin 3) (col x))
  have h1 := hcon (fun x => sideOf (1 : Fin 3) (col x))
  have h2 := hcon (fun x => sideOf (2 : Fin 3) (col x))
  rw [Fin.sum_univ_three] at hsum
  omega

/-- `H2` is closed here: it is exactly the double count `cutSize_le_two_thirds`. -/
theorem H2_closed : H2 :=
  fun n G hfaces side => cutSize_le_two_thirds G hfaces side

/-- Clause 1 from `H1`: a proper four-colouring gives three cuts, every edge crosses exactly two
of them, so one carries at least two thirds of the edges (`four_color_cut`, proved here). -/
theorem exists_cutSize_ge_two_thirds (h1 : H1) {n : ℕ} (G : SimpleGraph (Fin n))
    (hdraw : HasPlanarDrawing G) :
    ∃ side : Fin n → Bool, 2 * (edges G).card ≤ 3 * cutSize G side := by
  obtain ⟨col, hproper⟩ := h1 n G hdraw
  exact four_color_cut G col hproper

theorem main : H1 → H2 → type_of% @OMA.S_mo_417378.main := by
  intro h1 h2 n G hdraw
  obtain ⟨side, hge⟩ := exists_cutSize_ge_two_thirds h1 G hdraw
  refine ⟨⟨side, hge⟩, ?_⟩
  intro hfaces
  exact ⟨fun s => h2 n G hfaces s, ⟨side, le_antisymm (h2 n G hfaces side) hge⟩⟩

end OMA.R_mo_417378_R1
