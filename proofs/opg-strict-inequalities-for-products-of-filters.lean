import OMAStatements.S_opg_strict_inequalities_for_products_of_filters

import Mathlib.Order.Filter.Curry

open Filter Set
open scoped Topology
open OMA.S_opg_strict_inequalities_for_products_of_filters


private abbrev q1 := nhdsWithin (0 : ℝ) (Ioi 0)
private abbrev q2 {α : Type*} (F : Filter α) (s : Set α) := Meshes F s
private abbrev q3 {α β : Type*} (F : Filter α) (G : Filter β) (r : Set (α × β)) :=
  MeetsRectangles F G r
private abbrev q4 {α β : Type*} (F : Filter α) (G : Filter β) :=
  Filter.generate {r | MeetsRectangles F G r}
private abbrev q5 {α β : Type*} (F : Filter α) (G : Filter β) :=
  Filter.generate {r | ∃ t ∈ G, MeetsRectangles F (Filter.principal t) r}
private abbrev q6 {α β : Type*} (F : Filter α) (G : Filter β) :=
  q4 F G < q5 F G ∧ q5 F G < F ×ˢ G

private lemma q7 {α : Type*} (q : Set α → Prop) :
    (⨅ r : {r : Set α // q r}, Filter.principal r.val) = Filter.generate {r | q r} := by
  rw [Filter.generate_eq_biInf, iInf_subtype]
  rfl


private abbrev P := q1

private lemma q8 {S : Set ℝ} (h : q2 P S) {t : ℝ} (ht : 0 < t) :
    ∃ x ∈ S, 0 < x ∧ x < t :=
  h (Ioo 0 t) (Ioo_mem_nhdsGT ht)

private lemma q9 {S : Set ℝ} (h : S ∈ P) : q2 P S := by
  intro T ht
  have hp : (P : Filter ℝ).NeBot := (inferInstance : (𝓝[>] (0 : ℝ)).NeBot)
  exact Filter.nonempty_of_mem (inter_mem h ht)

private def q10 : Set (ℝ × ℝ) := {p | p.1 < p.2}
private def q11 : Set (ℝ × ℝ) := {p | p.2 < p.1}

private lemma q12 : q4 P P = ⊥ := by
  have hlow : q10 ∈ q4 P P := by
    apply Filter.mem_generate_of_mem
    intro X Y hx hy
    obtain ⟨y, hyY, hypos, _⟩ := q8 hy zero_lt_one
    obtain ⟨x, hxX, _, hxy⟩ := q8 hx hypos
    exact ⟨(x,y), ⟨hxX,hyY⟩, hxy⟩
  have hupp : q11 ∈ q4 P P := by
    apply Filter.mem_generate_of_mem
    intro X Y hx hy
    obtain ⟨x, hxX, hxpos, _⟩ := q8 hx zero_lt_one
    obtain ⟨y, hyY, _, hyx⟩ := q8 hy hxpos
    exact ⟨(x,y), ⟨hxX,hyY⟩, hyx⟩
  apply empty_mem_iff_bot.mp
  apply mem_of_superset (inter_mem hlow hupp)
  intro p h
  exact ((lt_asymm (show p.1 < p.2 from h.1)) (show p.2 < p.1 from h.2)).elim

private lemma q13 {S : Set ℝ} {R : Set (ℝ × ℝ)}
    (hR : q3 P (Filter.principal S) R) {y : ℝ} (hy : y ∈ S) :
    {x | (x,y) ∈ R} ∈ P := by
  by_contra hn
  let X : Set ℝ := {x | (x,y) ∉ R}
  have hx : q2 P X := by
    intro T ht
    by_contra h
    apply hn
    apply mem_of_superset ht
    intro x hxt
    by_contra hxy
    exact h ⟨x, hxy, hxt⟩
  have hy' : q2 (Filter.principal S) {y} := by
    intro T ht
    exact ⟨y, rfl, ht hy⟩
  obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, hab⟩ := hR X {y} hx hy'
  have heq : b = y := hb
  subst b
  exact ha hab

private lemma q14 : q5 P P ≠ ⊥ := by
  let iter : Filter (ℝ × ℝ) := Filter.map Prod.swap (P.curry P)
  have le : iter ≤ q5 P P := by
    apply le_generate_iff.mpr
    rintro R ⟨S, hS, hR⟩
    change {y | {x | (x,y) ∈ R} ∈ P} ∈ P
    exact mem_of_superset hS (fun y hy => q13 hR hy)
  intro eq
  have hem : (∅ : Set (ℝ × ℝ)) ∈ iter := le (eq ▸ Filter.empty_mem_iff_bot.mpr rfl)
  change {y : ℝ | {x : ℝ | (x,y) ∈ (∅ : Set (ℝ × ℝ))} ∈ P} ∈ P at hem
  have hp : (P : Filter ℝ).NeBot := (inferInstance : (𝓝[>] (0 : ℝ)).NeBot)
  obtain ⟨y, h⟩ := Filter.nonempty_of_mem hem
  change {x : ℝ | (x,y) ∈ (∅ : Set (ℝ × ℝ))} ∈ P at h
  obtain ⟨_, h'⟩ := Filter.nonempty_of_mem h
  exact h'

private lemma q15 : q5 P P ≤ P ×ˢ P := by
  intro R hR
  obtain ⟨A, hA, B, hB, sub⟩ := mem_prod_iff.mp hR
  apply mem_of_superset _ sub
  apply Filter.mem_generate_of_mem
  refine ⟨B, hB, ?_⟩
  intro X Y hx hy
  obtain ⟨x, hxX, hxa⟩ := hx A hA
  obtain ⟨y, hyY, hyb⟩ := hy B (by exact Subset.rfl)
  exact ⟨(x,y), ⟨hxX,hyY⟩, hxa, hyb⟩

private lemma q16 : q10 ∈ q5 P P := by
  apply Filter.mem_generate_of_mem
  refine ⟨Ioi (0 : ℝ), self_mem_nhdsWithin, ?_⟩
  intro X Y hx hy
  obtain ⟨y, hyY, hypos⟩ := hy _ (by exact Subset.rfl)
  obtain ⟨x, hxX, _, hxy⟩ := q8 hx hypos
  exact ⟨(x,y), ⟨hxX,hyY⟩, hxy⟩

private lemma q17 : q10 ∉ P ×ˢ P := by
  intro h
  obtain ⟨A, hA, B, hB, hrect⟩ := mem_prod_iff.mp h
  obtain ⟨x, hxA, hxpos, _⟩ := q8 (q9 hA) zero_lt_one
  obtain ⟨y, hyB, _, hyx⟩ := q8 (q9 hB) hxpos
  exact (not_lt_of_ge hyx.le) (hrect (show (x,y) ∈ A ×ˢ B from ⟨hxA,hyB⟩))

private lemma q18 : q6 P P := by
  constructor
  · rw [q12]
    exact bot_lt_iff_ne_bot.mpr q14
  · exact lt_of_le_not_ge q15 (fun h => q17 (h q16))

private theorem q19 : BothStrict P P := by
  simpa only [BothStrict, second, oblique, q7] using q18


theorem OMA.solution : type_of% @OMA.S_opg_strict_inequalities_for_products_of_filters.main := by
  let P := nhdsWithin (0 : ℝ) (Ioi 0)
  exact ⟨⟨ℝ, ℝ, P, P, q19⟩, q19⟩
