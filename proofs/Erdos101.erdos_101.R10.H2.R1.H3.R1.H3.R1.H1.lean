import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-! Triangle removal on two marked copies and one unrestricted copy of the points. -/

-- Credit: @longvvy

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

namespace MarkedSecants

noncomputable section

abbrev Pt := ℝ × ℝ

def good (P L W : Finset Pt) :=
  (P ×ˢ P ×ˢ P).filter fun t =>
    let side := fun (l x y : Pt) =>
      x.2 = l.1 * x.1 + l.2 ∧ y.2 = l.1 * y.1 + l.2
    let x := t.1
    let y := t.2.1
    let z := t.2.2
    x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
    ∃ a ∈ L, ∃ b ∈ L, ∃ c ∈ L,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ side a x y ∧ side b y z ∧ side c z x

lemma line_unique {x y l m : Pt} (hne : x ≠ y)
    (hx : x.2 = l.1 * x.1 + l.2) (hy : y.2 = l.1 * y.1 + l.2)
    (hx' : x.2 = m.1 * x.1 + m.2) (hy' : y.2 = m.1 * y.1 + m.2) : l = m := by
  have hd : x.1 ≠ y.1 := by
    intro e
    exact hne (Prod.ext e (by rw [hx, hy, e]))
  have hs : l.1 = m.1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
    linarith only [hx, hy, hx', hy']
  exact Prod.ext hs (by rw [hs] at hx; linarith only [hx, hx'])

variable {P L W : Finset Pt}

structure Witness (W : Finset Pt) (q : P × P × P) (l : Pt) : Prop where
  marked₁ : q.1.val ∈ W
  marked₂ : q.2.1.val ∈ W
  xy : q.1.val ≠ q.2.1.val
  yz : q.2.1.val ≠ q.2.2.val
  zx : q.2.2.val ≠ q.1.val
  hx : q.1.val.2 = l.1 * q.1.val.1 + l.2
  hy : q.2.1.val.2 = l.1 * q.2.1.val.1 + l.2
  hz : q.2.2.val.2 = l.1 * q.2.2.val.1 + l.2

lemma selectOne (l : Pt)
    (h : let F := P.filter (fun v => v.2 = l.1 * v.1 + l.2)
         F.card = 4 ∧ 2 ≤ (F.filter (fun v => v ∈ W)).card) :
    ∃ q : P × P × P, Witness W q l := by
  let F := P.filter fun v => v.2 = l.1 * v.1 + l.2
  obtain ⟨hfour, htwo⟩ := h
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp htwo
  obtain ⟨hxF, hxW⟩ := mem_filter.mp hx
  obtain ⟨hyF, hyW⟩ := mem_filter.mp hy
  have hpos : 0 < ((F.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hyF⟩), card_erase_of_mem hxF, hfour]
    decide
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
  obtain ⟨hzx, hzF⟩ := mem_erase.mp hz'
  obtain ⟨hxP, hxL⟩ := mem_filter.mp hxF
  obtain ⟨hyP, hyL⟩ := mem_filter.mp hyF
  obtain ⟨hzP, hzL⟩ := mem_filter.mp hzF
  exact ⟨(⟨x, hxP⟩, ⟨y, hyP⟩, ⟨z, hzP⟩), hxW, hyW, hxy, hzy.symm, hzx, hxL, hyL, hzL⟩

variable {T : Finset (P × P × P)}

structure Selection (L W : Finset Pt) (T : Finset (P × P × P)) : Prop where
  support : ∀ q ∈ T, ∃ l ∈ L, Witness W q l
  unique : ∀ q ∈ T, ∀ r ∈ T, ∀ l, Witness W q l → Witness W r l → q = r

lemma selectAll (pick : L → P × P × P) (hp : ∀ l : L, Witness W (pick l) l.val) :
    ∃ T : Finset (P × P × P), Selection L W T ∧ T.card = L.card := by
  have det : ∀ (l : L) (m : Pt), Witness W (pick l) m → l.val = m := by
    intro l m hm
    exact line_unique (hp l).xy (hp l).hx (hp l).hy hm.hx hm.hy
  have inj : Function.Injective pick := by
    intro l m e
    exact Subtype.ext (det l m.val (by rw [e]; exact hp m))
  refine ⟨L.attach.image pick, ⟨?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨l, _, rfl⟩ := mem_image.mp hq
    exact ⟨l.val, l.property, hp l⟩
  · intro q hq r hr
    obtain ⟨l, _, rfl⟩ := mem_image.mp hq
    obtain ⟨m, _, rfl⟩ := mem_image.mp hr
    intro a hl hm
    exact congrArg pick (Subtype.ext ((det l a hl).trans (det m a hm).symm))
  · rw [card_image_of_injective _ inj, card_attach]

lemma disjoint (h : Selection L W T) : ExplicitDisjoint T where
  inj₀ := by
    intro a b c a' h₁ h₂
    obtain ⟨l, _, p⟩ := h.support _ h₁
    obtain ⟨m, _, r⟩ := h.support _ h₂
    have e : l = m := line_unique p.yz p.hy p.hz r.hy r.hz
    subst m
    exact congrArg Prod.fst (h.unique _ h₁ _ h₂ l p r)
  inj₁ := by
    intro a b c b' h₁ h₂
    obtain ⟨l, _, p⟩ := h.support _ h₁
    obtain ⟨m, _, r⟩ := h.support _ h₂
    have e : l = m := line_unique p.zx p.hz p.hx r.hz r.hx
    subst m
    exact congrArg (fun q : P × P × P => q.2.1) (h.unique _ h₁ _ h₂ l p r)
  inj₂ := by
    intro a b c c' h₁ h₂
    obtain ⟨l, _, p⟩ := h.support _ h₁
    obtain ⟨m, _, r⟩ := h.support _ h₂
    have e : l = m := line_unique p.xy p.hx p.hy r.hx r.hy
    subst m
    exact congrArg (fun q : P × P × P => q.2.2) (h.unique _ h₁ _ h₂ l p r)

lemma few (T : Finset (P × P × P)) [ExplicitDisjoint T] : T.card ≤ P.card ^ 2 := by
  have bound : T.card ≤ (univ : Finset (P × P)).card := by
    apply card_le_card_of_injOn (fun q => (q.1, q.2.1))
    · exact fun _ _ => mem_univ _
    · rintro ⟨a, b, c⟩ h₁ ⟨x, y, z⟩ h₂ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have ec : c = z := ExplicitDisjoint.inj₂ h₁ h₂
      rw [ec]
  simpa only [card_univ, Fintype.card_prod, Fintype.card_coe, sq] using bound

def values (q : P × P × P) : Pt × Pt × Pt := (q.1.val, q.2.1.val, q.2.2.val)

lemma values_injective : Function.Injective (values (P := P)) := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ he
  obtain ⟨ha, hb, hc⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  exact Prod.ext (Subtype.ext ha) (Prod.ext (Subtype.ext hb) (Subtype.ext hc))

-- If two edges use the same line, they come from the same selected triple.
lemma count (h : Selection L W T) :
    ((graph T).cliqueFinset 3).card ≤ (good P L W).card + T.card := by
  let U := (univ : Finset (P × P × P)).filter fun q => values q ∈ good P L W
  have bound : U.card ≤ (good P L W).card := by
    apply card_le_card_of_injOn values
    · exact fun _ hq => (mem_filter.mp hq).2
    · exact values_injective.injOn
  have cover : (graph T).cliqueFinset 3 ⊆ (U ∪ T).map toTriangle := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, c, he, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
    obtain ⟨c', h₁⟩ := Graph.in₀₁_iff.mp hab
    obtain ⟨b', h₂⟩ := Graph.in₀₂_iff.mp hac
    obtain ⟨a', h₃⟩ := Graph.in₁₂_iff.mp hbc
    obtain ⟨l, hl, p⟩ := h.support _ h₁
    obtain ⟨m, hm, r⟩ := h.support _ h₃
    obtain ⟨n, hn, w⟩ := h.support _ h₂
    refine mem_map.mpr ⟨(a, b, c), mem_union.mpr ?_, he.trans (by ext v; simp)⟩
    by_cases ht : (a, b, c) ∈ T
    · exact Or.inr ht
    left
    refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_product.mpr
      ⟨a.property, mem_product.mpr ⟨b.property, c.property⟩⟩,
      p.marked₁, p.marked₂, p.xy, r.yz, w.zx, l, hl, m, hm, n, hn,
      ?_, ?_, ?_, ⟨p.hx, p.hy⟩, ⟨r.hy, r.hz⟩, w.hz, w.hx⟩⟩
    · intro e
      subst m
      have ec : c' = c := congrArg (fun q : P × P × P => q.2.2) (h.unique _ h₁ _ h₃ l p r)
      exact ht (ec ▸ h₁)
    · intro e
      subst n
      have ea : a' = a := congrArg Prod.fst (h.unique _ h₃ _ h₂ m r w)
      exact ht (ea ▸ h₃)
    · intro e
      subst n
      have ec : c' = c := congrArg (fun q : P × P × P => q.2.2) (h.unique _ h₁ _ h₂ l p w)
      exact ht (ec ▸ h₁)
  refine (card_le_card cover).trans ?_
  rw [card_map]
  exact (card_union_le _ _).trans (Nat.add_le_add_right bound _)

end

end MarkedSecants

open MarkedSecants

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R1.H1 := by
  intro ε hε
  let δ := triangleRemovalBound (ε / 9)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  refine ⟨δ / 2, by positivity, N, ?_⟩
  intro P L W hP _ _ hlines hd
  change ε * (P.card : ℝ) ^ 2 ≤ L.card at hd
  change δ / 2 * (P.card : ℝ) ^ 3 ≤ ((good P L W).card : ℝ)
  choose pick hp using fun l : L => selectOne (P := P) (W := W) l.val (hlines l.val l.property)
  obtain ⟨T, h, size⟩ := selectAll (L := L) pick hp
  let _ := MarkedSecants.disjoint h
  have far : (graph T).FarFromTriangleFree (ε / 9) := by
    apply TripartiteFromTriangles.farFromTriangleFree
    rw [size, Fintype.card_coe, Nat.cast_pow, Nat.cast_add, Nat.cast_add]
    linarith only [hd]
  have low := far.le_card_cliqueFinset
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Nat.cast_add, Nat.cast_add] at low
  have high : (((graph T).cliqueFinset 3).card : ℝ) ≤
      (good P L W).card + (P.card : ℝ) ^ 2 := by
    exact_mod_cast (MarkedSecants.count h).trans (Nat.add_le_add_left (few T) _)
  have hn : 2 ≤ (P.card : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hN.le.trans (Nat.cast_le.mpr hP))
  have bound := mul_le_mul_of_nonneg_right hn (sq_nonneg (P.card : ℝ))
  change δ * ((P.card : ℝ) + (P.card + P.card : ℝ)) ^ 3 ≤ _ at low
  linarith only [low, high, bound, sq_nonneg (P.card : ℝ)]
