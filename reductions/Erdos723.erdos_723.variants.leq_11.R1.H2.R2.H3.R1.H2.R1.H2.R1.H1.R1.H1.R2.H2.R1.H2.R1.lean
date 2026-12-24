import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1

/-! The four light rows through the exterior double block on heavy lines {3, 7}
partition the eight disjoint interior edges into four two-edge matchings.
Exactly four such partitions exist. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1

open Finset

private abbrev Line := Fin 8 ⊕ Fin 72
private abbrev Block := Finset Line
private abbrev Support := Finset (Fin 8)
private abbrev Graph := Finset Support

private def heavyAt (x : Block) : Support := univ.filter fun i => Sum.inl i ∈ x
private def lightAt (x : Block) : Finset (Fin 72) := univ.filter fun i => Sum.inr i ∈ x
private def shadow (s : Finset Block) (r : Fin 72) : Graph :=
  (s.filter fun x => Sum.inr r ∈ x).image heavyAt

private theorem mem_heavyAt {i : Fin 8} {x : Block} :
    i ∈ heavyAt x ↔ Sum.inl i ∈ x := by simp [heavyAt]

private theorem mem_lightAt {i : Fin 72} {x : Block} :
    i ∈ lightAt x ↔ Sum.inr i ∈ x := by simp [lightAt]

private def Cover (v s c : Finset Block) : Prop :=
  v.card = 61 ∧ s ⊆ v ∧ s.card = 16 ∧ c.card = 50 ∧
  (∀ x ∈ s, (heavyAt x).card = 2 ∧ (lightAt x).card = 9) ∧
  (∀ x ∈ v, x ∉ s → 0 < (heavyAt x).card ∧ (heavyAt x).card ≤ 3 ∧
    2 * (heavyAt x).card + (lightAt x).card = 8) ∧
  (v.filter fun x => (heavyAt x).card = 3).card = 1 ∧
  (∀ i : Fin 8, (s.filter fun x => Sum.inl i ∈ x).card = 4) ∧
  (∀ i : Fin 72, (s.filter fun x => Sum.inr i ∈ x).card = 2) ∧
  (∀ k ∈ c, (heavyAt k).card = 0 ∧ (lightAt k).card = 8) ∧
  (∀ r : Line, (v.filter fun x => r ∈ x).card + (c.filter fun k => r ∈ k).card = 11) ∧
  (∀ r t : Line, r ≠ t → (v.filter fun x => r ∈ x ∧ t ∈ x).card +
    (c.filter fun k => r ∈ k ∧ t ∈ k).card = 1)

private def chart : Graph :=
  {{0,3}, {0,4}, {0,5}, {0,6}, {1,3}, {1,4}, {1,5}, {1,7},
    {2,3}, {2,4}, {2,6}, {2,7}, {3,5}, {4,6}, {5,7}, {6,7}}
private def leftMatching : Graph := {{3,5}, {6,7}}
private def rightMatching : Graph := {{4,6}, {5,7}}
private def relabel (e : Equiv.Perm (Fin 8)) (s : Support) : Support := s.map e.toEmbedding

private def MarkedChart (g : Graph) (t : Support) (l r : Graph) : Prop :=
  ∃ e : Equiv.Perm (Fin 8),
    g = chart.image (relabel e) ∧ t = relabel e {0,1,2} ∧
    l = leftMatching.image (relabel e) ∧ r = rightMatching.image (relabel e)

private def avail37 : Graph :=
  {{0,4}, {0,5}, {0,6}, {1,4}, {1,5}, {2,4}, {2,6}, {4,6}}

private def pairs37 : Finset Graph :=
  {{{0,4}, {1,5}}, {{0,4}, {2,6}}, {{0,5}, {1,4}}, {{0,5}, {2,4}}, {{0,5}, {2,6}},
   {{0,5}, {4,6}}, {{0,6}, {1,4}}, {{0,6}, {1,5}}, {{0,6}, {2,4}}, {{1,4}, {2,6}},
   {{1,5}, {2,4}}, {{1,5}, {2,6}}, {{1,5}, {4,6}}}

private def part1 : Finset Graph :=
  {{{0,4}, {1,5}}, {{0,5}, {4,6}}, {{0,6}, {2,4}}, {{1,4}, {2,6}}}
private def part2 : Finset Graph :=
  {{{0,4}, {2,6}}, {{0,5}, {1,4}}, {{0,6}, {2,4}}, {{1,5}, {4,6}}}
private def part3 : Finset Graph :=
  {{{0,4}, {2,6}}, {{0,5}, {2,4}}, {{0,6}, {1,4}}, {{1,5}, {4,6}}}
private def part4 : Finset Graph :=
  {{{0,4}, {2,6}}, {{0,5}, {4,6}}, {{0,6}, {1,4}}, {{1,5}, {2,4}}}

private theorem chart_disj_37 :
    ∀ a ∈ chart, (∀ i : Fin 8, i ∈ a → i ∉ ({3, 7} : Support)) → a ∈ avail37 := by
  intro a ha hd
  simp only [chart, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | (exfalso; exact (hd 3 (by decide) (by decide))) | (exfalso; exact (hd 7 (by decide) (by decide)))

private theorem pair_in_pairs37 :
    ∀ a ∈ avail37, ∀ b ∈ avail37, (∀ i : Fin 8, i ∈ a → i ∉ b) → ({a, b} : Graph) ∈ pairs37 := by
  intro a ha b hb hd
  simp only [avail37, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | decide
    | (exfalso; exact hd 0 (by decide) (by decide))
    | (exfalso; exact hd 1 (by decide) (by decide))
    | (exfalso; exact hd 2 (by decide) (by decide))
    | (exfalso; exact hd 4 (by decide) (by decide))
    | (exfalso; exact hd 5 (by decide) (by decide))
    | (exfalso; exact hd 6 (by decide) (by decide))

private theorem pairs37_spec :
    ∀ m ∈ pairs37, m.card = 2 ∧ m ⊆ avail37 := by
  intro m hm
  simp only [pairs37, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem pairs37_04 :
    ∀ m ∈ pairs37, ({0, 4} : Support) ∈ m →
      m = {{0, 4}, {1, 5}} ∨ m = {{0, 4}, {2, 6}} := by
  intro m hm h
  simp only [pairs37, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs37_46 :
    ∀ m ∈ pairs37, ({4, 6} : Support) ∈ m →
      m = {{0, 5}, {4, 6}} ∨ m = {{1, 5}, {4, 6}} := by
  intro m hm h
  simp only [pairs37, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs37_06 :
    ∀ m ∈ pairs37, ({0, 6} : Support) ∈ m →
      m = {{0, 6}, {1, 4}} ∨ m = {{0, 6}, {1, 5}} ∨ m = {{0, 6}, {2, 4}} := by
  intro m hm h
  simp only [pairs37, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs37_14 :
    ∀ m ∈ pairs37, ({1, 4} : Support) ∈ m →
      m = {{0, 5}, {1, 4}} ∨ m = {{0, 6}, {1, 4}} ∨ m = {{1, 4}, {2, 6}} := by
  intro m hm h
  simp only [pairs37, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem pairs37_24 :
    ∀ m ∈ pairs37, ({2, 4} : Support) ∈ m →
      m = {{0, 5}, {2, 4}} ∨ m = {{0, 6}, {2, 4}} ∨ m = {{1, 5}, {2, 4}} := by
  intro m hm h
  simp only [pairs37, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    revert h <;> decide

private theorem classify_part37 {P : Finset Graph} (hsub : P ⊆ pairs37) (hcard : P.card = 4)
    (hdisj : ∀ m₁ ∈ P, ∀ m₂ ∈ P, m₁ ≠ m₂ → Disjoint m₁ m₂) :
    P ∈ ({part1, part2, part3, part4} : Finset (Finset Graph)) := by
  have hmem_card (m : Graph) (hm : m ∈ P) : m.card = 2 := (pairs37_spec m (hsub hm)).1
  have hmem_sub (m : Graph) (hm : m ∈ P) : m ⊆ avail37 := (pairs37_spec m (hsub hm)).2
  have hbi_sub : P.biUnion (fun m => m) ⊆ avail37 := by
    intro e he
    obtain ⟨m, hm, hem⟩ := mem_biUnion.mp he
    exact hmem_sub m hm hem
  have hbi_card : (P.biUnion (fun m => m)).card = 8 := by
    rw [card_biUnion (fun m₁ hm₁ m₂ hm₂ hne => hdisj m₁ hm₁ m₂ hm₂ hne)]
    calc ∑ m ∈ P, m.card = ∑ _m ∈ P, 2 := sum_congr rfl fun m hm => hmem_card m hm
      _ = P.card * 2 := by simp
      _ = 8 := by omega
  have hbi_eq : P.biUnion (fun m => m) = avail37 :=
    eq_of_subset_of_card_le hbi_sub (by rw [hbi_card]; decide)
  have cover_edge (e : Support) (he : e ∈ avail37) : ∃ m ∈ P, e ∈ m := by
    have : e ∈ P.biUnion (fun m => m) := hbi_eq ▸ he
    exact mem_biUnion.mp this
  have no_share {m₁ m₂ : Graph} (hm₁ : m₁ ∈ P) (hm₂ : m₂ ∈ P) (hne : m₁ ≠ m₂)
      {e : Support} (he₁ : e ∈ m₁) (he₂ : e ∈ m₂) : False :=
    disjoint_left.mp (hdisj m₁ hm₁ m₂ hm₂ hne) he₁ he₂
  have eq_of_four {a b c d : Graph} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P)
      (h4 : ({a, b, c, d} : Finset Graph).card = 4) : P = {a, b, c, d} := by
    have hsub4 : ({a, b, c, d} : Finset Graph) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact (eq_of_subset_of_card_le hsub4 (by omega)).symm
  obtain ⟨m04, hm04P, h04⟩ := cover_edge {0, 4} (by decide)
  obtain ⟨m46, hm46P, h46⟩ := cover_edge {4, 6} (by decide)
  obtain ⟨m06, hm06P, h06⟩ := cover_edge {0, 6} (by decide)
  obtain ⟨m14, hm14P, h14⟩ := cover_edge {1, 4} (by decide)
  obtain ⟨m24, hm24P, h24⟩ := cover_edge {2, 4} (by decide)
  have hm04 := pairs37_04 m04 (hsub hm04P) h04
  have hm46 := pairs37_46 m46 (hsub hm46P) h46
  have hm06 := pairs37_06 m06 (hsub hm06P) h06
  have hm14 := pairs37_14 m14 (hsub hm14P) h14
  have hm24 := pairs37_24 m24 (hsub hm24P) h24
  rcases hm04 with rfl | rfl <;> rcases hm46 with rfl | rfl
  · -- m04 = {{0,4},{1,5}}, m46 = {{0,5},{4,6}} -> part1
    rcases hm06 with rfl | rfl | rfl
    · rcases hm24 with rfl | rfl | rfl
      · exact (no_share hm46P hm24P (by decide) (by decide : ({0, 5} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm06P hm24P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm04P hm24P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
    · exact (no_share hm04P hm06P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
    · rcases hm14 with rfl | rfl | rfl
      · exact (no_share hm46P hm14P (by decide) (by decide : ({0, 5} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm06P hm14P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
      · have hP := eq_of_four hm04P hm46P hm06P hm14P (by decide)
        rw [hP]; decide
  · -- m04 = {{0,4},{1,5}}, m46 = {{1,5},{4,6}} -> impossible
    exact (no_share hm04P hm46P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
  · -- m04 = {{0,4},{2,6}}, m46 = {{0,5},{4,6}} -> part4
    rcases hm14 with rfl | rfl | rfl
    · exact (no_share hm46P hm14P (by decide) (by decide : ({0, 5} : Support) ∈ _) (by decide)).elim
    · rcases hm24 with rfl | rfl | rfl
      · exact (no_share hm46P hm24P (by decide) (by decide : ({0, 5} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm14P hm24P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
      · have hP := eq_of_four hm04P hm46P hm14P hm24P (by decide)
        rw [hP]; decide
    · exact (no_share hm04P hm14P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim
  · -- m04 = {{0,4},{2,6}}, m46 = {{1,5},{4,6}} -> part2 or part3
    rcases hm14 with rfl | rfl | rfl
    · rcases hm24 with rfl | rfl | rfl
      · exact (no_share hm14P hm24P (by decide) (by decide : ({0, 5} : Support) ∈ _) (by decide)).elim
      · have hP := eq_of_four hm04P hm14P hm24P hm46P (by decide)
        rw [hP]; decide
      · exact (no_share hm46P hm24P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
    · rcases hm24 with rfl | rfl | rfl
      · have hP := eq_of_four hm04P hm24P hm14P hm46P (by decide)
        rw [hP]; decide
      · exact (no_share hm14P hm24P (by decide) (by decide : ({0, 6} : Support) ∈ _) (by decide)).elim
      · exact (no_share hm46P hm24P (by decide) (by decide : ({1, 5} : Support) ∈ _) (by decide)).elim
    · exact (no_share hm04P hm14P (by decide) (by decide : ({2, 6} : Support) ∈ _) (by decide)).elim

private theorem relabel_symm_apply (e : Equiv.Perm (Fin 8)) (s : Support) :
    relabel e.symm (relabel e s) = s := by
  ext i
  simp [relabel]

private theorem relabel_inj (e : Equiv.Perm (Fin 8)) : Function.Injective (relabel e) := by
  intro a b h
  have := congrArg (relabel e.symm) h
  simpa only [relabel_symm_apply] using this

private theorem disjoint_relabel (e : Equiv.Perm (Fin 8)) {a b : Support} :
    Disjoint (relabel e a) (relabel e b) ↔ Disjoint a b := by
  simp [relabel]

private theorem unique_in_v {v c : Finset Block}
    (pairs : ∀ r t : Line, r ≠ t → (v.filter fun x => r ∈ x ∧ t ∈ x).card +
      (c.filter fun k => r ∈ k ∧ t ∈ k).card = 1)
    {r t : Line} (ne : r ≠ t) {x y : Block}
    (xv : x ∈ v) (yv : y ∈ v) (rx : r ∈ x) (tx : t ∈ x) (ry : r ∈ y) (ty : t ∈ y) :
    x = y := by
  have count := pairs r t ne
  have atMost : (v.filter fun z => r ∈ z ∧ t ∈ z).card ≤ 1 := by omega
  exact card_le_one.mp atMost x (mem_filter.mpr ⟨xv, rx, tx⟩) y (mem_filter.mpr ⟨yv, ry, ty⟩)

private def HasDouble37 (v s : Finset Block) (e : Equiv.Perm (Fin 8)) (part : Finset Graph) : Prop :=
  ∃ b ∈ v, heavyAt b = relabel e {3, 7} ∧
    (lightAt b).image (fun z => (shadow s z).image (relabel e.symm)) = part

private def Refined (part : Finset Graph) : Prop :=
  ¬ ∃ (v s c : Finset Block), Cover v s c ∧
    ∃ (q : Block) (_ : q ∈ v) (l r : Fin 72), l ≠ r ∧ Sum.inr l ∈ q ∧ Sum.inr r ∈ q ∧
      ∃ e : Equiv.Perm (Fin 8),
        s.image heavyAt = chart.image (relabel e) ∧
        heavyAt q = relabel e {0, 1, 2} ∧
        shadow s l = leftMatching.image (relabel e) ∧
        shadow s r = rightMatching.image (relabel e) ∧
        HasDouble37 v s e part

set_option maxHeartbeats 600000 in
private theorem find_double37 {v s c : Finset Block} (cover : Cover v s c)
    {q : Block} (qv : q ∈ v) {e : Equiv.Perm (Fin 8)}
    (hchart : s.image heavyAt = chart.image (relabel e))
    (hq : heavyAt q = relabel e {0, 1, 2}) :
    ∃ b ∈ v, heavyAt b = relabel e {3, 7} ∧
      (lightAt b).image (fun z => (shadow s z).image (relabel e.symm)) ∈
        ({part1, part2, part3, part4} : Finset (Finset Graph)) := by
  classical
  rcases cover with ⟨_, sub, _, _, inside, outside, triples, _, light, noHeavy, _, pairs⟩
  have linear := @unique_in_v v c pairs
  have inj : Set.InjOn heavyAt (s : Set Block) := by
    intro x xs y ys same
    have enough : 1 < (heavyAt x).card := by rw [(inside x xs).1]; decide
    obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.mp enough
    exact linear (fun eq => ij (Sum.inl.inj eq)) (sub xs) (sub ys)
      (mem_heavyAt.mp hi) (mem_heavyAt.mp hj) (mem_heavyAt.mp (same ▸ hi)) (mem_heavyAt.mp (same ▸ hj))
  have hne37 : (Sum.inl (e 3) : Line) ≠ Sum.inl (e 7) := by
    intro h
    have : (3 : Fin 8) = 7 := e.injective (Sum.inl.inj h)
    omega
  have hc0 : (c.filter fun k => Sum.inl (e 3) ∈ k ∧ Sum.inl (e 7) ∈ k).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro k hk ⟨h3, _⟩
    have h0 := (noHeavy k hk).1
    have hpos : 0 < (heavyAt k).card := card_pos.mpr ⟨e 3, mem_heavyAt.mpr h3⟩
    omega
  have hv1 : (v.filter fun x => Sum.inl (e 3) ∈ x ∧ Sum.inl (e 7) ∈ x).card = 1 := by
    have := pairs (Sum.inl (e 3)) (Sum.inl (e 7)) hne37
    omega
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [hv1]; decide)
  obtain ⟨bv, h3b, h7b⟩ := mem_filter.mp hb
  have h37sub : relabel e {3, 7} ⊆ heavyAt b := by
    intro i hi
    simp only [relabel, mem_map, Equiv.coe_toEmbedding, mem_insert, mem_singleton] at hi
    rcases hi with ⟨j, rfl | rfl, rfl⟩
    · exact mem_heavyAt.mpr h3b
    · exact mem_heavyAt.mpr h7b
  have h37card : (relabel e {3, 7}).card = 2 := by
    simp [relabel]
  have hb_ge : 2 ≤ (heavyAt b).card := by
    calc 2 = (relabel e {3, 7}).card := h37card.symm
      _ ≤ (heavyAt b).card := card_le_card h37sub
  have hbNotS : b ∉ s := by
    intro bs
    have h2 : (heavyAt b).card = 2 := (inside b bs).1
    have heq : relabel e {3, 7} = heavyAt b := eq_of_subset_of_card_le h37sub (by omega)
    have hmem : relabel e {3, 7} ∈ chart.image (relabel e) := by
      rw [← hchart, heq]
      exact mem_image_of_mem heavyAt bs
    obtain ⟨f, hf, hfe⟩ := mem_image.mp hmem
    have h37 : ({3, 7} : Support) = f := relabel_inj e hfe.symm
    have : ({3, 7} : Support) ∈ chart := h37 ▸ hf
    revert this
    decide
  have hq3 : (heavyAt q).card = 3 := by
    rw [hq]
    simp [relabel]
  have hbNeQ : b ≠ q := by
    intro eq
    subst eq
    have h3q : e 3 ∈ relabel e {0, 1, 2} := hq ▸ mem_heavyAt.mpr h3b
    simp only [relabel, mem_map, Equiv.coe_toEmbedding, mem_insert, mem_singleton] at h3q
    rcases h3q with ⟨j, hj, hje⟩
    have : j = 3 := e.injective hje
    subst this
    revert hj
    decide
  have hbNot3 : (heavyAt b).card ≠ 3 := by
    intro h3
    have hle : (v.filter fun x => (heavyAt x).card = 3).card ≤ 1 := by omega
    exact hbNeQ (card_le_one.mp hle b (mem_filter.mpr ⟨bv, h3⟩) q (mem_filter.mpr ⟨qv, hq3⟩))
  have hb2 : (heavyAt b).card = 2 := by
    have := (outside b bv hbNotS).2.1
    omega
  have hbHeavy : heavyAt b = relabel e {3, 7} :=
    (eq_of_subset_of_card_le h37sub (by omega)).symm
  have hbLight : (lightAt b).card = 4 := by
    have := (outside b bv hbNotS).2.2
    omega
  let pull : Fin 72 → Graph := fun z => (shadow s z).image (relabel e.symm)
  have hpull_mem (z : Fin 72) (hz : z ∈ lightAt b) : pull z ∈ pairs37 := by
    have zb : Sum.inr z ∈ b := mem_lightAt.mp hz
    have hsh_card : (shadow s z).card = 2 := by
      unfold shadow
      rw [card_image_of_injOn (inj.mono (show
        (↑(s.filter fun x => Sum.inr z ∈ x) : Set Block) ⊆ ↑s from filter_subset _ _))]
      exact light z
    have hpull_card : (pull z).card = 2 := by
      dsimp only [pull]
      rw [card_image_of_injective _ (relabel_inj e.symm), hsh_card]
    have hpull_sub : pull z ⊆ avail37 := by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
      obtain ⟨xs, zx⟩ := mem_filter.mp hx
      have hmem : heavyAt x ∈ chart.image (relabel e) := by
        rw [← hchart]
        exact mem_image_of_mem heavyAt xs
      obtain ⟨f₀, hf₀, hf₀e⟩ := mem_image.mp hmem
      have hreq : relabel e.symm (heavyAt x) = f₀ := by
        rw [← hf₀e, relabel_symm_apply]
      have hdisj : Disjoint (heavyAt x) (heavyAt b) := by
        apply disjoint_left.mpr
        intro i ix ib
        have same := linear (by simp : (Sum.inl i : Line) ≠ Sum.inr z) (sub xs) bv
          (mem_heavyAt.mp ix) zx (mem_heavyAt.mp ib) zb
        exact hbNotS (same ▸ xs)
      rw [hbHeavy, ← hf₀e, disjoint_relabel] at hdisj
      rw [hreq]
      exact chart_disj_37 f₀ hf₀ (disjoint_left.mp hdisj)
    have hpull_disj : ∀ f₁ ∈ pull z, ∀ f₂ ∈ pull z, f₁ ≠ f₂ → Disjoint f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂ hne
      obtain ⟨g₁, hg₁, rfl⟩ := mem_image.mp hf₁
      obtain ⟨g₂, hg₂, rfl⟩ := mem_image.mp hf₂
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hg₁
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hg₂
      obtain ⟨xs, zx⟩ := mem_filter.mp hx
      obtain ⟨ys, zy⟩ := mem_filter.mp hy
      rw [disjoint_relabel]
      apply disjoint_left.mpr
      intro i ix iy
      have same := linear (by simp : (Sum.inl i : Line) ≠ Sum.inr z) (sub xs) (sub ys)
        (mem_heavyAt.mp ix) zx (mem_heavyAt.mp iy) zy
      exact hne (congrArg (fun u => relabel e.symm (heavyAt u)) same)
    obtain ⟨f₁, f₂, hne, hpair⟩ := card_eq_two.mp hpull_card
    have hf₁ : f₁ ∈ pull z := by rw [hpair]; simp
    have hf₂ : f₂ ∈ pull z := by rw [hpair]; simp
    rw [hpair]
    exact pair_in_pairs37 f₁ (hpull_sub hf₁) f₂ (hpull_sub hf₂)
      (disjoint_left.mp (hpull_disj f₁ hf₁ f₂ hf₂ hne))
  have hpull_apart (z₁ z₂ : Fin 72) (hz₁ : z₁ ∈ lightAt b) (hz₂ : z₂ ∈ lightAt b) (hne : z₁ ≠ z₂) :
      Disjoint (pull z₁) (pull z₂) := by
    have z₁b : Sum.inr z₁ ∈ b := mem_lightAt.mp hz₁
    have z₂b : Sum.inr z₂ ∈ b := mem_lightAt.mp hz₂
    apply disjoint_left.mpr
    intro f hf₁ hf₂
    obtain ⟨g₁, hg₁, hf₁eq⟩ := mem_image.mp hf₁
    obtain ⟨g₂, hg₂, hf₂eq⟩ := mem_image.mp hf₂
    have hg : g₁ = g₂ := relabel_inj e.symm (hf₁eq.trans hf₂eq.symm)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg₁
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hg₂
    obtain ⟨xs, z₁x⟩ := mem_filter.mp hx
    obtain ⟨ys, z₂y⟩ := mem_filter.mp hy
    have xy : x = y := inj xs ys hg
    have same := linear (fun eq => hne (Sum.inr.inj eq)) (sub xs) bv z₁x (xy ▸ z₂y) z₁b z₂b
    exact hbNotS (same ▸ xs)
  have hpull_inj : Set.InjOn pull (lightAt b : Set (Fin 72)) := by
    intro z₁ hz₁ z₂ hz₂ eq
    by_contra hne
    have hd := hpull_apart z₁ z₂ hz₁ hz₂ hne
    rw [eq] at hd
    have hcard : (pull z₂).card = 2 := (pairs37_spec _ (hpull_mem z₂ hz₂)).1
    have hne0 : (pull z₂).Nonempty := card_pos.mp (by omega)
    obtain ⟨f, hf⟩ := hne0
    exact disjoint_left.mp hd hf hf
  let P : Finset Graph := (lightAt b).image pull
  have hP_sub : P ⊆ pairs37 := by
    intro m hm
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hm
    exact hpull_mem z hz
  have hP_card : P.card = 4 := by
    dsimp only [P]
    rw [card_image_of_injOn hpull_inj, hbLight]
  have hP_disj : ∀ m₁ ∈ P, ∀ m₂ ∈ P, m₁ ≠ m₂ → Disjoint m₁ m₂ := by
    intro m₁ hm₁ m₂ hm₂ hne
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.mp hm₁
    obtain ⟨z₂, hz₂, rfl⟩ := mem_image.mp hm₂
    exact hpull_apart z₁ z₂ hz₁ hz₂ (fun eq => hne (congrArg pull eq))
  exact ⟨b, bv, hbHeavy, classify_part37 hP_sub hP_card hP_disj⟩

/-- Refute the cover with double block {3, 7} realizing partition 1. -/
def H1 : Prop := Refined part1

/-- Refute the cover with double block {3, 7} realizing partition 2. -/
def H2 : Prop := Refined part2

/-- Refute the cover with double block {3, 7} realizing partition 3. -/
def H3 : Prop := Refined part3

/-- Refute the cover with double block {3, 7} realizing partition 4. -/
def H4 : Prop := Refined part4

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  change ¬ ∃ (v s c : Finset Block), Cover v s c ∧
    ∃ (q : Block) (_ : q ∈ v) (l r : Fin 72), l ≠ r ∧ Sum.inr l ∈ q ∧ Sum.inr r ∈ q ∧
      MarkedChart (s.image heavyAt) (heavyAt q) (shadow s l) (shadow s r)
  rintro ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr⟩
  obtain ⟨b, bv, hbHeavy, hbMem⟩ := find_double37 cover qv hchart hq
  simp only [mem_insert, mem_singleton] at hbMem
  rcases hbMem with hp | hp | hp | hp
  · exact h1 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, b, bv, hbHeavy, hp⟩
  · exact h2 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, b, bv, hbHeavy, hp⟩
  · exact h3 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, b, bv, hbHeavy, hp⟩
  · exact h4 ⟨v, s, c, cover, q, qv, l, r, lr, lq, rq, e, hchart, hq, hl, hr, b, bv, hbHeavy, hp⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1
