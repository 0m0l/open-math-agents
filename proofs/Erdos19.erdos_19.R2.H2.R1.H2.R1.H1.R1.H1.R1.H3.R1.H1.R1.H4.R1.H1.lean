import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1

-- Step Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1
-- Credit: @chikchikchak
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/287024 (@bigdegenenergy), the proof of the
-- identical step Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1, ported to this reduction, whose helper
-- namespaces are renamed (E19H4Core -> E19H4CorePort).

/-!
# Purely Analytic Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H1`

Closes the `n = 13`, `55 ≤ |L|`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`, `12 ≤ |⋃ L₃|`, `χ'(L₃) = 4`
leaf via two purely analytic regimes:

1. **Regime 1 (Cone vertex `u ∉ W` with two full colors `|S_{c0}| = |S_{c1}| = 12`)**:
   Every `v ∈ W` lies in two blocks (`deg_{L_2}(v) ≤ 8`), and cost `≤ 23` forces the other two
   colors `c2, c3` to have `|S_{c2}|, |S_{c3}| ≤ 6`. Splitting one block `B0 ∈ C_{c0}` into a
   fifth color `4`, matching `u` in `{c0, c2, c3, 4}`, and extending `N_{c2}` by a maximal
   matching on `W_8 \ {x2}` leaves `T_8 ⊆ I ∪ {u}` acyclic (`forest_of_indep_plus_center`),
   closed by `E19H4CorePort.color_of_match_absorb_fournier` (`k = 5`).

2. **Regime 2 (All remaining cases: `|W| = 13`, or `|W| = 12` with at most one full color)**:
   - Construct an initial `PreValid4Match` covering any cone vertex `u ∉ W` at least 3 times
     (since cost `≤ 23` prevents three colors from having `|S_c| ≥ 10`).
   - Minimizing `over10(N) = |{v ∈ V_{10} : hits N v = 0}|` gives `over10(N) = 0` unconditionally
     (`Valid4Match`), via single-edge insertion/replacement and `¬ 3-colorable(L₃)`.
   - Taking a `Valid4Match` minimizing `|tightSet L N|` (`deg_rem = 9`) forces acyclicity of
     `tightSet L N`: no `K_{2,2}` inside `W ∩ tightSet` (`min4_no_K22`) and no cycle through
     the cone vertex `u` (`valid4Match_replace_two`), closed by `color_of_match_absorb_fournier`
     (`k = 4`).
-/

section

namespace E19N13H1Proof

open Finset
open scoped Classical

/- ### Part 1: Basic Linear-Space, Support, Degree, and Cost Helpers -/

private abbrev L3 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2

private abbrev Wset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (L3 L).biUnion id

private abbrev deg2 (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev V10 (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (Wset L).filter fun v : Fin 13 => deg2 L v = 10

private abbrev supp {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 13) :=
  ((L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c).biUnion id

private abbrev freeSet {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 13) :=
  Finset.univ \ supp L c3 c

private lemma fin4_exhaust (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (x : Fin 4) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  have hcard : ({a, b, c, d} : Finset (Fin 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hcard)
  have hx : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx

private lemma mem_supp_iff {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) (v : Fin 13) :
    v ∈ supp L c3 c ↔ ∃ (b : Finset (Fin 13)) (hb : b ∈ L3 L), v ∈ b ∧ c3 ⟨b, hb⟩ = c := by
  simp only [supp, Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨b, ⟨hb, _, hc⟩, hvb⟩; exact ⟨b, hb, hvb, hc⟩
  · rintro ⟨b, hb, hvb, hc⟩; exact ⟨b, ⟨hb, hb, hc⟩, hvb⟩

private lemma supp_subset_W {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : supp L c3 c ⊆ Wset L := by
  intro v hv
  obtain ⟨b, hb, hvb, _⟩ := (mem_supp_iff L c3 c v).mp hv
  exact Finset.mem_biUnion.mpr ⟨b, hb, hvb⟩

private lemma disjoint_of_same_color {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {A B : ↑(L3 L)} (hne : A ≠ B) (heq : c3 A = c3 B) : Disjoint A.1 B.1 := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  exact hc3 A B hne (Finset.nonempty_iff_ne_empty.mpr hne_int) heq

private lemma deg2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    deg2 L v + ∑ B ∈ (L3 L).filter (fun b => v ∈ b), (B.card - 1) = 12 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
  rw [← E19H4Analytic.deg_L2_eq L v] at h
  exact h

private lemma deg2_le_10_of_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hv : v ∈ Wset L) : deg2 L v ≤ 10 :=
  E19H4Analytic.deg_L2_le_of_mem_L3 L hsize hlin hcov hv

private lemma deg2_eq_12_of_not_mem_W (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u : Fin 13} (hu : u ∉ Wset L) : deg2 L u = 12 := by
  have h := deg2_add_sum_L3 L hsize hlin hcov u
  have hemp : (L3 L).filter (fun b => u ∈ b) = ∅ := by
    ext b; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hb, hub⟩
    exact hu (Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr hb, hub⟩)
  rw [hemp, Finset.sum_empty, Nat.add_zero] at h
  exact h

private lemma unique_block_of_mem_W_deg2_ge_9 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13} (hvW : v ∈ Wset L) (h9 : 9 ≤ deg2 L v) :
    ∃ b ∈ L3 L, v ∈ b ∧ b.card + deg2 L v = 13 ∧ ∀ b' ∈ L3 L, v ∈ b' → b' = b := by
  set S3 := (L3 L).filter (fun b => v ∈ b)
  have hdeg : deg2 L v + ∑ a ∈ S3, (a.card - 1) = 12 := deg2_add_sum_L3 L hsize hlin hcov v
  have hsum_ge : 2 * S3.card ≤ ∑ a ∈ S3, (a.card - 1) := by
    calc 2 * S3.card = ∑ _a ∈ S3, 2 := by simp [mul_comm]
      _ ≤ ∑ a ∈ S3, (a.card - 1) := Finset.sum_le_sum fun a ha => by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2; omega
  obtain ⟨b0, hb0, hvb0⟩ := Finset.mem_biUnion.mp hvW
  have hpos : 1 ≤ S3.card := Finset.card_pos.mpr ⟨b0, Finset.mem_filter.mpr ⟨hb0, hvb0⟩⟩
  have hcard1 : S3.card = 1 := by omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
  have hbmem : b ∈ S3 := by rw [hb]; exact Finset.mem_singleton_self b
  obtain ⟨hbL3, hvb⟩ := Finset.mem_filter.mp hbmem
  rw [hb, Finset.sum_singleton] at hdeg
  have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hbL3).2
  refine ⟨b, hbL3, hvb, by omega, fun b' hb' hvb' => ?_⟩
  have hb'mem : b' ∈ S3 := Finset.mem_filter.mpr ⟨hb', hvb'⟩
  rw [hb] at hb'mem
  exact Finset.mem_singleton.mp hb'mem

private lemma unique_color_of_mem_W_deg2_ge_9 {k : ℕ} (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin k)
    {v : Fin 13} (hvW : v ∈ Wset L) (h9 : 9 ≤ deg2 L v) :
    ∃ c : Fin k, v ∈ supp L c3 c ∧ ∀ c' : Fin k, v ∈ supp L c3 c' → c' = c := by
  obtain ⟨b, hbL3, hvb, _, huniq⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hvW h9
  refine ⟨c3 ⟨b, hbL3⟩, (mem_supp_iff L c3 _ v).mpr ⟨b, hbL3, hvb, rfl⟩, fun c' hc' => ?_⟩
  obtain ⟨b', hb'L3, hvb', hcc'⟩ := (mem_supp_iff L c3 c' v).mp hc'
  have hbeq : b' = b := huniq b' hb'L3 hvb'
  subst hbeq
  exact hcc'.symm

private lemma pair_mem_L2_of_unique_not_mem (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v w : Fin 13} {b : Finset (Fin 13)}
    (hvb : v ∈ b) (hwb : w ∉ b)
    (huniq : ∀ b' ∈ L3 L, v ∈ b' → b' = b) :
    ({v, w} : Finset (Fin 13)) ∈ L2 L := by
  have hvw : v ≠ w := fun h => hwb (h ▸ hvb)
  obtain ⟨e, heL, hve, hwe⟩ := hcov v w hvw
  have h2 := hsize e heL
  have he2 : e.card = 2 := by
    by_contra hne2
    have he3 : e ∈ L3 L := Finset.mem_filter.mpr ⟨heL, by omega⟩
    exact hwb (huniq e he3 hve ▸ hwe)
  have hsub : ({v, w} : Finset (Fin 13)) ⊆ e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : ({v, w} : Finset (Fin 13)) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hvw, he2])
  rw [heq]; exact Finset.mem_filter.mpr ⟨heL, he2⟩

private lemma pair_mem_L2_of_unique_diff_block (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 13} (huv : u ≠ v)
    {bu bv : Finset (Fin 13)} (hne : bu ≠ bv)
    (hu : ∀ b ∈ L3 L, u ∈ b → b = bu)
    (hv : ∀ b ∈ L3 L, v ∈ b → b = bv) :
    ({u, v} : Finset (Fin 13)) ∈ L2 L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have h2 := hsize e heL
  have he2 : e.card = 2 := by
    by_contra hne2
    have he3 : e ∈ L3 L := Finset.mem_filter.mpr ⟨heL, by omega⟩
    exact hne ((hu e he3 hue).symm.trans (hv e he3 hve))
  have hsub : ({u, v} : Finset (Fin 13)) ⊆ e := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : ({u, v} : Finset (Fin 13)) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, he2])
  rw [heq]; exact Finset.mem_filter.mpr ⟨heL, he2⟩

private lemma deg2_le_8_of_two_supp {k : ℕ} (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin k)
    {v : Fin 13} {c₁ c₂ : Fin k} (hne : c₁ ≠ c₂)
    (h1 : v ∈ supp L c3 c₁) (h2 : v ∈ supp L c3 c₂) :
    deg2 L v ≤ 8 := by
  obtain ⟨b₁, hb₁, hvb₁, hc₁⟩ := (mem_supp_iff L c3 c₁ v).mp h1
  obtain ⟨b₂, hb₂, hvb₂, hc₂⟩ := (mem_supp_iff L c3 c₂ v).mp h2
  have hbne : b₁ ≠ b₂ := fun h => hne (by subst h; exact hc₁.symm.trans hc₂)
  exact E19H4Analytic.deg_L2_le_of_two_L3 L hsize hlin hcov hb₁ hb₂ hbne hvb₁ hvb₂

private lemma deg2_le_6_of_three_supp {k : ℕ} (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin k)
    {v : Fin 13} {c₁ c₂ c₃ : Fin k} (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (h1 : v ∈ supp L c3 c₁) (h2 : v ∈ supp L c3 c₂) (h3 : v ∈ supp L c3 c₃) :
    deg2 L v ≤ 6 := by
  obtain ⟨b₁, hb₁, hvb₁, hc₁⟩ := (mem_supp_iff L c3 c₁ v).mp h1
  obtain ⟨b₂, hb₂, hvb₂, hc₂⟩ := (mem_supp_iff L c3 c₂ v).mp h2
  obtain ⟨b₃, hb₃, hvb₃, hc₃⟩ := (mem_supp_iff L c3 c₃ v).mp h3
  have hb12 : b₁ ≠ b₂ := fun h => h12 (by subst h; exact hc₁.symm.trans hc₂)
  have hb13 : b₁ ≠ b₃ := fun h => h13 (by subst h; exact hc₁.symm.trans hc₃)
  have hb23 : b₂ ≠ b₃ := fun h => h23 (by subst h; exact hc₂.symm.trans hc₃)
  exact E19H4Analytic.deg_L2_le_of_three_L3 L hsize hlin hcov hb₁ hb₂ hb₃ hb12 hb13 hb23 hvb₁ hvb₂ hvb₃

private lemma exists_maximal_matching (E : Finset (Finset (Fin 13)))
    (h2 : ∀ e ∈ E, e.card = 2) (U : Finset (Fin 13)) :
    ∃ M : Finset (Finset (Fin 13)),
      M ⊆ E ∧
      (∀ e ∈ M, e ⊆ U) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      ∀ e ∈ E, ¬ (e ⊆ U \ M.biUnion id) := by
  let IsValid (M : Finset (Finset (Fin 13))) : Prop :=
    M ⊆ E ∧ (∀ e ∈ M, e ⊆ U) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
  have hvalid0 : IsValid ∅ := ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hbound : ∀ M, IsValid M → M.card ≤ E.card := fun M hM => Finset.card_le_card hM.1
  obtain ⟨M, hM, hMmax⟩ := E19H4Analytic.exists_max_nat IsValid Finset.card E.card ⟨∅, hvalid0⟩ hbound
  refine ⟨M, hM.1, hM.2.1, hM.2.2, fun e heE heSub => ?_⟩
  have heNotM : e ∉ M := by
    intro hm
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := h2 e heE; omega : 0 < e.card)
    exact (Finset.mem_sdiff.mp (heSub hv)).2 (Finset.mem_biUnion.mpr ⟨e, hm, hv⟩)
  have hM'_val : IsValid (insert e M) := by
    refine ⟨Finset.insert_subset heE hM.1, fun e' he' => ?_, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    · rcases Finset.mem_insert.mp he' with rfl | hm
      · exact heSub.trans Finset.sdiff_subset
      · exact hM.2.1 e' hm
    · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp he₂ with rfl | h2'
      · exact (hne rfl).elim
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (heSub hz1)).2 (Finset.mem_biUnion.mpr ⟨e₂, h2', hz2⟩)
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (heSub hz2)).2 (Finset.mem_biUnion.mpr ⟨e₁, h1, hz1⟩)
      · exact hM.2.2 e₁ h1 e₂ h2' hne
  have hle := hMmax (insert e M) hM'_val
  rw [Finset.card_insert_of_notMem heNotM] at hle
  omega

/- ### Cost Bounds from `55 ≤ L.card` and `¬ 3-colorable(L₃)` -/

private def blockCost (b : Finset (Fin 13)) : ℕ :=
  b.card * (b.card - 1) / 2 - 1

private def colorClass (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    (c : Fin 4) : Finset (Finset (Fin 13)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c

private def colorCost (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4) (c : Fin 4) : ℕ :=
  ∑ b ∈ colorClass L c3 c, blockCost b

set_option maxHeartbeats 400000 in
private lemma sum_blockCost_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ b ∈ L3 L, blockCost b ≤ 23 := by
  have hsum_deg : ∑ v : Fin 13, (deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1)) = 156 := by
    calc ∑ v : Fin 13, (deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1))
        = ∑ _v : Fin 13, 12 := Finset.sum_congr rfl fun v _ => deg2_add_sum_L3 L hsize hlin hcov v
      _ = 156 := by decide
  rw [Finset.sum_add_distrib] at hsum_deg
  have hL2_sum : ∑ v : Fin 13, deg2 L v = 2 * (L2 L).card := by
    have h1 : ∀ v : Fin 13, deg2 L v = ∑ e ∈ L2 L, if v ∈ e then 1 else 0 := by
      intro v; dsimp only [deg2]; rw [← Finset.card_filter]; congr 1
      ext e; simp only [L2, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    calc ∑ v : Fin 13, deg2 L v
        = ∑ v : Fin 13, ∑ e ∈ L2 L, (if v ∈ e then 1 else 0) := Finset.sum_congr rfl fun v _ => h1 v
      _ = ∑ e ∈ L2 L, ∑ v : Fin 13, (if v ∈ e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ L2 L, e.card := Finset.sum_congr rfl fun e _ => by
            rw [← Finset.card_filter]; congr 1; ext v; simp
      _ = ∑ _e ∈ L2 L, 2 := Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
      _ = 2 * (L2 L).card := by simp [mul_comm]
  have hL3_sum : ∑ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) =
      ∑ b ∈ L3 L, b.card * (b.card - 1) := by
    calc ∑ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1)
        = ∑ v : Fin 13, ∑ b ∈ L3 L, (if v ∈ b then b.card - 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
      _ = ∑ b ∈ L3 L, ∑ v : Fin 13, (if v ∈ b then b.card - 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ L3 L, b.card * (b.card - 1) := Finset.sum_congr rfl fun b _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            have hfb : (Finset.univ.filter fun v : Fin 13 => v ∈ b) = b := by ext v; simp
            rw [hfb]
  rw [hL2_sum, hL3_sum] at hsum_deg
  have hpart : (L2 L).card + (L3 L).card = L.card := by
    have hd : Disjoint (L2 L) (L3 L) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : L2 L ∪ L3 L = L := by
      ext b; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hb; have := hsize b hb; by_cases hc : b.card = 2
        · exact Or.inl ⟨hb, hc⟩
        · exact Or.inr ⟨hb, by omega⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have heven : ∀ b ∈ L3 L, 2 * (blockCost b + 1) = b.card * (b.card - 1) := by
    intro b hb
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
    have hge2 : 2 ≤ b.card * (b.card - 1) :=
      le_trans (by decide : 2 ≤ 3 * 2) (Nat.mul_le_mul h3 (by omega))
    have hev : Even (b.card * (b.card - 1)) := by
      rcases Nat.even_or_odd b.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (b.card - 1), by rw [hk]; ring⟩
      · exact ⟨b.card * k, by rw [show b.card - 1 = 2 * k by omega]; ring⟩
    rcases hev with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    dsimp only [blockCost]
    have hdiv : b.card * (b.card - 1) / 2 = m := by omega
    rw [hdiv]; omega
  have h2sum : 2 * (∑ b ∈ L3 L, blockCost b) + 2 * (L3 L).card = ∑ b ∈ L3 L, b.card * (b.card - 1) := by
    calc 2 * (∑ b ∈ L3 L, blockCost b) + 2 * (L3 L).card
        = ∑ b ∈ L3 L, 2 * (blockCost b + 1) := by
            rw [Finset.mul_sum]
            have hc : 2 * (L3 L).card = ∑ _b ∈ L3 L, 2 := by simp [mul_comm]
            rw [hc, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b ∈ L3 L, b.card * (b.card - 1) := Finset.sum_congr rfl heven
  omega

private lemma sum_colorCost_eq (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4) :
    ∑ c : Fin 4, colorCost L c3 c = ∑ b ∈ L3 L, blockCost b := by
  have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (colorClass L c3) := by
    intro c₁ _ c₂ _ hne
    show Disjoint (colorClass L c3 c₁) (colorClass L c3 c₂)
    rw [Finset.disjoint_left]; intro b h1 h2
    obtain ⟨hb1, _, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  have hu : Finset.univ.biUnion (colorClass L c3) = L3 L := by
    ext b; simp only [colorClass, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hb, _⟩; exact hb
    · intro hb; have hb' : b ∈ L3 L := Finset.mem_filter.mpr hb; exact ⟨c3 ⟨b, hb'⟩, hb, hb, rfl⟩
  calc ∑ c : Fin 4, colorCost L c3 c
      = ∑ b ∈ Finset.univ.biUnion (colorClass L c3), blockCost b := (Finset.sum_biUnion hdisj).symm
    _ = ∑ b ∈ L3 L, blockCost b := by rw [hu]

private lemma colorClass_nonempty_of_not_3col (L : Finset (Finset (Fin 13)))
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c : Fin 4) : (colorClass L c3 c).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hne : ∀ A : ↑(L3 L), c3 A ≠ c := fun A hA => by
    have hm : A.1 ∈ colorClass L c3 c := Finset.mem_filter.mpr ⟨A.2, A.2, hA⟩
    rw [hemp] at hm; exact Finset.notMem_empty _ hm
  let toFin3 : Fin 4 → Fin 3 := fun x =>
    if hx : x.1 < c.1 then ⟨x.1, by have := c.2; omega⟩
    else ⟨x.1 - 1, by have := x.2; have := c.2; omega⟩
  apply hno3
  refine ⟨fun A => toFin3 (c3 A), fun A B hAB hmeet heq => ?_⟩
  have hA := hne A
  have hB := hne B
  have hval := congrArg Fin.val heq
  dsimp only [toFin3] at hval
  have hAv : (c3 A).1 ≠ c.1 := fun h => hA (Fin.ext h)
  have hBv : (c3 B).1 ≠ c.1 := fun h => hB (Fin.ext h)
  split_ifs at hval with h1 h2 h3
  · exact hc3 A B hAB hmeet (Fin.ext hval)
  · dsimp at hval; omega
  · dsimp at hval; omega
  · dsimp at hval; exact hc3 A B hAB hmeet (Fin.ext (by omega))

private lemma card_supp_eq_sum_colorClass (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4) :
    (supp L c3 c).card = ∑ b ∈ colorClass L c3 c, b.card := by
  have hdisj : (colorClass L c3 c : Set (Finset (Fin 13))).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨haL3, _, hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbL3, _, hcb⟩ := Finset.mem_filter.mp hb
    exact disjoint_of_same_color L c3 hc3 (fun h => hab (Subtype.mk.inj h)) (hca.trans hcb.symm)
  exact Finset.card_biUnion hdisj

private lemma block_2size_le_3cost {b : Finset (Fin 13)} (h3 : 3 ≤ b.card) (h5 : b.card ≤ 5) :
    2 * b.card ≤ 3 * blockCost b := by
  dsimp only [blockCost]
  have hcases : b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by omega
  rcases hcases with h | h | h <;> rw [h] <;> decide

private lemma blockCost_ge_2 {b : Finset (Fin 13)} (h3 : 3 ≤ b.card) : 2 ≤ blockCost b := by
  dsimp only [blockCost]
  have h6 : 6 ≤ b.card * (b.card - 1) := by
    have : 2 ≤ b.card - 1 := by omega
    nlinarith
  omega

private lemma colorCost_ge_2 (L : Finset (Finset (Fin 13)))
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4) :
    2 ≤ colorCost L c3 c := by
  obtain ⟨b, hb⟩ := colorClass_nonempty_of_not_3col L hno3 c3 hc3 c
  have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  calc 2 ≤ blockCost b := blockCost_ge_2 h3
    _ ≤ colorCost L c3 c := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb

private lemma two_card_supp_le_three_colorCost (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4) :
    2 * (supp L c3 c).card ≤ 3 * colorCost L c3 c := by
  rw [card_supp_eq_sum_colorClass L c3 hc3 c, colorCost, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hbL3 := (Finset.mem_filter.mp hb).1
  exact block_2size_le_3cost (Finset.mem_filter.mp hbL3).2 (hle5 b (Finset.mem_filter.mp hbL3).1)

private lemma colorCost_ge_of_supp_ge_4 (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4)
    (h4 : 4 ≤ (supp L c3 c).card) : 4 ≤ colorCost L c3 c := by
  have hsum := card_supp_eq_sum_colorClass L c3 hc3 c
  by_cases hge2 : 2 ≤ (colorClass L c3 c).card
  · calc 4 = 2 * 2 := rfl
      _ ≤ (colorClass L c3 c).card * 2 := Nat.mul_le_mul_right 2 hge2
      _ = ∑ _b ∈ colorClass L c3 c, 2 := by simp
      _ ≤ colorCost L c3 c := Finset.sum_le_sum fun b hb =>
            blockCost_ge_2 (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  · by_cases h0 : (colorClass L c3 c).card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum; omega
    · have h1 : (colorClass L c3 c).card = 1 := by omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
      have hbmem : b ∈ colorClass L c3 c := by rw [hb]; exact Finset.mem_singleton_self b
      have hbL3 := (Finset.mem_filter.mp hbmem).1
      rw [hb, Finset.sum_singleton] at hsum
      have hb5 := hle5 b (Finset.mem_filter.mp hbL3).1
      have hcases : b.card = 4 ∨ b.card = 5 := by omega
      dsimp only [colorCost]; rw [hb, Finset.sum_singleton]; dsimp only [blockCost]
      rcases hcases with h | h <;> rw [h] <;> decide

private lemma colorCost_ge_of_supp_eq_10_or_11 (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4)
    (h10 : (supp L c3 c).card = 10 ∨ (supp L c3 c).card = 11) : 9 ≤ colorCost L c3 c := by
  have hsum := card_supp_eq_sum_colorClass L c3 hc3 c
  -- Cannot have all blocks of size 3 since 3 does not divide 10 or 11
  have hex4 : ∃ b ∈ colorClass L c3 c, 4 ≤ b.card := by
    by_contra hall; push Not at hall
    have h3 : ∀ b ∈ colorClass L c3 c, b.card = 3 := fun b hb => by
      have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
      have hle := hall b hb; omega
    have hmul : ∑ b ∈ colorClass L c3 c, b.card = 3 * (colorClass L c3 c).card := by
      calc ∑ b ∈ colorClass L c3 c, b.card = ∑ _b ∈ colorClass L c3 c, 3 := Finset.sum_congr rfl h3
        _ = 3 * (colorClass L c3 c).card := by simp [mul_comm]
    omega
  obtain ⟨b0, hb0, hb04⟩ := hex4
  have hb05 : b0.card ≤ 5 := hle5 b0 (Finset.mem_filter.mp (Finset.mem_filter.mp hb0).1).1
  have hrest_sum : ∑ b ∈ (colorClass L c3 c).erase b0, b.card + b0.card = (supp L c3 c).card := by
    rw [add_comm, Finset.add_sum_erase _ _ hb0, hsum]
  have hrest_cost : 2 * (∑ b ∈ (colorClass L c3 c).erase b0, b.card) ≤
      3 * (∑ b ∈ (colorClass L c3 c).erase b0, blockCost b) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbL3 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1
    exact block_2size_le_3cost (Finset.mem_filter.mp hbL3).2 (hle5 b (Finset.mem_filter.mp hbL3).1)
  have hcost_split : blockCost b0 + ∑ b ∈ (colorClass L c3 c).erase b0, blockCost b = colorCost L c3 c := by
    dsimp only [colorCost]
    exact Finset.add_sum_erase (colorClass L c3 c) blockCost hb0
  have hb0_cases : b0.card = 4 ∨ b0.card = 5 := by omega
  rcases hb0_cases with h4 | h5
  · have hc0 : blockCost b0 = 5 := by dsimp [blockCost]; rw [h4]
    omega
  · have hc0 : blockCost b0 = 9 := by dsimp [blockCost]; rw [h5]
    omega

private lemma colorCost_ge_8_of_supp_ge_10 (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4)
    (h10 : 10 ≤ (supp L c3 c).card) : 8 ≤ colorCost L c3 c := by
  have hle13 : (supp L c3 c).card ≤ 13 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
  by_cases h12 : 12 ≤ (supp L c3 c).card
  · have := two_card_supp_le_three_colorCost L hle5 c3 hc3 c; omega
  · exact (by omega : 8 ≤ 9).trans (colorCost_ge_of_supp_eq_10_or_11 L hle5 c3 hc3 c (by omega))

private lemma card_supp_le_6_of_cost_le_5 (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin 4)
    (hcost : colorCost L c3 c ≤ 5) : (supp L c3 c).card ≤ 6 := by
  have h23 := two_card_supp_le_three_colorCost L hle5 c3 hc3 c
  -- 2 * |S| ≤ 15 => |S| ≤ 7; rule out |S| = 7 (which needs 4+3, cost 7 > 5)
  by_contra hgt
  have h7 : (supp L c3 c).card = 7 := by omega
  have hsum := card_supp_eq_sum_colorClass L c3 hc3 c
  have hex4 : ∃ b ∈ colorClass L c3 c, 4 ≤ b.card := by
    by_contra hall; push Not at hall
    have hmul : ∑ b ∈ colorClass L c3 c, b.card = 3 * (colorClass L c3 c).card := by
      calc ∑ b ∈ colorClass L c3 c, b.card
          = ∑ _b ∈ colorClass L c3 c, 3 := Finset.sum_congr rfl fun b hb => by
              have hge := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
              have hle := hall b hb; omega
        _ = 3 * (colorClass L c3 c).card := by simp [mul_comm]
    omega
  obtain ⟨b0, hb0, hb04⟩ := hex4
  have hb05 : b0.card ≤ 5 := hle5 b0 (Finset.mem_filter.mp (Finset.mem_filter.mp hb0).1).1
  have hrest_sum : b0.card + ∑ b ∈ (colorClass L c3 c).erase b0, b.card = 7 := by
    rw [Finset.add_sum_erase _ _ hb0, ← hsum, h7]
  have hrest_ne : ((colorClass L c3 c).erase b0).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hrest_sum; omega
  obtain ⟨b1, hb1⟩ := hrest_ne
  have hb1c : 2 ≤ blockCost b1 :=
    blockCost_ge_2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb1)).1).2
  have hb0c : 5 ≤ blockCost b0 := by
    rcases (show b0.card = 4 ∨ b0.card = 5 by omega) with h | h <;> simp [blockCost, h]
  have hcost_ge : blockCost b0 + blockCost b1 ≤ colorCost L c3 c := by
    dsimp only [colorCost]
    rw [← Finset.add_sum_erase (colorClass L c3 c) blockCost hb0]
    exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb1) _
  omega

private lemma singleton_block_meets_all_other_colors (L : Finset (Finset (Fin 13)))
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {c0 : Fin 4} {B0 : Finset (Fin 13)} (hB0L3 : B0 ∈ L3 L)
    (hB0c : c3 ⟨B0, hB0L3⟩ = c0) (hSc0_3 : (supp L c3 c0).card = 3)
    (c' : Fin 4) (hc' : c' ≠ c0) :
    (B0 ∩ supp L c3 c').Nonempty := by
  have hclass_eq : colorClass L c3 c0 = {B0} := by
    have hB0_mem : B0 ∈ colorClass L c3 c0 := Finset.mem_filter.mpr ⟨hB0L3, hB0L3, hB0c⟩
    have hsum := card_supp_eq_sum_colorClass L c3 hc3 c0
    rw [hSc0_3, ← Finset.add_sum_erase _ _ hB0_mem] at hsum
    have hB03 : 3 ≤ B0.card := (Finset.mem_filter.mp hB0L3).2
    have hrest0 : ((colorClass L c3 c0).erase B0).card = 0 := by
      by_contra hpos
      obtain ⟨B1, hB1⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
      have hB13 : 3 ≤ B1.card := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB1)).1).2
      have hle := Finset.single_le_sum (f := Finset.card) (fun _ _ => Nat.zero_le _) hB1
      omega
    have hemp : (colorClass L c3 c0).erase B0 = ∅ := Finset.card_eq_zero.mp hrest0
    ext B; simp only [Finset.mem_singleton]
    constructor
    · intro hB; by_contra hne
      have hm : B ∈ (colorClass L c3 c0).erase B0 := Finset.mem_erase.mpr ⟨hne, hB⟩
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    · rintro rfl; exact hB0_mem
  by_contra hdisj
  rw [Finset.not_nonempty_iff_eq_empty] at hdisj
  -- Recolor B0 to c' so color c0 becomes empty, contradicting hno3!
  let c3' : ↑(L3 L) → Fin 4 := fun A => if A.1 = B0 then c' else c3 A
  have hc3' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := by
    intro A B hAB hmeet
    dsimp only [c3']
    split_ifs with hA hB hB2
    · exact (hAB (Subtype.ext (hA.trans hB.symm))).elim
    · intro heq
      obtain ⟨z, hz⟩ := hmeet
      have hzA : z ∈ B0 := hA ▸ (Finset.mem_inter.mp hz).1
      have hzS : z ∈ supp L c3 c' := (mem_supp_iff L c3 c' z).mpr ⟨B.1, B.2, (Finset.mem_inter.mp hz).2, heq.symm⟩
      have hm : z ∈ B0 ∩ supp L c3 c' := Finset.mem_inter.mpr ⟨hzA, hzS⟩
      rw [hdisj] at hm; exact Finset.notMem_empty _ hm
    · intro heq
      obtain ⟨z, hz⟩ := hmeet
      have hzB : z ∈ B0 := hB2 ▸ (Finset.mem_inter.mp hz).2
      have hzS : z ∈ supp L c3 c' := (mem_supp_iff L c3 c' z).mpr ⟨A.1, A.2, (Finset.mem_inter.mp hz).1, heq⟩
      have hm : z ∈ B0 ∩ supp L c3 c' := Finset.mem_inter.mpr ⟨hzB, hzS⟩
      rw [hdisj] at hm; exact Finset.notMem_empty _ hm
    · exact hc3 A B hAB hmeet
  obtain ⟨B, hB⟩ := colorClass_nonempty_of_not_3col L hno3 c3' hc3' c0
  obtain ⟨hBL3, _, hBc'⟩ := Finset.mem_filter.mp hB
  dsimp only [c3'] at hBc'
  split_ifs at hBc' with hBeq
  · exact hc' hBc'
  · have hBm : B ∈ colorClass L c3 c0 := Finset.mem_filter.mpr ⟨hBL3, hBL3, hBc'⟩
    rw [hclass_eq, Finset.mem_singleton] at hBm
    exact hBeq hBm

/- ### Part 2: Regime 1 (Cone Vertex `u ∉ W` with Two Full Colors `|S_{c0}| = |S_{c1}| = 12`) -/

private theorem close_double_full_cone (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (u : Fin 13) (hW12 : (Wset L).card = 12) (huW : u ∉ Wset L)
    (hWcov : ∀ v : Fin 13, v ≠ u → v ∈ Wset L)
    (c0 c1 : Fin 4) (hc01 : c0 ≠ c1)
    (hS0 : (supp L c3 c0).card = 12) (hS1 : (supp L c3 c1).card = 12) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hS0_eq : supp L c3 c0 = Wset L :=
    Finset.eq_of_subset_of_card_le (supp_subset_W L c3 c0) (by omega)
  have hS1_eq : supp L c3 c1 = Wset L :=
    Finset.eq_of_subset_of_card_le (supp_subset_W L c3 c1) (by omega)
  -- Pick the other two colors c2, c3x ∈ Fin 4 \ {c0, c1}
  have hpair_lt : ({c0, c1} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_pair hc01, Finset.card_univ, Fintype.card_fin]; decide
  obtain ⟨c2, _, hc2not⟩ := Finset.exists_mem_notMem_of_card_lt_card hpair_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc2not
  have htri_lt : ({c0, c1, c2} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hc01, Ne.symm hc2not.1]),
      Finset.card_pair (Ne.symm hc2not.2), Finset.card_univ, Fintype.card_fin]; decide
  obtain ⟨c3x, _, hc3not⟩ := Finset.exists_mem_notMem_of_card_lt_card htri_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc3not
  have hc20 : c2 ≠ c0 := hc2not.1
  have hc21 : c2 ≠ c1 := hc2not.2
  have hc30 : c3x ≠ c0 := hc3not.1
  have hc31 : c3x ≠ c1 := hc3not.2.1
  have hc32 : c3x ≠ c2 := hc3not.2.2
  -- Cost bounds: cost(c0) ≥ 8, cost(c1) ≥ 8, cost(c2) ≥ 2, cost(c3x) ≥ 2 => cost(c2), cost(c3x) ≤ 5 => |S c2|, |S c3x| ≤ 6
  have hsum_c : colorCost L c3 c0 + colorCost L c3 c1 + colorCost L c3 c2 + colorCost L c3 c3x ≤ 23 := by
    have huniv : ({c0, c1, c2, c3x} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hc01, hc20.symm, hc30.symm]),
        Finset.card_insert_of_notMem (by simp [hc21.symm, hc31.symm]),
        Finset.card_pair hc32.symm, Fintype.card_fin]
    have hsum := sum_blockCost_le_23 L hsize hlin hcov h55
    rw [← sum_colorCost_eq L c3, ← huniv,
      Finset.sum_insert (by simp [hc01, hc20.symm, hc30.symm]),
      Finset.sum_insert (by simp [hc21.symm, hc31.symm]),
      Finset.sum_pair hc32.symm] at hsum
    omega
  have hc0_8 : 8 ≤ colorCost L c3 c0 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c0 (by omega)
  have hc1_8 : 8 ≤ colorCost L c3 c1 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c1 (by omega)
  have hc2_2 : 2 ≤ colorCost L c3 c2 := colorCost_ge_2 L hno3 c3 hc3 c2
  have hc3_2 : 2 ≤ colorCost L c3 c3x := colorCost_ge_2 L hno3 c3 hc3 c3x
  have hS2_le6 : (supp L c3 c2).card ≤ 6 := card_supp_le_6_of_cost_le_5 L hle5 c3 hc3 c2 (by omega)
  have hS3_le6 : (supp L c3 c3x).card ≤ 6 := card_supp_le_6_of_cost_le_5 L hle5 c3 hc3 c3x (by omega)
  -- Pick one block B0 ∈ colorClass c0
  obtain ⟨B0, hB0_mem⟩ := colorClass_nonempty_of_not_3col L hno3 c3 hc3 c0
  have hB0L3 : B0 ∈ L3 L := (Finset.mem_filter.mp hB0_mem).1
  have hB0c : c3 ⟨B0, hB0L3⟩ = c0 := (Finset.mem_filter.mp hB0_mem).2.choose_spec
  have hB0_subW : B0 ⊆ Wset L := Finset.subset_biUnion_of_mem id hB0L3
  have hB0_3 : 3 ≤ B0.card := (Finset.mem_filter.mp hB0L3).2
  have hB0_5 : B0.card ≤ 5 := hle5 B0 (Finset.mem_filter.mp hB0L3).1
  -- Every v ∈ W has deg2 L v ≤ 8, and every v ∈ W8 misses S c2 and S c3x
  have hW_deg8 : ∀ v ∈ Wset L, deg2 L v ≤ 8 := fun v hv =>
    deg2_le_8_of_two_supp L hsize hlin hcov c3 hc01 (hS0_eq.symm ▸ hv) (hS1_eq.symm ▸ hv)
  set W8 := (Wset L).filter fun v => deg2 L v = 8
  have hW8_notS2 : ∀ v ∈ W8, v ∉ supp L c3 c2 := fun v hv hv2 => by
    have hvW := (Finset.mem_filter.mp hv).1
    have hv8 := (Finset.mem_filter.mp hv).2
    have h6 := deg2_le_6_of_three_supp L hsize hlin hcov c3 hc01 hc20.symm hc21.symm
      (hS0_eq.symm ▸ hvW) (hS1_eq.symm ▸ hvW) hv2
    omega
  -- Choose distinct neighbors x0, x3, x4, x2 of u in B0, W\S_c3x, W\B0, W\S_c2
  obtain ⟨x0, hx0B0⟩ := Finset.card_pos.mp (by omega : 0 < B0.card)
  have hWs3_card : 6 ≤ (Wset L \ supp L c3 c3x).card := by
    rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (supp_subset_W L c3 c3x)]; omega
  obtain ⟨x3, hx3_mem, hx3_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x0} : Finset (Fin 13))) (t := Wset L \ supp L c3 c3x) (by simp; omega)
  have hx30 : x3 ≠ x0 := fun h => hx3_ne (Finset.mem_singleton.mpr h)
  have hWB0_card : 7 ≤ (Wset L \ B0).card := by
    rw [E19H4Analytic.card_sdiff_eq_sub_of_subset hB0_subW]; omega
  obtain ⟨x4, hx4_mem, hx4_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x0, x3} : Finset (Fin 13))) (t := Wset L \ B0)
    (by have := Finset.card_le_two (a := x0) (b := x3); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx4_ne
  have hWs2_card : 6 ≤ (Wset L \ supp L c3 c2).card := by
    rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (supp_subset_W L c3 c2)]; omega
  obtain ⟨x2, hx2_mem, hx2_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x0, x3, x4} : Finset (Fin 13))) (t := Wset L \ supp L c3 c2)
    (by have := Finset.card_insert_le x0 {x3, x4}; have := Finset.card_le_two (a := x3) (b := x4); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx2_ne
  -- Maximal matching M2 of L2 on W8 \ {x2}
  have h2L2 : ∀ e ∈ L2 L, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2
  obtain ⟨M2, hM2_L2, hM2_sub, hM2_disj, hM2_max⟩ :=
    exists_maximal_matching (L2 L) h2L2 (W8.erase x2)
  -- Build proper 5-coloring c5 splitting B0 into color 4
  let c5 : ↑(L3 L) → Fin 5 := fun A =>
    if A.1 = B0 then 4 else ⟨(c3 A).1, by have := (c3 A).2; omega⟩
  have hc5 : ∀ A B : ↑(L3 L), A ≠ B → (A.1 ∩ B.1).Nonempty → c5 A ≠ c5 B := by
    intro A B hne hmeet; dsimp only [c5]
    split_ifs with hA hB
    · exact (hne (Subtype.ext (hA.trans hB.symm))).elim
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (c3 B).2; omega
    · intro h; have hv := congrArg Fin.val h; dsimp at hv; have := (c3 A).2; omega
    · intro h; exact hc3 A B hne hmeet (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h))
  let f0 : Fin 5 := ⟨c0.1, by have := c0.2; omega⟩
  let f2 : Fin 5 := ⟨c2.1, by have := c2.2; omega⟩
  let f3 : Fin 5 := ⟨c3x.1, by have := c3x.2; omega⟩
  have hf02 : f0 ≠ f2 := fun h => hc20 (Fin.ext (congrArg Fin.val h).symm)
  have hf03 : f0 ≠ f3 := fun h => hc30 (Fin.ext (congrArg Fin.val h).symm)
  have hf23 : f2 ≠ f3 := fun h => hc32 (Fin.ext (congrArg Fin.val h).symm)
  have hf04 : f0 ≠ 4 := fun h => by have := congrArg Fin.val h; dsimp [f0] at this; have := c0.2; omega
  have hf24 : f2 ≠ 4 := fun h => by have := congrArg Fin.val h; dsimp [f2] at this; have := c2.2; omega
  have hf34 : f3 ≠ 4 := fun h => by have := congrArg Fin.val h; dsimp [f3] at this; have := c3x.2; omega
  let N5 : Fin 5 → Finset (Finset (Fin 13)) := fun c =>
    if c = f0 then {{u, x0}}
    else if c = f2 then insert {u, x2} M2
    else if c = f3 then {{u, x3}}
    else if c = 4 then {{u, x4}}
    else ∅
  have hux0 : u ≠ x0 := fun h => huW (h ▸ hB0_subW hx0B0)
  have hux2 : u ≠ x2 := fun h => huW (h ▸ (Finset.mem_sdiff.mp hx2_mem).1)
  have hux3 : u ≠ x3 := fun h => huW (h ▸ (Finset.mem_sdiff.mp hx3_mem).1)
  have hux4 : u ≠ x4 := fun h => huW (h ▸ (Finset.mem_sdiff.mp hx4_mem).1)
  have hM2_no_u : ∀ e ∈ M2, u ∉ e := fun e he hue =>
    huW (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hM2_sub e he hue))).1
  have hM2_no_x2 : ∀ e ∈ M2, x2 ∉ e := fun e he hx2e =>
    (Finset.ne_of_mem_erase (hM2_sub e he hx2e)) rfl
  have hN5_sub : ∀ c, ∀ e ∈ N5 c, e ∈ L ∧ e.card = 2 := by
    intro c e he; dsimp only [N5] at he
    split_ifs at he
    · rw [Finset.mem_singleton.mp he]
      exact Finset.mem_filter.mp (E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hux0 huW)
    · rcases Finset.mem_insert.mp he with rfl | heM
      · exact Finset.mem_filter.mp (E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hux2 huW)
      · exact Finset.mem_filter.mp (hM2_L2 heM)
    · rw [Finset.mem_singleton.mp he]
      exact Finset.mem_filter.mp (E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hux3 huW)
    · rw [Finset.mem_singleton.mp he]
      exact Finset.mem_filter.mp (E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hux4 huW)
    · exact (Finset.notMem_empty _ he).elim
  have hN5_match : ∀ c, ∀ e₁ ∈ N5 c, ∀ e₂ ∈ N5 c, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c e₁ h₁ e₂ h₂ hne; dsimp only [N5] at h₁ h₂
    split_ifs at h₁ h₂
    · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · rcases Finset.mem_insert.mp h₁ with rfl | h1' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h2'
      · exact (hne rfl).elim
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hM2_no_u e₂ h2' hz2
        · exact hM2_no_x2 e₂ h2' hz2
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · exact hM2_no_u e₁ h1' hz1
        · exact hM2_no_x2 e₁ h1' hz1
      · exact hM2_disj e₁ h1' e₂ h2' hne
    · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    · exact (Finset.notMem_empty _ h₁).elim
  have hpair_not_M2 : ∀ w : Fin 13, ({u, w} : Finset (Fin 13)) ∉ M2 :=
    fun w hm => hM2_no_u {u, w} hm (by simp)
  have hN5_pair : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N5 c₁) (N5 c₂) := by
    intro c₁ c₂ hne; dsimp only [N5]
    split_ifs <;> first
      | (subst_vars; exact absurd rfl hne)
      | exact Finset.disjoint_empty_left _
      | exact Finset.disjoint_empty_right _
      | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux0 hx30.symm)
      | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux3 hx30)
      | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux0 (Ne.symm hx4_ne.1))
      | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux4 hx4_ne.1)
      | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux3 (Ne.symm hx4_ne.2))
      | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux4 hx4_ne.2)
      | exact Finset.disjoint_singleton_left.mpr (by rw [Finset.mem_insert]; push Not; exact ⟨E19H4Analytic.pair_ne_of_ne_right hux0 (Ne.symm hx2_ne.1), hpair_not_M2 x0⟩)
      | exact Finset.disjoint_singleton_right.mpr (by rw [Finset.mem_insert]; push Not; exact ⟨E19H4Analytic.pair_ne_of_ne_right hux0 (Ne.symm hx2_ne.1), hpair_not_M2 x0⟩)
      | exact Finset.disjoint_singleton_left.mpr (by rw [Finset.mem_insert]; push Not; exact ⟨E19H4Analytic.pair_ne_of_ne_right hux3 (Ne.symm hx2_ne.2.1), hpair_not_M2 x3⟩)
      | exact Finset.disjoint_singleton_right.mpr (by rw [Finset.mem_insert]; push Not; exact ⟨E19H4Analytic.pair_ne_of_ne_right hux3 (Ne.symm hx2_ne.2.1), hpair_not_M2 x3⟩)
      | exact Finset.disjoint_singleton_left.mpr (by rw [Finset.mem_insert]; push Not; exact ⟨E19H4Analytic.pair_ne_of_ne_right hux4 (Ne.symm hx2_ne.2.2), hpair_not_M2 x4⟩)
      | exact Finset.disjoint_singleton_right.mpr (by rw [Finset.mem_insert]; push Not; exact ⟨E19H4Analytic.pair_ne_of_ne_right hux4 (Ne.symm hx2_ne.2.2), hpair_not_M2 x4⟩)
  have hN5_L3 : ∀ (A : ↑(L3 L)) (e : Finset (Fin 13)), e ∈ N5 (c5 A) → Disjoint A.1 e := by
    intro A e he
    have hAsubW : A.1 ⊆ Wset L := Finset.subset_biUnion_of_mem id A.2
    dsimp only [N5] at he
    split_ifs at he with h0 h2 h3 h4
    · -- c5 A = f0 => A ≠ B0 and c3 A = c0
      have hAne : A.1 ≠ B0 := by
        intro h; dsimp only [c5] at h0; rw [if_pos h] at h0; exact hf04 h0.symm
      have hAc0 : c3 A = c0 := by
        dsimp only [c5] at h0; rw [if_neg hAne] at h0; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h0)
      rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
      intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact huW (hAsubW hzA)
      · exact Finset.disjoint_left.mp (disjoint_of_same_color L c3 hc3
          (fun h => hAne (congrArg Subtype.val h)) (hAc0.trans hB0c.symm)) hzA hx0B0
    · -- c5 A = f2 => c3 A = c2
      have hAne : A.1 ≠ B0 := by
        intro h; dsimp only [c5] at h2; rw [if_pos h] at h2; exact hf24 h2.symm
      have hAc2 : c3 A = c2 := by
        dsimp only [c5] at h2; rw [if_neg hAne] at h2; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h2)
      rw [Finset.disjoint_right]; intro z hze hzA
      have hzS2 : z ∈ supp L c3 c2 := (mem_supp_iff L c3 c2 z).mpr ⟨A.1, A.2, hzA, hAc2⟩
      rcases Finset.mem_insert.mp he with rfl | heM
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hze
        rcases hze with rfl | rfl
        · exact huW (hAsubW hzA)
        · exact (Finset.mem_sdiff.mp hx2_mem).2 hzS2
      · exact hW8_notS2 z (Finset.mem_of_mem_erase (hM2_sub e heM hze)) hzS2
    · -- c5 A = f3 => c3 A = c3x
      have hAne : A.1 ≠ B0 := by
        intro h; dsimp only [c5] at h3; rw [if_pos h] at h3; exact hf34 h3.symm
      have hAc3 : c3 A = c3x := by
        dsimp only [c5] at h3; rw [if_neg hAne] at h3; exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) h3)
      rw [Finset.mem_singleton.mp he, Finset.disjoint_right]
      intro z hz hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact huW (hAsubW hzA)
      · exact (Finset.mem_sdiff.mp hx3_mem).2 ((mem_supp_iff L c3 c3x z).mpr ⟨A.1, A.2, hzA, hAc3⟩)
    · -- c5 A = 4 => A = B0
      have hAeq : A.1 = B0 := by
        by_contra hne; dsimp only [c5] at h4; rw [if_neg hne] at h4
        have hv := congrArg Fin.val h4; dsimp at hv; have := (c3 A).2; omega
      rw [hAeq, Finset.mem_singleton.mp he, Finset.disjoint_right]
      intro z hz hzB; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact huW (hB0_subW hzB)
      · exact (Finset.mem_sdiff.mp hx4_mem).2 hzB
    · exact (Finset.notMem_empty _ he).elim
  -- Verify residual degree ≤ 8 and acyclicity of T_8 ⊆ insert u I
  have hu_rem : ((L.filter fun e => e.card = 2 ∧ u ∈ e) \ Finset.univ.biUnion N5).card ≤ 8 := by
    rw [E19H4Analytic.card_removed_eq N5 u hN5_sub hN5_match hN5_pair]
    have h12 := E19H4Analytic.deg_L2_le_twelve L hsize hlin hcov u
    have hsub : ({f0, f2, f3, (4 : Fin 5)} : Finset (Fin 5)) ⊆
        Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N5 c, u ∈ e := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, x0}, by simp [N5], by simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, x2}, by simp [N5, hf02.symm], by simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, x3}, by simp [N5, hf03.symm, hf23.symm], by simp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, {u, x4}, by simp [N5, hf04.symm, hf24.symm, hf34.symm], by simp⟩
    have h4card : ({f0, f2, f3, (4 : Fin 5)} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hf02, hf03, hf04]),
        Finset.card_insert_of_notMem (by simp [hf23, hf24]),
        Finset.card_pair hf34]
    have h4 : 4 ≤ (Finset.univ.filter fun c : Fin 5 => ∃ e ∈ N5 c, u ∈ e).card :=
      h4card ▸ Finset.card_le_card hsub
    omega
  set I := (W8.erase x2) \ M2.biUnion id
  have hI_indep : ∀ e ∈ (L2 L) \ Finset.univ.biUnion N5, ¬ e ⊆ I := fun e he =>
    hM2_max e (Finset.mem_sdiff.mp he).1
  refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 5 c5 N5
    hc5 hN5_match hN5_L3 ?_ ?_
  · intro v
    by_cases hvu : v = u
    · subst hvu; omega
    · have hvW := hWcov v hvu
      have hle := E19H4Analytic.card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N5)
      have hdeq : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = deg2 L v := rfl
      have h8 := hW_deg8 v hvW
      omega
  · intro B hB hBne
    refine E19H4Analytic.forest_of_indep_plus_center
      (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2) I hI_indep u
      (hB.trans fun v hv => ?_) hBne
    have hv8 : ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N5).card = 8 := by
      have := (Finset.mem_filter.mp hv).2; omega
    by_cases hvu : v = u
    · exact hvu ▸ Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      have hvW := hWcov v hvu
      have hv_deg8 : deg2 L v = 8 := by
        have hle := E19H4Analytic.card_sdiff_le_self (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N5)
        have hdeq : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = deg2 L v := rfl
        have h8 := hW_deg8 v hvW; omega
      have hvW8 : v ∈ W8 := Finset.mem_filter.mpr ⟨hvW, hv_deg8⟩
      rw [E19H4Analytic.card_removed_eq N5 v hN5_sub hN5_match hN5_pair] at hv8
      have hno_hit : ∀ c : Fin 5, ∀ e ∈ N5 c, v ∉ e := by
        intro c e he hve
        have hpos : 1 ≤ (Finset.univ.filter fun c' : Fin 5 => ∃ e' ∈ N5 c', v ∈ e').card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hve⟩⟩
        change deg2 L v - (Finset.univ.filter fun c' : Fin 5 => ∃ e' ∈ N5 c', v ∈ e').card = 8 at hv8
        omega
      have hv_ne_x2 : v ≠ x2 := fun h => by
        subst h; exact hno_hit f2 {u, v} (by simp [N5, hf02.symm]) (by simp)
      have hv_not_M2 : v ∉ M2.biUnion id := by
        intro hm; obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hm
        exact hno_hit f2 e (by simp [N5, hf02.symm, heM]) hve
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_x2, hvW8⟩, hv_not_M2⟩

/- ### Part 3: `Valid4Match` and Minimum-Tight-Set Acyclicity on `Fin 13` -/

private abbrev remEdges (L : Finset (Finset (Fin 13)))
    (N : Fin 4 → Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L2 L \ Finset.univ.biUnion N

private abbrev remDeg (L : Finset (Finset (Fin 13)))
    (N : Fin 4 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card

private abbrev tightSet (L : Finset (Finset (Fin 13)))
    (N : Fin 4 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  Finset.univ.filter fun v : Fin 13 => remDeg L N v = 9

private abbrev hits (N : Fin 4 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (Finset.univ.filter fun c : Fin 4 => v ∈ (N c).biUnion id).card

private def Base4Match (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 4) (N : Fin 4 → Finset (Finset (Fin 13))) : Prop :=
  (∀ c, N c ⊆ L2 L) ∧
  (∀ c, ∀ e ∈ N c, Disjoint e (supp L c3 c)) ∧
  (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂))

private def Valid4Match (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 4) (N : Fin 4 → Finset (Finset (Fin 13))) : Prop :=
  Base4Match L c3 N ∧ ∀ v : Fin 13, remDeg L N v ≤ 9

private lemma remDeg_add_hits (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Base4Match L c3 N) (v : Fin 13) :
    remDeg L N v + hits N v = deg2 L v := by
  obtain ⟨hNL2, _, hNmatch, hNpair⟩ := hN
  have hNsub : ∀ c, ∀ e ∈ N c, e ∈ L ∧ e.card = 2 := fun c e he => Finset.mem_filter.mp (hNL2 c he)
  have hrm := E19H4Analytic.card_removed_eq N v hNsub hNmatch hNpair
  have hfilt : (Finset.univ.filter fun c : Fin 4 => ∃ e ∈ N c, v ∈ e) =
      (Finset.univ.filter fun c : Fin 4 => v ∈ (N c).biUnion id) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq]
  rw [hfilt] at hrm
  change remDeg L N v = deg2 L v - hits N v at hrm
  have hle : hits N v ≤ deg2 L v := by
    let U := Finset.univ.biUnion N
    have hU_sub : U.filter (fun e => v ∈ e) ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
      intro e he; obtain ⟨heU, hve⟩ := Finset.mem_filter.mp he
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp heU
      have h2 := hNsub c e hec
      exact Finset.mem_filter.mpr ⟨h2.1, h2.2, hve⟩
    have hbi : U.filter (fun e => v ∈ e) = Finset.univ.biUnion (fun c : Fin 4 => (N c).filter fun e => v ∈ e) := by
      ext e; simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨c, hc⟩, hve⟩; exact ⟨c, hc, hve⟩
      · rintro ⟨c, hc, hve⟩; exact ⟨⟨c, hc⟩, hve⟩
    have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun c => (N c).filter fun e => v ∈ e) :=
      fun c₁ _ c₂ _ hne => (hNpair c₁ c₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_each : ∀ c : Fin 4, ((N c).filter fun e => v ∈ e).card =
        if v ∈ (N c).biUnion id then 1 else 0 := by
      intro c; split_ifs with h
      · obtain ⟨e0, he0, hve0⟩ := Finset.mem_biUnion.mp h
        have hsing : (N c).filter (fun e => v ∈ e) = {e0} := by
          ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨he, hve⟩; by_contra hne
            exact Finset.disjoint_left.mp (hNmatch c e he e0 he0 hne) hve hve0
          · rintro rfl; exact ⟨he0, hve0⟩
        rw [hsing, Finset.card_singleton]
      · have hemp : (N c).filter (fun e => v ∈ e) = ∅ := by
          ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨he, hve⟩; exact h (Finset.mem_biUnion.mpr ⟨e, he, hve⟩)
        rw [hemp, Finset.card_empty]
    have hEq : (U.filter fun e => v ∈ e).card = hits N v := by
      rw [hbi, Finset.card_biUnion hdisj]; simp only [hcard_each, Finset.sum_boole, Nat.cast_id]
    rw [← hEq]
    exact Finset.card_le_card hU_sub
  omega

private lemma base4Match_insert (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Base4Match L c3 N)
    (c : Fin 4) {x y : Fin 13}
    (he_rem : ({x, y} : Finset (Fin 13)) ∈ remEdges L N)
    (hxS : x ∉ supp L c3 c) (hyS : y ∉ supp L c3 c)
    (hxN : x ∉ (N c).biUnion id) (hyN : y ∉ (N c).biUnion id) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 13)),
      N' = Function.update N c (insert {x, y} (N c)) ∧
      Base4Match L c3 N' ∧
      (∀ z : Fin 13, hits N' z = hits N z + if z = x ∨ z = y then 1 else 0) := by
  obtain ⟨hNL2, hNS, hNmatch, hNpair⟩ := hN
  let N' := Function.update N c (insert {x, y} (N c))
  have heL2 : ({x, y} : Finset (Fin 13)) ∈ L2 L := (Finset.mem_sdiff.mp he_rem).1
  have heNotU : ({x, y} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := (Finset.mem_sdiff.mp he_rem).2
  have hN'_L2 : ∀ c', N' c' ⊆ L2 L := fun c' => by
    dsimp only [N']; by_cases hc : c' = c
    · subst hc; rw [Function.update_self]; exact Finset.insert_subset heL2 (hNL2 c')
    · rw [Function.update_of_ne hc]; exact hNL2 c'
  have hN'_S : ∀ c', ∀ e ∈ N' c', Disjoint e (supp L c3 c') := fun c' e he => by
    dsimp only [N'] at he; by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> contradiction
      · exact hNS c' e he'
    · rw [Function.update_of_ne hc] at he; exact hNS c' e he
  have hN'_match : ∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c' e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂
    by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at he₁ he₂
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact hxN (Finset.mem_biUnion.mpr ⟨e₂, he₂', hz2⟩)
        · exact hyN (Finset.mem_biUnion.mpr ⟨e₂, he₂', hz2⟩)
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · exact hxN (Finset.mem_biUnion.mpr ⟨e₁, he₁', hz1⟩)
        · exact hyN (Finset.mem_biUnion.mpr ⟨e₁, he₁', hz1⟩)
      · exact hNmatch c' e₁ he₁' e₂ he₂' hne
    · rw [Function.update_of_ne hc] at he₁ he₂; exact hNmatch c' e₁ he₁ e₂ he₂ hne
  have hN'_pair : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂) := by
    intro c₁ c₂ hne; dsimp only [N']
    by_cases h1 : c₁ = c
    · subst h1; rw [Function.update_self, Function.update_of_ne hne.symm]
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_insert.mp he1 with rfl | he1'
      · exact heNotU (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, he2⟩)
      · exact Finset.disjoint_left.mp (hNpair c₁ c₂ hne) he1' he2
    · by_cases h2 : c₂ = c
      · subst h2; rw [Function.update_of_ne h1, Function.update_self]
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_insert.mp he2 with rfl | he2'
        · exact heNotU (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, he1⟩)
        · exact Finset.disjoint_left.mp (hNpair c₁ c₂ hne) he1 he2'
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hNpair c₁ c₂ hne
  refine ⟨N', rfl, ⟨hN'_L2, hN'_S, hN'_match, hN'_pair⟩, fun z => ?_⟩
  have hmem_c : z ∈ (N' c).biUnion id ↔ z ∈ (N c).biUnion id ∨ z = x ∨ z = y := by
    dsimp only [N']; rw [Function.update_self]
    simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq]
    constructor
    · rintro ⟨e, rfl | he, hze⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hze; exact Or.inr hze
      · exact Or.inl ⟨e, he, hze⟩
    · rintro (⟨e, he, hze⟩ | rfl | rfl)
      · exact ⟨e, Or.inr he, hze⟩
      · exact ⟨{z, y}, Or.inl rfl, by simp⟩
      · exact ⟨{x, z}, Or.inl rfl, by simp⟩
  by_cases hzx : z = x ∨ z = y
  · rw [if_pos hzx]
    have hzNotC : z ∉ (N c).biUnion id := by rcases hzx with rfl | rfl <;> assumption
    have hfilt : (Finset.univ.filter fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
        insert c (Finset.univ.filter fun c' : Fin 4 => z ∈ (N c').biUnion id) := by
      ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hc : c' = c
      · subst hc; simp [hmem_c, hzx]
      · simp [N', hc]
    rw [hits, hfilt, Finset.card_insert_of_notMem]
    exact fun hm => hzNotC (Finset.mem_filter.mp hm).2
  · rw [if_neg hzx, Nat.add_zero]
    have hfilt : (Finset.univ.filter fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
        Finset.univ.filter fun c' : Fin 4 => z ∈ (N c').biUnion id := by
      ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : c' = c
      · subst hc; simp [hmem_c, hzx]
      · simp [N', Function.update_of_ne hc]
    simp only [hits, hfilt]

private lemma valid4Match_insert (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Valid4Match L c3 N)
    (c : Fin 4) {x y : Fin 13}
    (he_rem : ({x, y} : Finset (Fin 13)) ∈ remEdges L N)
    (hxS : x ∉ supp L c3 c) (hyS : y ∉ supp L c3 c)
    (hxN : x ∉ (N c).biUnion id) (hyN : y ∉ (N c).biUnion id) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 13)),
      N' = Function.update N c (insert {x, y} (N c)) ∧
      Valid4Match L c3 N' ∧
      (∀ z : Fin 13, hits N' z = hits N z + if z = x ∨ z = y then 1 else 0) := by
  obtain ⟨N', hEq, hBase, hhits⟩ := base4Match_insert L c3 hN.1 c he_rem hxS hyS hxN hyN
  refine ⟨N', hEq, ⟨hBase, fun z => ?_⟩, hhits⟩
  have h0 := remDeg_add_hits L c3 hN.1 z
  have h1 := remDeg_add_hits L c3 hBase z
  have h2 := hhits z
  have h3 := hN.2 z
  omega

private lemma base4Match_replace_one (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Base4Match L c3 N)
    (c : Fin 4) {a b u : Fin 13} (hab : a ≠ b)
    (he_old : ({a, b} : Finset (Fin 13)) ∈ N c)
    (he_new : ({a, u} : Finset (Fin 13)) ∈ remEdges L N)
    (huS : u ∉ supp L c3 c) (huN : u ∉ (N c).biUnion id) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 13)),
      N' = Function.update N c (insert {a, u} ((N c).erase {a, b})) ∧
      Base4Match L c3 N' ∧
      (∀ z : Fin 13,
        (z = u → hits N' z = hits N z + 1) ∧
        (z = b → hits N' z + 1 = hits N z) ∧
        (z ≠ u → z ≠ b → hits N' z = hits N z)) ∧
      ({a, b} : Finset (Fin 13)) ∈ remEdges L N' := by
  obtain ⟨hNL2, hNS, hNmatch, hNpair⟩ := hN
  let N' := Function.update N c (insert {a, u} ((N c).erase {a, b}))
  have hau : a ≠ u := fun h => huN (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he_old, by simp⟩)
  have hbu : b ≠ u := fun h => huN (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he_old, by simp⟩)
  have haS : a ∉ supp L c3 c := fun h => Finset.disjoint_left.mp (hNS c {a, b} he_old) (by simp) h
  have he_new_L2 : ({a, u} : Finset (Fin 13)) ∈ L2 L := (Finset.mem_sdiff.mp he_new).1
  have he_new_notU : ({a, u} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := (Finset.mem_sdiff.mp he_new).2
  have he_ne : ({a, u} : Finset (Fin 13)) ≠ {a, b} := fun h =>
    hbu (by
      have : b ∈ ({a, u} : Finset (Fin 13)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h1 | h1
      · exact (hab h1.symm).elim
      · exact h1)
  have ha_not_er : a ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hNmatch c e (Finset.mem_of_mem_erase he) {a, b} he_old (Finset.ne_of_mem_erase he)) hae (by simp)
  have hb_not_er : b ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hbe⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hNmatch c e (Finset.mem_of_mem_erase he) {a, b} he_old (Finset.ne_of_mem_erase he)) hbe (by simp)
  have hu_not_er : u ∉ ((N c).erase {a, b}).biUnion id := fun h =>
    huN (by obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp h; exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_of_mem_erase he, hue⟩)
  have hN'_L2 : ∀ c', N' c' ⊆ L2 L := fun c' => by
    dsimp only [N']; by_cases hc : c' = c
    · subst hc; rw [Function.update_self]
      exact Finset.insert_subset he_new_L2 ((Finset.erase_subset _ _).trans (hNL2 c'))
    · rw [Function.update_of_ne hc]; exact hNL2 c'
  have hN'_S : ∀ c', ∀ e ∈ N' c', Disjoint e (supp L c3 c') := fun c' e he => by
    dsimp only [N'] at he; by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> contradiction
      · exact hNS c' e (Finset.mem_of_mem_erase he')
    · rw [Function.update_of_ne hc] at he; exact hNS c' e he
  have hN'_match : ∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c' e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂
    by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at he₁ he₂
      rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
      rcases Finset.mem_insert.mp he₂ with rfl | he₂'
      · exact (hne rfl).elim
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl
        · exact ha_not_er (Finset.mem_biUnion.mpr ⟨e₂, he₂', hz2⟩)
        · exact hu_not_er (Finset.mem_biUnion.mpr ⟨e₂, he₂', hz2⟩)
      · rw [Finset.disjoint_left]; intro z hz1 hz2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · exact ha_not_er (Finset.mem_biUnion.mpr ⟨e₁, he₁', hz1⟩)
        · exact hu_not_er (Finset.mem_biUnion.mpr ⟨e₁, he₁', hz1⟩)
      · exact hNmatch c' e₁ (Finset.mem_of_mem_erase he₁') e₂ (Finset.mem_of_mem_erase he₂') hne
    · rw [Function.update_of_ne hc] at he₁ he₂; exact hNmatch c' e₁ he₁ e₂ he₂ hne
  have hN'_pair : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂) := by
    intro c₁ c₂ hne; dsimp only [N']
    by_cases h1 : c₁ = c
    · subst h1; rw [Function.update_self, Function.update_of_ne hne.symm]
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_insert.mp he1 with rfl | he1'
      · exact he_new_notU (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, he2⟩)
      · exact Finset.disjoint_left.mp (hNpair c₁ c₂ hne) (Finset.mem_of_mem_erase he1') he2
    · by_cases h2 : c₂ = c
      · subst h2; rw [Function.update_of_ne h1, Function.update_self]
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_insert.mp he2 with rfl | he2'
        · exact he_new_notU (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, he1⟩)
        · exact Finset.disjoint_left.mp (hNpair c₁ c₂ hne) he1 (Finset.mem_of_mem_erase he2')
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hNpair c₁ c₂ hne
  have hhits' : ∀ z : Fin 13,
      (z = u → hits N' z = hits N z + 1) ∧
      (z = b → hits N' z + 1 = hits N z) ∧
      (z ≠ u → z ≠ b → hits N' z = hits N z) := by
    intro z
    have hmem_Nc : ∀ w, w ∈ (N c).biUnion id ↔ w ∈ ((N c).erase {a, b}).biUnion id ∨ w = a ∨ w = b := by
      intro w; simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq]
      constructor
      · rintro ⟨e, he, hwe⟩
        by_cases h : e = {a, b}
        · subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hwe; exact Or.inr hwe
        · exact Or.inl ⟨e, ⟨h, he⟩, hwe⟩
      · rintro (⟨e, ⟨_, he⟩, hwe⟩ | rfl | rfl)
        · exact ⟨e, he, hwe⟩
        · exact ⟨{w, b}, he_old, by simp⟩
        · exact ⟨{a, w}, he_old, by simp⟩
    have hmem_N'c : ∀ w, w ∈ (N' c).biUnion id ↔ w ∈ ((N c).erase {a, b}).biUnion id ∨ w = a ∨ w = u := by
      intro w; dsimp only [N']; rw [Function.update_self]
      simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq]
      constructor
      · rintro ⟨e, rfl | he, hwe⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hwe; exact Or.inr hwe
        · exact Or.inl ⟨e, he, hwe⟩
      · rintro (⟨e, he, hwe⟩ | rfl | rfl)
        · exact ⟨e, Or.inr he, hwe⟩
        · exact ⟨{w, u}, Or.inl rfl, by simp⟩
        · exact ⟨{a, w}, Or.inl rfl, by simp⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hfilt : (Finset.univ.filter fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          insert c (Finset.univ.filter fun c' : Fin 4 => z ∈ (N c').biUnion id) := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hc : c' = c
        · subst hc; simp [hmem_N'c]
        · simp [N', hc]
      rw [hits, hfilt, Finset.card_insert_of_notMem]
      exact fun hm => huN (Finset.mem_filter.mp hm).2
    · rintro rfl
      have hb_in : z ∈ (N c).biUnion id := Finset.mem_biUnion.mpr ⟨{a, z}, he_old, by simp⟩
      have hb_not' : z ∉ (N' c).biUnion id := by
        rw [hmem_N'c]; push Not; exact ⟨hb_not_er, hab.symm, hbu⟩
      have hfilt : (Finset.univ.filter fun c' : Fin 4 => z ∈ (N c').biUnion id) =
          insert c (Finset.univ.filter fun c' : Fin 4 => z ∈ (N' c').biUnion id) := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hc : c' = c
        · subst hc; simp [hb_in]
        · simp [N', hc]
      simp only [hits]
      rw [hfilt, Finset.card_insert_of_notMem]
      exact fun hm => hb_not' (Finset.mem_filter.mp hm).2
    · intro hzu hzb
      have hfilt : (Finset.univ.filter fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          Finset.univ.filter fun c' : Fin 4 => z ∈ (N c').biUnion id := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hc : c' = c
        · subst hc; rw [hmem_N'c, hmem_Nc]; simp [hzu, hzb]
        · simp [N', Function.update_of_ne hc]
      simp only [hits, hfilt]
  have hab_rem : ({a, b} : Finset (Fin 13)) ∈ remEdges L N' := by
    refine Finset.mem_sdiff.mpr ⟨hNL2 c he_old, fun hmem => ?_⟩
    obtain ⟨c', _, he'⟩ := Finset.mem_biUnion.mp hmem
    dsimp only [N'] at he'
    by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at he'
      rcases Finset.mem_insert.mp he' with h | h
      · exact he_ne h.symm
      · exact (Finset.ne_of_mem_erase h) rfl
    · rw [Function.update_of_ne hc] at he'
      exact Finset.disjoint_left.mp (hNpair c' c hc) he' he_old
  exact ⟨N', rfl, ⟨hN'_L2, hN'_S, hN'_match, hN'_pair⟩, hhits', hab_rem⟩

private lemma valid4Match_replace_one (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Valid4Match L c3 N)
    (c : Fin 4) {a b u : Fin 13} (hab : a ≠ b)
    (he_old : ({a, b} : Finset (Fin 13)) ∈ N c)
    (he_new : ({a, u} : Finset (Fin 13)) ∈ remEdges L N)
    (huS : u ∉ supp L c3 c) (huN : u ∉ (N c).biUnion id)
    (hb_deg : remDeg L N b ≤ 8) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 13)),
      N' = Function.update N c (insert {a, u} ((N c).erase {a, b})) ∧
      Valid4Match L c3 N' ∧
      (∀ z : Fin 13,
        (z = u → remDeg L N' z = remDeg L N z - 1) ∧
        (z = b → remDeg L N' z = remDeg L N z + 1) ∧
        (z ≠ u → z ≠ b → remDeg L N' z = remDeg L N z)) ∧
      ({a, b} : Finset (Fin 13)) ∈ remEdges L N' := by
  obtain ⟨N', hEq, hBase, hhits, hab_rem⟩ := base4Match_replace_one L c3 hN.1 c hab he_old he_new huS huN
  have hdeg_rel : ∀ z : Fin 13,
      (z = u → remDeg L N' z = remDeg L N z - 1) ∧
      (z = b → remDeg L N' z = remDeg L N z + 1) ∧
      (z ≠ u → z ≠ b → remDeg L N' z = remDeg L N z) := fun z => by
    have h0 := remDeg_add_hits L c3 hN.1 z
    have h1 := remDeg_add_hits L c3 hBase z
    obtain ⟨hu1, hb1, ho1⟩ := hhits z
    exact ⟨fun h => by have := hu1 h; omega, fun h => by have := hb1 h; omega,
      fun h1' h2' => by have := ho1 h1' h2'; omega⟩
  refine ⟨N', hEq, ⟨hBase, fun z => ?_⟩, hdeg_rel, hab_rem⟩
  by_cases hzu : z = u
  · have := (hdeg_rel z).1 hzu; have := hN.2 z; omega
  · by_cases hzb : z = b
    · have := (hdeg_rel z).2.1 hzb; subst hzb; omega
    · have := (hdeg_rel z).2.2 hzu hzb; have := hN.2 z; omega

private lemma valid4Match_replace_two (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Valid4Match L c3 N)
    (c : Fin 4) {a b u₁ u₂ : Fin 13} (hab : a ≠ b) (hu12 : u₁ ≠ u₂)
    (he_old : ({a, b} : Finset (Fin 13)) ∈ N c)
    (he_new1 : ({a, u₁} : Finset (Fin 13)) ∈ remEdges L N)
    (he_new2 : ({b, u₂} : Finset (Fin 13)) ∈ remEdges L N)
    (hu₁S : u₁ ∉ supp L c3 c) (hu₂S : u₂ ∉ supp L c3 c)
    (hu₁N : u₁ ∉ (N c).biUnion id) (hu₂N : u₂ ∉ (N c).biUnion id) :
    ∃ N' : Fin 4 → Finset (Finset (Fin 13)),
      N' = Function.update N c (insert {a, u₁} (insert {b, u₂} ((N c).erase {a, b}))) ∧
      Valid4Match L c3 N' ∧
      (∀ z : Fin 13, hits N' z = hits N z + if z = u₁ ∨ z = u₂ then 1 else 0) := by
  obtain ⟨⟨hNL2, hNS, hNmatch, hNpair⟩, hNdeg⟩ := hN
  let N' := Function.update N c (insert {a, u₁} (insert {b, u₂} ((N c).erase {a, b})))
  have haS : a ∉ supp L c3 c := fun h => Finset.disjoint_left.mp (hNS c {a, b} he_old) (by simp) h
  have hbS : b ∉ supp L c3 c := fun h => Finset.disjoint_left.mp (hNS c {a, b} he_old) (by simp) h
  have hau₁ : a ≠ u₁ := fun h => hu₁N (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he_old, by simp⟩)
  have hbu₁ : b ≠ u₁ := fun h => hu₁N (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he_old, by simp⟩)
  have hau₂ : a ≠ u₂ := fun h => hu₂N (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he_old, by simp⟩)
  have hbu₂ : b ≠ u₂ := fun h => hu₂N (h ▸ Finset.mem_biUnion.mpr ⟨{a, b}, he_old, by simp⟩)
  have ha_not_er : a ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hNmatch c e (Finset.mem_of_mem_erase he) {a, b} he_old (Finset.ne_of_mem_erase he)) hae (by simp)
  have hb_not_er : b ∉ ((N c).erase {a, b}).biUnion id := by
    intro h; obtain ⟨e, he, hbe⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (hNmatch c e (Finset.mem_of_mem_erase he) {a, b} he_old (Finset.ne_of_mem_erase he)) hbe (by simp)
  have hu₁_not_er : u₁ ∉ ((N c).erase {a, b}).biUnion id := fun h =>
    hu₁N (by obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp h; exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_of_mem_erase he, hue⟩)
  have hu₂_not_er : u₂ ∉ ((N c).erase {a, b}).biUnion id := fun h =>
    hu₂N (by obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp h; exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_of_mem_erase he, hue⟩)
  have hN'_L2 : ∀ c', N' c' ⊆ L2 L := fun c' => by
    dsimp only [N']; by_cases hc : c' = c
    · subst hc; rw [Function.update_self]
      exact Finset.insert_subset (Finset.mem_sdiff.mp he_new1).1
        (Finset.insert_subset (Finset.mem_sdiff.mp he_new2).1 ((Finset.erase_subset _ _).trans (hNL2 c')))
    · rw [Function.update_of_ne hc]; exact hNL2 c'
  have hN'_S : ∀ c', ∀ e ∈ N' c', Disjoint e (supp L c3 c') := fun c' e he => by
    dsimp only [N'] at he; by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1; rcases hz1 with rfl | rfl <;> contradiction
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1; rcases hz1 with rfl | rfl <;> contradiction
        · exact hNS c' e (Finset.mem_of_mem_erase he'')
    · rw [Function.update_of_ne hc] at he; exact hNS c' e he
  have hdisj_new : Disjoint ({a, u₁} : Finset (Fin 13)) {b, u₂} := by
    rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · exact hab rfl
    · exact hau₂ rfl
    · exact hbu₁ rfl
    · exact hu12 rfl
  have hN'_match : ∀ c', ∀ e₁ ∈ N' c', ∀ e₂ ∈ N' c', e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro c' e₁ he₁ e₂ he₂ hne; dsimp only [N'] at he₁ he₂
    by_cases hc : c' = c
    · subst hc; rw [Function.update_self] at he₁ he₂
      rcases Finset.mem_insert.mp he₁ with rfl | he₁'
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact (hne rfl).elim
        · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
          · exact hdisj_new
          · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1
            rcases hz1 with rfl | rfl
            · exact ha_not_er (Finset.mem_biUnion.mpr ⟨e₂, he₂'', hz2⟩)
            · exact hu₁_not_er (Finset.mem_biUnion.mpr ⟨e₂, he₂'', hz2⟩)
      · rcases Finset.mem_insert.mp he₁' with rfl | he₁''
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · exact hdisj_new.symm
          · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
            · exact (hne rfl).elim
            · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1
              rcases hz1 with rfl | rfl
              · exact hb_not_er (Finset.mem_biUnion.mpr ⟨e₂, he₂'', hz2⟩)
              · exact hu₂_not_er (Finset.mem_biUnion.mpr ⟨e₂, he₂'', hz2⟩)
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz2
            rcases hz2 with rfl | rfl
            · exact ha_not_er (Finset.mem_biUnion.mpr ⟨e₁, he₁'', hz1⟩)
            · exact hu₁_not_er (Finset.mem_biUnion.mpr ⟨e₁, he₁'', hz1⟩)
          · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
            · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz2
              rcases hz2 with rfl | rfl
              · exact hb_not_er (Finset.mem_biUnion.mpr ⟨e₁, he₁'', hz1⟩)
              · exact hu₂_not_er (Finset.mem_biUnion.mpr ⟨e₁, he₁'', hz1⟩)
            · exact hNmatch c' e₁ (Finset.mem_of_mem_erase he₁'') e₂ (Finset.mem_of_mem_erase he₂'') hne
    · rw [Function.update_of_ne hc] at he₁ he₂; exact hNmatch c' e₁ he₁ e₂ he₂ hne
  have hN'_pair : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N' c₁) (N' c₂) := by
    intro c₁ c₂ hne; dsimp only [N']
    by_cases h1 : c₁ = c
    · subst h1; rw [Function.update_self, Function.update_of_ne hne.symm]
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_insert.mp he1 with rfl | he1'
      · exact (Finset.mem_sdiff.mp he_new1).2 (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, he2⟩)
      · rcases Finset.mem_insert.mp he1' with rfl | he1''
        · exact (Finset.mem_sdiff.mp he_new2).2 (Finset.mem_biUnion.mpr ⟨c₂, Finset.mem_univ _, he2⟩)
        · exact Finset.disjoint_left.mp (hNpair c₁ c₂ hne) (Finset.mem_of_mem_erase he1'') he2
    · by_cases h2 : c₂ = c
      · subst h2; rw [Function.update_of_ne h1, Function.update_self]
        rw [Finset.disjoint_left]; intro e he1 he2
        rcases Finset.mem_insert.mp he2 with rfl | he2'
        · exact (Finset.mem_sdiff.mp he_new1).2 (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, he1⟩)
        · rcases Finset.mem_insert.mp he2' with rfl | he2''
          · exact (Finset.mem_sdiff.mp he_new2).2 (Finset.mem_biUnion.mpr ⟨c₁, Finset.mem_univ _, he1⟩)
          · exact Finset.disjoint_left.mp (hNpair c₁ c₂ hne) he1 (Finset.mem_of_mem_erase he2'')
      · rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hNpair c₁ c₂ hne
  have hBase' : Base4Match L c3 N' := ⟨hN'_L2, hN'_S, hN'_match, hN'_pair⟩
  have hhits' : ∀ z : Fin 13, hits N' z = hits N z + if z = u₁ ∨ z = u₂ then 1 else 0 := by
    intro z
    have hmem_Nc : z ∈ (N c).biUnion id ↔ z ∈ ((N c).erase {a, b}).biUnion id ∨ z = a ∨ z = b := by
      simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq]
      constructor
      · rintro ⟨e, he, hze⟩
        by_cases h : e = {a, b}
        · subst h; simp only [Finset.mem_insert, Finset.mem_singleton] at hze; exact Or.inr hze
        · exact Or.inl ⟨e, ⟨h, he⟩, hze⟩
      · rintro (⟨e, ⟨_, he⟩, hze⟩ | rfl | rfl)
        · exact ⟨e, he, hze⟩
        · exact ⟨{z, b}, he_old, by simp⟩
        · exact ⟨{a, z}, he_old, by simp⟩
    have hmem_N'c : z ∈ (N' c).biUnion id ↔
        z ∈ ((N c).erase {a, b}).biUnion id ∨ z = a ∨ z = b ∨ z = u₁ ∨ z = u₂ := by
      dsimp only [N']; rw [Function.update_self]
      simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq]
      constructor
      · rintro ⟨e, rfl | rfl | he, hze⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inl ⟨e, he, hze⟩
      · rintro (⟨e, he, hze⟩ | rfl | rfl | rfl | rfl)
        · exact ⟨e, Or.inr (Or.inr he), hze⟩
        · exact ⟨{z, u₁}, Or.inl rfl, by simp⟩
        · exact ⟨{z, u₂}, Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨{a, z}, Or.inl rfl, by simp⟩
        · exact ⟨{b, z}, Or.inr (Or.inl rfl), by simp⟩
    by_cases hzu : z = u₁ ∨ z = u₂
    · rw [if_pos hzu]
      have hzNotC : z ∉ (N c).biUnion id := by rcases hzu with rfl | rfl <;> assumption
      have hfilt : (Finset.univ.filter fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          insert c (Finset.univ.filter fun c' : Fin 4 => z ∈ (N c').biUnion id) := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hc : c' = c
        · subst hc; rw [hmem_N'c]; rcases hzu with h | h <;> simp [h]
        · simp [N', hc]
      rw [hits, hfilt, Finset.card_insert_of_notMem]
      exact fun hm => hzNotC (Finset.mem_filter.mp hm).2
    · rw [if_neg hzu, Nat.add_zero]
      have hfilt : (Finset.univ.filter fun c' : Fin 4 => z ∈ (N' c').biUnion id) =
          Finset.univ.filter fun c' : Fin 4 => z ∈ (N c').biUnion id := by
        ext c'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hc : c' = c
        · subst hc; rw [hmem_N'c, hmem_Nc]; push Not at hzu; simp [hzu.1, hzu.2]
        · simp [N', Function.update_of_ne hc]
      simp only [hits, hfilt]
  refine ⟨N', rfl, ⟨hBase', fun z => ?_⟩, hhits'⟩
  have h0 := remDeg_add_hits L c3 ⟨hNL2, hNS, hNmatch, hNpair⟩ z
  have h1 := remDeg_add_hits L c3 hBase' z
  have h2 := hhits' z
  have h3 := hNdeg z
  omega

private lemma min4_no_free_edge (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    (c : Fin 4) {x y : Fin 13}
    (hxT : x ∈ tightSet L N) (he_rem : ({x, y} : Finset (Fin 13)) ∈ remEdges L N)
    (hxS : x ∉ supp L c3 c) (hyS : y ∉ supp L c3 c) :
    x ∈ (N c).biUnion id ∨ y ∈ (N c).biUnion id := by
  by_contra hnot
  push Not at hnot
  obtain ⟨N', _, hN'_val, hhits'⟩ := valid4Match_insert L c3 hN c he_rem hxS hyS hnot.1 hnot.2
  have hsub : tightSet L N' ⊆ (tightSet L N).erase x := by
    intro z hz
    have hz9' : remDeg L N' z = 9 := (Finset.mem_filter.mp hz).2
    have h0 := remDeg_add_hits L c3 hN.1 z
    have h1 := remDeg_add_hits L c3 hN'_val.1 z
    have h2 := hhits' z
    have hle9 := hN.2 z
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · intro hzx; subst hzx
      have hx9 : remDeg L N z = 9 := (Finset.mem_filter.mp hxT).2
      simp only [true_or, if_true] at h2; omega
    · split_ifs at h2 <;> omega
  have hlt : (tightSet L N').card < (tightSet L N).card := by
    have := Finset.card_le_card hsub
    have := Finset.card_erase_add_one hxT
    omega
  have := hmin _ hN'_val
  omega

private lemma min4_edge_struct (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    {u v : Fin 13}
    (huW : u ∈ Wset L) (hvW : v ∈ Wset L)
    (huT : u ∈ tightSet L N) (hvT : v ∈ tightSet L N)
    (he_rem : ({u, v} : Finset (Fin 13)) ∈ remEdges L N) :
    u ∈ V10 L ∧ v ∈ V10 L ∧
    ∃ (cu hu cv hv : Fin 4),
      u ∈ supp L c3 cu ∧ v ∈ supp L c3 cv ∧
      u ∈ (N hu).biUnion id ∧ v ∈ (N hv).biUnion id ∧
      (∀ c, u ∈ (N c).biUnion id → c = hu) ∧
      (∀ c, v ∈ (N c).biUnion id → c = hv) ∧
      cu ≠ hu ∧ cu ≠ cv ∧ cu ≠ hv ∧ hu ≠ cv ∧ hu ≠ hv ∧ cv ≠ hv := by
  have hu9_rem : remDeg L N u = 9 := (Finset.mem_filter.mp huT).2
  have hv9_rem : remDeg L N v = 9 := (Finset.mem_filter.mp hvT).2
  have hu_acc := remDeg_add_hits L c3 hN.1 u
  have hv_acc := remDeg_add_hits L c3 hN.1 v
  have hu_le10 : deg2 L u ≤ 10 := deg2_le_10_of_mem_W L hsize hlin hcov huW
  have hv_le10 : deg2 L v ≤ 10 := deg2_le_10_of_mem_W L hsize hlin hcov hvW
  have hu_ge9 : 9 ≤ deg2 L u := by omega
  have hv_ge9 : 9 ≤ deg2 L v := by omega
  obtain ⟨cu, hcu_in, hcu_uniq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 huW hu_ge9
  obtain ⟨cv, hcv_in, hcv_uniq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hvW hv_ge9
  set A := (Finset.univ : Finset (Fin 4)).filter (fun c => c ≠ cu ∧ c ≠ cv)
  have hA_sub : A ⊆ (Finset.univ.filter fun c : Fin 4 => u ∈ (N c).biUnion id) ∪
      (Finset.univ.filter fun c : Fin 4 => v ∈ (N c).biUnion id) := by
    intro c hc
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hc
    have huNot : u ∉ supp L c3 c := fun h => h1 (hcu_uniq c h)
    have hvNot : v ∉ supp L c3 c := fun h => h2 (hcv_uniq c h)
    rcases min4_no_free_edge L c3 hN hmin c huT he_rem huNot hvNot with huN | hvN
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huN⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvN⟩)
  have hA_le : A.card ≤ hits N u + hits N v :=
    (Finset.card_le_card hA_sub).trans (Finset.card_union_le _ _)
  have hA_eq : A = Finset.univ \ ({cu, cv} : Finset (Fin 4)) := by
    ext c; simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
  have hA_card : A.card = 4 - ({cu, cv} : Finset (Fin 4)).card := by
    rw [hA_eq, E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hcu_ne_cv : cu ≠ cv := by
    intro h; subst h; simp only [Finset.pair_eq_singleton, Finset.card_singleton] at hA_card; omega
  rw [Finset.card_pair hcu_ne_cv] at hA_card
  have hhu1 : hits N u = 1 := by omega
  have hhv1 : hits N v = 1 := by omega
  obtain ⟨hu, hhu_eq⟩ := Finset.card_eq_one.mp hhu1
  obtain ⟨hv, hhv_eq⟩ := Finset.card_eq_one.mp hhv1
  have hhu_in : u ∈ (N hu).biUnion id := by
    have : hu ∈ Finset.univ.filter (fun c : Fin 4 => u ∈ (N c).biUnion id) := by rw [hhu_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hhv_in : v ∈ (N hv).biUnion id := by
    have : hv ∈ Finset.univ.filter (fun c : Fin 4 => v ∈ (N c).biUnion id) := by rw [hhv_eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hhu_uniq : ∀ c, u ∈ (N c).biUnion id → c = hu := fun c hc => by
    have : c ∈ Finset.univ.filter (fun c : Fin 4 => u ∈ (N c).biUnion id) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    rw [hhu_eq] at this; exact Finset.mem_singleton.mp this
  have hhv_uniq : ∀ c, v ∈ (N c).biUnion id → c = hv := fun c hc => by
    have : c ∈ Finset.univ.filter (fun c : Fin 4 => v ∈ (N c).biUnion id) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    rw [hhv_eq] at this; exact Finset.mem_singleton.mp this
  have hcu_ne_hu : cu ≠ hu := by
    intro h; subst h
    obtain ⟨e, he, hue⟩ := Finset.mem_biUnion.mp hhu_in
    exact Finset.disjoint_left.mp (hN.1.2.1 cu e he) hue hcu_in
  have hcv_ne_hv : cv ≠ hv := by
    intro h; subst h
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hhv_in
    exact Finset.disjoint_left.mp (hN.1.2.1 cv e he) hve hcv_in
  have hA_eq_pair : A = {hu, hv} := by
    have hsub2 : A ⊆ {hu, hv} := by
      intro c hc
      rcases Finset.mem_union.mp (hA_sub hc) with h1 | h2
      · rw [hhu_eq, Finset.mem_singleton] at h1; exact h1 ▸ by simp
      · rw [hhv_eq, Finset.mem_singleton] at h2; exact h2 ▸ by simp
    have hne : hu ≠ hv := by
      intro h; subst h; simp only [Finset.pair_eq_singleton] at hsub2
      have := Finset.card_le_card hsub2; rw [Finset.card_singleton] at this; omega
    exact Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne]; omega)
  have hhu_A : hu ∈ A := by rw [hA_eq_pair]; simp
  have hhv_A : hv ∈ A := by rw [hA_eq_pair]; simp
  have hhu_ne_hv : hu ≠ hv := by
    intro h; subst h; rw [Finset.pair_eq_singleton] at hA_eq_pair
    have := congrArg Finset.card hA_eq_pair; rw [Finset.card_singleton] at this; omega
  refine ⟨Finset.mem_filter.mpr ⟨huW, by omega⟩,
    Finset.mem_filter.mpr ⟨hvW, by omega⟩,
    cu, hu, cv, hv, hcu_in, hcv_in, hhu_in, hhv_in, hhu_uniq, hhv_uniq,
    hcu_ne_hu, hcu_ne_cv, (Finset.mem_filter.mp hhv_A).2.1.symm,
    (Finset.mem_filter.mp hhu_A).2.2, hhu_ne_hv, hcv_ne_hv⟩

private lemma min4_same_pair_same_ch (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 4)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    {u₁ u₂ : Fin 13} (hu₁W : u₁ ∈ Wset L) (hu₂W : u₂ ∈ Wset L)
    (hu₁T : u₁ ∈ tightSet L N) (hu₂T : u₂ ∈ tightSet L N)
    {c₁ h₁ c₂ h₂ : Fin 4}
    (hc₁ : u₁ ∈ supp L c3 c₁) (hh₁ : ∀ c, u₁ ∈ (N c).biUnion id → c = h₁)
    (hc₂ : u₂ ∈ supp L c3 c₂) (hh₂ : ∀ c, u₂ ∈ (N c).biUnion id → c = h₂)
    (hpair : ({c₁, h₁} : Finset (Fin 4)) = {c₂, h₂}) :
    c₁ = c₂ ∧ h₁ = h₂ := by
  by_cases hcc : c₁ = c₂
  · subst hcc
    have hhh : h₁ = h₂ := by
      by_contra hne
      have h1_in : h₁ ∈ ({c₁, h₂} : Finset (Fin 4)) := hpair ▸ by simp
      have h2_in : h₂ ∈ ({c₁, h₁} : Finset (Fin 4)) := hpair.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
      rcases h1_in with rfl | rfl
      · rcases h2_in with rfl | rfl <;> exact hne rfl
      · exact hne rfl
    exact ⟨rfl, hhh⟩
  · exfalso
    have h12 : u₁ ≠ u₂ := by
      intro h; subst h
      have hu9 : 9 ≤ deg2 L u₁ := by
        have := remDeg_add_hits L c3 hN.1 u₁
        have := (Finset.mem_filter.mp hu₁T).2; omega
      obtain ⟨c, _, huq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₁W hu9
      exact hcc ((huq c₁ hc₁).trans (huq c₂ hc₂).symm)
    have hhh : h₁ ≠ h₂ := by
      intro h; subst h
      have hc1_in : c₁ ∈ ({c₂, h₁} : Finset (Fin 4)) := hpair ▸ by simp
      have hc2_in : c₂ ∈ ({c₁, h₁} : Finset (Fin 4)) := hpair.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc1_in hc2_in
      rcases hc1_in with rfl | rfl
      · exact hcc rfl
      · rcases hc2_in with rfl | rfl <;> exact hcc rfl
    have hu₁_ge9 : 9 ≤ deg2 L u₁ := by
      have := remDeg_add_hits L c3 hN.1 u₁; have := (Finset.mem_filter.mp hu₁T).2; omega
    have hu₂_ge9 : 9 ≤ deg2 L u₂ := by
      have := remDeg_add_hits L c3 hN.1 u₂; have := (Finset.mem_filter.mp hu₂T).2; omega
    obtain ⟨b₁, hb₁, hu₁b₁, _, huq₁⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hu₁W hu₁_ge9
    obtain ⟨b₂, hb₂, hu₂b₂, _, huq₂⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hu₂W hu₂_ge9
    have hbne : b₁ ≠ b₂ := by
      intro h; subst h
      have hc1' : c3 ⟨b₁, hb₁⟩ = c₁ := by
        obtain ⟨_, _, huniq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₁W hu₁_ge9
        exact (huniq _ ((mem_supp_iff L c3 _ u₁).mpr ⟨b₁, hb₁, hu₁b₁, rfl⟩)).trans (huniq c₁ hc₁).symm
      have hc2' : c3 ⟨b₁, hb₁⟩ = c₂ := by
        obtain ⟨_, _, huniq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₂W hu₂_ge9
        exact (huniq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨b₁, hb₁, hu₂b₂, rfl⟩)).trans (huniq c₂ hc₂).symm
      exact hcc (hc1'.symm.trans hc2')
    have heL2 : ({u₁, u₂} : Finset (Fin 13)) ∈ L2 L :=
      pair_mem_L2_of_unique_diff_block L hsize hcov h12 hbne huq₁ huq₂
    have heNotU : ({u₁, u₂} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
      intro hmem
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hmem
      have h1' := hh₁ c (Finset.mem_biUnion.mpr ⟨{u₁, u₂}, hec, by simp⟩)
      have h2' := hh₂ c (Finset.mem_biUnion.mpr ⟨{u₁, u₂}, hec, by simp⟩)
      exact hhh (h1'.symm.trans h2')
    obtain ⟨_, _, cu', hu', cv', hv', hcu', hcv', hhu', hhv', _, _, _, hne1, hne2, _, _, _⟩ :=
      min4_edge_struct L hsize hlin hcov c3 hN hmin hu₁W hu₂W hu₁T hu₂T (Finset.mem_sdiff.mpr ⟨heL2, heNotU⟩)
    obtain ⟨_, _, huniq1⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₁W hu₁_ge9
    obtain ⟨_, _, huniq2⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₂W hu₂_ge9
    have hcu_eq : cu' = c₁ := (huniq1 cu' hcu').trans (huniq1 c₁ hc₁).symm
    have hcv_eq : cv' = c₂ := (huniq2 cv' hcv').trans (huniq2 c₂ hc₂).symm
    have hhv_eq : hv' = h₂ := hh₂ hv' hhv'
    rw [hcu_eq] at hne1 hne2
    rw [hcv_eq] at hne1
    rw [hhv_eq] at hne2
    have hc₁_in : c₁ ∈ ({c₂, h₂} : Finset (Fin 4)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁_in
    rcases hc₁_in with rfl | rfl
    · exact hne1 rfl
    · exact hne2 rfl

private lemma min4_no_K22 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {N : Fin 4 → Finset (Finset (Fin 13))} (hN : Valid4Match L c3 N)
    (hmin : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card)
    {cu hu cv hv : Fin 4}
    (hcu_hu : cu ≠ hu) (hcu_cv : cu ≠ cv) (hcu_hv : cu ≠ hv)
    (hhu_cv : hu ≠ cv) (hhu_hv : hu ≠ hv) (hcv_hv : cv ≠ hv)
    {u₁ u₂ v₁ v₂ : Fin 13} (hu12 : u₁ ≠ u₂) (hv12 : v₁ ≠ v₂)
    (hu₁T : u₁ ∈ tightSet L N) (hu₂T : u₂ ∈ tightSet L N)
    (hv₁T : v₁ ∈ tightSet L N) (hv₂T : v₂ ∈ tightSet L N)
    (hu₁c : u₁ ∈ supp L c3 cu) (hu₂c : u₂ ∈ supp L c3 cu)
    (hv₁c : v₁ ∈ supp L c3 cv) (hv₂c : v₂ ∈ supp L c3 cv)
    (hu₁h : u₁ ∈ (N hu).biUnion id) (hu₂h : u₂ ∈ (N hu).biUnion id)
    (hv₁h : v₁ ∈ (N hv).biUnion id) (hv₂h : v₂ ∈ (N hv).biUnion id)
    (hu₁hu : ∀ c, u₁ ∈ (N c).biUnion id → c = hu) (hu₂hu : ∀ c, u₂ ∈ (N c).biUnion id → c = hu)
    (hv₁hu : ∀ c, v₁ ∈ (N c).biUnion id → c = hv) (hv₂hu : ∀ c, v₂ ∈ (N c).biUnion id → c = hv) :
    False := by
  have hu₁W : u₁ ∈ Wset L := supp_subset_W L c3 cu hu₁c
  have hu₂W : u₂ ∈ Wset L := supp_subset_W L c3 cu hu₂c
  have hv₁W : v₁ ∈ Wset L := supp_subset_W L c3 cv hv₁c
  have hv₂W : v₂ ∈ Wset L := supp_subset_W L c3 cv hv₂c
  have hge9_T : ∀ z ∈ tightSet L N, 9 ≤ deg2 L z := fun z hz => by
    have := remDeg_add_hits L c3 hN.1 z; have := (Finset.mem_filter.mp hz).2; omega
  obtain ⟨bu₁, hbu₁L3, hu₁b, hbu₁_s, hbu₁_u⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hu₁W (hge9_T u₁ hu₁T)
  obtain ⟨bu₂, hbu₂L3, hu₂b, hbu₂_s, hbu₂_u⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hu₂W (hge9_T u₂ hu₂T)
  obtain ⟨bv₁, hbv₁L3, hv₁b, hbv₁_s, hbv₁_u⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hv₁W (hge9_T v₁ hv₁T)
  obtain ⟨bv₂, hbv₂L3, hv₂b, hbv₂_s, hbv₂_u⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hv₂W (hge9_T v₂ hv₂T)
  have hbu₁3 : bu₁.card = 3 := by
    have := remDeg_add_hits L c3 hN.1 u₁
    have h1 : 1 ≤ hits N u₁ := Finset.card_pos.mpr ⟨hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁h⟩⟩
    have := (Finset.mem_filter.mp hu₁T).2
    have := deg2_le_10_of_mem_W L hsize hlin hcov hu₁W
    omega
  have hu_c_not : ∀ (z : Fin 13), z ∈ Wset L → z ∈ tightSet L N → z ∈ supp L c3 cu → ∀ c, c ≠ cu → z ∉ supp L c3 c := by
    intro z hzW hzT hzc c hc hmem
    obtain ⟨_, _, huq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hzW (hge9_T z hzT)
    exact hc ((huq c hmem).trans (huq cu hzc).symm)
  have hpair_uv : ∀ u ∈ ({u₁, u₂} : Finset (Fin 13)), ∀ v ∈ ({v₁, v₂} : Finset (Fin 13)),
      u ≠ v ∧ ({u, v} : Finset (Fin 13)) ∈ remEdges L N := by
    intro u huM v hvM
    have huc : u ∈ supp L c3 cu := by simp at huM; rcases huM with rfl | rfl <;> assumption
    have hvc : v ∈ supp L c3 cv := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have huT : u ∈ tightSet L N := by simp at huM; rcases huM with rfl | rfl <;> assumption
    have hvT : v ∈ tightSet L N := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have huW : u ∈ Wset L := supp_subset_W L c3 cu huc
    have hvW : v ∈ Wset L := supp_subset_W L c3 cv hvc
    have hne : u ≠ v := fun h => hu_c_not u huW huT huc cv hcu_cv.symm (h ▸ hvc)
    obtain ⟨bu, hbuL3, hub, _, hbu_u⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov huW (hge9_T u huT)
    obtain ⟨bv, hbvL3, hvb, _, hbv_u⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hvW (hge9_T v hvT)
    have hbne : bu ≠ bv := by
      intro h; subst h
      obtain ⟨_, _, hq1⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 huW (hge9_T u huT)
      obtain ⟨_, _, hq2⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hvW (hge9_T v hvT)
      have h1 : c3 ⟨bu, hbuL3⟩ = cu := (hq1 _ ((mem_supp_iff L c3 _ u).mpr ⟨bu, hbuL3, hub, rfl⟩)).trans (hq1 cu huc).symm
      have h2 : c3 ⟨bu, hbuL3⟩ = cv := (hq2 _ ((mem_supp_iff L c3 _ v).mpr ⟨bu, hbuL3, hvb, rfl⟩)).trans (hq2 cv hvc).symm
      exact hcu_cv (h1.symm.trans h2)
    have heL2 := pair_mem_L2_of_unique_diff_block L hsize hcov hne hbne hbu_u hbv_u
    have heNotU : ({u, v} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
      intro hm; obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hm
      have h1 : c = hu := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at huM
        rcases huM with rfl | rfl
        · exact hu₁hu c (Finset.mem_biUnion.mpr ⟨{u, v}, hec, by simp⟩)
        · exact hu₂hu c (Finset.mem_biUnion.mpr ⟨{u, v}, hec, by simp⟩)
      have h2 : c = hv := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvM
        rcases hvM with rfl | rfl
        · exact hv₁hu c (Finset.mem_biUnion.mpr ⟨{u, v}, hec, by simp⟩)
        · exact hv₂hu c (Finset.mem_biUnion.mpr ⟨{u, v}, hec, by simp⟩)
      exact hhu_hv (h1.symm.trans h2)
    exact ⟨hne, Finset.mem_sdiff.mpr ⟨heL2, heNotU⟩⟩
  have hpartner : ∀ v, v ∈ (N hv).biUnion id → ∃ w, v ≠ w ∧ ({v, w} : Finset (Fin 13)) ∈ N hv := by
    intro v hv_in
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv_in
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (hN.1.1 hv he)).2
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hve
    rcases hve with rfl | rfl
    · exact ⟨y, hxy, he⟩
    · exact ⟨x, hxy.symm, Finset.pair_comm x v ▸ he⟩
  obtain ⟨w3, hv1w3, he3⟩ := hpartner v₁ hv₁h
  obtain ⟨w4, hv2w4, he4⟩ := hpartner v₂ hv₂h
  have hu₁NotHv : u₁ ∉ (N hv).biUnion id := fun h => hhu_hv (hu₁hu hv h).symm
  have hu₂NotHv : u₂ ∉ (N hv).biUnion id := fun h => hhu_hv (hu₂hu hv h).symm
  have hu₁NotShv : u₁ ∉ supp L c3 hv := hu_c_not u₁ hu₁W hu₁T hu₁c hv hcu_hv.symm
  have hu₂NotShv : u₂ ∉ supp L c3 hv := hu_c_not u₂ hu₂W hu₂T hu₂c hv hcu_hv.symm
  have hw3_ne_w4 : w3 ≠ w4 := by
    intro h; subst h
    have he_ne : ({v₁, w3} : Finset (Fin 13)) ≠ {v₂, w3} := by
      intro heq
      have hv1_in : v₁ ∈ ({v₂, w3} : Finset (Fin 13)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1_in
      rcases hv1_in with h1 | h1
      · exact hv12 h1
      · exact hv1w3 h1
    exact Finset.disjoint_left.mp (hN.1.2.2.1 hv {v₁, w3} he3 {v₂, w3} he4 he_ne) (by simp : w3 ∈ {v₁, w3}) (by simp : w3 ∈ {v₂, w3})
  -- Main claim: for (v, w) ∈ {(v₁, w3), (v₂, w4)}, w ∈ bu₁ ∧ w ∈ bu₂ ∧ w ≠ u₁ ∧ w ≠ u₂!
  have hclaim : ∀ v ∈ ({v₁, v₂} : Finset (Fin 13)), ∀ w : Fin 13,
      v ≠ w → ({v, w} : Finset (Fin 13)) ∈ N hv → w ∈ bu₁ ∧ w ∈ bu₂ ∧ w ≠ u₁ ∧ w ≠ u₂ := by
    intro v hvM w hvw he_vw
    have hvT : v ∈ tightSet L N := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have hvc : v ∈ supp L c3 cv := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have hvW : v ∈ Wset L := supp_subset_W L c3 cv hvc
    have hvhu : ∀ c, v ∈ (N c).biUnion id → c = hv := by simp at hvM; rcases hvM with rfl | rfl <;> assumption
    have hw_not_u1 : w ≠ u₁ := fun h => hu₁NotHv (h ▸ Finset.mem_biUnion.mpr ⟨{v, w}, he_vw, by simp⟩)
    have hw_not_u2 : w ≠ u₂ := fun h => hu₂NotHv (h ▸ Finset.mem_biUnion.mpr ⟨{v, w}, he_vw, by simp⟩)
    have hw_deg_le9 : remDeg L N w ≤ 9 := hN.2 w
    -- First rule out w ∉ Wset L (cone vertex)!
    have hwW : w ∈ Wset L := by
      by_contra hwNotW
      -- If w ∉ W, then deg2 L w = 12, so hits N w ≥ 3; and since {v, w} ∈ N hv and u1, u2 are free in hv,
      -- if remDeg L N w ≤ 8 then {u2, w} ∈ L2 (cone!); wait: either {u2, w} ∈ remEdges => replace_two!
      -- Even simpler: if w ∉ W, {u₂, w} ∈ L2 L! And could {u₂, w} ∈ ⋃ N? Only in N hu!
      -- Wait: u₁ and u₂ are distinct, so at most ONE of {u₁, w}, {u₂, w} can be in N hu!
      have hnot_both_Nhu : ¬ (({u₁, w} : Finset (Fin 13)) ∈ N hu ∧ ({u₂, w} : Finset (Fin 13)) ∈ N hu) := by
        rintro ⟨h1, h2⟩
        have hne : ({u₁, w} : Finset (Fin 13)) ≠ {u₂, w} := fun heq => by
          have : u₁ ∈ ({u₂, w} : Finset (Fin 13)) := heq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact hu12 rfl
          · exact hw_not_u1 rfl
        exact Finset.disjoint_left.mp (hN.1.2.2.1 hu _ h1 _ h2 hne) (by simp : w ∈ {u₁, w}) (by simp : w ∈ {u₂, w})
      have hdo_replace2 : ∀ (ui uj : Fin 13), ui ≠ uj →
          ui ∈ ({u₁, u₂} : Finset (Fin 13)) → uj ∈ ({u₁, u₂} : Finset (Fin 13)) →
          ({uj, w} : Finset (Fin 13)) ∉ N hu → False := by
        intro ui uj hij huiM hujM hnotNhu
        have huiT : ui ∈ tightSet L N := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have huiNotHv : ui ∉ (N hv).biUnion id := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have huiNotShv : ui ∉ supp L c3 hv := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have hujNotHv : uj ∉ (N hv).biUnion id := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have hujNotShv : uj ∉ supp L c3 hv := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have hujhu : ∀ c, uj ∈ (N c).biUnion id → c = hu := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have hw_ne_uj : w ≠ uj := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have he_ujw_L2 : ({uj, w} : Finset (Fin 13)) ∈ L2 L :=
          Finset.pair_comm w uj ▸ E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hw_ne_uj hwNotW
        have he_ujw_rem : ({uj, w} : Finset (Fin 13)) ∈ remEdges L N := by
          refine Finset.mem_sdiff.mpr ⟨he_ujw_L2, fun hm => ?_⟩
          obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hm
          have hc := hujhu c (Finset.mem_biUnion.mpr ⟨{uj, w}, hec, by simp⟩)
          subst hc; exact hnotNhu hec
        obtain ⟨N', _, hN'_val, hhits'⟩ := valid4Match_replace_two L c3 hN hv hvw hij he_vw
          (Finset.pair_comm ui v ▸ (hpair_uv ui huiM v hvM).2)
          (Finset.pair_comm uj w ▸ he_ujw_rem)
          huiNotShv hujNotShv huiNotHv hujNotHv
        have hsub : tightSet L N' ⊆ (tightSet L N).erase ui := by
          intro z hz
          have h0 := remDeg_add_hits L c3 hN.1 z
          have h1 := remDeg_add_hits L c3 hN'_val.1 z
          have h2 := hhits' z
          have hz9' : remDeg L N' z = 9 := (Finset.mem_filter.mp hz).2
          have hle9 := hN.2 z
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · intro h; subst h; have := (Finset.mem_filter.mp huiT).2; simp only [true_or, if_true] at h2; omega
          · split_ifs at h2 <;> omega
        have hlt : (tightSet L N').card < (tightSet L N).card := by
          have := Finset.card_le_card hsub; have := Finset.card_erase_add_one huiT; omega
        have := hmin _ hN'_val; omega
      by_cases h1 : ({u₁, w} : Finset (Fin 13)) ∈ N hu
      · exact hdo_replace2 u₁ u₂ hu12 (by simp) (by simp) (fun h2 => hnot_both_Nhu ⟨h1, h2⟩)
      · exact hdo_replace2 u₂ u₁ hu12.symm (by simp) (by simp) h1
    -- Now w ∈ Wset L! Case 1: remDeg L N w ≤ 7 => impossible by valid4Match_replace_one
    have hw_ge8 : 8 ≤ remDeg L N w := by
      by_contra hlt
      obtain ⟨N', _, hN'_val, hdeg', _⟩ := valid4Match_replace_one L c3 hN hv hvw he_vw
        (Finset.pair_comm u₁ v ▸ (hpair_uv u₁ (by simp) v hvM).2) hu₁NotShv hu₁NotHv (by omega)
      have hsub : tightSet L N' ⊆ (tightSet L N).erase u₁ := by
        intro z hz
        have hz9' : remDeg L N' z = 9 := (Finset.mem_filter.mp hz).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · intro h; subst h; have := (hdeg' z).1 rfl; have := (Finset.mem_filter.mp hu₁T).2; omega
        · by_cases h1 : z = u₁
          · have := (hdeg' z).1 h1; subst h1; have := (Finset.mem_filter.mp hu₁T).2; omega
          · by_cases h2 : z = w
            · have := (hdeg' z).2.1 h2; subst h2; omega
            · have := (hdeg' z).2.2 h1 h2; omega
      have hlt' : (tightSet L N').card < (tightSet L N).card := by
        have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hu₁T; omega
      have := hmin _ hN'_val; omega
    by_cases hw9 : remDeg L N w = 9
    · -- Case 2: w ∈ tightSet L N
      have hwT : w ∈ tightSet L N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw9⟩
      have hw_ge9 : 9 ≤ deg2 L w := hge9_T w hwT
      have hw_hits1 : hits N w = 1 := by
        have h0 := remDeg_add_hits L c3 hN.1 w
        have h1 : 1 ≤ hits N w := Finset.card_pos.mpr ⟨hv, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨{v, w}, he_vw, by simp⟩⟩⟩
        have h10 := deg2_le_10_of_mem_W L hsize hlin hcov hwW
        omega
      have hw_huniq : ∀ c, w ∈ (N c).biUnion id → c = hv := by
        obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hw_hits1
        have hhv_mem : hv ∈ Finset.univ.filter (fun c : Fin 4 => w ∈ (N c).biUnion id) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨{v, w}, he_vw, by simp⟩⟩
        rw [hc0, Finset.mem_singleton] at hhv_mem
        intro c hc
        have hm : c ∈ Finset.univ.filter (fun c : Fin 4 => w ∈ (N c).biUnion id) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
        rw [hc0, Finset.mem_singleton] at hm
        exact hm.trans hhv_mem.symm
      obtain ⟨cw, hcw_in, hcw_uniq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hwW hw_ge9
      have hcw_ne_hv : cw ≠ hv := fun h =>
        Finset.disjoint_left.mp (hN.1.2.1 hv {v, w} he_vw) (by simp) (h ▸ hcw_in)
      have hrem_uw : ∀ (u : Fin 13) (bu : Finset (Fin 13)),
          u ∈ ({u₁, u₂} : Finset (Fin 13)) → bu ∈ L3 L → u ∈ bu →
          (∀ b' ∈ L3 L, u ∈ b' → b' = bu) → w ∉ bu →
          ({u, w} : Finset (Fin 13)) ∈ remEdges L N := by
        intro u bu huM _ hub hbu_u hwnb
        have heL2 := pair_mem_L2_of_unique_not_mem L hsize hcov hub hwnb hbu_u
        refine Finset.mem_sdiff.mpr ⟨heL2, fun hm => ?_⟩
        obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hm
        have h1 : c = hu := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at huM
          rcases huM with rfl | rfl
          · exact hu₁hu c (Finset.mem_biUnion.mpr ⟨{u, w}, hec, by simp⟩)
          · exact hu₂hu c (Finset.mem_biUnion.mpr ⟨{u, w}, hec, by simp⟩)
        have h2 : c = hv := hw_huniq c (Finset.mem_biUnion.mpr ⟨{u, w}, hec, by simp⟩)
        exact hhu_hv (h1.symm.trans h2)
      by_cases hcw_cv : cw = cv
      · exfalso
        have hwnb2 : w ∉ bu₂ := by
          intro hwb2
          have h1 : c3 ⟨bu₂, hbu₂L3⟩ = cu := by
            obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₂W (hge9_T u₂ hu₂T)
            exact (hq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨bu₂, hbu₂L3, hu₂b, rfl⟩)).trans (hq cu hu₂c).symm
          have h2 : c3 ⟨bu₂, hbu₂L3⟩ = cv :=
            (hcw_uniq _ ((mem_supp_iff L c3 _ w).mpr ⟨bu₂, hbu₂L3, hwb2, rfl⟩)).trans hcw_cv
          exact hcu_cv (h1.symm.trans h2)
        have he_u2w := hrem_uw u₂ bu₂ (by simp) hbu₂L3 hu₂b hbu₂_u hwnb2
        obtain ⟨N', _, hN'_val, hhits'⟩ := valid4Match_replace_two L c3 hN hv hvw hu12 he_vw
          (Finset.pair_comm u₁ v ▸ (hpair_uv u₁ (by simp) v hvM).2)
          (Finset.pair_comm u₂ w ▸ he_u2w)
          hu₁NotShv hu₂NotShv hu₁NotHv hu₂NotHv
        have hsub : tightSet L N' ⊆ (tightSet L N).erase u₁ := by
          intro z hz
          have h0 := remDeg_add_hits L c3 hN.1 z
          have h1 := remDeg_add_hits L c3 hN'_val.1 z
          have h2 := hhits' z
          have hz9' : remDeg L N' z = 9 := (Finset.mem_filter.mp hz).2
          have hle9 := hN.2 z
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · intro h; subst h; have := (Finset.mem_filter.mp hu₁T).2; simp only [true_or, if_true] at h2; omega
          · split_ifs at h2 <;> omega
        have hlt' : (tightSet L N').card < (tightSet L N).card := by
          have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hu₁T; omega
        have := hmin _ hN'_val; omega
      · have hw_in_both : ∀ (u : Fin 13) (bu : Finset (Fin 13)),
            u ∈ ({u₁, u₂} : Finset (Fin 13)) → bu ∈ L3 L → u ∈ bu →
            (∀ b' ∈ L3 L, u ∈ b' → b' = bu) → w ∈ bu := by
          intro u bu huM hbuL3 hub hbu_u
          by_contra hwnb
          have huT : u ∈ tightSet L N := by simp at huM; rcases huM with rfl | rfl <;> assumption
          have huc : u ∈ supp L c3 cu := by simp at huM; rcases huM with rfl | rfl <;> assumption
          have huW : u ∈ Wset L := supp_subset_W L c3 cu huc
          have he_uw := hrem_uw u bu huM hbuL3 hub hbu_u hwnb
          obtain ⟨_, _, cu', hu', cw', _, hcu', hcw', hhu', _, _, _, _, hne1, _, hne3, _, _⟩ :=
            min4_edge_struct L hsize hlin hcov c3 hN hmin huW hwW huT hwT he_uw
          obtain ⟨_, _, hqu⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 huW (hge9_T u huT)
          have h1 : cu' = cu := (hqu cu' hcu').trans (hqu cu huc).symm
          have h2 : cw' = cw := hcw_uniq cw' hcw'
          have h3 : hu' = hu := by
            simp at huM; rcases huM with rfl | rfl
            · exact hu₁hu hu' hhu'
            · exact hu₂hu hu' hhu'
          rw [h1] at hne1
          rw [h2] at hne1 hne3
          rw [h3] at hne3
          rcases fin4_exhaust cu hu cv hv hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv cw with rfl | rfl | rfl | rfl
          · exact hne1 rfl
          · exact hne3 rfl
          · exact hcw_cv rfl
          · exact hcw_ne_hv rfl
        exact ⟨hw_in_both u₁ bu₁ (by simp) hbu₁L3 hu₁b hbu₁_u,
               hw_in_both u₂ bu₂ (by simp) hbu₂L3 hu₂b hbu₂_u, hw_not_u1, hw_not_u2⟩
    · -- Case 3: remDeg L N w = 8
      have hw8 : remDeg L N w = 8 := by omega
      have hswap_prop : ∀ (ui uj : Fin 13) (buj : Finset (Fin 13)),
          ui ≠ uj →
          ui ∈ ({u₁, u₂} : Finset (Fin 13)) → uj ∈ ({u₁, u₂} : Finset (Fin 13)) →
          buj ∈ L3 L → uj ∈ buj → (∀ b' ∈ L3 L, uj ∈ b' → b' = buj) →
          w ∈ buj ∨ ({uj, w} : Finset (Fin 13)) ∈ N hu := by
        intro ui uj buj hij huiM hujM _ hujb hbuj_u
        have huiT : ui ∈ tightSet L N := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have hujT : uj ∈ tightSet L N := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have huiNotHv : ui ∉ (N hv).biUnion id := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have huiNotShv : ui ∉ supp L c3 hv := by simp at huiM; rcases huiM with rfl | rfl <;> assumption
        have hujc : uj ∈ supp L c3 cu := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        have hujW : uj ∈ Wset L := supp_subset_W L c3 cu hujc
        have hujhu : ∀ c, uj ∈ (N c).biUnion id → c = hu := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
        obtain ⟨N', hN'eq, hNi_val, hdegi, hvw_rem⟩ := valid4Match_replace_one L c3 hN hv hvw he_vw
          (Finset.pair_comm ui v ▸ (hpair_uv ui huiM v hvM).2) huiNotShv huiNotHv (by omega)
        have hTi_eq : tightSet L N' = insert w ((tightSet L N).erase ui) := by
          ext z; simp only [tightSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_erase]
          by_cases h1 : z = ui
          · subst h1; have := (hdegi z).1 rfl; have := (Finset.mem_filter.mp huiT).2
            have hne : z ≠ w := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at huiM
              rcases huiM with rfl | rfl
              · exact hw_not_u1.symm
              · exact hw_not_u2.symm
            simp [hne]; omega
          · by_cases h2 : z = w
            · subst h2; have := (hdegi z).2.1 rfl; simp; omega
            · have := (hdegi z).2.2 h1 h2; simp [h1, h2, this]
        have hTi_card : (tightSet L N').card = (tightSet L N).card := by
          rw [hTi_eq, Finset.card_insert_of_notMem (by
            intro hm; have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).2; omega)]
          exact Finset.card_erase_add_one huiT
        have hNi_min : ∀ N'', Valid4Match L c3 N'' → (tightSet L N').card ≤ (tightSet L N'').card :=
          fun N'' hN'' => hTi_card ▸ hmin N'' hN''
        have hvT' : v ∈ tightSet L N' := by
          rw [hTi_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(hpair_uv ui huiM v hvM).1.symm, hvT⟩)
        have hwT' : w ∈ tightSet L N' := by rw [hTi_eq]; exact Finset.mem_insert_self _ _
        have hujT' : uj ∈ tightSet L N' := by
          rw [hTi_eq]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hujT⟩)
        obtain ⟨_, _, cv', hv', cw', hw', hcv', hcw', hhv', hhw', _, hhw_u,
            _, hne1, hne2, hne3, hne4, _⟩ :=
          min4_edge_struct L hsize hlin hcov c3 hNi_val hNi_min hvW hwW hvT' hwT' hvw_rem
        have hcv_eq : cv' = cv := by
          obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hvW (hge9_T v hvT)
          exact (hq cv' hcv').trans (hq cv hvc).symm
        have hhv_eq : hv' = hv := by
          by_cases hc : hv' = hv
          · exact hc
          · rw [hN'eq, Function.update_of_ne hc] at hhv'
            exact hvhu hv' hhv'
        rw [hcv_eq] at hne1 hne2
        rw [hhv_eq] at hne3 hne4
        have hpair_w : ({cw', hw'} : Finset (Fin 4)) = {cu, hu} := by
          have hsub4 := fin4_exhaust cu hu cv hv hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv
          have h1 : cw' = cu ∨ cw' = hu := by
            rcases hsub4 cw' with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact (hne1 h.symm).elim
            · exact (hne3 h.symm).elim
          have h2 : hw' = cu ∨ hw' = hu := by
            rcases hsub4 hw' with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact (hne2 h.symm).elim
            · exact (hne4 h.symm).elim
          have hne_wh : cw' ≠ hw' := by
            intro h; subst h
            obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hhw'
            exact Finset.disjoint_left.mp (hNi_val.1.2.1 cw' e he) hwe hcw'
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact (hne_wh rfl).elim
          · rfl
          · exact Finset.pair_comm cw' hw'
          · exact (hne_wh rfl).elim
        have hujhu' : ∀ c, uj ∈ (N' c).biUnion id → c = hu := by
          intro c hc; rw [hN'eq] at hc
          by_cases hchv : c = hv
          · rw [hchv, Function.update_self] at hc
            obtain ⟨e, he, huje⟩ := Finset.mem_biUnion.mp hc
            rcases Finset.mem_insert.mp he with rfl | he'
            · simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at huje
              rcases huje with rfl | rfl
              · exact ((hpair_uv uj hujM uj hvM).1 rfl).elim
              · exact (hij rfl).elim
            · have hujNotHv : uj ∉ (N hv).biUnion id := by simp at hujM; rcases hujM with rfl | rfl <;> assumption
              exact (hujNotHv (Finset.mem_biUnion.mpr ⟨e, Finset.mem_of_mem_erase he', huje⟩)).elim
          · rw [Function.update_of_ne hchv] at hc; exact hujhu c hc
        obtain ⟨hcw_cu, _⟩ := min4_same_pair_same_ch L hsize hlin hcov c3 hNi_val hNi_min
          hwW hujW hwT' hujT' hcw' hhw_u hujc hujhu' hpair_w
        rw [hcw_cu] at hcw'
        by_contra hneither
        push Not at hneither
        have heL2 := pair_mem_L2_of_unique_not_mem L hsize hcov hujb hneither.1 hbuj_u
        have heNotU' : ({uj, w} : Finset (Fin 13)) ∉ Finset.univ.biUnion N' := by
          intro hm; obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hm
          have hchu : c = hu := hujhu' c (Finset.mem_biUnion.mpr ⟨{uj, w}, hec, by simp⟩)
          subst hchu; rw [hN'eq, Function.update_of_ne hhu_hv] at hec
          exact hneither.2 hec
        obtain ⟨_, _, c1', _, c2', _, hc1', hc2', _, _, _, _, _, hne1', _, _, _, _⟩ :=
          min4_edge_struct L hsize hlin hcov c3 hNi_val hNi_min hujW hwW hujT' hwT'
            (Finset.mem_sdiff.mpr ⟨heL2, heNotU'⟩)
        obtain ⟨_, _, hquj⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hujW (hge9_T uj hujT)
        have hw_ge9' : 9 ≤ deg2 L w := by
          have := remDeg_add_hits L c3 hNi_val.1 w
          have := (Finset.mem_filter.mp hwT').2; omega
        obtain ⟨_, _, hqw⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hwW hw_ge9'
        exact hne1' (((hquj c1' hc1').trans (hquj cu hujc).symm).trans ((hqw c2' hc2').trans (hqw cu hcw').symm).symm)
      have hdir1 := hswap_prop u₁ u₂ bu₂ hu12 (by simp) (by simp) hbu₂L3 hu₂b hbu₂_u
      have hdir2 := hswap_prop u₂ u₁ bu₁ hu12.symm (by simp) (by simp) hbu₁L3 hu₁b hbu₁_u
      by_cases hbeq : bu₁ = bu₂
      · have hw_in : w ∈ bu₁ := by
          rcases hdir2 with h | h1
          · exact h
          · rcases hdir1 with h | h2
            · exact hbeq ▸ h
            · exfalso
              have he_ne : ({u₁, w} : Finset (Fin 13)) ≠ {u₂, w} := fun heq => by
                have : u₁ ∈ ({u₂, w} : Finset (Fin 13)) := heq ▸ by simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact hu12 rfl
                · exact hw_not_u1 rfl
              exact Finset.disjoint_left.mp (hN.1.2.2.1 hu {u₁, w} h1 {u₂, w} h2 he_ne) (by simp : w ∈ {u₁, w}) (by simp : w ∈ {u₂, w})
        exact ⟨hw_in, hbeq ▸ hw_in, hw_not_u1, hw_not_u2⟩
      · exfalso
        have hu1u2_Nhu : ({u₁, u₂} : Finset (Fin 13)) ∈ N hu := by
          have heL2 := pair_mem_L2_of_unique_diff_block L hsize hcov hu12 hbeq hbu₁_u hbu₂_u
          by_contra hnot
          have heNotU : ({u₁, u₂} : Finset (Fin 13)) ∉ Finset.univ.biUnion N := by
            intro hm; obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hm
            have hc := hu₁hu c (Finset.mem_biUnion.mpr ⟨{u₁, u₂}, hec, by simp⟩)
            subst hc; exact hnot hec
          obtain ⟨_, _, c1', _, c2', _, hc1', hc2', _, _, _, _, _, hne1', _, _, _, _⟩ :=
            min4_edge_struct L hsize hlin hcov c3 hN hmin hu₁W hu₂W hu₁T hu₂T (Finset.mem_sdiff.mpr ⟨heL2, heNotU⟩)
          obtain ⟨_, _, hq1⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₁W (hge9_T u₁ hu₁T)
          obtain ⟨_, _, hq2⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₂W (hge9_T u₂ hu₂T)
          exact hne1' (((hq1 c1' hc1').trans (hq1 cu hu₁c).symm).trans ((hq2 c2' hc2').trans (hq2 cu hu₂c).symm).symm)
        have hnot1 : ({u₁, w} : Finset (Fin 13)) ∉ N hu := fun h => by
          have hne : ({u₁, w} : Finset (Fin 13)) ≠ {u₁, u₂} := fun heq => by
            have : w ∈ ({u₁, u₂} : Finset (Fin 13)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact hw_not_u1 rfl
            · exact hw_not_u2 rfl
          exact Finset.disjoint_left.mp (hN.1.2.2.1 hu _ h _ hu1u2_Nhu hne) (by simp : u₁ ∈ {u₁, w}) (by simp : u₁ ∈ {u₁, u₂})
        have hnot2 : ({u₂, w} : Finset (Fin 13)) ∉ N hu := fun h => by
          have hne : ({u₂, w} : Finset (Fin 13)) ≠ {u₁, u₂} := fun heq => by
            have : w ∈ ({u₁, u₂} : Finset (Fin 13)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact hw_not_u1 rfl
            · exact hw_not_u2 rfl
          exact Finset.disjoint_left.mp (hN.1.2.2.1 hu _ h _ hu1u2_Nhu hne) (by simp : u₂ ∈ {u₂, w}) (by simp : u₂ ∈ {u₁, u₂})
        have hw1 : w ∈ bu₁ := hdir2.resolve_right hnot1
        have hw2 : w ∈ bu₂ := hdir1.resolve_right hnot2
        have hc1' : c3 ⟨bu₁, hbu₁L3⟩ = cu := by
          obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₁W (hge9_T u₁ hu₁T)
          exact (hq _ ((mem_supp_iff L c3 _ u₁).mpr ⟨bu₁, hbu₁L3, hu₁b, rfl⟩)).trans (hq cu hu₁c).symm
        have hc2' : c3 ⟨bu₂, hbu₂L3⟩ = cu := by
          obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₂W (hge9_T u₂ hu₂T)
          exact (hq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨bu₂, hbu₂L3, hu₂b, rfl⟩)).trans (hq cu hu₂c).symm
        have hdisj := disjoint_of_same_color L c3 hc3 (fun h => hbeq (Subtype.mk.inj h)) (hc1'.trans hc2'.symm)
        exact Finset.disjoint_left.mp hdisj hw1 hw2
  obtain ⟨hw3_b1, hw3_b2, hw3_u1, hw3_u2⟩ := hclaim v₁ (by simp) w3 hv1w3 he3
  obtain ⟨hw4_b1, _, hw4_u1, hw4_u2⟩ := hclaim v₂ (by simp) w4 hv2w4 he4
  have hbu_eq : bu₁ = bu₂ := by
    by_contra hbeq
    have hc1' : c3 ⟨bu₁, hbu₁L3⟩ = cu := by
      obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₁W (hge9_T u₁ hu₁T)
      exact (hq _ ((mem_supp_iff L c3 _ u₁).mpr ⟨bu₁, hbu₁L3, hu₁b, rfl⟩)).trans (hq cu hu₁c).symm
    have hc2' : c3 ⟨bu₂, hbu₂L3⟩ = cu := by
      obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hu₂W (hge9_T u₂ hu₂T)
      exact (hq _ ((mem_supp_iff L c3 _ u₂).mpr ⟨bu₂, hbu₂L3, hu₂b, rfl⟩)).trans (hq cu hu₂c).symm
    have hdisj := disjoint_of_same_color L c3 hc3 (fun h => hbeq (Subtype.mk.inj h)) (hc1'.trans hc2'.symm)
    exact Finset.disjoint_left.mp hdisj hw3_b1 hw3_b2
  have hu₂b1 : u₂ ∈ bu₁ := hbu_eq ▸ hu₂b
  let Q : Finset (Fin 13) := {u₁, u₂, w3, w4}
  have hQsub : Q ⊆ bu₁ := by
    intro z hz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : Q.card = 4 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (by simp [hu12, hw3_u1.symm, hw4_u1.symm]),
      Finset.card_insert_of_notMem (by simp [hw3_u2.symm, hw4_u2.symm]),
      Finset.card_insert_of_notMem (by simp [hw3_ne_w4]), Finset.card_singleton]
  have := Finset.card_le_card hQsub
  omega

/-- **Minimum-Tight-Set Acyclicity Theorem for `k = 4` on `Fin 13` (both `|W| = 12` and `|W| = 13`)**. -/
private theorem color_of_valid4Match_13 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hW12 : 12 ≤ (Wset L).card)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hEx : ∃ N0, Valid4Match L c3 N0) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hex_min : ∃ m : ℕ, ∃ N, Valid4Match L c3 N ∧ (tightSet L N).card = m := by
    obtain ⟨N0, hN0⟩ := hEx; exact ⟨(tightSet L N0).card, N0, hN0, rfl⟩
  obtain ⟨N, hN_valid, hN_card⟩ := Nat.find_spec hex_min
  have hN_min : ∀ N', Valid4Match L c3 N' → (tightSet L N).card ≤ (tightSet L N').card :=
    fun N' hN' => hN_card ▸ Nat.find_min' hex_min ⟨N', hN', rfl⟩
  refine E19H4CorePort.color_of_match_absorb_fournier L L (Finset.Subset.refl L) hsize 4 c3 N hc3
    hN_valid.1.2.2.1 (fun A e he => ?_)
    (fun v => by have h := hN_valid.2 v; dsimp only [remDeg] at h; omega) (fun B hB hBne => ?_)
  · rw [Finset.disjoint_left]; intro z hzA hze
    exact Finset.disjoint_left.mp (hN_valid.1.2.1 (c3 A) e he) hze ((mem_supp_iff L c3 _ z).mpr ⟨A.1, A.2, hzA, rfl⟩)
  · have hB_T : B ⊆ tightSet L N := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have h := (Finset.mem_filter.mp (hB hv)).2; dsimp only [remDeg]; omega⟩
    -- Prove by contradiction: assume ∀ x ∈ B, 2 ≤ deg_B(x)!
    by_contra hno_leaf
    push Not at hno_leaf
    have hdeg2B : ∀ x ∈ B, 2 ≤ ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B).card := fun x hx => by
      have h := hno_leaf x hx; dsimp only [remEdges, L2]; omega
    -- At most one vertex of B is outside Wset L!
    have hcompl_le1 : (Finset.univ \ Wset L).card ≤ 1 := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    set BW := B ∩ Wset L
    have hBW_deg1 : ∀ x ∈ BW, 1 ≤ ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ BW).card := by
      intro x hx
      obtain ⟨hxB, hxW⟩ := Finset.mem_inter.mp hx
      have h2 := hdeg2B x hxB
      -- At most 1 edge incident to x inside B leaves BW (going to the at-most-one vertex outside W)!
      by_contra hlt
      have h0 : ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ BW).card = 0 := by omega
      obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B).card)
      have hother : ∀ e ∈ (remEdges L N).filter (fun e => x ∈ e ∧ e ⊆ B), ∃ y ∈ B \ Wset L, e = {x, y} := by
        intro e he
        obtain ⟨he_rem, hxe, heB⟩ := Finset.mem_filter.mp he
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_rem).1).2
        have hnotBW : ¬ ({p, q} : Finset (Fin 13)) ⊆ BW := fun hsub => by
          have hpos : 1 ≤ ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ BW).card :=
            Finset.card_pos.mpr ⟨{p, q}, Finset.mem_filter.mpr ⟨he_rem, hxe, hsub⟩⟩
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · have hqB : q ∈ B := heB (by simp)
          have hqNotW : q ∉ Wset L := fun hqW => hnotBW (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hxB, hxW⟩
            · exact Finset.mem_inter.mpr ⟨hqB, hqW⟩)
          exact ⟨q, Finset.mem_sdiff.mpr ⟨hqB, hqNotW⟩, rfl⟩
        · have hpB : p ∈ B := heB (by simp)
          have hpNotW : p ∉ Wset L := fun hpW => hnotBW (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hpB, hpW⟩
            · exact Finset.mem_inter.mpr ⟨hxB, hxW⟩)
          exact ⟨p, Finset.mem_sdiff.mpr ⟨hpB, hpNotW⟩, Finset.pair_comm p x⟩
      obtain ⟨y1, hy1, rfl⟩ := hother e1 he1
      obtain ⟨y2, hy2, rfl⟩ := hother e2 he2
      have hy12 : y1 = y2 := by
        by_contra hne
        have hsub : ({y1, y2} : Finset (Fin 13)) ⊆ Finset.univ \ Wset L := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy1).2⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy2).2⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
      exact he12 (by rw [hy12])
    have hBW_ne : BW.Nonempty := by
      obtain ⟨x0, hx0B⟩ := hBne
      by_cases hx0W : x0 ∈ Wset L
      · exact ⟨x0, Finset.mem_inter.mpr ⟨hx0B, hx0W⟩⟩
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (by have := hdeg2B x0 hx0B; omega : 0 < ((remEdges L N).filter fun e => x0 ∈ e ∧ e ⊆ B).card)
        obtain ⟨he_rem, hx0e, heB⟩ := Finset.mem_filter.mp he
        obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_rem).1).2
        have hotherW : ∀ y : Fin 13, y ≠ x0 → y ∈ Wset L := fun y hy => by
          by_contra hyNotW
          have hsub : ({x0, y} : Finset (Fin 13)) ⊆ Finset.univ \ Wset L := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx0W⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyNotW⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hy.symm] at this; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx0e
        rcases hx0e with rfl | rfl
        · exact ⟨q, Finset.mem_inter.mpr ⟨heB (by simp), hotherW q hpq.symm⟩⟩
        · exact ⟨p, Finset.mem_inter.mpr ⟨heB (by simp), hotherW p hpq⟩⟩
    obtain ⟨u0, hu0BW⟩ := hBW_ne
    obtain ⟨e0, he0⟩ := Finset.card_pos.mp (by have := hBW_deg1 u0 hu0BW; omega : 0 < ((remEdges L N).filter fun e => u0 ∈ e ∧ e ⊆ BW).card)
    obtain ⟨he0_rem, _, he0_BW⟩ := Finset.mem_filter.mp he0
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he0_rem).1).2
    have haBW : a ∈ BW := he0_BW (by simp)
    have hbBW : b ∈ BW := he0_BW (by simp)
    have haB : a ∈ B := (Finset.mem_inter.mp haBW).1
    have hbB : b ∈ B := (Finset.mem_inter.mp hbBW).1
    have haW : a ∈ Wset L := (Finset.mem_inter.mp haBW).2
    have hbW : b ∈ Wset L := (Finset.mem_inter.mp hbBW).2
    obtain ⟨_, _, cu, hu, cv, hv, hac, hbc, hah, hbh, hahu, hbhu,
        hcu_hu, hcu_cv, hcu_hv, hhu_cv, hhu_hv, hcv_hv⟩ :=
      min4_edge_struct L hsize hlin hcov c3 hN_valid hN_min haW hbW (hB_T haB) (hB_T hbB) he0_rem
    set AB := BW.filter fun x => ∃ (cx hx : Fin 4),
      x ∈ supp L c3 cx ∧ (∀ c, x ∈ (N c).biUnion id → c = hx) ∧ ({cx, hx} : Finset (Fin 4)) = {cu, hu}
    set CB := BW.filter fun y => ∃ (cy hy : Fin 4),
      y ∈ supp L c3 cy ∧ (∀ c, y ∈ (N c).biUnion id → c = hy) ∧ ({cy, hy} : Finset (Fin 4)) = {cv, hv}
    have ha_AB : a ∈ AB := Finset.mem_filter.mpr ⟨haBW, cu, hu, hac, hahu, rfl⟩
    have hb_CB : b ∈ CB := Finset.mem_filter.mpr ⟨hbBW, cv, hv, hbc, hbhu, rfl⟩
    have hhit_ex : ∀ x ∈ BW, ∃ c : Fin 4, x ∈ (N c).biUnion id := by
      intro x hxBW
      obtain ⟨ex, hex⟩ := Finset.card_pos.mp (by have := hBW_deg1 x hxBW; omega : 0 < ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ BW).card)
      obtain ⟨hex_rem, hxex, hex_BW⟩ := Finset.mem_filter.mp hex
      obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hex_rem).1).2
      obtain ⟨_, _, _, hp_h, _, hq_h, _, _, hp_in, hq_in, _⟩ :=
        min4_edge_struct L hsize hlin hcov c3 hN_valid hN_min
          (Finset.mem_inter.mp (hex_BW (by simp))).2 (Finset.mem_inter.mp (hex_BW (by simp))).2
          (hB_T (Finset.mem_inter.mp (hex_BW (by simp))).1) (hB_T (Finset.mem_inter.mp (hex_BW (by simp))).1) hex_rem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxex
      rcases hxex with rfl | rfl
      · exact ⟨hp_h, hp_in⟩
      · exact ⟨hq_h, hq_in⟩
    have hnot_both : ¬ (2 ≤ AB.card ∧ 2 ≤ CB.card) := by
      rintro ⟨hAB2, hCB2⟩
      obtain ⟨a2, ha2'⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one ha_AB; omega : 0 < (AB.erase a).card)
      obtain ⟨b2, hb2'⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one hb_CB; omega : 0 < (CB.erase b).card)
      have ha2_AB : a2 ∈ AB := Finset.mem_of_mem_erase ha2'
      have hb2_CB : b2 ∈ CB := Finset.mem_of_mem_erase hb2'
      have ha12 : a ≠ a2 := (Finset.ne_of_mem_erase ha2').symm
      have hb12 : b ≠ b2 := (Finset.ne_of_mem_erase hb2').symm
      obtain ⟨ha2BW, ca2, ha2, hca2, hha2u, hpa2⟩ := Finset.mem_filter.mp ha2_AB
      obtain ⟨hb2BW, cb2, hb2, hcb2, hhb2u, hpb2⟩ := Finset.mem_filter.mp hb2_CB
      obtain ⟨hca2_eq, hha2_eq⟩ := min4_same_pair_same_ch L hsize hlin hcov c3 hN_valid hN_min
        (Finset.mem_inter.mp ha2BW).2 haW (hB_T (Finset.mem_inter.mp ha2BW).1) (hB_T haB) hca2 hha2u hac hahu hpa2
      obtain ⟨hcb2_eq, hhb2_eq⟩ := min4_same_pair_same_ch L hsize hlin hcov c3 hN_valid hN_min
        (Finset.mem_inter.mp hb2BW).2 hbW (hB_T (Finset.mem_inter.mp hb2BW).1) (hB_T hbB) hcb2 hhb2u hbc hbhu hpb2
      rw [hca2_eq] at hca2; rw [hha2_eq] at hha2u
      rw [hcb2_eq] at hcb2; rw [hhb2_eq] at hhb2u
      obtain ⟨c_a2, hca2_in⟩ := hhit_ex a2 ha2BW
      obtain ⟨c_b2, hcb2_in⟩ := hhit_ex b2 hb2BW
      exact min4_no_K22 L hsize hlin hcov c3 hc3 hN_valid hN_min
        hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv ha12 hb12
        (hB_T haB) (hB_T (Finset.mem_inter.mp ha2BW).1) (hB_T hbB) (hB_T (Finset.mem_inter.mp hb2BW).1)
        hac hca2 hbc hcb2 hah ((hha2u c_a2 hca2_in) ▸ hca2_in) hbh ((hhb2u c_b2 hcb2_in) ▸ hcb2_in)
        hahu hha2u hbhu hhb2u
    have hdisj_compl : ∀ (c1 h1 c2 h2 : Fin 4),
        c1 ≠ h1 → c1 ≠ c2 → c1 ≠ h2 → h1 ≠ c2 → h1 ≠ h2 → c2 ≠ h2 →
        ∀ (x y : Fin 4), x ≠ y → x ≠ c1 → x ≠ h1 → y ≠ c1 → y ≠ h1 →
        ({x, y} : Finset (Fin 4)) = {c2, h2} := by
      intro c1 h1 c2 h2 h12 h13 h14 h23 h24 h34 x y hxy hx1 hx2 hy1 hy2
      have hsub4 := fin4_exhaust c1 h1 c2 h2 h12 h13 h14 h23 h24 h34
      rcases hsub4 x with rfl | rfl | rfl | rfl
      · exact (hx1 rfl).elim
      · exact (hx2 rfl).elim
      · rcases hsub4 y with rfl | rfl | rfl | rfl
        · exact (hy1 rfl).elim
        · exact (hy2 rfl).elim
        · exact (hxy rfl).elim
        · rfl
      · rcases hsub4 y with rfl | rfl | rfl | rfl
        · exact (hy1 rfl).elim
        · exact (hy2 rfl).elim
        · exact Finset.pair_comm x y
        · exact (hxy rfl).elim
    -- Helper: if some side has card 1 (say all BW-neighbors of x ∈ Side1 lie in {y0}), derive False!
    have hside_contra : ∀ (x0 y0 : Fin 13) (cx0 hx0 cy0 hy0 : Fin 4)
        (S1 S2 : Finset (Fin 13)),
        cx0 ≠ hx0 → cx0 ≠ cy0 → cx0 ≠ hy0 → hx0 ≠ cy0 → hx0 ≠ hy0 → cy0 ≠ hy0 →
        x0 ∈ S1 → y0 ∈ S2 → S2.card = 1 →
        (∀ x ∈ S1, x ∈ BW ∧ x ∈ supp L c3 cx0 ∧ x ∈ (N hx0).biUnion id ∧ (∀ c, x ∈ (N c).biUnion id → c = hx0)) →
        (∀ y ∈ S2, y ∈ BW ∧ y ∈ supp L c3 cy0 ∧ y ∈ (N hy0).biUnion id ∧ (∀ c, y ∈ (N c).biUnion id → c = hy0)) →
        (∀ x ∈ S1, ∀ e ∈ remEdges L N, x ∈ e → e ⊆ BW → e = {x, y0}) →
        (S1.card = 1 → ∀ e ∈ remEdges L N, y0 ∈ e → e ⊆ BW → e = {y0, x0}) →
        False := by
      intro x0 y0 cx0 hx0 cy0 hy0 S1 S2 h12 h13 h14 h23 h24 h34 hx0S1 hy0S2 _ hS1_p hS2_p hS1_nbr hS2_nbr
      -- Every x ∈ S1 has deg_BW(x) ≤ 1 (only possible BW-edge is {x, y0}), so MUST have an edge in B to u ∉ W!
      have hex_cone : ∀ x ∈ S1, ∃ u ∈ B \ Wset L, ({x, u} : Finset (Fin 13)) ∈ remEdges L N := by
        intro x hxS1
        have hxBW := (hS1_p x hxS1).1
        have hxB := (Finset.mem_inter.mp hxBW).1
        have hxW := (Finset.mem_inter.mp hxBW).2
        have hdeg2 := hdeg2B x hxB
        have hBW_le1 : ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ BW).card ≤ 1 := by
          have hsub : ((remEdges L N).filter fun e => x ∈ e ∧ e ⊆ BW) ⊆ {{x, y0}} := fun e he => by
            obtain ⟨he_rem, hxe, heBW⟩ := Finset.mem_filter.mp he
            exact Finset.mem_singleton.mpr (hS1_nbr x hxS1 e he_rem hxe heBW)
          exact (Finset.card_le_card hsub).trans (by simp)
        obtain ⟨e, heB_f, heNotBW⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := (remEdges L N).filter fun e => x ∈ e ∧ e ⊆ BW)
          (t := (remEdges L N).filter fun e => x ∈ e ∧ e ⊆ B) (by omega)
        obtain ⟨he_rem, hxe, heB⟩ := Finset.mem_filter.mp heB_f
        obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_rem).1).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · have hqB : q ∈ B := heB (by simp)
          have hqNotW : q ∉ Wset L := fun hqW => heNotBW (Finset.mem_filter.mpr ⟨he_rem, by simp, fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hxB, hxW⟩
            · exact Finset.mem_inter.mpr ⟨hqB, hqW⟩⟩)
          exact ⟨q, Finset.mem_sdiff.mpr ⟨hqB, hqNotW⟩, he_rem⟩
        · have hpB : p ∈ B := heB (by simp)
          have hpNotW : p ∉ Wset L := fun hpW => heNotBW (Finset.mem_filter.mpr ⟨he_rem, by simp, fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hpB, hpW⟩
            · exact Finset.mem_inter.mpr ⟨hxB, hxW⟩⟩)
          exact ⟨p, Finset.mem_sdiff.mpr ⟨hpB, hpNotW⟩, Finset.pair_comm p x ▸ he_rem⟩
      obtain ⟨u, huBW, hx0u_rem⟩ := hex_cone x0 hx0S1
      obtain ⟨huB, huNotW⟩ := Finset.mem_sdiff.mp huBW
      have hu_uniq : ∀ z ∈ B \ Wset L, z = u := fun z hz => by
        by_contra hne
        have hsub : ({z, u} : Finset (Fin 13)) ⊆ Finset.univ \ Wset L := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huNotW⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
      -- Cone vertex u ∈ tightSet has hits N u = 3, hence a unique free color cu_free!
      have hu_hits3 : hits N u = 3 := by
        have h12 := deg2_eq_12_of_not_mem_W L hsize hlin hcov huNotW
        have hacc := remDeg_add_hits L c3 hN_valid.1 u
        have h9 : remDeg L N u = 9 := (Finset.mem_filter.mp (hB_T huB)).2
        omega
      have hfree_card : (Finset.univ \ Finset.univ.filter fun c : Fin 4 => u ∈ (N c).biUnion id).card = 1 := by
        rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        change 4 - hits N u = 1; omega
      obtain ⟨cuf, hcuf_eq⟩ := Finset.card_eq_one.mp hfree_card
      have hcuf_notNu : u ∉ (N cuf).biUnion id := by
        have hm : cuf ∈ Finset.univ \ Finset.univ.filter fun c : Fin 4 => u ∈ (N c).biUnion id := by
          rw [hcuf_eq]; exact Finset.mem_singleton_self cuf
        have hnot := (Finset.mem_sdiff.mp hm).2
        exact fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hu_notS : ∀ c : Fin 4, u ∉ supp L c3 c := fun c hc => huNotW (supp_subset_W L c3 c hc)
      -- Any x ∈ S1 with {x, u} ∈ remEdges forces cuf ∈ {cx0, hx0}!
      have hcuf_in_x0 : cuf = cx0 ∨ cuf = hx0 := by
        by_contra hneither; push Not at hneither
        obtain ⟨hx0BW, hx0c, _, hx0hu⟩ := hS1_p x0 hx0S1
        have hx0NotS : x0 ∉ supp L c3 cuf := fun hm => by
          have hx0_ge9 : 9 ≤ deg2 L x0 := by
            have := remDeg_add_hits L c3 hN_valid.1 x0
            have := (Finset.mem_filter.mp (hB_T (Finset.mem_inter.mp hx0BW).1)).2; omega
          obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 (Finset.mem_inter.mp hx0BW).2 hx0_ge9
          exact hneither.1 ((hq cuf hm).trans (hq cx0 hx0c).symm)
        have hx0NotN : x0 ∉ (N cuf).biUnion id := fun hm => hneither.2 (hx0hu cuf hm)
        rcases min4_no_free_edge L c3 hN_valid hN_min cuf (hB_T (Finset.mem_inter.mp hx0BW).1) hx0u_rem hx0NotS (hu_notS cuf) with h | h
        · exact hx0NotN h
        · exact hcuf_notNu h
      -- Therefore cuf ≠ cy0 and cuf ≠ hy0!
      have hcuf_ne_cy0 : cuf ≠ cy0 := by rcases hcuf_in_x0 with rfl | rfl <;> assumption
      have hcuf_ne_hy0 : cuf ≠ hy0 := by rcases hcuf_in_x0 with rfl | rfl <;> assumption
      obtain ⟨hy0BW, hy0c, _, hy0hu⟩ := hS2_p y0 hy0S2
      have hy0B := (Finset.mem_inter.mp hy0BW).1
      have hy0W := (Finset.mem_inter.mp hy0BW).2
      have hy0NotS_cuf : y0 ∉ supp L c3 cuf := fun hm => by
        have hy0_ge9 : 9 ≤ deg2 L y0 := by
          have := remDeg_add_hits L c3 hN_valid.1 y0
          have := (Finset.mem_filter.mp (hB_T hy0B)).2; omega
        obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hy0W hy0_ge9
        exact hcuf_ne_cy0 ((hq cuf hm).trans (hq cy0 hy0c).symm)
      have hy0NotN_cuf : y0 ∉ (N cuf).biUnion id := fun hm => hcuf_ne_hy0 (hy0hu cuf hm)
      -- Therefore {u, y0} ∉ remEdges (otherwise add to N cuf!), so {u, y0} ∈ N hy0!
      have huy0 : u ≠ y0 := fun h => huNotW (h ▸ hy0W)
      have huy0_L2 : ({u, y0} : Finset (Fin 13)) ∈ L2 L :=
        E19H4Analytic.pair_mem_L2_of_cone L hsize hcov huy0 huNotW
      have huy0_not_rem : ({u, y0} : Finset (Fin 13)) ∉ remEdges L N := fun hrem => by
        rcases min4_no_free_edge L c3 hN_valid hN_min cuf (hB_T huB) hrem (hu_notS cuf) hy0NotS_cuf with h | h
        · exact hcuf_notNu h
        · exact hy0NotN_cuf h
      have huy0_Nhy0 : ({u, y0} : Finset (Fin 13)) ∈ N hy0 := by
        have hmU : ({u, y0} : Finset (Fin 13)) ∈ Finset.univ.biUnion N := by
          by_contra hnot; exact huy0_not_rem (Finset.mem_sdiff.mpr ⟨huy0_L2, hnot⟩)
        obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hmU
        have hc := hy0hu c (Finset.mem_biUnion.mpr ⟨{u, y0}, hec, by simp⟩)
        exact hc ▸ hec
      -- Now split S1.card = 1 vs 2 ≤ S1.card!
      by_cases hS1_1 : S1.card = 1
      · -- Then deg_BW(y0) ≤ 1, so y0 also has an edge in B to u, contradicting huy0_not_rem!
        have hdeg2y := hdeg2B y0 hy0B
        have hBW_le1 : ((remEdges L N).filter fun e => y0 ∈ e ∧ e ⊆ BW).card ≤ 1 := by
          have hsub : ((remEdges L N).filter fun e => y0 ∈ e ∧ e ⊆ BW) ⊆ {{y0, x0}} := fun e he => by
            obtain ⟨he_rem, hye, heBW⟩ := Finset.mem_filter.mp he
            exact Finset.mem_singleton.mpr (hS2_nbr hS1_1 e he_rem hye heBW)
          exact (Finset.card_le_card hsub).trans (by simp)
        obtain ⟨e, heB_f, heNotBW⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (s := (remEdges L N).filter fun e => y0 ∈ e ∧ e ⊆ BW)
          (t := (remEdges L N).filter fun e => y0 ∈ e ∧ e ⊆ B) (by omega)
        obtain ⟨he_rem, hye, heB⟩ := Finset.mem_filter.mp heB_f
        obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_rem).1).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hye
        rcases hye with rfl | rfl
        · have hqB : q ∈ B := heB (by simp)
          have hqNotW : q ∉ Wset L := fun hqW => heNotBW (Finset.mem_filter.mpr ⟨he_rem, by simp, fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hy0B, hy0W⟩
            · exact Finset.mem_inter.mpr ⟨hqB, hqW⟩⟩)
          have hqu : q = u := hu_uniq q (Finset.mem_sdiff.mpr ⟨hqB, hqNotW⟩)
          subst hqu; exact huy0_not_rem (Finset.pair_comm y0 q ▸ he_rem)
        · have hpB : p ∈ B := heB (by simp)
          have hpNotW : p ∉ Wset L := fun hpW => heNotBW (Finset.mem_filter.mpr ⟨he_rem, by simp, fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hpB, hpW⟩
            · exact Finset.mem_inter.mpr ⟨hy0B, hy0W⟩⟩)
          have hpu : p = u := hu_uniq p (Finset.mem_sdiff.mpr ⟨hpB, hpNotW⟩)
          subst hpu; exact huy0_not_rem he_rem
      · -- 2 ≤ S1.card: pick x1 ∈ S1 \ {x0}! Both {x0, y0}, {x1, u} ∈ remEdges and x0, x1 free in hy0!
        have hS1_ge2 : 2 ≤ S1.card := by
          have := Finset.card_pos.mpr ⟨x0, hx0S1⟩; omega
        obtain ⟨x1, hx1'⟩ := Finset.card_pos.mp (by have := Finset.card_erase_add_one hx0S1; omega : 0 < (S1.erase x0).card)
        have hx1S1 : x1 ∈ S1 := Finset.mem_of_mem_erase hx1'
        have hx01 : x0 ≠ x1 := (Finset.ne_of_mem_erase hx1').symm
        obtain ⟨u1, hu1BW, hx1u1_rem⟩ := hex_cone x1 hx1S1
        have hu1eq : u1 = u := hu_uniq u1 hu1BW
        rw [hu1eq] at hx1u1_rem
        -- {y0, x0} ∈ remEdges: since deg_BW(x0) ≥ 1 and only BW-edge from x0 is {x0, y0}!
        obtain ⟨ex0, hex0⟩ := Finset.card_pos.mp (by have := hBW_deg1 x0 (hS1_p x0 hx0S1).1; omega : 0 < ((remEdges L N).filter fun e => x0 ∈ e ∧ e ⊆ BW).card)
        obtain ⟨hex0_rem, hx0_ex0, hex0_BW⟩ := Finset.mem_filter.mp hex0
        have hex0_eq : ex0 = {x0, y0} := hS1_nbr x0 hx0S1 ex0 hex0_rem hx0_ex0 hex0_BW
        have hy0x0_rem : ({y0, x0} : Finset (Fin 13)) ∈ remEdges L N :=
          Finset.pair_comm x0 y0 ▸ (hex0_eq ▸ hex0_rem)
        have hux1_rem : ({u, x1} : Finset (Fin 13)) ∈ remEdges L N := Finset.pair_comm x1 u ▸ hx1u1_rem
        obtain ⟨hx0BW, hx0c, _, hx0hu⟩ := hS1_p x0 hx0S1
        obtain ⟨hx1BW, hx1c, _, hx1hu⟩ := hS1_p x1 hx1S1
        have hx0NotS : x0 ∉ supp L c3 hy0 := fun hm => by
          have h9 : 9 ≤ deg2 L x0 := by
            have := remDeg_add_hits L c3 hN_valid.1 x0
            have := (Finset.mem_filter.mp (hB_T (Finset.mem_inter.mp hx0BW).1)).2; omega
          obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 (Finset.mem_inter.mp hx0BW).2 h9
          exact h14 ((hq cx0 hx0c).trans (hq hy0 hm).symm)
        have hx1NotS : x1 ∉ supp L c3 hy0 := fun hm => by
          have h9 : 9 ≤ deg2 L x1 := by
            have := remDeg_add_hits L c3 hN_valid.1 x1
            have := (Finset.mem_filter.mp (hB_T (Finset.mem_inter.mp hx1BW).1)).2; omega
          obtain ⟨_, _, hq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 (Finset.mem_inter.mp hx1BW).2 h9
          exact h14 ((hq cx0 hx1c).trans (hq hy0 hm).symm)
        have hx0NotN : x0 ∉ (N hy0).biUnion id := fun hm => h24 (hx0hu hy0 hm).symm
        have hx1NotN : x1 ∉ (N hy0).biUnion id := fun hm => h24 (hx1hu hy0 hm).symm
        obtain ⟨N', _, hN'_val, hhits'⟩ := valid4Match_replace_two L c3 hN_valid hy0 huy0 hx01.symm
          huy0_Nhy0 hux1_rem hy0x0_rem hx1NotS hx0NotS hx1NotN hx0NotN
        have hsub : tightSet L N' ⊆ (tightSet L N).erase x1 := by
          intro z hz
          have h0 := remDeg_add_hits L c3 hN_valid.1 z
          have h1 := remDeg_add_hits L c3 hN'_val.1 z
          have h2 := hhits' z
          have hz9' : remDeg L N' z = 9 := (Finset.mem_filter.mp hz).2
          have hle9 := hN_valid.2 z
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · intro h; subst h; have := (Finset.mem_filter.mp (hB_T (Finset.mem_inter.mp hx1BW).1)).2
            simp only [true_or, if_true] at h2; omega
          · split_ifs at h2 <;> omega
        have hlt : (tightSet L N').card < (tightSet L N).card := by
          have := Finset.card_le_card hsub
          have := Finset.card_erase_add_one (hB_T (Finset.mem_inter.mp hx1BW).1)
          omega
        have := hN_min _ hN'_val; omega
    -- Establish uniform properties of AB and CB
    have hAB_p : ∀ x ∈ AB, x ∈ BW ∧ x ∈ supp L c3 cu ∧ x ∈ (N hu).biUnion id ∧ (∀ c, x ∈ (N c).biUnion id → c = hu) := by
      intro x hx
      obtain ⟨hxBW, cx, hx', hcx, hhxu, hpx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hc_eq, hh_eq⟩ := min4_same_pair_same_ch L hsize hlin hcov c3 hN_valid hN_min
        (Finset.mem_inter.mp hxBW).2 haW (hB_T (Finset.mem_inter.mp hxBW).1) (hB_T haB) hcx hhxu hac hahu hpx
      rw [hc_eq] at hcx; rw [hh_eq] at hhxu
      obtain ⟨c_x, hcx_in⟩ := hhit_ex x hxBW
      exact ⟨hxBW, hcx, (hhxu c_x hcx_in) ▸ hcx_in, hhxu⟩
    have hCB_p : ∀ y ∈ CB, y ∈ BW ∧ y ∈ supp L c3 cv ∧ y ∈ (N hv).biUnion id ∧ (∀ c, y ∈ (N c).biUnion id → c = hv) := by
      intro y hy
      obtain ⟨hyBW, cy, hy', hcy, hhyu, hpy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hc_eq, hh_eq⟩ := min4_same_pair_same_ch L hsize hlin hcov c3 hN_valid hN_min
        (Finset.mem_inter.mp hyBW).2 hbW (hB_T (Finset.mem_inter.mp hyBW).1) (hB_T hbB) hcy hhyu hbc hbhu hpy
      rw [hc_eq] at hcy; rw [hh_eq] at hhyu
      obtain ⟨c_y, hcy_in⟩ := hhit_ex y hyBW
      exact ⟨hyBW, hcy, (hhyu c_y hcy_in) ▸ hcy_in, hhyu⟩
    have hAB_nbr_CB : ∀ x ∈ AB, ∀ e ∈ remEdges L N, x ∈ e → e ⊆ BW → ∃ y ∈ CB, e = {x, y} := by
      intro x hxAB e he_rem hxe heBW
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_rem).1).2
      obtain ⟨hxBW, hxc, _, hxhu⟩ := hAB_p x hxAB
      have hother : ∃ y ∈ BW, ({p, q} : Finset (Fin 13)) = {x, y} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact ⟨q, heBW (by simp), rfl⟩
        · exact ⟨p, heBW (by simp), Finset.pair_comm p x⟩
      obtain ⟨y, hyBW, heq⟩ := hother
      rw [heq] at he_rem
      obtain ⟨_, _, cx', hx', cy', hy', hcx', hcy', hhx', _, _, hhyu',
          _, h1, h2, h3, h4, h5⟩ :=
        min4_edge_struct L hsize hlin hcov c3 hN_valid hN_min
          (Finset.mem_inter.mp hxBW).2 (Finset.mem_inter.mp hyBW).2
          (hB_T (Finset.mem_inter.mp hxBW).1) (hB_T (Finset.mem_inter.mp hyBW).1) he_rem
      have hx9 : 9 ≤ deg2 L x := by
        have := remDeg_add_hits L c3 hN_valid.1 x
        have := (Finset.mem_filter.mp (hB_T (Finset.mem_inter.mp hxBW).1)).2; omega
      obtain ⟨_, _, hqx⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 (Finset.mem_inter.mp hxBW).2 hx9
      have hcx_eq : cx' = cu := (hqx cx' hcx').trans (hqx cu hxc).symm
      have hhx_eq : hx' = hu := hxhu hx' hhx'
      rw [hcx_eq] at h1 h2; rw [hhx_eq] at h3 h4
      have hpair_y := hdisj_compl cu hu cv hv hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv cy' hy' h5 h1.symm h3.symm h2.symm h4.symm
      exact ⟨y, Finset.mem_filter.mpr ⟨hyBW, cy', hy', hcy', hhyu', hpair_y⟩, heq⟩
    have hCB_nbr_AB : ∀ y ∈ CB, ∀ e ∈ remEdges L N, y ∈ e → e ⊆ BW → ∃ x ∈ AB, e = {y, x} := by
      intro y hyCB e he_rem hye heBW
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he_rem).1).2
      obtain ⟨hyBW, hyc, _, hyhu⟩ := hCB_p y hyCB
      have hother : ∃ x ∈ BW, ({p, q} : Finset (Fin 13)) = {y, x} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hye
        rcases hye with rfl | rfl
        · exact ⟨q, heBW (by simp), rfl⟩
        · exact ⟨p, heBW (by simp), Finset.pair_comm p y⟩
      obtain ⟨x, hxBW, heq⟩ := hother
      rw [heq] at he_rem
      obtain ⟨_, _, cy', hy', cx', hx', hcy', hcx', hhy', _, _, hhxu',
          _, h1, h2, h3, h4, h5⟩ :=
        min4_edge_struct L hsize hlin hcov c3 hN_valid hN_min
          (Finset.mem_inter.mp hyBW).2 (Finset.mem_inter.mp hxBW).2
          (hB_T (Finset.mem_inter.mp hyBW).1) (hB_T (Finset.mem_inter.mp hxBW).1) he_rem
      have hy9 : 9 ≤ deg2 L y := by
        have := remDeg_add_hits L c3 hN_valid.1 y
        have := (Finset.mem_filter.mp (hB_T (Finset.mem_inter.mp hyBW).1)).2; omega
      obtain ⟨_, _, hqy⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 (Finset.mem_inter.mp hyBW).2 hy9
      have hcy_eq : cy' = cv := (hqy cy' hcy').trans (hqy cv hyc).symm
      have hhy_eq : hy' = hv := hyhu hy' hhy'
      rw [hcy_eq] at h1 h2; rw [hhy_eq] at h3 h4
      have hpair_x := hdisj_compl cv hv cu hu hcv_hv hcu_cv.symm hhu_cv.symm hcu_hv.symm hhu_hv.symm hcu_hu cx' hx' h5 h1.symm h3.symm h2.symm h4.symm
      exact ⟨x, Finset.mem_filter.mpr ⟨hxBW, cx', hx', hcx', hhxu', hpair_x⟩, heq⟩
    by_cases hCB1 : CB.card = 1
    · have hCB_eq : CB = {b} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hCB1
        have hbz : b = z := Finset.mem_singleton.mp (hz ▸ hb_CB)
        rw [hz, ← hbz]
      exact hside_contra a b cu hu cv hv AB CB hcu_hu hcu_cv hcu_hv hhu_cv hhu_hv hcv_hv
        ha_AB hb_CB hCB1 hAB_p hCB_p
        (fun x hx e her hxe heBW => by
          obtain ⟨y, hyCB, rfl⟩ := hAB_nbr_CB x hx e her hxe heBW
          rw [hCB_eq, Finset.mem_singleton] at hyCB; rw [hyCB])
        (fun hAB1 e her hbe heBW => by
          have hAB_eq : AB = {a} := by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hAB1
            have haz : a = z := Finset.mem_singleton.mp (hz ▸ ha_AB)
            rw [hz, ← haz]
          obtain ⟨x, hxAB, rfl⟩ := hCB_nbr_AB b hb_CB e her hbe heBW
          rw [hAB_eq, Finset.mem_singleton] at hxAB; rw [hxAB])
    · have hAB1 : AB.card = 1 := by
        have h1 := Finset.card_pos.mpr ⟨a, ha_AB⟩
        have h2 := Finset.card_pos.mpr ⟨b, hb_CB⟩
        omega
      have hAB_eq : AB = {a} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hAB1
        have haz : a = z := Finset.mem_singleton.mp (hz ▸ ha_AB)
        rw [hz, ← haz]
      exact hside_contra b a cv hv cu hu CB AB hcv_hv hcu_cv.symm hhu_cv.symm hcu_hv.symm hhu_hv.symm hcu_hu
        hb_CB ha_AB hAB1 hCB_p hAB_p
        (fun y hy e her hye heBW => by
          obtain ⟨x, hxAB, rfl⟩ := hCB_nbr_AB y hy e her hye heBW
          rw [hAB_eq, Finset.mem_singleton] at hxAB; rw [hxAB])
        (fun hCB1' _ _ _ _ => (hCB1 hCB1').elim)

/- ### Part 4: Existence of `Valid4Match` Outside Regime 1 -/

private def PreValid4Match (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin 4) (N : Fin 4 → Finset (Finset (Fin 13))) : Prop :=
  Base4Match L c3 N ∧ ∀ u : Fin 13, u ∉ Wset L → 3 ≤ hits N u

private abbrev over10 (L : Finset (Finset (Fin 13)))
    (N : Fin 4 → Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (V10 L).filter fun v => hits N v = 0

private lemma exists_initial_preValid4Match (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hW12 : 12 ≤ (Wset L).card)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno_dbl : ¬ ((Wset L).card = 12 ∧ ∃ c0 c1 : Fin 4, c0 ≠ c1 ∧
      (supp L c3 c0).card = 12 ∧ (supp L c3 c1).card = 12)) :
    ∃ N : Fin 4 → Finset (Finset (Fin 13)), PreValid4Match L c3 N := by
  by_cases hW13 : (Wset L).card = 13
  · have hWuniv : Wset L = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hW13)
    refine ⟨fun _ => ∅, ⟨fun _ => Finset.empty_subset _, fun _ _ h => (Finset.notMem_empty _ h).elim,
      fun _ _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => Finset.disjoint_empty_left _⟩,
      fun u hu => (hu (hWuniv ▸ Finset.mem_univ u)).elim⟩
  · have hWle13 : (Wset L).card ≤ 13 := (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
    have hW12eq : (Wset L).card = 12 := by omega
    have hcone_card : (Finset.univ \ Wset L).card = 1 := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW12eq]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcone_card
    have huW : u ∉ Wset L := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
    have hu_only : ∀ v : Fin 13, v ∉ Wset L → v = u := fun v hv => by
      have : v ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
      rw [hu_eq, Finset.mem_singleton] at this; exact this
    -- Pick a color c0 maximizing (supp L c3 c).card; then the other 3 colors have at most one with |S| ≥ 10
    -- and none with |S| = 12!
    obtain ⟨c0, _, hc0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun c => (supp L c3 c).card) (by simp)
    have hother_le11 : ∀ c : Fin 4, c ≠ c0 → (supp L c3 c).card ≤ 11 := by
      intro c hc
      have hle12 : (supp L c3 c).card ≤ 12 := hW12eq ▸ Finset.card_le_card (supp_subset_W L c3 c)
      by_contra hgt
      have h12c : (supp L c3 c).card = 12 := by omega
      have h12c0 : (supp L c3 c0).card = 12 := by
        have h1 := hc0_max c (Finset.mem_univ c)
        have h2 := hW12eq ▸ Finset.card_le_card (supp_subset_W L c3 c0)
        omega
      exact hno_dbl ⟨hW12eq, c0, c, hc.symm, h12c0, h12c⟩
    -- Among Fin 4 \ {c0}, pick c1 maximizing |S c|; then the remaining two c2, c3x have |S| ≤ 9!
    obtain ⟨c1, hc1_mem, hc1_max⟩ := Finset.exists_max_image (Finset.univ.erase c0)
      (fun c => (supp L c3 c).card) (by
        have hcard : (Finset.univ.erase c0 : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact Finset.card_pos.mp (by omega))
    have hc10 : c1 ≠ c0 := (Finset.mem_erase.mp hc1_mem).1
    have hrem_card : ((Finset.univ.erase c0).erase c1).card = 2 := by
      rw [Finset.card_erase_of_mem hc1_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    obtain ⟨c2, c3x, hc23, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hc2_in : c2 ∈ (Finset.univ.erase c0).erase c1 := by rw [hrem_eq]; simp
    have hc3_in : c3x ∈ (Finset.univ.erase c0).erase c1 := by rw [hrem_eq]; simp
    have hc21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2_in).1
    have hc20 : c2 ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2_in).2).1
    have hc31 : c3x ≠ c1 := (Finset.mem_erase.mp hc3_in).1
    have hc30 : c3x ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc3_in).2).1
    have hsum_all : colorCost L c3 c0 + colorCost L c3 c1 + colorCost L c3 c2 + colorCost L c3 c3x ≤ 23 := by
      have huniv : ({c0, c1, c2, c3x} : Finset (Fin 4)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hc10.symm, hc20.symm, hc30.symm]),
          Finset.card_insert_of_notMem (by simp [hc21.symm, hc31.symm]),
          Finset.card_pair hc23, Fintype.card_fin]
      have hsum := sum_blockCost_le_23 L hsize hlin hcov h55
      rw [← sum_colorCost_eq L c3, ← huniv,
        Finset.sum_insert (by simp [hc10.symm, hc20.symm, hc30.symm]),
        Finset.sum_insert (by simp [hc21.symm, hc31.symm]),
        Finset.sum_pair hc23] at hsum
      omega
    have hS2_le9 : (supp L c3 c2).card ≤ 9 := by
      by_contra hgt
      have h10_2 : 10 ≤ (supp L c3 c2).card := by omega
      have h10_1 : 10 ≤ (supp L c3 c1).card := h10_2.trans (hc1_max c2 (Finset.mem_erase.mp hc2_in).2)
      have h10_0 : 10 ≤ (supp L c3 c0).card := h10_1.trans (hc0_max c1 (Finset.mem_univ _))
      have h8_0 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c0 h10_0
      have h8_1 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c1 h10_1
      have h8_2 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c2 h10_2
      omega
    have hS3_le9 : (supp L c3 c3x).card ≤ 9 := by
      by_contra hgt
      have h10_3 : 10 ≤ (supp L c3 c3x).card := by omega
      have h10_1 : 10 ≤ (supp L c3 c1).card := h10_3.trans (hc1_max c3x (Finset.mem_erase.mp hc3_in).2)
      have h10_0 : 10 ≤ (supp L c3 c0).card := h10_1.trans (hc0_max c1 (Finset.mem_univ _))
      have h8_0 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c0 h10_0
      have h8_1 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c1 h10_1
      have h8_3 := colorCost_ge_8_of_supp_ge_10 L hle5 c3 hc3 c3x h10_3
      omega
    have hS1_le11 : (supp L c3 c1).card ≤ 11 := hother_le11 c1 hc10
    have hW1_pos : 1 ≤ (Wset L \ supp L c3 c1).card := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (supp_subset_W L c3 c1)]; omega
    have hW2_ge3 : 3 ≤ (Wset L \ supp L c3 c2).card := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (supp_subset_W L c3 c2)]; omega
    have hW3_ge3 : 3 ≤ (Wset L \ supp L c3 c3x).card := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (supp_subset_W L c3 c3x)]; omega
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (Wset L \ supp L c3 c1).card)
    obtain ⟨x2, hx2, hx2_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x1} : Finset (Fin 13))) (t := Wset L \ supp L c3 c2) (by simp; omega)
    have hx21 : x2 ≠ x1 := fun h => hx2_ne (Finset.mem_singleton.mpr h)
    obtain ⟨x3, hx3, hx3_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x1, x2} : Finset (Fin 13))) (t := Wset L \ supp L c3 c3x)
      (by have := Finset.card_le_two (a := x1) (b := x2); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx3_ne
    have hux1 : u ≠ x1 := fun h => huW (h ▸ (Finset.mem_sdiff.mp hx1).1)
    have hux2 : u ≠ x2 := fun h => huW (h ▸ (Finset.mem_sdiff.mp hx2).1)
    have hux3 : u ≠ x3 := fun h => huW (h ▸ (Finset.mem_sdiff.mp hx3).1)
    let N : Fin 4 → Finset (Finset (Fin 13)) := fun c =>
      if c = c1 then {{u, x1}}
      else if c = c2 then {{u, x2}}
      else if c = c3x then {{u, x3}}
      else ∅
    refine ⟨N, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro c e he; dsimp only [N] at he; split_ifs at he
      · rw [Finset.mem_singleton.mp he]; exact E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hux1 huW
      · rw [Finset.mem_singleton.mp he]; exact E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hux2 huW
      · rw [Finset.mem_singleton.mp he]; exact E19H4Analytic.pair_mem_L2_of_cone L hsize hcov hux3 huW
      · exact (Finset.notMem_empty _ he).elim
    · intro c e he; dsimp only [N] at he; split_ifs at he with h1 h2 h3
      · subst h1; rw [Finset.mem_singleton.mp he, Finset.disjoint_left]; intro z hz hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact huW (supp_subset_W L c3 _ hzS); exact (Finset.mem_sdiff.mp hx1).2 hzS
      · subst h2; rw [Finset.mem_singleton.mp he, Finset.disjoint_left]; intro z hz hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact huW (supp_subset_W L c3 _ hzS); exact (Finset.mem_sdiff.mp hx2).2 hzS
      · subst h3; rw [Finset.mem_singleton.mp he, Finset.disjoint_left]; intro z hz hzS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl; exact huW (supp_subset_W L c3 _ hzS); exact (Finset.mem_sdiff.mp hx3).2 hzS
      · exact (Finset.notMem_empty _ he).elim
    · intro c e₁ h₁ e₂ h₂ hne; dsimp only [N] at h₁ h₂; split_ifs at h₁ h₂
      · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
      · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
      · exact (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
      · exact (Finset.notMem_empty _ h₁).elim
    · intro a b hab; dsimp only [N]; split_ifs <;> first
        | (subst_vars; exact absurd rfl hab)
        | exact Finset.disjoint_empty_left _
        | exact Finset.disjoint_empty_right _
        | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux1 hx21.symm)
        | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux2 hx21)
        | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux1 (Ne.symm hx3_ne.1))
        | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux3 hx3_ne.1)
        | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux2 (Ne.symm hx3_ne.2))
        | exact Finset.disjoint_singleton.mpr (E19H4Analytic.pair_ne_of_ne_right hux3 hx3_ne.2)
    · intro v hvNotW
      have hvu : v = u := hu_only v hvNotW; subst hvu
      have hsub : ({c1, c2, c3x} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => v ∈ (N c).biUnion id := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨{v, x1}, by simp [N], by simp⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨{v, x2}, by simp [N, hc21], by simp⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨{v, x3}, by simp [N, hc31, hc23.symm], by simp⟩⟩
      have h3card : ({c1, c2, c3x} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hc21.symm, hc31.symm]), Finset.card_pair hc23]
      exact h3card ▸ Finset.card_le_card hsub

private lemma exists_valid4Match_of_preValid (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hW12 : 12 ≤ (Wset L).card)
    (hno3 : ¬ ∃ c3 : ↑(L3 L) → Fin 3, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hPre : ∃ N0, PreValid4Match L c3 N0) :
    ∃ N, Valid4Match L c3 N := by
  have hex_min : ∃ m : ℕ, ∃ N, PreValid4Match L c3 N ∧ (over10 L N).card = m := by
    obtain ⟨N0, hN0⟩ := hPre; exact ⟨(over10 L N0).card, N0, hN0, rfl⟩
  obtain ⟨N, hN_pre, hN_card⟩ := Nat.find_spec hex_min
  have hN_min : ∀ N', PreValid4Match L c3 N' → (over10 L N).card ≤ (over10 L N').card :=
    fun N' hN' => hN_card ▸ Nat.find_min' hex_min ⟨N', hN', rfl⟩
  suffices h0 : (over10 L N).card = 0 by
    refine ⟨N, hN_pre.1, fun v => ?_⟩
    have hacc := remDeg_add_hits L c3 hN_pre.1 v
    by_cases hvW : v ∈ Wset L
    · have hle10 := deg2_le_10_of_mem_W L hsize hlin hcov hvW
      by_cases hv10 : deg2 L v = 10
      · have hne0 : hits N v ≠ 0 := fun h0v => by
          have hm : v ∈ over10 L N := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvW, hv10⟩, h0v⟩
          have hpos : 0 < (over10 L N).card := Finset.card_pos.mpr ⟨v, hm⟩
          omega
        omega
      · omega
    · have h12 := deg2_eq_12_of_not_mem_W L hsize hlin hcov hvW
      have h3 := hN_pre.2 v hvW
      omega
  by_contra hpos
  obtain ⟨x, hx_ov⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
  obtain ⟨hxV10, hx_hits0⟩ := Finset.mem_filter.mp hx_ov
  obtain ⟨hxW, hx_deg10⟩ := Finset.mem_filter.mp hxV10
  obtain ⟨Bx, hBxL3, hxBx, hBx_sum, hBx_uniq⟩ := unique_block_of_mem_W_deg2_ge_9 L hsize hlin hcov hxW (by omega)
  have hBx3 : Bx.card = 3 := by omega
  set c0 : Fin 4 := c3 ⟨Bx, hBxL3⟩
  have hx_notS : ∀ c : Fin 4, c ≠ c0 → x ∉ supp L c3 c := by
    intro c hc hm
    obtain ⟨b, hbL3, hxb, hcb⟩ := (mem_supp_iff L c3 c x).mp hm
    have hbeq : b = Bx := hBx_uniq b hbL3 hxb
    subst hbeq; exact hc hcb.symm
  have hx_notN : ∀ c : Fin 4, x ∉ (N c).biUnion id := by
    intro c hm
    have hpos_h : 1 ≤ hits N x := Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
    omega
  have hx_edge_rem : ∀ w : Fin 13, w ∉ Bx → ({x, w} : Finset (Fin 13)) ∈ remEdges L N := by
    intro w hwnB
    have hL2 := pair_mem_L2_of_unique_not_mem L hsize hcov hxBx hwnB hBx_uniq
    refine Finset.mem_sdiff.mpr ⟨hL2, fun hm => ?_⟩
    obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hm
    exact hx_notN c (Finset.mem_biUnion.mpr ⟨{x, w}, hec, by simp⟩)
  -- Key lemma: for any c ≠ c0 and any w ∈ freeSet c \ Bx, w is matched in N c to some z with:
  --   (z ∈ Bx \ {x} ∧ z ∈ V10 L ∧ hits N z = 1) ∨ (z ∉ Wset L ∧ hits N z = 3)!
  -- Moreover if w ∉ Wset L, z cannot be w, so z ∈ Bx \ {x} ∧ hits N z = 1!
  have hpartner_prop : ∀ (c : Fin 4), c ≠ c0 → ∀ w ∈ freeSet L c3 c \ Bx,
      ∃ z : Fin 13, w ≠ z ∧ ({w, z} : Finset (Fin 13)) ∈ N c ∧
        ((z ∈ Bx.erase x ∧ z ∈ V10 L ∧ hits N z = 1) ∨ (z ∉ Wset L ∧ hits N z = 3)) := by
    intro c hc w hw
    have hwNotS : w ∉ supp L c3 c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
    have hwNotB : w ∉ Bx := (Finset.mem_sdiff.mp hw).2
    have hxNotS : x ∉ supp L c3 c := hx_notS c hc
    have he_xw : ({x, w} : Finset (Fin 13)) ∈ remEdges L N := hx_edge_rem w hwNotB
    -- w MUST be matched in N c (else insert {x, w} into N c!)
    have hw_in_Nc : w ∈ (N c).biUnion id := by
      by_contra hwNotN
      obtain ⟨N', _, hBase', hhits'⟩ := base4Match_insert L c3 hN_pre.1 c he_xw hxNotS hwNotS (hx_notN c) hwNotN
      have hPre' : PreValid4Match L c3 N' := ⟨hBase', fun u hu => by have := hN_pre.2 u hu; have := hhits' u; omega⟩
      have hsub : over10 L N' ⊆ (over10 L N).erase x := by
        intro v hv; obtain ⟨hv10, hv0⟩ := Finset.mem_filter.mp hv
        have hh := hhits' v
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hv10, ?_⟩⟩
        · intro h; subst h; simp only [true_or, if_true] at hh; omega
        · split_ifs at hh <;> omega
      have hlt : (over10 L N').card < (over10 L N).card := by
        have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hx_ov; omega
      have := hN_min _ hPre'; omega
    obtain ⟨e, heNc, hwe⟩ := Finset.mem_biUnion.mp hw_in_Nc
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp (hN_pre.1.1 c heNc)).2
    have hex_z : ∃ z : Fin 13, w ≠ z ∧ ({w, z} : Finset (Fin 13)) ∈ N c := by
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hwe
      rcases hwe with rfl | rfl
      · exact ⟨q, hpq, heNc⟩
      · exact ⟨p, hpq.symm, Finset.pair_comm p w ▸ heNc⟩
    obtain ⟨z, hwz, he_wz⟩ := hex_z
    refine ⟨z, hwz, he_wz, ?_⟩
    -- Replace {w, z} by {w, x} in N c!
    obtain ⟨N', _, hBase', hhits', _⟩ := base4Match_replace_one L c3 hN_pre.1 c hwz he_wz
      (Finset.pair_comm x w ▸ he_xw) hxNotS (hx_notN c)
    have hzx : z ≠ x := fun h => hx_notN c (h ▸ Finset.mem_biUnion.mpr ⟨{w, z}, he_wz, by simp⟩)
    -- If z can be safely dropped without breaking PreValid4Match or adding z to over10, contradiction!
    by_cases hzW : z ∈ Wset L
    · left
      have hz_block : z ∈ V10 L ∧ hits N z = 1 := by
        by_contra hnot
        have hPre' : PreValid4Match L c3 N' := ⟨hBase', fun u hu => by
          have huz : u ≠ z := fun h => hu (h ▸ hzW)
          have := hN_pre.2 u hu
          by_cases hux : u = x
          · have := (hhits' u).1 hux; omega
          · have := (hhits' u).2.2 hux huz; omega⟩
        have hsub : over10 L N' ⊆ (over10 L N).erase x := by
          intro v hv; obtain ⟨hv10, hv0⟩ := Finset.mem_filter.mp hv
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hv10, ?_⟩⟩
          · intro h; subst h; have := (hhits' v).1 rfl; omega
          · by_cases hvx : v = x
            · have := (hhits' v).1 hvx; omega
            · by_cases hvz : v = z
              · subst hvz; have := (hhits' v).2.1 rfl
                exact (hnot ⟨hv10, by omega⟩).elim
              · have := (hhits' v).2.2 hvx hvz; omega
        have hlt : (over10 L N').card < (over10 L N).card := by
          have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hx_ov; omega
        have := hN_min _ hPre'; omega
      -- Now prove z ∈ Bx! If z ∉ Bx, z ∈ V10 with hits N z = 1 is free in some c' ∈ Fin 4 \ {c0, c}!
      have hzBx : z ∈ Bx := by
        by_contra hzNotB
        obtain ⟨cz, hzc, hcz_uniq⟩ := unique_color_of_mem_W_deg2_ge_9 L hsize hlin hcov c3 hzW
          (by have := (Finset.mem_filter.mp hz_block.1).2; omega)
        have hlt3 : ({c0, c, cz} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          have h1 : ({c0, c, cz} : Finset (Fin 4)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨c', _, hc'not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt3
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc'not
        have hzNotS' : z ∉ supp L c3 c' := fun hm => hc'not.2.2 (hcz_uniq c' hm)
        have hzNotN' : z ∉ (N c').biUnion id := by
          intro hm
          have hc_in : c ∈ Finset.univ.filter fun c1 : Fin 4 => z ∈ (N c1).biUnion id :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨{w, z}, he_wz, by simp⟩⟩
          have hc'_in : c' ∈ Finset.univ.filter fun c1 : Fin 4 => z ∈ (N c1).biUnion id :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          have h2 : 2 ≤ hits N z := by
            have hsub : ({c, c'} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c1 : Fin 4 => z ∈ (N c1).biUnion id := by
              intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
            exact (Finset.card_pair (Ne.symm hc'not.2.1)).symm ▸ Finset.card_le_card hsub
          omega
        obtain ⟨N2, _, hBase2, hhits2⟩ := base4Match_insert L c3 hN_pre.1 c' (hx_edge_rem z hzNotB)
          (hx_notS c' hc'not.1) hzNotS' (hx_notN c') hzNotN'
        have hPre2 : PreValid4Match L c3 N2 := ⟨hBase2, fun u hu => by have := hN_pre.2 u hu; have := hhits2 u; omega⟩
        have hsub : over10 L N2 ⊆ (over10 L N).erase x := by
          intro v hv; obtain ⟨hv10, hv0⟩ := Finset.mem_filter.mp hv
          have hh := hhits2 v
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hv10, ?_⟩⟩
          · intro h; subst h; simp only [true_or, if_true] at hh; omega
          · split_ifs at hh <;> omega
        have hlt : (over10 L N2).card < (over10 L N).card := by
          have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hx_ov; omega
        have := hN_min _ hPre2; omega
      exact ⟨Finset.mem_erase.mpr ⟨hzx, hzBx⟩, hz_block.1, hz_block.2⟩
    · right
      refine ⟨hzW, ?_⟩
      have h3 := hN_pre.2 z hzW
      by_contra hne3
      have hge4 : 4 ≤ hits N z := by omega
      have hPre' : PreValid4Match L c3 N' := ⟨hBase', fun u hu => by
        by_cases hux : u = x
        · have := (hhits' u).1 hux; have := hN_pre.2 u hu; omega
        · by_cases huz : u = z
          · subst huz; have := (hhits' u).2.1 rfl; omega
          · have := (hhits' u).2.2 hux huz; have := hN_pre.2 u hu; omega⟩
      have hsub : over10 L N' ⊆ (over10 L N).erase x := by
        intro v hv; obtain ⟨hv10, hv0⟩ := Finset.mem_filter.mp hv
        have hvW := (Finset.mem_filter.mp hv10).1
        have hvz : v ≠ z := fun h => hzW (h ▸ hvW)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hv10, ?_⟩⟩
        · intro h; subst h; have := (hhits' v).1 rfl; omega
        · by_cases hvx : v = x
          · have := (hhits' v).1 hvx; omega
          · have := (hhits' v).2.2 hvx hvz; omega
      have hlt : (over10 L N').card < (over10 L N).card := by
        have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hx_ov; omega
      have := hN_min _ hPre'; omega
  -- Now split |Wset L| = 12 (instant contradiction from cone vertex u!) vs |Wset L| = 13!
  by_cases hW13 : (Wset L).card = 13
  · -- |W| = 13: no vertex outside W, so EVERY w ∈ freeSet c \ Bx pairs with a DISTINCT z ∈ (Bx.erase x) with hits = 1!
    have hWuniv : Wset L = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hW13)
    let M (c : Fin 4) : Finset (Fin 13) :=
      (Bx.erase x).filter fun z => z ∈ V10 L ∧ hits N z = 1 ∧ z ∈ (N c).biUnion id
    have hle_M : ∀ c : Fin 4, c ≠ c0 → (freeSet L c3 c \ Bx).card ≤ (M c).card := by
      intro c hc
      have hpick : ∀ w ∈ freeSet L c3 c \ Bx, ∃ z ∈ M c, ({w, z} : Finset (Fin 13)) ∈ N c := by
        intro w hw
        obtain ⟨z, _, he, hcase⟩ := hpartner_prop c hc w hw
        rcases hcase with ⟨hzBx, hz10, hzh1⟩ | ⟨hzNotW, _⟩
        · exact ⟨z, Finset.mem_filter.mpr ⟨hzBx, hz10, hzh1, Finset.mem_biUnion.mpr ⟨{w, z}, he, by simp⟩⟩, he⟩
        · exact (hzNotW (hWuniv ▸ Finset.mem_univ z)).elim
      let f : Fin 13 → Fin 13 := fun w => if h : w ∈ freeSet L c3 c \ Bx then Classical.choose (hpick w h) else w
      refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ h₁ w₂ h₂ heq => ?_)
      · have hw' : w ∈ freeSet L c3 c \ Bx := hw
        dsimp only [f]; rw [dif_pos hw']; exact (Classical.choose_spec (hpick w hw')).1
      · have h₁' : w₁ ∈ freeSet L c3 c \ Bx := h₁
        have h₂' : w₂ ∈ freeSet L c3 c \ Bx := h₂
        dsimp only [f] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
        set z := Classical.choose (hpick w₁ h₁')
        have he1 : ({w₁, z} : Finset (Fin 13)) ∈ N c := (Classical.choose_spec (hpick w₁ h₁')).2
        have he2 : ({w₂, z} : Finset (Fin 13)) ∈ N c := heq ▸ (Classical.choose_spec (hpick w₂ h₂')).2
        by_contra hw12
        have he_ne : ({w₁, z} : Finset (Fin 13)) ≠ {w₂, z} := fun h => by
          have : w₁ ∈ ({w₂, z} : Finset (Fin 13)) := h ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h12 | h1z
          · exact hw12 h12
          · exact (Finset.mem_sdiff.mp h₁').2 (h1z ▸ Finset.mem_of_mem_erase (Finset.mem_filter.mp (Classical.choose_spec (hpick w₁ h₁')).1).1)
        exact Finset.disjoint_left.mp (hN_pre.1.2.2.1 c _ he1 _ he2 he_ne) (by simp : z ∈ {w₁, z}) (by simp : z ∈ {w₂, z})
    have hM_disj : ((Finset.univ.erase c0 : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint M := by
      intro c₁ _ c₂ _ hne
      show Disjoint (M c₁) (M c₂)
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have h1 := (Finset.mem_filter.mp hz1).2.2
      have h2 := (Finset.mem_filter.mp hz2).2.2
      have hsub : ({c₁, c₂} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => z ∈ (N c).biUnion id := by
        intro a ha; simp at ha; rcases ha with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2⟩
      have hge2 : 2 ≤ hits N z := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
      omega
    have hsum_M_le : ∑ c ∈ Finset.univ.erase c0, (M c).card ≤ ((Bx.erase x).filter fun z => z ∈ V10 L).card := by
      rw [← Finset.card_biUnion hM_disj]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzc).1, (Finset.mem_filter.mp hzc).2.1⟩
    have hsum_free_eq : ∑ c ∈ Finset.univ.erase c0, (freeSet L c3 c \ Bx).card +
        ∑ c ∈ Finset.univ.erase c0, (supp L c3 c).card =
        30 + ∑ c ∈ Finset.univ.erase c0, (supp L c3 c ∩ Bx).card := by
      have heach : ∀ c ∈ Finset.univ.erase c0,
          (freeSet L c3 c \ Bx).card + (supp L c3 c).card = 10 + (supp L c3 c ∩ Bx).card := by
        intro c _
        have h1 : (freeSet L c3 c \ Bx) = (Finset.univ \ Bx) \ supp L c3 c := by
          ext z; simp only [freeSet, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        have h2 : (Finset.univ \ Bx : Finset (Fin 13)).card = 10 := by
          rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hBx3]
        have h3 : (supp L c3 c \ Bx).card + (supp L c3 c ∩ Bx).card = (supp L c3 c).card :=
          Finset.card_sdiff_add_card_inter _ _
        have h4 : supp L c3 c \ Bx ⊆ Finset.univ \ Bx := Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Subset.refl _)
        have h5 : (Finset.univ \ Bx) \ supp L c3 c = (Finset.univ \ Bx) \ (supp L c3 c \ Bx) := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
        rw [h1, h5, E19H4Analytic.card_sdiff_eq_sub_of_subset h4, h2]
        have hle10 := h2 ▸ Finset.card_le_card h4
        omega
      calc ∑ c ∈ Finset.univ.erase c0, (freeSet L c3 c \ Bx).card + ∑ c ∈ Finset.univ.erase c0, (supp L c3 c).card
          = ∑ c ∈ Finset.univ.erase c0, ((freeSet L c3 c \ Bx).card + (supp L c3 c).card) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ c ∈ Finset.univ.erase c0, (10 + (supp L c3 c ∩ Bx).card) := Finset.sum_congr rfl heach
        _ = (Finset.univ.erase c0 : Finset (Fin 4)).card * 10 + ∑ c ∈ Finset.univ.erase c0, (supp L c3 c ∩ Bx).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = 30 + ∑ c ∈ Finset.univ.erase c0, (supp L c3 c ∩ Bx).card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
    have hsum_free_le : ∑ c ∈ Finset.univ.erase c0, (freeSet L c3 c \ Bx).card ≤
        ((Bx.erase x).filter fun z => z ∈ V10 L).card :=
      (Finset.sum_le_sum fun c hc => hle_M c (Finset.mem_erase.mp hc).1).trans hsum_M_le
    have hcost_tot : colorCost L c3 c0 + ∑ c ∈ Finset.univ.erase c0, colorCost L c3 c ≤ 23 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ c0), sum_colorCost_eq L c3]
      exact sum_blockCost_le_23 L hsize hlin hcov h55
    have hsum23 : 2 * (∑ c ∈ Finset.univ.erase c0, (supp L c3 c).card) ≤
        3 * (∑ c ∈ Finset.univ.erase c0, colorCost L c3 c) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => two_card_supp_le_three_colorCost L hle5 c3 hc3 c
    have hc0_ge2 : 2 ≤ colorCost L c3 c0 := colorCost_ge_2 L hno3 c3 hc3 c0
    -- Split: |S c0| = 3 vs |S c0| ≥ 4!
    by_cases hSc0_3 : (supp L c3 c0).card = 3
    · -- Every c ≠ c0 meets Bx (inside Bx \ {x} since x ∉ S c!), so sum |S c ∩ Bx| ≥ 3 AND some z ∈ Bx \ {x} is NOT in V10!
      have hmeet_all : ∀ c ∈ Finset.univ.erase c0, 1 ≤ (supp L c3 c ∩ Bx).card := fun c hc => by
        obtain ⟨z, hz⟩ := singleton_block_meets_all_other_colors L hno3 c3 hc3 hBxL3 rfl hSc0_3 c (Finset.mem_erase.mp hc).1
        exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩⟩
      have hsum_inter_ge3 : 3 ≤ ∑ c ∈ Finset.univ.erase c0, (supp L c3 c ∩ Bx).card := by
        calc 3 = (Finset.univ.erase c0 : Finset (Fin 4)).card * 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
          _ = ∑ _c ∈ Finset.univ.erase c0, 1 := by simp
          _ ≤ ∑ c ∈ Finset.univ.erase c0, (supp L c3 c ∩ Bx).card := Finset.sum_le_sum hmeet_all
      -- Pick any c1 ∈ univ.erase c0: its intersection with Bx gives z0 ∈ Bx.erase x with deg2 L z0 ≤ 8 (so z0 ∉ V10)!
      obtain ⟨c1, hc1⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]; decide : 0 < (Finset.univ.erase c0 : Finset (Fin 4)).card)
      obtain ⟨z0, hz0⟩ := singleton_block_meets_all_other_colors L hno3 c3 hc3 hBxL3 rfl hSc0_3 c1 (Finset.mem_erase.mp hc1).1
      obtain ⟨hz0Bx, hz0Sc1⟩ := Finset.mem_inter.mp hz0
      have hz0x : z0 ≠ x := fun h => hx_notS c1 (Finset.mem_erase.mp hc1).1 (h ▸ hz0Sc1)
      have hz0NotV10 : z0 ∉ V10 L := fun hm => by
        have h10 := (Finset.mem_filter.mp hm).2
        have h8 := deg2_le_8_of_two_supp L hsize hlin hcov c3 (Finset.mem_erase.mp hc1).1 hz0Sc1
          ((mem_supp_iff L c3 c0 z0).mpr ⟨Bx, hBxL3, hz0Bx, rfl⟩)
        omega
      have hV10_le1 : ((Bx.erase x).filter fun z => z ∈ V10 L).card ≤ 1 := by
        have hsub : ((Bx.erase x).filter fun z => z ∈ V10 L) ⊆ (Bx.erase x).erase z0 := fun z hz =>
          Finset.mem_erase.mpr ⟨fun h => hz0NotV10 (h ▸ (Finset.mem_filter.mp hz).2), (Finset.mem_filter.mp hz).1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hz0x, hz0Bx⟩), Finset.card_erase_of_mem hxBx, hBx3] at hle
        exact hle
      omega
    · -- |S c0| ≥ 4 => cost(c0) ≥ 4 => remaining 3 colors cost ≤ 19!
      have hSc0_ge3 : 3 ≤ (supp L c3 c0).card :=
        hBx3 ▸ Finset.card_le_card fun z hz => (mem_supp_iff L c3 c0 z).mpr ⟨Bx, hBxL3, hz, rfl⟩
      have hc0_ge4 : 4 ≤ colorCost L c3 c0 := colorCost_ge_of_supp_ge_4 L hle5 c3 hc3 c0 (by omega)
      have hBx_er_le2 : ((Bx.erase x).filter fun z => z ∈ V10 L).card ≤ 2 := by
        have h1 := Finset.card_le_card (Finset.filter_subset (fun z => z ∈ V10 L) (Bx.erase x))
        rw [Finset.card_erase_of_mem hxBx, hBx3] at h1; exact h1
      -- Check if some c1 ≠ c0 has |S c1| = 12 (then S c1 = univ \ {x}, so BOTH vertices of Bx.erase x are in S c1!)
      by_cases hex12 : ∃ c1 ∈ Finset.univ.erase c0, (supp L c3 c1).card = 12
      · obtain ⟨c1, hc1, hS1_12⟩ := hex12
        have hS1_eq : supp L c3 c1 = Finset.univ.erase x :=
          Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_erase.mpr
            ⟨fun h => hx_notS c1 (Finset.mem_erase.mp hc1).1 (h ▸ hz), Finset.mem_univ _⟩)
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]; omega)
        have hV10_0 : ((Bx.erase x).filter fun z => z ∈ V10 L).card = 0 := by
          rw [Finset.card_eq_zero]; ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hzBx, hzV10⟩
          have hzS1 : z ∈ supp L c3 c1 := by rw [hS1_eq]; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzBx).1, Finset.mem_univ _⟩
          have h8 := deg2_le_8_of_two_supp L hsize hlin hcov c3 (Finset.mem_erase.mp hc1).1 hzS1
            ((mem_supp_iff L c3 c0 z).mpr ⟨Bx, hBxL3, (Finset.mem_erase.mp hzBx).2, rfl⟩)
          have h10 := hzV10.2; omega
        omega
      · -- All 3 colors c ≠ c0 have |S c| ≤ 11 and total cost ≤ 19 => ∑ |S c| ≤ 27!
        push Not at hex12
        have hle11 : ∀ c ∈ Finset.univ.erase c0, (supp L c3 c).card ≤ 11 := fun c hc => by
          have hsub : supp L c3 c ⊆ Finset.univ.erase x := fun z hz =>
            Finset.mem_erase.mpr ⟨fun h => hx_notS c (Finset.mem_erase.mp hc).1 (h ▸ hz), Finset.mem_univ _⟩
          have hle12 : (supp L c3 c).card ≤ 12 := by
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at this; exact this
          have hne12 := hex12 c hc; omega
        have hsum_le27 : ∑ c ∈ Finset.univ.erase c0, (supp L c3 c).card ≤ 27 := by
          by_cases hex10 : ∃ c1 ∈ Finset.univ.erase c0, 10 ≤ (supp L c3 c1).card
          · obtain ⟨c1, hc1, h10⟩ := hex10
            have hc1_ge9 : 9 ≤ colorCost L c3 c1 :=
              colorCost_ge_of_supp_eq_10_or_11 L hle5 c3 hc3 c1 (by have := hle11 c1 hc1; omega)
            have hrest_c : ∑ c ∈ (Finset.univ.erase c0).erase c1, colorCost L c3 c ≤ 10 := by
              rw [← Finset.add_sum_erase (Finset.univ.erase c0) (colorCost L c3) hc1] at hcost_tot; omega
            have hrest_23 : 2 * (∑ c ∈ (Finset.univ.erase c0).erase c1, (supp L c3 c).card) ≤
                3 * (∑ c ∈ (Finset.univ.erase c0).erase c1, colorCost L c3 c) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_le_sum fun c _ => two_card_supp_le_three_colorCost L hle5 c3 hc3 c
            have hsplit : (supp L c3 c1).card + ∑ c ∈ (Finset.univ.erase c0).erase c1, (supp L c3 c).card =
                ∑ c ∈ Finset.univ.erase c0, (supp L c3 c).card :=
              Finset.add_sum_erase (Finset.univ.erase c0) (fun c => (supp L c3 c).card) hc1
            have h11 := hle11 c1 hc1
            omega
          · push Not at hex10
            calc ∑ c ∈ Finset.univ.erase c0, (supp L c3 c).card
                ≤ ∑ _c ∈ Finset.univ.erase c0, 9 := Finset.sum_le_sum fun c hc => by have := hex10 c hc; omega
              _ = 27 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]; decide
        omega
  · -- |W| = 12: there is a unique cone vertex u ∉ W; in EVERY color c ≠ c0, u ∈ freeSet c \ Bx pairs with a DISTINCT z_c ∈ Bx.erase x!
    have hWle13 : (Wset L).card ≤ 13 := (Finset.card_le_card (Finset.subset_univ _)).trans (by decide)
    have hW12eq : (Wset L).card = 12 := by omega
    have hcone_card : (Finset.univ \ Wset L).card = 1 := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW12eq]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcone_card
    have huNotW : u ∉ Wset L := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
    have huNotB : u ∉ Bx := fun hm => huNotW (Finset.mem_biUnion.mpr ⟨Bx, hBxL3, hm⟩)
    have hpick_u : ∀ c ∈ Finset.univ.erase c0, ∃ z ∈ Bx.erase x, hits N z = 1 ∧ z ∈ (N c).biUnion id := by
      intro c hc
      have hu_mem : u ∈ freeSet L c3 c \ Bx :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => huNotW (supp_subset_W L c3 c hm)⟩, huNotB⟩
      obtain ⟨z, huz, he, hcase⟩ := hpartner_prop c (Finset.mem_erase.mp hc).1 u hu_mem
      rcases hcase with ⟨hzBx, _, hzh1⟩ | ⟨hzNotW, _⟩
      · exact ⟨z, hzBx, hzh1, Finset.mem_biUnion.mpr ⟨{u, z}, he, by simp⟩⟩
      · exfalso
        have hzu : z = u := by
          have : z ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzNotW⟩
          rw [hu_eq, Finset.mem_singleton] at this; exact this
        exact huz hzu.symm
    let g : Fin 4 → Fin 13 := fun c => if h : c ∈ Finset.univ.erase c0 then Classical.choose (hpick_u c h) else x
    have hcard_le : (Finset.univ.erase c0 : Finset (Fin 4)).card ≤ (Bx.erase x).card := by
      refine Finset.card_le_card_of_injOn g (fun c hc => ?_) (fun c₁ h₁ c₂ h₂ heq => ?_)
      · have hc' : c ∈ Finset.univ.erase c0 := hc
        dsimp only [g]; rw [dif_pos hc']; exact (Classical.choose_spec (hpick_u c hc')).1
      · have h₁' : c₁ ∈ Finset.univ.erase c0 := h₁
        have h₂' : c₂ ∈ Finset.univ.erase c0 := h₂
        dsimp only [g] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
        set z := Classical.choose (hpick_u c₁ h₁')
        have hzh1 : hits N z = 1 := (Classical.choose_spec (hpick_u c₁ h₁')).2.1
        have hz1 : z ∈ (N c₁).biUnion id := (Classical.choose_spec (hpick_u c₁ h₁')).2.2
        have hz2 : z ∈ (N c₂).biUnion id := heq ▸ (Classical.choose_spec (hpick_u c₂ h₂')).2.2
        by_contra hne
        have hsub : ({c₁, c₂} : Finset (Fin 4)) ⊆ Finset.univ.filter fun c : Fin 4 => z ∈ (N c).biUnion id := by
          intro a ha; simp at ha; rcases ha with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2⟩
        have hge2 : 2 ≤ hits N z := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
        omega
    rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem hxBx, hBx3] at hcard_le
    omega

/- ### Part 5: Main Theorem for `P13.H1` -/

theorem solve_H1 : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro L hsize hlin hcov _ h55 _ _ hle5 hW12 hno3 h4col
  obtain ⟨c3, hc3⟩ := h4col
  by_cases hReg1 : (Wset L).card = 12 ∧ ∃ c0 c1 : Fin 4, c0 ≠ c1 ∧
      (supp L c3 c0).card = 12 ∧ (supp L c3 c1).card = 12
  · obtain ⟨hW12eq, c0, c1, hc01, hS0, hS1⟩ := hReg1
    have hcone_card : (Finset.univ \ Wset L).card = 1 := by
      rw [E19H4Analytic.card_sdiff_eq_sub_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW12eq]
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcone_card
    have huW : u ∉ Wset L := (Finset.mem_sdiff.mp (hu_eq ▸ Finset.mem_singleton_self u)).2
    have hWcov : ∀ v : Fin 13, v ≠ u → v ∈ Wset L := fun v hv => by
      by_contra hnv
      have : v ∈ Finset.univ \ Wset L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnv⟩
      rw [hu_eq, Finset.mem_singleton] at this; exact hv this
    exact close_double_full_cone L hsize hlin hcov h55 hle5 hno3 c3 hc3 u hW12eq huW hWcov c0 c1 hc01 hS0 hS1
  · have hPre := exists_initial_preValid4Match L hsize hlin hcov h55 hle5 hW12 c3 hc3 hReg1
    have hVal := exists_valid4Match_of_preValid L hsize hlin hcov h55 hle5 hW12 hno3 c3 hc3 hPre
    exact color_of_valid4Match_13 L hsize hlin hcov hW12 c3 hc3 hVal

end E19N13H1Proof

end

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 :=
  E19N13H1Proof.solve_H1
