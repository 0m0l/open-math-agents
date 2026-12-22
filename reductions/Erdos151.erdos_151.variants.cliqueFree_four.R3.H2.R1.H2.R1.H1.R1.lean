import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1

/-!
The 58-vertex boundary follows from KNS averaging and an edge-sharing
triangle estimate. The order-19 argument forces at least nine triangles
before averaging. The separate local deletion argument narrows the
remaining order regime and constrains triangle-supported neighbours.

The peeling and triangle-counting framework is adapted from @hkalodner's
merged parent, https://github.com/lefttosolve2/open-math-agents/pull/215332.
-/

/- Link and triangle-counting ingredients for the order-58 boundary.
Some auxiliary lemmas are adapted from the parent reduction by @hkalodner,
https://github.com/lefttosolve2/open-math-agents/pull/215332.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Erdos151Boundary

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

private lemma sum_filter_adj_even {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    Even (∑ v ∈ S, (S.filter (G.Adj v)).card) := by
  let P := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hcard : ∑ v ∈ S, (S.filter (G.Adj v)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_filter]
  rw [hcard]
  let P1 := P.filter (fun p => p.1.val < p.2.val)
  let P2 := P.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    omega
  have hunion : P1 ∪ P2 = P := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
      have hne : p.1.val ≠ p.2.val := fun h => hadj.ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hbij : P1.card = P2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨P2.card, rfl⟩

private lemma no_tri_of_adj_cliqueFree4 {m : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4) (v : Fin m) {S : Finset (Fin m)}
    (hS : ∀ x ∈ S, G.Adj v x) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  intro a ha b hb c hc ⟨hab, hac, hbc⟩
  have hva := hS a ha
  have hvb := hS b hb
  have hvc := hS c hc
  apply h4 {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [card_insert_of_notMem (by simp [hva.ne, hvb.ne, hvc.ne]),
      card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]

private lemma ramsey_4_1 {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : 1 ≤ S.card) :
    ∃ I ⊆ S, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact G.loopless.irrefl _

private lemma ramsey_4_2 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 4 ≤ S.card) :
    ∃ I ⊆ S, I.card = 2 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  apply h4 T
  refine ⟨?_, hTcard⟩
  intro a ha b hb hab
  by_contra hna
  have hsub : ({a, b} : Finset (Fin m)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hTS ha
    · exact hTS hb
  obtain ⟨x, hx, y, hy, hxy⟩ := hno {a, b} hsub (card_pair hab)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact G.loopless.irrefl _ hxy
  · exact hna hxy
  · exact hna hxy.symm
  · exact G.loopless.irrefl _ hxy

private lemma ramsey_3_3 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 6 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
  · have hM : 3 ≤ M.card := by omega
    by_cases hne : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hne
      have haM := mem_filter.mp ha
      have hbM := mem_filter.mp hb
      have hva : v ≠ a := (mem_erase.mp haM.1).1.symm
      have hvb : v ≠ b := (mem_erase.mp hbM.1).1.symm
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact mem_of_mem_erase haM.1
        · exact mem_of_mem_erase hbM.1
      · rw [card_insert_of_notMem (by simp [hva, hvb]), card_pair hab]
      · intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hxy
        · exact haM.2 hxy
        · exact hbM.2 hxy
        · exact haM.2 hxy.symm
        · exact G.loopless.irrefl _ hxy
        · exact hnab hxy
        · exact hbM.2 hxy.symm
        · exact hnab hxy.symm
        · exact G.loopless.irrefl _ hxy
    · push Not at hne
      obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hM
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
          ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
        exact ⟨a, ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase (mem_of_mem_erase hc),
          (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_of_mem_erase hc)).1.symm,
          (mem_erase.mp hc).1.symm⟩
      have haM := hTM ha; have hbM := hTM hb; have hcM := hTM hc
      exact (h3 a (mem_of_mem_erase (mem_filter.mp haM).1)
        b (mem_of_mem_erase (mem_filter.mp hbM).1)
        c (mem_of_mem_erase (mem_filter.mp hcM).1)
        ⟨hne a haM b hbM hab, hne a haM c hcM hac, hne b hbM c hcM hbc⟩).elim

private lemma ramsey_4_3 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, _, hN6⟩ := hdeg6
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN6
    exact ⟨I, hIN.trans (filter_subset _ _), hIcard, hIind⟩
  · push Not at hdeg6
    have hex : ∃ v ∈ S, 4 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg6 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := by
          intro v hv
          have hlt := hdeg6 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 45 := by
          rw [Finset.sum_congr rfl hall5, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM4⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_2 h4 M hM4
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_3_4 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hN4⟩ := hdeg4
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN4
    refine ⟨I, hIN.trans (filter_subset _ _), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a haN.1 b hbN.1 ⟨haN.2, hbN.2, hab⟩
  · push Not at hdeg4
    have hex : ∃ v ∈ S, 6 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg4 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := by
          intro v hv
          have hlt := hdeg4 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 27 := by
          rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM6⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_3 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM6
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 18 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN9 : 9 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_4 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN9
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM9 : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_3 h4 M hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
    (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    2 * (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card ^ 2 := by
  let d : Fin m → ℕ := fun a => (N.filter (G.Adj a)).card
  let E : ℕ := ∑ a ∈ N, d a
  by_cases hE0 : E = 0
  · simp only [E, d] at hE0 ⊢; omega
  have hpair : ∀ a ∈ N, ∀ b ∈ N.filter (G.Adj a), d a + d b ≤ N.card := by
    intro a ha b hb
    have hbN := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2
    have hdisj : Disjoint (N.filter (G.Adj a)) (N.filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact h3 a ha b hbN c (mem_filter.mp hca).1 ⟨hab, (mem_filter.mp hca).2, (mem_filter.mp hcb).2⟩
    have hunion : N.filter (G.Adj a) ∪ N.filter (G.Adj b) ⊆ N :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc d a + d b
        = (N.filter (G.Adj a) ∪ N.filter (G.Adj b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ N.card := Finset.card_le_card hunion
  have hsum_pair : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) ≤ E * N.card := by
    calc ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b)
        ≤ ∑ a ∈ N, ∑ _b ∈ N.filter (G.Adj a), N.card :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a ha b hb
      _ = ∑ a ∈ N, d a * N.card := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_const, smul_eq_mul]
      _ = E * N.card := by rw [← Finset.sum_mul]
  have hsum_eq : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) = 2 * ∑ a ∈ N, d a ^ 2 := by
    have h1 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d a = ∑ a ∈ N, d a ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, sq]
    have h2 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d b = ∑ a ∈ N, d a ^ 2 := by
      trans (∑ a ∈ N, ∑ b ∈ N, if G.Adj a b then d b else 0)
      · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have hsym : (∑ a ∈ N, if G.Adj a b then d b else 0) =
            ∑ a ∈ N.filter (G.Adj b), d b := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, h']
        rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, two_mul]
  have hcs : E ^ 2 ≤ N.card * ∑ a ∈ N, d a ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 =
        2 * (N.card : ℤ) * (∑ a ∈ N, (d a : ℤ) ^ 2) - 2 * (∑ a ∈ N, (d a : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    have hle : (∑ a ∈ N, (d a : ℤ)) ^ 2 ≤ (N.card : ℤ) * ∑ a ∈ N, (d a : ℤ) ^ 2 := by linarith
    exact_mod_cast hle
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos

private lemma sum_link_ordered_edges_eq_six_tri {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card =
    6 * (G.cliqueFinset 3).card := by
  let P := (univ ×ˢ univ ×ˢ univ : Finset (Fin m × Fin m × Fin m)).filter
    (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
  have hLHS : ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hwa : G.Adj w a
    · simp only [hwa, ↓reduceIte, true_and]
      rw [Finset.card_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hwb : G.Adj w b <;> by_cases hab : G.Adj a b <;> simp [hwb, hab]
    · simp [hwa]
  rw [hLHS]
  let f : Fin m × Fin m × Fin m → Finset (Fin m) := fun t => {t.1, t.2.1, t.2.2}
  have hf : ∀ t ∈ P, f t ∈ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := (mem_filter.mp ht).2
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [f, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h12
      · exact h13
      · exact h12.symm
      · exact absurd rfl hxy
      · exact h23
      · exact h13.symm
      · exact h23.symm
      · exact absurd rfl hxy
    · simp only [f]
      rw [card_insert_of_notMem (by simp [h12.ne, h13.ne]), card_pair h23.ne]
  have hfiber : ∀ T ∈ G.cliqueFinset 3, (P.filter (fun t => f t = T)).card = 6 := by
    intro T hT
    obtain ⟨hTcl, hTcard⟩ := mem_cliqueFinset_iff.mp hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :
        ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
      have hba : b ≠ a := (mem_erase.mp hb).1
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_of_mem_erase hc)).1
      refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hx' : x ∈ ((T.erase a).erase b).erase c := by
          simp only [mem_erase, mem_insert, mem_singleton, not_or] at hnot ⊢
          exact ⟨hnot.2.2, hnot.2.1, hnot.1, hx⟩
        have hpos : 0 < (((T.erase a).erase b).erase c).card := Finset.card_pos.mpr ⟨x, hx'⟩
        rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha, hTcard] at hpos
        omega
      · rw [card_insert_of_notMem (by simp [hba.symm, hca.symm]), card_pair hcb.symm, hTcard]
    have h_ab : G.Adj a b := hTcl (by simp) (by simp) hab
    have h_ac : G.Adj a c := hTcl (by simp) (by simp) hac
    have h_bc : G.Adj b c := hTcl (by simp) (by simp) hbc
    let S6 : Finset (Fin m × Fin m × Fin m) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hEq : P.filter (fun t => f t = {a, b, c}) = S6 := by
      ext ⟨x, y, z⟩
      simp only [S6, P, f, mem_filter, mem_product, mem_univ, true_and,
        mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, hset⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy.ne
        | exact absurd rfl hxz.ne
        | exact absurd rfl hyz.ne
        | simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨h_ab, h_ac, h_bc⟩, by ext u; simp⟩
        · exact ⟨⟨h_ac, h_ab, h_bc.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ab.symm, h_bc, h_ac⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc, h_ab.symm, h_ac.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ac.symm, h_bc.symm, h_ab⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc.symm, h_ac.symm, h_ab.symm⟩, by ext u; simp; tauto⟩
    rw [hEq]
    simp only [S6]
    rw [card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
      card_pair (by simp [hab])]
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma ramsey_3_5 {m : ℕ} {G : SimpleGraph (Fin m)}
    (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 14 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN5 : 5 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN5
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have ha' := mem_filter.mp (hIN ha)
    have hb' := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase ha'.1) b (mem_of_mem_erase hb'.1) ⟨ha'.2, hb'.2, hab⟩
  · have hM9 : 9 ≤ M.card := by omega
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_4 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_5 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 32 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN14 : 14 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_5 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN14
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM18 : 18 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_4 h4 M hM18
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma sum_twoS_lower {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4) :
    36 * (G.cliqueFinset 3).card ≤
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      12 * ∑ w : Fin m, (univ.filter (G.Adj w)).card := by
  let C : Fin m → Fin m → Finset (Fin m) := fun a b =>
    univ.filter (fun w => G.Adj w a ∧ G.Adj w b)
  have hsum_eq :
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1) := by
    have hL2 :
        (∑ w : Fin m,
          let N := univ.filter (G.Adj w)
          ∑ z ∈ (univ.erase w) \ N,
            ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ z : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      dsimp only
      have hRz : (univ.erase w) \ (univ.filter (G.Adj w)) =
          univ.filter (fun z => z ≠ w ∧ ¬ G.Adj w z) := by
        ext z; simp
      rw [hRz, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro z _
      have hNa : (univ.filter (G.Adj w)).filter (G.Adj z) =
          univ.filter (fun a => G.Adj w a ∧ G.Adj z a) := by
        ext a; simp
      rw [hNa, Finset.sum_filter]
      by_cases hz : z ≠ w ∧ ¬ G.Adj w z
      · rw [if_pos hz]
        apply Finset.sum_congr rfl; intro a _
        by_cases ha : G.Adj w a ∧ G.Adj z a
        · rw [if_pos ha, Finset.card_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro b _
          by_cases hwbz : G.Adj w b ∧ G.Adj z b
          · rw [if_pos hwbz]
            by_cases hab : G.Adj a b
            · rw [if_pos hab, if_pos ⟨hz.1, ha.1, ha.2, hwbz.1, hwbz.2, hab⟩]
            · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2.2.2.2
          · rw [if_neg hwbz, if_neg]; intro h; exact hwbz ⟨h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg ha]
          symm; apply Finset.sum_eq_zero; intro b _
          rw [if_neg]; intro h; exact ha ⟨h.2.1, h.2.2.1⟩
      · rw [if_neg hz]
        symm; apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        rw [if_neg]; intro h
        apply hz
        refine ⟨h.1, fun hwz => ?_⟩
        exact no_tri_of_adj_cliqueFree4 h4 w (S := univ.filter (G.Adj w))
          (fun x hx => (mem_filter.mp hx).2)
          z (mem_filter.mpr ⟨mem_univ _, hwz⟩)
          a (mem_filter.mpr ⟨mem_univ _, h.2.1⟩)
          b (mem_filter.mpr ⟨mem_univ _, h.2.2.2.1⟩)
          ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have hR2 :
        (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1)) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m, ∑ z : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab]
        have hcc : (C a b).card * ((C a b).card - 1) =
            ∑ w ∈ C a b, ((C a b).erase w).card := by
          trans ∑ _w ∈ C a b, ((C a b).card - 1)
          · rw [Finset.sum_const, smul_eq_mul]
          · apply Finset.sum_congr rfl; intro w hw
            rw [card_erase_of_mem hw]
        rw [hcc, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        by_cases hw : G.Adj w a ∧ G.Adj w b
        · rw [if_pos hw]
          have her : ((C a b).erase w).card =
              ∑ z : Fin m, if (z ≠ w ∧ G.Adj z a ∧ G.Adj z b) then 1 else 0 := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext z; simp [C]
          rw [her]
          apply Finset.sum_congr rfl; intro z _
          by_cases hz : z ≠ w ∧ G.Adj z a ∧ G.Adj z b
          · rw [if_pos hz, if_pos ⟨hz.1, hw.1, hz.2.1, hw.2, hz.2.2, hab⟩]
          · rw [if_neg hz, if_neg]; intro h; exact hz ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg hw]
          symm; apply Finset.sum_eq_zero; intro z _
          rw [if_neg]; intro h; exact hw ⟨h.2.1, h.2.2.2.1⟩
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        apply Finset.sum_eq_zero; intro z _
        rw [if_neg]; intro h; exact hab h.2.2.2.2.2
    rw [hL2, hR2]
    -- Swap (w, z, a, b) to (a, b, w, z)
    trans ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ z : Fin m,
        if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
  have hsum_c :
      (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) = 6 * (G.cliqueFinset 3).card := by
    rw [← sum_link_ordered_edges_eq_six_tri G]
    have h1 : (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab, Finset.card_filter]
        apply Finset.sum_congr rfl; intro w _
        simp [hab]
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        simp [hab]
    have h2 : (∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
          ((univ.filter (G.Adj w)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      by_cases hwa : G.Adj w a
      · rw [if_pos hwa, Finset.card_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b _
        by_cases hwb : G.Adj w b
        · rw [if_pos hwb]
          by_cases hab : G.Adj a b
          · rw [if_pos hab, if_pos ⟨hwa, hwb, hab⟩]
          · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2
        · rw [if_neg hwb, if_neg]; intro h; exact hwb h.2.1
      · rw [if_neg hwa]
        symm; apply Finset.sum_eq_zero; intro b _
        simp [hwa]
    rw [h1, h2]
    trans ∑ a : Fin m, ∑ w : Fin m, ∑ b : Fin m,
        if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hpt : ∀ c : ℕ, 6 * c ≤ c * (c - 1) + 12 := by
    intro c
    rcases le_or_gt c 3 with h | h
    · interval_cases c <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 4 := ⟨c - 4, by omega⟩
      have hsub : k + 4 - 1 = k + 3 := by omega
      rw [hsub]
      nlinarith
  have hagg :
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), 6 * (C a b).card ≤
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), ((C a b).card * ((C a b).card - 1) + 12) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt (C a b).card
  simp_rw [← Finset.mul_sum] at hagg
  rw [hsum_c] at hagg
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 12] at hagg
  rw [← Finset.mul_sum, ← hsum_eq] at hagg
  omega

private lemma local_peeling_setup {m : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 12)
    (halpha : ∀ U : Finset (Fin m), U.card = 13 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let k : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
    let twoE : Fin m → ℕ := fun z =>
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    let A := R.filter (fun z => 0 < twoE z)
    (2 * twoT ≤ N.card * N.card) ∧
    (Even twoT) ∧
    (∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z) ∧
    (Even (∑ z ∈ R, twoE z)) ∧
    ((∑ z ∈ R, k z) + twoT ≤ 11 * N.card) ∧
    (∀ z ∈ A, 2 ≤ k z) ∧
    (∀ z ∈ R, 2 * twoE z ≤ k z * k z) ∧
    (∀ z ∈ R, twoE z ≤ twoT) ∧
    (∀ z ∈ R, Even (twoE z)) ∧
    (∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
        ∃ I ⊆ S, I.card = 13 - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4) := by
  intro N R twoT k twoE A
  have hN3 := no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2)
  have hMantelT : 2 * twoT ≤ N.card * N.card := by
    simpa [sq] using mantel_ordered_edges G N hN3
  have hEvenT : Even twoT := sum_filter_adj_even G N
  have htwoS_eq : ∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z := by
    symm
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro z hz hnotA
    have : ¬ 0 < twoE z := fun hpos => hnotA (mem_filter.mpr ⟨hz, hpos⟩)
    omega
  have hEvenE : ∀ z ∈ R, Even (twoE z) := fun z _ => sum_filter_adj_even G (N.filter (G.Adj z))
  have hEvenS : Even (∑ z ∈ R, twoE z) := by
    have : ∀ s : Finset (Fin m), (∀ z ∈ s, Even (twoE z)) → Even (∑ z ∈ s, twoE z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx]
        exact (hs x (mem_insert_self x s)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
    exact this R hEvenE
  have hsum_k : (∑ z ∈ R, k z) + twoT ≤ 11 * N.card := by
    have hcross : ∑ z ∈ R, k z = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
      simp_rw [k, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro z _
      by_cases h : G.Adj z a
      · simp [h, h.symm]
      · have h' : ¬ G.Adj a z := fun hau => h hau.symm
        simp [h, h']
    rw [hcross, ← Finset.sum_add_distrib]
    calc ∑ a ∈ N, ((R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card)
        ≤ ∑ _a ∈ N, 11 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hwa : G.Adj w a := (mem_filter.mp ha).2
          have hNR : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
            Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left
          have hw_not : w ∉ (R.filter (G.Adj a)) ∪ (N.filter (G.Adj a)) := by
            simp [R, N]
          have hsub : insert w ((R.filter (G.Adj a)) ∪ (N.filter (G.Adj a))) ⊆
              univ.filter (G.Adj a) := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
            · rcases mem_union.mp hx' with hxR | hxN
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxR).2⟩
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxN).2⟩
          have hcard := Finset.card_le_card hsub
          rw [card_insert_of_notMem hw_not, card_union_of_disjoint hNR] at hcard
          have hd := hdeg a
          omega
      _ = 11 * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hA2 : ∀ z ∈ A, 2 ≤ k z := by
    intro z hz
    have hpos : 0 < twoE z := (mem_filter.mp hz).2
    have hex : ∃ a ∈ N.filter (G.Adj z), 0 < ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
      by_contra hall
      push Not at hall
      have h0 : twoE z = 0 := Finset.sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (hall a ha)
      omega
    obtain ⟨a, ha, hpos2⟩ := hex
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
    have hab : G.Adj a b := (mem_filter.mp hb).2
    have hb' : b ∈ N.filter (G.Adj z) := (mem_filter.mp hb).1
    have hpair : ({a, b} : Finset (Fin m)) ⊆ N.filter (G.Adj z) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({a, b} : Finset (Fin m)).card := (card_pair hab.ne).symm
      _ ≤ k z := Finset.card_le_card hpair
  have hMantelE : ∀ z ∈ R, 2 * twoE z ≤ k z * k z := fun z _ => by
    simpa [sq] using mantel_ordered_edges G (N.filter (G.Adj z))
      (fun a ha b hb c hc => hN3 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1)
  have hEleT : ∀ z ∈ R, twoE z ≤ twoT := by
    intro z _
    calc twoE z
        ≤ ∑ a ∈ N.filter (G.Adj z), (N.filter (G.Adj a)).card :=
          Finset.sum_le_sum fun a _ => Finset.card_le_card (filter_subset_filter _ (filter_subset _ _))
      _ ≤ twoT := Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hRam : ∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = 13 - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4 := by
    intro r4 hram
    have hRcard : R.card + N.card + 1 = m := by
      have hsub : N ⊆ univ.erase w := fun x hx =>
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, mem_univ x⟩
      have h1 : R.card = (univ.erase w).card - N.card := card_sdiff_of_subset hsub
      have h2 : (univ.erase w).card = m - 1 := by simp [card_erase_of_mem]
      have h3 : 1 ≤ m := by have := w.isLt; omega
      have h4' : N.card ≤ m - 1 := by have := Finset.card_le_card hsub; omega
      omega
    have hRA : (R \ A).card < r4 := by
      by_contra hge
      push Not at hge
      obtain ⟨I, hIRA, hIcard, hIind⟩ := hram (R \ A) hge
      have hNI_disj : Disjoint N I :=
        Disjoint.mono_right (hIRA.trans sdiff_subset) disjoint_sdiff_self_right
      have hUcard : (N ∪ I).card = 13 := by
        rw [card_union_of_disjoint hNI_disj, hIcard]
        have hNw : N.card ≤ 12 := hdeg w
        omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha (N ∪ I) hUcard
      have hcontra : ∀ u ∈ I, ∀ x ∈ N, ∀ y ∈ N, G.Adj x y → G.Adj u x → G.Adj u y → False := by
        intro u huI x hxN y hyN hxy hux huy
        have huR := (mem_sdiff.mp (hIRA huI)).1
        have hunotA := (mem_sdiff.mp (hIRA huI)).2
        apply hunotA
        refine mem_filter.mpr ⟨huR, ?_⟩
        have hpos1 : 1 ≤ ((N.filter (G.Adj u)).filter (G.Adj x)).card :=
          Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hyN, huy⟩, hxy⟩⟩
        have hle := Finset.single_le_sum (f := fun a => ((N.filter (G.Adj u)).filter (G.Adj a)).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hxN, hux⟩)
        change 0 < ∑ a ∈ N.filter (G.Adj u), ((N.filter (G.Adj u)).filter (G.Adj a)).card
        omega
      rcases mem_union.mp ha with haN | haI <;>
      rcases mem_union.mp hb with hbN | hbI <;>
      rcases mem_union.mp hc with hcN | hcI
      · exact hN3 a haN b hbN c hcN ⟨hab, hac, hbc⟩
      · exact hcontra c hcI a haN b hbN hab hac.symm hbc.symm
      · exact hcontra b hbI a haN c hcN hac hab.symm hbc
      · exact hIind b hbI c hcI hbc
      · exact hcontra a haI b hbN c hcN hbc hab hac
      · exact hIind a haI c hcI hac
      · exact hIind a haI b hbI hab
      · exact hIind a haI b hbI hab
    have hAs : A ⊆ R := filter_subset _ _
    have hsd : (R \ A).card = R.card - A.card := card_sdiff_of_subset hAs
    have hAle : A.card ≤ R.card := Finset.card_le_card hAs
    omega
  exact ⟨hMantelT, hEvenT, htwoS_eq, hEvenS, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩

private lemma tri_k4free_19_13 (G : SimpleGraph (Fin 19))
    (h4 : G.CliqueFree 4)
    (halpha : ∀ U : Finset (Fin 19), U.card = 13 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :
    9 ≤ ((univ.powersetCard 3).filter (fun t => G.IsNClique 3 t)).card := by
  let E := (univ.powersetCard 3).filter (fun t => G.IsNClique 3 t)
  change 9 ≤ E.card
  by_contra hlt
  push Not at hlt
  have hE8 : E.card ≤ 8 := by omega
  have hE3 : ∀ T ∈ E, T.card = 3 := fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2
  have hEcl : ∀ T ∈ E, G.IsNClique 3 T := fun T hT => (mem_filter.mp hT).2
  -- No transversal of E has size <= 6
  have hno_trans : ∀ X : Finset (Fin 19), X.card ≤ 6 →
      (∀ T ∈ E, ∃ x ∈ X, x ∈ T) → False := by
    intro X hX6 hhit
    have hcomp : 13 ≤ (univ \ X).card := by
      rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin]; omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcomp
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha U hUcard
    have hTmem : ({a, b, c} : Finset (Fin 19)) ∈ E := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]
      · refine ⟨?_, by rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]⟩
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
    obtain ⟨x, hxX, hxT⟩ := hhit {a, b, c} hTmem
    have hxU : x ∈ U := by
      simp only [mem_insert, mem_singleton] at hxT
      rcases hxT with rfl | rfl | rfl <;> assumption
    exact (mem_sdiff.mp (hUsub hxU)).2 hxX
  -- Helper: any subset F of E can be hit by a set of size <= F.card
  have hhit_sub : ∀ F : Finset (Finset (Fin 19)), F ⊆ E →
      ∃ Y : Finset (Fin 19), Y.card ≤ F.card ∧ ∀ T ∈ F, ∃ y ∈ Y, y ∈ T := by
    intro F hFE
    induction F using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | @insert T F hTF ih =>
      obtain ⟨Y, hYc, hYhit⟩ := ih (subset_trans (subset_insert T F) hFE)
      have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hE3 T (hFE (mem_insert_self T F))]; omega)
      obtain ⟨t, ht⟩ := hTne
      refine ⟨insert t Y, (card_insert_le t Y).trans (by rw [card_insert_of_notMem hTF]; omega), ?_⟩
      intro S hS
      rcases mem_insert.mp hS with rfl | hSF
      · exact ⟨t, mem_insert_self t Y, ht⟩
      · obtain ⟨y, hyY, hyS⟩ := hYhit S hSF
        exact ⟨y, mem_insert_of_mem hyY, hyS⟩
  -- Fact A: every vertex lies in at most 2 triangles
  have hdeg2 : ∀ v : Fin 19, (E.filter (fun T => v ∈ T)).card ≤ 2 := by
    intro v
    by_contra h3
    push Not at h3
    have hrem : (E.filter (fun T => v ∉ T)).card ≤ 5 := by
      have := card_filter_add_not E (fun T => v ∈ T)
      omega
    obtain ⟨Y, hYc, hYhit⟩ := hhit_sub (E.filter (fun T => v ∉ T)) (filter_subset _ _)
    refine hno_trans (insert v Y) ((card_insert_le v Y).trans (by omega)) ?_
    intro T hT
    by_cases hvT : v ∈ T
    · exact ⟨v, mem_insert_self v Y, hvT⟩
    · obtain ⟨y, hyY, hyT⟩ := hYhit T (mem_filter.mpr ⟨hT, hvT⟩)
      exact ⟨y, mem_insert_of_mem hyY, hyT⟩
  -- Fact B: any two vertices hit at most 3 triangles combined
  have hpair3 : ∀ u v : Fin 19, (E.filter (fun T => u ∈ T ∨ v ∈ T)).card ≤ 3 := by
    intro u v
    by_contra h4'
    push Not at h4'
    have hrem : (E.filter (fun T => ¬ (u ∈ T ∨ v ∈ T))).card ≤ 4 := by
      have := card_filter_add_not E (fun T => u ∈ T ∨ v ∈ T)
      omega
    obtain ⟨Y, hYc, hYhit⟩ := hhit_sub (E.filter (fun T => ¬ (u ∈ T ∨ v ∈ T))) (filter_subset _ _)
    refine hno_trans (insert u (insert v Y))
      ((card_insert_le u _).trans (by have := card_insert_le v Y; omega)) ?_
    intro T hT
    by_cases huv : u ∈ T ∨ v ∈ T
    · rcases huv with huT | hvT
      · exact ⟨u, mem_insert_self u _, huT⟩
      · exact ⟨v, mem_insert_of_mem (mem_insert_self v Y), hvT⟩
    · obtain ⟨y, hyY, hyT⟩ := hYhit T (mem_filter.mpr ⟨hT, huv⟩)
      exact ⟨y, mem_insert_of_mem (mem_insert_of_mem hyY), hyT⟩
  -- E.card >= 7
  have hE7 : 7 ≤ E.card := by
    by_contra hle6
    obtain ⟨Y, hYc, hYhit⟩ := hhit_sub E Subset.rfl
    exact hno_trans Y (by omega) hYhit
  -- Some vertex v1 lies in 2 triangles
  have hex_v1 : ∃ v1 : Fin 19, (E.filter (fun T => v1 ∈ T)).card = 2 := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ v : Fin 19, (E.filter (fun T => v ∈ T)).card ≤ 1 := by
      intro v; have := hdeg2 v; have := hall v; omega
    have hsum1 : ∑ v : Fin 19, (E.filter (fun T => v ∈ T)).card ≤ 19 := by
      calc _ ≤ ∑ _v : Fin 19, 1 := Finset.sum_le_sum fun v _ => hle1 v
        _ = 19 := by simp
    have hsum2 : ∑ v : Fin 19, (E.filter (fun T => v ∈ T)).card = 3 * E.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ T ∈ E, ∑ v : Fin 19, (if v ∈ T then 1 else 0)
          = ∑ T ∈ E, T.card := by
            apply Finset.sum_congr rfl; intro T _
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ _T ∈ E, 3 := Finset.sum_congr rfl fun T hT => hE3 T hT
        _ = 3 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨v1, hv1_deg⟩ := hex_v1
  set E1 := E.filter (fun T => v1 ∈ T)
  set E' := E.filter (fun T => v1 ∉ T)
  have hE'card : E'.card = 6 := by
    have hsum : E1.card + E'.card = E.card := card_filter_add_not E (fun T => v1 ∈ T)
    have hge6 : 6 ≤ E'.card := by
      by_contra hle5
      obtain ⟨Y, hYc, hYhit⟩ := hhit_sub E' (filter_subset _ _)
      refine hno_trans (insert v1 Y) ((card_insert_le v1 Y).trans (by omega)) ?_
      intro T hT
      by_cases hv : v1 ∈ T
      · exact ⟨v1, mem_insert_self v1 Y, hv⟩
      · obtain ⟨y, hyY, hyT⟩ := hYhit T (mem_filter.mpr ⟨hT, hv⟩)
        exact ⟨y, mem_insert_of_mem hyY, hyT⟩
    omega
  -- Triangles in E' are pairwise disjoint
  have hE'disj : (E' : Set (Finset (Fin 19))).PairwiseDisjoint id := by
    intro U1 hU1 U2 hU2 hne
    change Disjoint U1 U2
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hsub : E1 ∪ {U1, U2} ⊆ E.filter (fun T => v1 ∈ T ∨ v ∈ T) := by
      intro T hT
      rcases mem_union.mp hT with hT1 | hT2
      · exact mem_filter.mpr ⟨(mem_filter.mp hT1).1, Or.inl (mem_filter.mp hT1).2⟩
      · simp only [mem_insert, mem_singleton] at hT2
        rcases hT2 with rfl | rfl
        · exact mem_filter.mpr ⟨(mem_filter.mp hU1).1, Or.inr hv1⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hU2).1, Or.inr hv2⟩
    have hdisj12 : Disjoint E1 {U1, U2} := by
      rw [Finset.disjoint_right]
      intro T hT hT1
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl
      · exact (mem_filter.mp hU1).2 (mem_filter.mp hT1).2
      · exact (mem_filter.mp hU2).2 (mem_filter.mp hT1).2
    have hcard := Finset.card_le_card hsub
    rw [card_union_of_disjoint hdisj12, card_pair hne] at hcard
    have := hpair3 v1 v
    omega
  -- V' = biUnion of E' has size 18 and v1 ∉ V'
  let V' : Finset (Fin 19) := E'.biUnion id
  have hV'card : V'.card = 18 := by
    rw [Finset.card_biUnion hE'disj]
    calc ∑ U ∈ E', U.card = ∑ _U ∈ E', 3 := Finset.sum_congr rfl fun U hU => hE3 U (mem_filter.mp hU).1
      _ = 18 := by rw [Finset.sum_const, smul_eq_mul, hE'card]
  have hv1_notV' : v1 ∉ V' := by
    intro h
    obtain ⟨U, hU, hvU⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hU).2 hvU
  have hall : insert v1 V' = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin,card_insert_of_notMem hv1_notV',hV'card]
  have hcover (x : Fin 19) (hx : x ≠ v1) : x ∈ V' := by
    have hx' : x ∈ insert v1 V' := hall.symm ▸ mem_univ x
    exact (mem_insert.mp hx').resolve_left hx
  -- Get the two triangles T1 ≠ T2 in E1
  obtain ⟨T1, T2, hT12, hE1_eq⟩ := Finset.card_eq_two.mp hv1_deg
  have hT1E : T1 ∈ E := (mem_filter.mp (by rw [hE1_eq]; exact mem_insert_self T1 {T2} : T1 ∈ E1)).1
  have hT2E : T2 ∈ E := (mem_filter.mp (by rw [hE1_eq]; exact mem_insert_of_mem (mem_singleton_self T2) : T2 ∈ E1)).1
  have hv1T1 : v1 ∈ T1 := (mem_filter.mp (by rw [hE1_eq]; exact mem_insert_self T1 {T2} : T1 ∈ E1)).2
  have hv1T2 : v1 ∈ T2 := (mem_filter.mp (by rw [hE1_eq]; exact mem_insert_of_mem (mem_singleton_self T2) : T2 ∈ E1)).2
  -- No two distinct U1 ≠ U2 in E' can meet T1.erase v1 and T2.erase v1 respectively
  have hsameU : ∀ x ∈ T1.erase v1, ∀ U1 ∈ E', x ∈ U1 →
      ∀ y ∈ T2.erase v1, ∀ U2 ∈ E', y ∈ U2 → U1 = U2 := by
    intro x hx1 U1 hU1 hxU1 y hy2 U2 hU2 hyU2
    by_contra hUne
    have hxy : x ≠ y := by
      intro h; subst h
      exact Finset.disjoint_left.mp (hE'disj hU1 hU2 hUne) hxU1 hyU2
    have hT1neU1 : T1 ≠ U1 := fun h => (mem_filter.mp hU1).2 (h ▸ hv1T1)
    have hT1neU2 : T1 ≠ U2 := fun h => (mem_filter.mp hU2).2 (h ▸ hv1T1)
    have hT2neU1 : T2 ≠ U1 := fun h => (mem_filter.mp hU1).2 (h ▸ hv1T2)
    have hT2neU2 : T2 ≠ U2 := fun h => (mem_filter.mp hU2).2 (h ▸ hv1T2)
    have hsub : ({T1, T2, U1, U2} : Finset (Finset (Fin 19))) ⊆
        E.filter (fun T => x ∈ T ∨ y ∈ T) := by
      intro T hT
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hT1E, Or.inl (mem_of_mem_erase hx1)⟩
      · exact mem_filter.mpr ⟨hT2E, Or.inr (mem_of_mem_erase hy2)⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hU1).1, Or.inl hxU1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hU2).1, Or.inr hyU2⟩
    have hcard4 : ({T1, T2, U1, U2} : Finset (Finset (Fin 19))).card = 4 := by
      rw [card_insert_of_notMem (by simp [hT12, hT1neU1, hT1neU2]),
          card_insert_of_notMem (by simp [hT2neU1, hT2neU2]),
          card_pair hUne]
    have hle := Finset.card_le_card hsub
    have := hpair3 x y
    omega
  -- Both T1.erase v1 and T2.erase v1 have size 2, so each has a vertex in V'
  have hT1e : (T1.erase v1).card = 2 := by rw [card_erase_of_mem hv1T1, hE3 T1 hT1E]
  have hT2e : (T2.erase v1).card = 2 := by rw [card_erase_of_mem hv1T2, hE3 T2 hT2E]
  obtain ⟨x1,hx1⟩ := Finset.card_pos.mp (by omega : 0 < (T1.erase v1).card)
  have hx1V := hcover x1 (mem_erase.mp hx1).1
  obtain ⟨U,hU,hx1U⟩ := mem_biUnion.mp hx1V
  obtain ⟨y1,hy1⟩ := Finset.card_pos.mp (by omega : 0 < (T2.erase v1).card)
  have hy1V := hcover y1 (mem_erase.mp hy1).1
  obtain ⟨U',hU',hy1U'⟩ := mem_biUnion.mp hy1V
  have hUU' : U=U' := hsameU x1 hx1 U hU hx1U y1 hy1 U' hU' hy1U'
  subst U'
  have hT1sub' : T1.erase v1 ⊆ U := by
    intro z hz
    obtain ⟨V,hV,hzV⟩ := mem_biUnion.mp (hcover z (mem_erase.mp hz).1)
    have eq := hsameU z hz V hV hzV y1 hy1 U hU hy1U'
    rwa [← eq]
  have hT2sub' : T2.erase v1 ⊆ U := by
    intro z hz
    obtain ⟨V,hV,hzV⟩ := mem_biUnion.mp (hcover z (mem_erase.mp hz).1)
    have eq := hsameU x1 hx1 U hU hx1U z hz V hV hzV
    rwa [eq]
  -- Helper: if U ⊆ (T1.erase v1) ∪ (T2.erase v1), then insert v1 U is a K_4!
  have hnoK4 : ¬ U ⊆ (T1.erase v1) ∪ (T2.erase v1) := by
    intro hUsub
    have hv1U : v1 ∉ U := (mem_filter.mp hU).2
    apply h4 (insert v1 U)
    refine ⟨?_, by rw [card_insert_of_notMem hv1U, hE3 U (mem_filter.mp hU).1]⟩
    intro a ha b hb hab
    simp only [coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    have hadj_v1 : ∀ z ∈ U, G.Adj v1 z := by
      intro z hz
      rcases mem_union.mp (hUsub hz) with hz1 | hz2
      · exact (hEcl T1 hT1E).1 hv1T1 (mem_of_mem_erase hz1) (mem_erase.mp hz1).1.symm
      · exact (hEcl T2 hT2E).1 hv1T2 (mem_of_mem_erase hz2) (mem_erase.mp hz2).1.symm
    rcases ha with rfl | haU <;> rcases hb with rfl | hbU
    · exact absurd rfl hab
    · exact hadj_v1 b hbU
    · exact (hadj_v1 a haU).symm
    · exact (hEcl U (mem_filter.mp hU).1).1 haU hbU hab
  have hsubU : (T1.erase v1) ∪ (T2.erase v1) ⊆ U := union_subset hT1sub' hT2sub'
  have hne : T1.erase v1 ≠ T2.erase v1 := by
    intro h
    apply hT12
    rw [← insert_erase hv1T1, ← insert_erase hv1T2, h]
  have h3le : 3 ≤ ((T1.erase v1) ∪ (T2.erase v1)).card := by
    by_contra hlt3
    have hle2 : ((T1.erase v1) ∪ (T2.erase v1)).card ≤ 2 := by omega
    have h1 : T1.erase v1 = (T1.erase v1) ∪ (T2.erase v1) :=
      Finset.eq_of_subset_of_card_le subset_union_left (by omega)
    have h2 : T2.erase v1 = (T1.erase v1) ∪ (T2.erase v1) :=
      Finset.eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (h1.trans h2.symm)
  have hEqU : (T1.erase v1) ∪ (T2.erase v1) = U :=
    Finset.eq_of_subset_of_card_le hsubU (by rw [hE3 U (mem_filter.mp hU).1]; omega)
  exact hnoK4 (hEqU ▸ Subset.rfl)

private lemma kns_step {n : ℕ} (_hn : 4 ≤ n) (E : Finset (Finset (Fin n)))
    (hE3 : ∀ T ∈ E, T.card = 3) (b : ℕ)
    (hsub : ∀ v : Fin n, b ≤ (E.filter (fun T => v ∉ T)).card) :
    n * b ≤ (n - 3) * E.card := by
  have h1 : n * b ≤ ∑ v : Fin n, (E.filter (fun T => v ∉ T)).card := by
    calc n * b = ∑ _v : Fin n, b := by simp
      _ ≤ ∑ v : Fin n, (E.filter (fun T => v ∉ T)).card := Finset.sum_le_sum fun v _ => hsub v
  have h2 : ∑ v : Fin n, (E.filter (fun T => v ∉ T)).card = (n - 3) * E.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ T ∈ E, ∑ v : Fin n, (if v ∉ T then 1 else 0)
        = ∑ T ∈ E, (univ \ T).card := by
          apply Finset.sum_congr rfl; intro T _
          rw [← Finset.card_filter]
          congr 1; ext v; simp
      _ = ∑ _T ∈ E, (n - 3) := by
          apply Finset.sum_congr rfl; intro T hT
          rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hE3 T hT]
      _ = (n - 3) * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega




private def minimumHits (d : ℕ) : ℕ :=
  match d with | 8 => 18 | 9 => 31 | 10 => 39 | 11 => 43 | 12 => 45 | _ => 0
private def slope (t : ℕ) : ℕ :=
  if t ≤ 3 then 1 else
  if t ≤ 6 then 2 else
  if t ≤ 11 then 3 else
  if t ≤ 22 then 4 else
  if t ≤ 37 then 5 else
  if t ≤ 56 then 6 else 7

private theorem point_fin : ∀ (t : Fin 73) (k : Fin 13), 2 ≤ k.val →
    min t.val (2*(k.val*k.val/4)) + 2*(slope t.val-1) ≤ slope t.val*k.val := by
  decide +kernel

theorem point_bound (t k e : ℕ) (ht : t ≤ 72) (hk : k ≤ 12) (hk2 : 2≤k)
    (he1 : e≤t) (he2 : 2*e≤k*k) (even : Even e) :
    e+2*(slope t-1) ≤ slope t*k := by
  have he : e≤2*(k*k/4) := by
    obtain ⟨a,ha⟩ := even
    omega
  exact (Nat.add_le_add_right (le_min he1 he) _).trans
    (point_fin ⟨t,by omega⟩ ⟨k,by omega⟩ hk2)

private theorem budget_fin : ∀ (d : Fin 13) (t : Fin 73), 8 ≤ d.val → Even t.val →
    2*t.val≤d.val*d.val → 2*minimumHits d.val + t.val ≤ 11*d.val →
    5*t.val+(slope t.val*(11*d.val-t.val)-2*(slope t.val-1)*minimumHits d.val)+12*d.val ≤ 448 := by
  decide +kernel

theorem budget_bound (d t s A : ℕ) (hd : d≤12) (hd8 : 8≤d)
    (hm : 2*t≤d*d) (hEven : Even t) (ha : minimumHits d≤A)
    (hB : 2*A+t≤11*d)
    (hS : s+2*(slope t-1)*A ≤ slope t*(11*d-t)) :
    5*t+s+12*d ≤ 448 := by
  have ht : t≤72 := by nlinarith
  have hA := Nat.mul_le_mul_left (2*(slope t-1)) ha
  have hBmin : 2*minimumHits d+t≤11*d := by omega
  have hs : s ≤ slope t*(11*d-t)-2*(slope t-1)*minimumHits d := by omega
  exact (Nat.add_le_add_right (Nat.add_le_add_left hs _) _).trans
    (budget_fin ⟨d,by omega⟩ ⟨t,by omega⟩ hd8 hEven hm hBmin)


private lemma kns_ge_398 (G : SimpleGraph (Fin 58))
    (h4 : G.CliqueFree 4)
    (halpha : ∀ U : Finset (Fin 58), U.card = 13 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :
    398 ≤ ((univ.powersetCard 3).filter (fun t => G.IsNClique 3 t)).card := by
  let kns : ℕ → ℕ := Nat.rec 9 (fun j b => ((20 + j) * b + (16 + j)) / (17 + j))
  have hind : ∀ j : ℕ, ∀ H : SimpleGraph (Fin (19 + j)),
      H.CliqueFree 4 →
      (∀ U : Finset (Fin (19 + j)), U.card = 13 →
        ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) →
      kns j ≤ ((univ.powersetCard 3).filter (fun t => H.IsNClique 3 t)).card := by
    intro j
    induction j with
    | zero =>
      intro H hH4 hHalpha
      exact tri_k4free_19_13 H hH4 hHalpha
    | succ j ih =>
      intro H hH4 hHalpha
      let E := (univ.powersetCard 3).filter (fun t => H.IsNClique 3 t)
      have hE3 : ∀ T ∈ E, T.card = 3 := fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2
      have hsub : ∀ v : Fin (19 + (j + 1)), kns j ≤ (E.filter (fun T => v ∉ T)).card := by
        intro v
        let e : Fin (19 + j) ↪ Fin (19 + (j + 1)) := v.succAboveEmb
        let H' : SimpleGraph (Fin (19 + j)) :=
          { Adj := fun i k => H.Adj (e i) (e k)
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun i h => H.loopless.irrefl (e i) h⟩ }
        have hH'4 : H'.CliqueFree 4 := by
          intro T hT
          apply hH4 (T.map e)
          refine ⟨?_, by rw [card_map, hT.2]⟩
          intro x hx y hy hxy
          simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, rfl⟩ := hy
          exact hT.1 ha hb (fun h => hxy (congrArg e h))
        have hH'alpha : ∀ U : Finset (Fin (19 + j)), U.card = 13 →
            ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, H'.Adj a b ∧ H'.Adj a c ∧ H'.Adj b c := by
          intro U hUc
          obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := hHalpha (U.map e) (by rw [card_map, hUc])
          obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
          obtain ⟨c, hc, rfl⟩ := mem_map.mp hz
          exact ⟨a, ha, b, hb, c, hc, hxy, hxz, hyz⟩
        have hbase := ih H' hH'4 hH'alpha
        let E' := (univ.powersetCard 3).filter (fun t => H'.IsNClique 3 t)
        have hmap_sub : E'.image (fun T => T.map e) ⊆ E.filter (fun T => v ∉ T) := by
          intro S hS
          obtain ⟨T, hT, rfl⟩ := mem_image.mp hS
          have hTcl := (mem_filter.mp hT).2
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, hTcl.2]⟩,
            ⟨?_, by rw [card_map, hTcl.2]⟩⟩, ?_⟩
          · intro x hx y hy hxy
            simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
            obtain ⟨a, ha, rfl⟩ := hx
            obtain ⟨b, hb, rfl⟩ := hy
            exact hTcl.1 ha hb (fun h => hxy (congrArg e h))
          · intro hv
            obtain ⟨a, _, ha⟩ := mem_map.mp hv
            exact Fin.succAbove_ne v a ha
        have hinj : Set.InjOn (fun T : Finset (Fin (19 + j)) => T.map e) (E' : Set _) :=
          fun _ _ _ _ hEq => Finset.map_injective e hEq
        have hcard_le : E'.card ≤ (E.filter (fun T => v ∉ T)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hmap_sub
        exact hbase.trans hcard_le
      have hstep := kns_step (n := 19 + (j + 1)) (by omega) E hE3 (kns j) hsub
      change ((20 + j) * kns j + (16 + j)) / (17 + j) ≤ E.card
      have hmul : (20 + j) * kns j ≤ (17 + j) * E.card := by
        calc (20 + j) * kns j = (19 + (j + 1)) * kns j := by ring
          _ ≤ (19 + (j + 1) - 3) * E.card := hstep
          _ = (17 + j) * E.card := by congr 1; omega
      have hdiv : ((20 + j) * kns j + (16 + j)) / (17 + j) ≤
          ((17 + j) * E.card + (16 + j)) / (17 + j) :=
        Nat.div_le_div_right (Nat.add_le_add_right hmul (16 + j))
      have hsimp : ((17 + j) * E.card + (16 + j)) / (17 + j) = E.card := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      omega
  have h47 : kns 39 = 398 := by decide
  rw [← h47]
  exact hind 39 G h4 halpha


private lemma local_bound_m58 {G : SimpleGraph (Fin 58)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 12)
    (halpha : ∀ U : Finset (Fin 58), U.card = 13 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 58) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let twoS := ∑ z ∈ R,
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    5 * twoT + twoS + 12 * N.card ≤ 448 := by
  intro N0 R0 twoT0 twoS0
  obtain ⟨hMantelT,hEvenT,htwoS_eq,_,hsum_k,hA2,hMantelE,hEleT,hEvenE,hRam⟩ :=
    local_peeling_setup h4 hdeg halpha w
  dsimp only [N0,R0,twoT0,twoS0] at *
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  let k (z : Fin 58) := (N.filter (G.Adj z)).card
  let e (z : Fin 58) :=
    ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  let A := R.filter (fun z => 0 < e z)
  let S := ∑ z ∈ R, e z
  let d := N.card
  change 5*twoT+S+12*d≤448
  have hd : d≤12 := hdeg w
  have hm : 2*twoT≤d*d := hMantelT
  have ht : twoT≤72 := by nlinarith
  have bk : (∑ z ∈ R,k z)+twoT≤11*d := hsum_k
  have me (z : Fin 58) (hz : z ∈ R) : 2*e z≤k z*k z := hMantelE z hz
  have kle (z : Fin 58) : k z≤d := card_le_card (filter_subset _ _)
  by_cases hd7 : d≤7
  · have hpt (z : Fin 58) (hz : z ∈ R) : e z≤4*k z := by
      have hM := me z hz
      have hK := kle z
      nlinarith
    have hS : S ≤ 4 * ∑ z ∈ R,k z := by
      calc S ≤ ∑ z ∈ R,4*k z := Finset.sum_le_sum hpt
         _ = _ := (Finset.mul_sum _ _ _).symm
    have hT24 : twoT≤24 := by nlinarith
    omega
  · have hd8 : 8≤d := by omega
    have hAvalues : (d=8 → 18≤A.card) ∧ (d=9 → 31≤A.card) ∧ (d=10 → 39≤A.card) ∧
        (d=11 → 43≤A.card) ∧ (d=12 → 45≤A.card) := by
      refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
      · have z := hRam 32 (fun V hV => by rw [show 13-N.card=5 by change 13-d=5; omega]; exact ramsey_4_5 h4 V hV)
        change 58 ≤ d + A.card + 32 at z
        omega
      · have z := hRam 18 (fun V hV => by rw [show 13-N.card=4 by change 13-d=4; omega]; exact ramsey_4_4 h4 V hV)
        change 58 ≤ d + A.card + 18 at z
        omega
      · have z := hRam 9 (fun V hV => by rw [show 13-N.card=3 by change 13-d=3; omega]; exact ramsey_4_3 h4 V hV)
        change 58 ≤ d + A.card + 9 at z
        omega
      · have z := hRam 4 (fun V hV => by rw [show 13-N.card=2 by change 13-d=2; omega]; exact ramsey_4_2 h4 V hV)
        change 58 ≤ d + A.card + 4 at z
        omega
      · have z := hRam 1 (fun V hV => by rw [show 13-N.card=1 by change 13-d=1; omega]; exact ramsey_4_1 G V hV)
        change 58 ≤ d + A.card + 1 at z
        omega
    have hA : minimumHits d ≤ A.card := by
      interval_cases d <;> simp_all [minimumHits]
    have hpt (z : Fin 58) (hz : z ∈ A) :
        e z+2*(slope twoT-1) ≤ slope twoT*k z := by
      have hzR := (mem_filter.mp hz).1
      exact point_bound twoT (k z) (e z) ht ((kle z).trans hd) (hA2 z hz)
        (hEleT z hzR) (hMantelE z hzR) (hEvenE z hzR)
    have hB1 : ∑ z ∈ A,k z ≤ ∑ z ∈ R,k z :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    have hB2 : 2*A.card ≤ ∑ z ∈ A,k z := by
      calc 2*A.card = ∑ _z ∈ A,2 := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
           _ ≤ _ := Finset.sum_le_sum hA2
    have hBE : 2*A.card+twoT≤11*d := by omega
    have hsEq : S = ∑ z ∈ A,e z := htwoS_eq
    have htS : S+2*(slope twoT-1)*A.card ≤ slope twoT*(11*d-twoT) := by
      calc S+2*(slope twoT-1)*A.card = ∑ z ∈ A,(e z+2*(slope twoT-1)) := by
              rw [hsEq,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_comm A.card]
           _ ≤ ∑ z ∈ A,slope twoT*k z := Finset.sum_le_sum hpt
           _ = slope twoT * ∑ z ∈ A,k z := (Finset.mul_sum _ _ _).symm
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    exact budget_bound d twoT S A.card hd hd8 hm hEvenT hA hBE htS

/-- Every K4-free graph of order 58 and maximum degree at most 12 has a
triangle-free set of size 13. -/
theorem no_k4free_k12_m58 (G : SimpleGraph (Fin 58))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 12) :
    ∃ I : Finset (Fin 58), I.card=13 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have halpha : ∀ U : Finset (Fin 58), U.card=13 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := hno
  have ht' := kns_ge_398 G h4 halpha
  have hTeq : (univ.powersetCard 3).filter (fun t => G.IsNClique 3 t) = G.cliqueFinset 3 := by
    ext t
    simp [SimpleGraph.mem_cliqueFinset_iff,mem_powersetCard,SimpleGraph.isNClique_iff]
  have ht : 398≤ (G.cliqueFinset 3).card := by rwa [← hTeq]
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 58,
      (5 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 448 * 58 := by
    calc _ ≤ ∑ _w : Fin 58,448 := Finset.sum_le_sum fun w _ => local_bound_m58 h4 hdeg halpha w
         _ = 448 * 58 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum] at hloc
  change 5*_+_+12*_ ≤448*58 at hloc
  dsimp only at hTsum hSsum
  omega


end Erdos151Boundary

/- Applying the order-58 result inside complements of lone-edge covers.
The transversal complement argument is adapted from the merged parent. -/

open Finset SimpleGraph
open scoped Classical BigOperators

namespace Erdos151Boundary

private lemma transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hLone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax, hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K ⊆ S := fun v hv => by
      have := hnone v hv
      simpa using this
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card = 2
    · obtain ⟨z, hza, hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2, card_pair hab]
      have hzK : z ∉ K := by
        rw [hKeq]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hza.ne, hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K)
      exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK)
        ⟨hG_ab, hMax.prop ha hcK hca.symm, hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ, htrans, ?_⟩
  simp [card_compl, Fintype.card_fin]

theorem lone_vertex_cover_ge {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : Erdos151.H n = 13)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (S : Finset (Fin n))
    (hS : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ S ∨ v ∈ S) :
    n - 57 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  let W : Finset (Fin n) := univ \ S
  have hWcard : 58 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]; omega
  obtain ⟨V,hsub,hcard⟩ := Finset.exists_subset_card_eq hWcard
  let e : {x : Fin n // x ∈ V} ≃ Fin 58 := Finset.equivFinOfCardEq hcard
  let emb : Fin 58 ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin 58) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  obtain ⟨U,hUcard,hno⟩ := no_k4free_k12_m58 G'
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hT.1 hi hj (fun h => hxy (congrArg emb h)))
    (fun i => by
      have hsub : (univ.filter (G'.Adj i)).map emb ⊆ univ.filter (G.Adj (emb i)) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      have hle : (univ.filter (G'.Adj i)).card ≤ (univ.filter (G.Adj (emb i))).card := by
        simpa [card_map] using Finset.card_le_card hsub
      have := hdeg (emb i); omega)
  have htr := transversal_of_free (G := G) (U.map emb)
    (fun a ha b hb c hc ⟨hab,hac,hbc⟩ => by
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hc
      exact hno i hi j hj k hk ⟨hab,hac,hbc⟩)
    (fun a ha b hb hab => by
      by_contra hnolone
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      rcases hS (emb i) (emb j) hab hnolone with hiS | hjS
      · exact (mem_sdiff.mp (hsub (e.symm i).property)).2 hiS
      · exact (mem_sdiff.mp (hsub (e.symm j).property)).2 hjS)
  rw [card_map,hUcard,← hH] at htr
  exact hfail htr

end Erdos151Boundary

/- A small independent set of triangle-supported neighbours can be omitted
from a local guard without leaving a maximal clique through the centre. -/

open SimpleGraph Finset
open scoped BigOperators Classical

namespace Erdos151Boundary

private noncomputable def supportedNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => G.Adj v u ∧ ∃ z, G.Adj z v ∧ G.Adj z u

private theorem supported_subset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    supportedNeighbors G v ⊆ univ.filter (G.Adj v) := by
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩

private theorem seven_supported {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (v : Fin n) (S : Finset (Fin n))
    (ht : 20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) :
    7 ≤ (supportedNeighbors G v).card := by
  let N := S.filter (G.Adj v)
  let R := supportedNeighbors G v
  let I := N ∩ R
  have lr (a b : Fin n) (ha : a∈N) (hb : b∈N) (hab : G.Adj a b) :
      a∈R ∧ b∈R := by
    exact ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2,b,(mem_filter.mp hb).2.symm,hab.symm⟩,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2,a,(mem_filter.mp ha).2.symm,hab⟩⟩
  have eq : ∑ u ∈ I, (N.filter (G.Adj u)).card = ∑ u ∈ N, (N.filter (G.Adj u)).card := by
    apply Finset.sum_subset inter_subset_left
    intro u hu hn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hn (mem_inter.mpr ⟨hu,(lr u w hu (mem_filter.mp hw).1 (mem_filter.mp hw).2).1⟩)
  have hB : 20 ≤ ∑ u ∈ R, (R.filter (G.Adj u)).card := by
    change 20 ≤ ∑ u ∈ N, (N.filter (G.Adj u)).card at ht
    rw [← eq] at ht
    refine ht.trans ((sum_le_sum (fun u hu => Finset.card_le_card ?_)).trans
      (sum_le_sum_of_subset inter_subset_right))
    intro w hw
    obtain ⟨hwN,huW⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨(lr u w (mem_inter.mp hu).1 hwN huW).2,huW⟩
  have htri := no_tri_of_adj_cliqueFree4 h4 v
    (S := R) (fun u hu => (mem_filter.mp (supported_subset G v hu)).2)
  have hm := mantel_ordered_edges G R htri
  change 7≤R.card
  by_contra! hh
  nlinarith

private theorem pad_to_card {n : ℕ} (W : Finset (Fin n)) {b : ℕ}
    (hw : W.card≤b) (hb : b≤n) : ∃ B, W⊆B ∧ B.card=b := by
  have hroom : b-W.card≤(univ \ W).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨X,hX,hXc⟩ := exists_subset_card_eq hroom
  have hdis : Disjoint W X := Disjoint.mono_right hX disjoint_sdiff_self_right
  refine ⟨W∪X,subset_union_left,?_⟩
  rw [card_union_of_disjoint hdis,hXc]
  omega

private theorem guard_block {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin n)
    (I : Finset (Fin n)) (hI : I⊆supportedNeighbors G v)
    (hInd : ∀ u∈I, ∀ w∈I, ¬ G.Adj u w) {b : ℕ}
    (hb : b≤n) (hsize : (univ.filter (G.Adj v)).card - I.card + 1 ≤ b) :
    ∃ B : Finset (Fin n), B.card=b ∧ v∈B ∧
      ∀ t, G.IsBigMaximalClique t → v ∈ t → ∃ y ∈ t, y ∈ B \ {v} := by
  let N := univ.filter (G.Adj v)
  let W := insert v (N \ I)
  have hvN : v∉N := by simp [N]
  have hw : W.card≤b := by
    rw [show W=insert v (N \ I) from rfl, card_insert_of_notMem (fun h => hvN (mem_sdiff.mp h).1),
      card_sdiff_of_subset (hI.trans (supported_subset G v))]
    exact hsize
  obtain ⟨B,hWB,hBc⟩ := pad_to_card W hw hb
  refine ⟨B,hBc,hWB (mem_insert_self _ _),?_⟩
  intro t ⟨maximal,big⟩ hvt
  by_contra none
  have sub : t.erase v ⊆ I := by
    intro u hu
    have huv := (mem_erase.mp hu).1
    have hut := (mem_erase.mp hu).2
    by_contra huI
    have huN : u ∈ N := mem_filter.mpr ⟨mem_univ _,maximal.prop hvt hut huv.symm⟩
    have huB := hWB (mem_insert_of_mem (mem_sdiff.mpr ⟨huN,huI⟩))
    exact none ⟨u,hut,mem_sdiff.mpr ⟨huB,by simp [huv]⟩⟩
  have one : (t.erase v).card≤1 := by
    by_contra! h
    obtain ⟨a,ha,c,hc,hac⟩ := Finset.one_lt_card.mp h
    exact hInd a (sub ha) c (sub hc) (maximal.prop (mem_of_mem_erase ha) (mem_of_mem_erase hc) hac)
  obtain ⟨u,hu⟩ := card_pos.mp (by rw [card_erase_of_mem hvt]; omega : 0<(t.erase v).card)
  have huv := (mem_erase.mp hu).1
  have hpair : {v,u} = t := by
    apply Finset.eq_of_subset_of_card_le
    · exact insert_subset hvt (singleton_subset_iff.mpr (mem_of_mem_erase hu))
    · rw [card_pair huv.symm]
      rw [card_erase_of_mem hvt] at one
      omega
  obtain ⟨z,hzv,hzu⟩ := (mem_filter.mp (hI (sub hu))).2.2
  have hz : z ∉ t := by
    rw [← hpair]
    simp [hzv.ne,hzu.ne]
  have hc : G.IsClique ((insert z t : Finset (Fin n)) : Set (Fin n)) := by
    rw [← hpair]
    intro a ha c hc ne
    simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hc
    rcases ha with rfl|rfl|rfl <;> rcases hc with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact hzv
    · exact hzu
    · exact hzv.symm
    · exact (ne rfl).elim
    · exact maximal.prop hvt (mem_of_mem_erase hu) huv.symm
    · exact hzu.symm
    · exact maximal.prop (mem_of_mem_erase hu) hvt huv
    · exact (ne rfl).elim
  exact hz (maximal.le_of_ge hc (subset_insert _ _) (mem_insert_self _ _))

private theorem H_le_order (n : ℕ) : Erdos151.H n≤n := by
  unfold Erdos151.H
  apply csSup_le'
  intro k hk
  obtain ⟨X,hX⟩ := hk ⊥ (SimpleGraph.cliqueFree_bot (by decide))
  rw [← hX.2]
  simpa [Fintype.card_fin] using (Finset.card_le_univ X)

private theorem block_forbidden {n : ℕ} {G : SimpleGraph (Fin n)} (hH : Erdos151.H n=13)
    (hblock : ∀ A B : Finset (Fin n), B.Nonempty → 2*B.card≤n → A⊆B →
      (∀ t, G.IsBigMaximalClique t → (∃ x∈t,x∈A) → ∃ y∈t,y∈B\A) →
      A.card+Erdos151.H (n-B.card)<Erdos151.H n)
    (v : Fin n) (I : Finset (Fin n)) (hI : I⊆supportedNeighbors G v)
    (hInd : ∀ u∈I, ∀ w∈I, ¬G.Adj u w) (b : ℕ) (hb : 2*b≤n)
    (hsize : (univ.filter (G.Adj v)).card - I.card + 1≤b)
    (hrest : 12≤Erdos151.H (n-b)) : False := by
  obtain ⟨B,hBc,hvB,hcover⟩ := guard_block v I hI hInd (by omega) hsize
  have hh := hblock {v} B ⟨v,hvB⟩ (by rwa [hBc]) (singleton_subset_iff.mpr hvB)
    (fun t hT hA => by
      obtain ⟨u,hut,hua⟩ := hA
      have e : u=v := mem_singleton.mp hua
      exact hcover t hT (e ▸ hut))
  rw [card_singleton,hBc,hH] at hh
  omega

theorem core_guard_constraints {n : ℕ} {G : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (hH : Erdos151.H n = 13)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hblock : ∀ A B : Finset (Fin n), B.Nonempty → 2*B.card≤n → A⊆B →
      (∀ t, G.IsBigMaximalClique t → (∃ x∈t,x∈A) → ∃ y∈t,y∈B\A) →
      A.card+Erdos151.H (n-B.card)<Erdos151.H n)
    (S : Finset (Fin n)) (hne : S.Nonempty)
    (ht : ∀ v∈S,20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) :
    Erdos151.H (n-10)≤11 ∧
      (12≤Erdos151.H (n-9) → ∀ v∈S,
        (univ.filter (G.Adj v)).card=12 ∧
        7≤(supportedNeighbors G v).card ∧ (supportedNeighbors G v).card≤8) := by
  have setup (v : Fin n) (hv : v∈S) : ∃ I⊆supportedNeighbors G v,
      I.card=3 ∧ ∀ a∈I, ∀ b∈I, ¬ G.Adj a b :=
    ramsey_3_3 _ (no_tri_of_adj_cliqueFree4 h4 v
      (fun u hu => (mem_filter.mp (supported_subset G v hu)).2))
      ((by decide : 6≤7).trans (seven_supported h4 v S (ht v hv)))
  constructor
  · by_contra! h
    have order := H_le_order (n-10)
    obtain ⟨v,hv⟩ := hne
    obtain ⟨I,hI,hIc,hInd⟩ := setup v hv
    have deg := hdeg v
    exact block_forbidden hH hblock v I hI hInd 10 (by omega) (by omega) (by omega)
  · intro h v hv
    have order := H_le_order (n-9)
    have deg := hdeg v
    have dv : (univ.filter (G.Adj v)).card=12 := by
      by_contra hbad
      obtain ⟨I,hI,hIc,hInd⟩ := setup v hv
      exact block_forbidden hH hblock v I hI hInd 9 (by omega) (by omega) h
    refine ⟨dv,seven_supported h4 v S (ht v hv),?_⟩
    by_contra! many
    obtain ⟨I,hI,hIc,hInd⟩ := ramsey_3_4 (supportedNeighbors G v)
      (no_tri_of_adj_cliqueFree4 h4 v
        (fun u hu => (mem_filter.mp (supported_subset G v hu)).2)) (by omega)
    exact block_forbidden hH hblock v I hI hInd 9 (by omega) (by omega) h

end Erdos151Boundary

open Finset SimpleGraph Erdos151Boundary
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1

/-- The residual order regime below the first 12-independent-set
Ramsey threshold after deleting nine vertices. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    Erdos151.H n = 13 → Erdos151.H (n-9) ≤ 11 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ ∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 57 ≤ C.card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- At the boundary where deleting nine vertices preserves the guarantee
of an independent 12-set, every vertex of the core has degree twelve
and between seven and eight triangle-supported neighbours. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    Erdos151.H n = 13 → Erdos151.H (n-10) ≤ 11 → 12 ≤ Erdos151.H (n-9) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∀ A B : Finset (Fin n), B.Nonempty → 2 * B.card ≤ n → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n - B.card) < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ ∀ v ∈ S,
      let R := univ.filter fun u => G.Adj v u ∧ ∃ z, G.Adj z v ∧ G.Adj z u
      8 ≤ (S.filter (G.Adj v)).card ∧
      20 ≤ (∑ u ∈ S.filter (G.Adj v), ((S.filter (G.Adj v)).filter (G.Adj u)).card) ∧
      (univ.filter (G.Adj v)).card = 12 ∧ 7 ≤ R.card ∧ R.card ≤ 8) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 57 ≤ C.card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 n G h4 hH hdeg hblock hcore _
  by_contra fail
  have hc : ∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n-57 ≤ C.card := lone_vertex_cover_ge hH h4 hdeg fail
  by_cases rest : Erdos151.H (n-9)≤11
  · exact fail (h1 n G h4 hH rest hdeg hblock hcore hc)
  · obtain ⟨S,hne,hS⟩ := hcore
    obtain ⟨h10,hlinks⟩ := core_guard_constraints h4 hH hdeg hblock S hne (fun v hv => (hS v hv).2)
    have r9 : 12≤Erdos151.H (n-9) := by omega
    exact fail (h2 n G h4 hH h10 r9 hdeg hblock
      ⟨S,hne,fun v hv => ⟨(hS v hv).1,(hS v hv).2,hlinks r9 v hv⟩⟩ hc)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R1_H2_R1_H1_R1
