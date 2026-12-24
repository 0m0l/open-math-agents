import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
# Erdős 151, Four-Clique-Free Variant: Complete Closure of Pure-Triangle `H(n) = 16`

Unconditionally eliminates the entire threshold `Erdos151.H n = 16` from the pure-triangle
(no-lone-edge) branch `R2.H2.R2.H2.R1.H2.R2.H2.R1.H1.R1.H3`, splitting the remaining cases cleanly
into `H1` (`Erdos151.H n = 17`) and `H2` (`18 ≤ Erdos151.H n`):
1. `n ≤ 81`: ruled out by a compact (~92 KiB), symmetry-reduced, pure-kernel proof of
   `R(3, 16) ≥ 82` via Exoo's 81-vertex 14-regular Cayley graph on `ℤ/27ℤ × ℤ/3ℤ`
   (`3-16-81-1` on ramseygraphs.org, using vertex-transitivity and an order-6 stabilizer
   in `Aut(ℤ/27ℤ × ℤ/3ℤ)`).
2. `82 ≤ n ≤ 87`: ruled out by combining the two-neighbor swap and KNS `27/7/6` triangle
   lower bound (adapted from `...R1.H1.R1.H2.lean`, with `local_peeling_setup_gen` and
   `ramsey_4_1..ramsey_4_5`) with a new zero-neighbor outsider bound `|U₀| ≤ (16 - d)(15 - d)`:
   any `K_4`-free graph on `> r(r - 1)` vertices contains either a vertex of degree `≥ r`
   (giving a triangle-free neighborhood of size `r`) or a greedy independent set of size `r`,
   yielding a triangle-free set of size `d + r = 16` with `N(w)`. This yields
   `150 * T + S + 12 * d ≤ 8088` per vertex, contradicting `936 * t / n ≥ 8299.5` for all
   `82 ≤ n ≤ 87`.
3. `n ≥ 88`: already excluded by the parent Full-Link Peeling hypothesis `Erdos151.H n = 16 → n ≤ 87`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold16

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/217517
-- The following helpers are from the merged parent reduction by hkalodner.
lemma transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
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


lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

lemma sum_filter_adj_even {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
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

lemma no_tri_of_adj_cliqueFree4 {m : ℕ} {G : SimpleGraph (Fin m)}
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

lemma ramsey_4_1 {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : 1 ≤ S.card) :
    ∃ I ⊆ S, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact G.loopless.irrefl _

lemma ramsey_4_2 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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

lemma ramsey_3_3 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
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

lemma ramsey_4_3 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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

lemma ramsey_3_4 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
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

lemma ramsey_4_4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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

lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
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


lemma sum_link_ordered_edges_eq_six_tri {m : ℕ} (G : SimpleGraph (Fin m)) :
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
    rw [card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
      card_pair (by simp [hab])]
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]


lemma ramsey_3_5 {m : ℕ} {G : SimpleGraph (Fin m)}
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

lemma ramsey_4_5 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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

lemma sum_twoS_lower {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4) :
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


lemma local_peeling_setup_gen {m k : ℕ} {G : SimpleGraph (Fin m)}
    (hk1 : 1 ≤ k)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
    let twoE : Fin m → ℕ := fun z =>
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    let A := R.filter (fun z => 0 < twoE z)
    (2 * twoT ≤ N.card * N.card) ∧
    (Even twoT) ∧
    (∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z) ∧
    (Even (∑ z ∈ R, twoE z)) ∧
    ((∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card) ∧
    (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * twoE z ≤ kz z * kz z) ∧
    (∀ z ∈ R, twoE z ≤ twoT) ∧
    (∀ z ∈ R, Even (twoE z)) ∧
    (∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
        ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4) := by
  intro N R twoT kz twoE A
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
  have hsum_k : (∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card := by
    have hcross : ∑ z ∈ R, kz z = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
      simp_rw [kz, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro z _
      by_cases h : G.Adj z a
      · simp [h, h.symm]
      · have h' : ¬ G.Adj a z := fun hau => h hau.symm
        simp [h, h']
    rw [hcross, ← Finset.sum_add_distrib]
    calc ∑ a ∈ N, ((R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card)
        ≤ ∑ _a ∈ N, (k - 1) := by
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
      _ = (k - 1) * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hA2 : ∀ z ∈ A, 2 ≤ kz z := by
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
      _ ≤ kz z := Finset.card_le_card hpair
  have hMantelE : ∀ z ∈ R, 2 * twoE z ≤ kz z * kz z := fun z _ => by
    simpa [sq] using mantel_ordered_edges G (N.filter (G.Adj z))
      (fun a ha b hb c hc => hN3 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1)
  have hEleT : ∀ z ∈ R, twoE z ≤ twoT := by
    intro z _
    calc twoE z
        ≤ ∑ a ∈ N.filter (G.Adj z), (N.filter (G.Adj a)).card :=
          Finset.sum_le_sum fun a _ => Finset.card_le_card (filter_subset_filter _ (filter_subset _ _))
      _ ≤ twoT := Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hRam : ∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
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
      have hUcard : (N ∪ I).card = k + 1 := by
        rw [card_union_of_disjoint hNI_disj, hIcard]
        have hNw : N.card ≤ k := hdeg w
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


end Threshold16

end


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold16

private abbrev NoTriangle {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private abbrev AllHaveTriangle {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ U : Finset (Fin m), U.card = 16 →
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

private noncomputable abbrev twiceEdges {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : ℕ :=
  ∑ x ∈ S, (S.filter (G.Adj x)).card

lemma card_triangle_free_le {m : ℕ} {G : SimpleGraph (Fin m)}
    {U : Finset (Fin m)} (halpha : AllHaveTriangle G) (hU : NoTriangle G U) : U.card ≤ 15 := by
  by_contra! h
  obtain ⟨V, hVU, hV⟩ := le_card_iff_exists_subset_card.mp (show 16 ≤ U.card by omega)
  obtain ⟨a, ha, b, hb, c, hc, ht⟩ := halpha V hV
  exact hU a (hVU ha) b (hVU hb) c (hVU hc) ht

lemma equal_pair_of_card_two {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (hcard : S.card = 2) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    S = {a,b} := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    · simpa only [mem_singleton.mp hx] using hb
  · rw [hcard, card_pair hab]

lemma two_neighbor_swap {m : ℕ} {G : SimpleGraph (Fin m)} (hG : G.CliqueFree 4)
    {N B : Finset (Fin m)} (hN : NoTriangle G N)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)))
    (p : Fin m) (hpN : p ∈ N) : NoTriangle G (N.erase p ∪ B.filter (G.Adj p)) := by
  let V := N.erase p
  let W := B.filter (G.Adj p)
  have hwB : ∀ z ∈ W, z ∈ B := fun z hz => (mem_filter.mp hz).1
  have hpW : ∀ z ∈ W, G.Adj p z := fun z hz => (mem_filter.mp hz).2
  have hvN : ∀ a ∈ V, a ∈ N := fun a ha => mem_of_mem_erase ha
  have hvp : ∀ a ∈ V, a ≠ p := fun a ha => (mem_erase.mp ha).1
  intro x hx y hy z hz ht
  have hOne : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    have hpair := equal_pair_of_card_two (hB c (hwB c hc)).1
      (mem_filter.mpr ⟨hvN a ha, hac.symm⟩) (mem_filter.mpr ⟨hvN b hb, hbc.symm⟩) hab.ne
    have hmem : p ∈ N.filter (G.Adj c) := mem_filter.mpr ⟨hpN, (hpW c hc).symm⟩
    rw [hpair] at hmem
    simp [Ne.symm (hvp a ha), Ne.symm (hvp b hb)] at hmem
  have hTwo : ∀ a ∈ V, ∀ b ∈ W, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    have hpair := equal_pair_of_card_two (hB b (hwB b hb)).1
      (mem_filter.mpr ⟨hvN a ha, hab.symm⟩)
      (mem_filter.mpr ⟨hpN, (hpW b hb).symm⟩) (hvp a ha)
    have hap : G.Adj a p := by
      have hpos := (hB b (hwB b hb)).2
      rw [hpair] at hpos
      by_contra h
      have hzero : twiceEdges G ({a,p} : Finset (Fin m)) = 0 := by
        apply sum_eq_zero
        intro u hu
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv, huv⟩ := mem_filter.mp hv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G.irrefl huv
        · exact h huv
        · exact h huv.symm
        · exact G.irrefl huv
      omega
    exact no_tri_of_adj_cliqueFree4 hG p (S := insert a W)
      (fun v hv => by
        rcases mem_insert.mp hv with rfl | hv
        · exact hap.symm
        · exact hpW v hv)
      a (mem_insert_self _ _) b (mem_insert_of_mem hb) c (mem_insert_of_mem hc) ⟨hab,hac,hbc⟩
  change x ∈ V ∪ W at hx
  change y ∈ V ∪ W at hy
  change z ∈ V ∪ W at hz
  obtain ⟨hxy, hxz, hyz⟩ := ht
  rcases mem_union.mp hx with hx | hx <;>
    rcases mem_union.mp hy with hy | hy <;>
    rcases mem_union.mp hz with hz | hz
  · exact hN x (hvN x hx) y (hvN y hy) z (hvN z hz) ⟨hxy,hxz,hyz⟩
  · exact hOne x hx y hy z hz hxy hxz hyz
  · exact hOne x hx z hz y hy hxz hxy hyz.symm
  · exact hTwo x hx y hy z hz hxy hxz hyz
  · exact hOne y hy z hz x hx hyz hxy.symm hxz.symm
  · exact hTwo y hy x hx z hz hxy.symm hyz hxz
  · exact hTwo z hz x hx y hy hxz.symm hyz.symm hxy
  · exact no_tri_of_adj_cliqueFree4 hG p hpW x hx y hy z hz ⟨hxy,hxz,hyz⟩

lemma count_two_neighbor_rows {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N B : Finset (Fin m)} (hN : NoTriangle G N) (hNB : Disjoint N B)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z))) :
    2 * B.card ≤ N.card * (16 - N.card) := by
  have hrow : ∀ p ∈ N, (B.filter (G.Adj p)).card ≤ 16 - N.card := by
    intro p hp
    have h := card_triangle_free_le halpha (two_neighbor_swap hG hN hB p hp)
    rw [card_union_of_disjoint (Disjoint.mono (erase_subset _ _) (filter_subset _ _) hNB),
      card_erase_of_mem hp] at h
    have hn : 0 < N.card := card_pos.mpr ⟨p,hp⟩
    omega
  calc
    2 * B.card = ∑ z ∈ B, (N.filter (G.Adj z)).card := by
      calc
        2 * B.card = ∑ _z ∈ B, 2 := by simp [mul_comm]
        _ = _ := sum_congr rfl (fun z hz => (hB z hz).1.symm)
    _ = ∑ p ∈ N, (B.filter (G.Adj p)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => sum_congr rfl (fun z _ => by
        by_cases h : G.Adj p z
        · simp [h, h.symm]
        · simp [h, show ¬ G.Adj z p from fun hzp => h hzp.symm]))
    _ ≤ N.card * (16 - N.card) := by
      simpa only [sum_const, smul_eq_mul] using sum_le_sum hrow

/-- Greedy independent set bound in a bounded-degree induced subgraph. -/
lemma exists_indep_of_deg_le {m : ℕ} {G : SimpleGraph (Fin m)} (b : ℕ) :
    ∀ (k : ℕ) (S : Finset (Fin m)),
      (∀ x ∈ S, (S.filter (G.Adj x)).card ≤ b) →
      k * (b + 1) ≤ S.card + b →
      ∃ I ⊆ S, I.card = k ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  intro k
  induction k with
  | zero =>
    intro S _ _
    exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    intro S hdeg hcard
    have hSpos : 0 < S.card := by
      have : k * (b + 1) + (b + 1) ≤ S.card + b := by simpa [Nat.succ_mul] using hcard
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hSpos
    let S' := (S.erase x).filter (fun y => ¬ G.Adj x y)
    have hS'sub : S' ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    have hcov : S ⊆ insert x (S.filter (G.Adj x) ∪ S') := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx; exact mem_insert_self _ _
      · apply mem_insert_of_mem
        by_cases hadj : G.Adj x y
        · exact mem_union_left _ (mem_filter.mpr ⟨hy, hadj⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hy⟩, hadj⟩)
    have hcle := card_le_card hcov
    have hins := card_insert_le x (S.filter (G.Adj x) ∪ S')
    have huni := card_union_le (S.filter (G.Adj x)) S'
    have hdx := hdeg x hx
    have hS'card : k * (b + 1) ≤ S'.card + b := by
      have : (k + 1) * (b + 1) = k * (b + 1) + (b + 1) := by ring
      omega
    have hS'deg : ∀ y ∈ S', (S'.filter (G.Adj y)).card ≤ b := fun y hy =>
      (card_le_card (filter_subset_filter _ hS'sub)).trans (hdeg y (hS'sub hy))
    obtain ⟨I', hI'sub, hI'card, hI'ind⟩ := ih S' hS'deg hS'card
    have hxI' : x ∉ I' := fun hx' => (mem_erase.mp (mem_filter.mp (hI'sub hx')).1).1 rfl
    refine ⟨insert x I', insert_subset hx (hI'sub.trans hS'sub),
      by rw [card_insert_of_notMem hxI', hI'card], ?_⟩
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hI'sub hv')).2
    · exact fun h => (mem_filter.mp (hI'sub hu')).2 h.symm
    · exact hI'ind u hu' v hv'

/-- Zero-neighbor outsiders `U₀ ⊆ R` satisfy `|U₀| ≤ (16 - d)(15 - d)`: otherwise `U₀` contains
a triangle-free subset `T` of size `16 - d` with no edges to `N`, contradicting `AllHaveTriangle`. -/
lemma zero_nbr_card_le {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hd : N.card ≤ 15) :
    (R.filter (fun z => (N.filter (G.Adj z)).card = 0)).card ≤
      (16 - N.card) * (15 - N.card) := by
  let U₀ := R.filter (fun z => (N.filter (G.Adj z)).card = 0)
  let r := 16 - N.card
  change U₀.card ≤ r * (15 - N.card)
  by_contra! hgt
  have htri : ∃ T ⊆ U₀, T.card = r ∧ NoTriangle G T := by
    by_cases hbig : ∃ x ∈ U₀, r ≤ (U₀.filter (G.Adj x)).card
    · obtain ⟨x, _, hrx⟩ := hbig
      obtain ⟨T, hTsub, hTcard⟩ := le_card_iff_exists_subset_card.mp hrx
      refine ⟨T, hTsub.trans (filter_subset _ _), hTcard, ?_⟩
      exact no_tri_of_adj_cliqueFree4 hG x (fun y hy => (mem_filter.mp (hTsub hy)).2)
    · push Not at hbig
      have hdeg : ∀ x ∈ U₀, (U₀.filter (G.Adj x)).card ≤ r - 1 := fun x hx => by
        have := hbig x hx; omega
      have hcard : r * ((r - 1) + 1) ≤ U₀.card + (r - 1) := by
        have h1 : (r - 1) + 1 = r := by omega
        have h2 : r * (r - 1) = r * (15 - N.card) := by
          have : r - 1 = 15 - N.card := by omega
          rw [this]
        have h3 : r * r = r * (r - 1) + r := by
          calc r * r = r * ((r - 1) + 1) := by rw [h1]
            _ = r * (r - 1) + r := by ring
        rw [h1, h3, h2]; omega
      obtain ⟨I, hIsub, hIcard, hIind⟩ := exists_indep_of_deg_le (r - 1) r U₀ hdeg hcard
      exact ⟨I, hIsub, hIcard, fun a ha b hb _ _ ⟨hab, _, _⟩ => hIind a ha b hb hab⟩
  obtain ⟨T, hTsub, hTcard, hTtri⟩ := htri
  have hNTdisj : Disjoint N T := Disjoint.mono_right (hTsub.trans (filter_subset _ _)) hNR
  have hnoEdge : ∀ a ∈ N, ∀ b ∈ T, ¬ G.Adj a b := by
    intro a ha b hb hab
    have h0 := (mem_filter.mp (hTsub hb)).2
    have hmem : a ∈ N.filter (G.Adj b) := mem_filter.mpr ⟨ha, hab.symm⟩
    have hpos := card_pos.mpr ⟨a, hmem⟩
    omega
  have hUnionTri : NoTriangle G (N ∪ T) := by
    intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;>
      rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc
    · exact hN a ha b hb c hc ⟨hab, hac, hbc⟩
    · exact hnoEdge a ha c hc hac
    · exact hnoEdge a ha b hb hab
    · exact hnoEdge a ha b hb hab
    · exact hnoEdge b hb a ha hab.symm
    · exact hnoEdge b hb a ha hab.symm
    · exact hnoEdge c hc a ha hac.symm
    · exact hTtri a ha b hb c hc ⟨hab, hac, hbc⟩
  have hle := card_triangle_free_le halpha hUnionTri
  rw [card_union_of_disjoint hNTdisj, hTcard] at hle
  omega

lemma outsider_charge_A {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R A : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hAR : A ⊆ R)
    (hA : ∀ z ∈ A, 2 ≤ (N.filter (G.Adj z)).card ∧
      0 < twiceEdges G (N.filter (G.Adj z))) :
    2 * (3 * A.card) ≤ 2 * (∑ z ∈ A, (N.filter (G.Adj z)).card) +
      N.card * (16 - N.card) := by
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let B := A.filter (fun z => kz z = 2)
  have hB : ∀ z ∈ B, kz z = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)) := fun z hz =>
    ⟨(mem_filter.mp hz).2, (hA z (mem_filter.mp hz).1).2⟩
  have hcount := count_two_neighbor_rows hG halpha hN
    (Disjoint.mono_right ((filter_subset _ _).trans hAR) hNR) hB
  change 2 * B.card ≤ N.card * (16 - N.card) at hcount
  have hpoint : ∀ z ∈ A, 3 ≤ kz z + if kz z = 2 then 1 else 0 := by
    intro z hz
    have hmin := (hA z hz).1
    change 2 ≤ kz z at hmin
    split <;> omega
  have hsum : 3 * A.card ≤ (∑ z ∈ A, kz z) + B.card := by
    have h := sum_le_sum hpoint
    simp only [sum_const, smul_eq_mul, sum_add_distrib] at h
    rw [← card_filter] at h
    simpa [B, mul_comm] using h
  dsimp only [kz] at hsum
  omega

set_option maxHeartbeats 800000 in
lemma local_count {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 82 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 15)
    (halpha : AllHaveTriangle G) (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let T := twiceEdges G N
    let S := ∑ z ∈ (univ.erase w) \ N, twiceEdges G (N.filter (G.Adj z))
    150 * T + S + 12 * N.card ≤ 8088 := by
  have hsetup := local_peeling_setup_gen (k := 15) (by omega) hG hdegree halpha w
  dsimp only at hsetup ⊢
  let N := univ.filter (G.Adj w)
  let R := (univ.erase w) \ N
  let T := twiceEdges G N
  let E : Fin m → ℕ := fun z => twiceEdges G (N.filter (G.Adj z))
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let S := ∑ z ∈ R, E z
  let A := R.filter (fun z => 0 < E z)
  let d := N.card
  change 150 * T + S + 12 * d ≤ 8088
  change (2 * T ≤ d * d) ∧ Even T ∧ (S = ∑ z ∈ A, E z) ∧ Even S ∧
    ((∑ z ∈ R, kz z) + T ≤ 14 * d) ∧ (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * E z ≤ kz z * kz z) ∧ (∀ z ∈ R, E z ≤ T) ∧
    (∀ z ∈ R, Even (E z)) ∧ _ at hsetup
  obtain ⟨hMantelT, hEvenT, hS, _, hcross, hmin, hMantelE, hEt, _, hRam⟩ := hsetup
  change ∀ r4 : ℕ, (∀ U : Finset (Fin m), r4 ≤ U.card →
    ∃ I ⊆ U, I.card = (16 : ℕ) - d ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
    m ≤ d + A.card + r4 at hRam
  have hd : d ≤ 15 := hdegree w
  have hkz : ∀ z, kz z ≤ d := fun z => card_le_card (filter_subset _ _)
  by_cases hd10 : d ≤ 10
  · have hd2 : d * d ≤ 100 := Nat.mul_le_mul hd10 hd10
    have hT : T ≤ 50 := by omega
    have hpoint : ∀ z ∈ R, 2 * E z ≤ 10 * kz z := fun z hz =>
      (hMantelE z hz).trans (Nat.mul_le_mul_right _ ((hkz z).trans hd10))
    have hSbound : 2 * S ≤ 10 * ∑ z ∈ R, kz z := by
      simp only [S, mul_sum]; exact sum_le_sum hpoint
    omega
  · have hA : (d = 11 → 39 ≤ A.card) ∧ (d = 12 → 52 ≤ A.card) ∧
        (d = 13 → 60 ≤ A.card) ∧ (d = 14 → 64 ≤ A.card) ∧ (d = 15 → 66 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro he; have h := hRam 32 (fun U hU => by rw [he]; exact ramsey_4_5 hG U hU); omega
      · intro he; have h := hRam 18 (fun U hU => by rw [he]; exact ramsey_4_4 hG U hU); omega
      · intro he; have h := hRam 9 (fun U hU => by rw [he]; exact ramsey_4_3 hG U hU); omega
      · intro he; have h := hRam 4 (fun U hU => by rw [he]; exact ramsey_4_2 hG U hU); omega
      · intro he; have h := hRam 1 (fun U hU => by rw [he]; exact ramsey_4_1 G U hU); omega
    have hN : NoTriangle G N :=
      no_tri_of_adj_cliqueFree4 hG w (fun x hx => (mem_filter.mp hx).2)
    have hcharge := outsider_charge_A hG halpha hN disjoint_sdiff_self_right (filter_subset _ _)
      (fun z hz => ⟨hmin z hz, (mem_filter.mp hz).2⟩)
    change 2 * (3 * A.card) ≤ 2 * (∑ z ∈ A, kz z) + d * (16 - d) at hcharge
    -- Zero-neighbor outsider bound `|U₀| ≤ (16 - d)(15 - d)` strengthens the cross-edge split.
    let U₀ := R.filter (fun z => kz z = 0)
    have hU₀ : U₀.card ≤ (16 - d) * (15 - d) :=
      zero_nbr_card_le hG halpha hN disjoint_sdiff_self_right hd
    have hDisjAU₀ : Disjoint A U₀ := by
      rw [Finset.disjoint_left]
      intro z hzA hzU
      have h2 := hmin z hzA
      have h0 := (mem_filter.mp hzU).2
      omega
    have hRcard : R.card = m - 1 - d := by
      have hwN : w ∉ N := fun h => G.loopless.irrefl w (mem_filter.mp h).2
      have hNsub : N ⊆ univ.erase w := fun x hx =>
        mem_erase.mpr ⟨fun h => hwN (h ▸ hx), mem_univ x⟩
      rw [card_sdiff, inter_eq_left.mpr hNsub, card_erase_of_mem (mem_univ w),
        card_univ, Fintype.card_fin]
    have hAUsub : A ∪ U₀ ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
    have hPosCard : (R \ (A ∪ U₀)).card + A.card + U₀.card = m - 1 - d := by
      have h1 := card_sdiff_add_card_eq_card hAUsub
      rw [card_union_of_disjoint hDisjAU₀, hRcard] at h1
      omega
    have hPosSum : (R \ (A ∪ U₀)).card ≤ ∑ z ∈ R \ A, kz z := by
      calc (R \ (A ∪ U₀)).card
          = ∑ _z ∈ R \ (A ∪ U₀), 1 := by simp
        _ ≤ ∑ z ∈ R \ (A ∪ U₀), kz z := by
            refine sum_le_sum fun z hz => ?_
            have hzR : z ∈ R := (mem_sdiff.mp hz).1
            have hzNotU : z ∉ U₀ := fun hu => (mem_sdiff.mp hz).2 (mem_union_right _ hu)
            have hne0 : kz z ≠ 0 := fun h0 => hzNotU (mem_filter.mpr ⟨hzR, h0⟩)
            omega
        _ ≤ ∑ z ∈ R \ A, kz z := by
            refine sum_le_sum_of_subset ?_
            intro z hz
            exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun ha => (mem_sdiff.mp hz).2 (mem_union_left _ ha)⟩
    have hSplitSum : (∑ z ∈ R \ A, kz z) + (∑ z ∈ A, kz z) = ∑ z ∈ R, kz z :=
      Finset.sum_sdiff (filter_subset _ _)
    have hSumA : (∑ z ∈ A, kz z) + (R \ (A ∪ U₀)).card + T ≤ 14 * d := by omega
    obtain ⟨qT, hqT⟩ := hEvenT
    have hTmax : T ≤ 52 := by
      interval_cases d <;> simp_all <;> omega
    have hpt : ∀ z ∈ A, E z + 10 ≤ 6 * kz z := by
      intro z hz
      have hzR := (mem_filter.mp hz).1
      have hmantel := hMantelE z hzR
      have hlo := hmin z hz
      have hle := hEt z hzR
      have hkd := hkz z
      by_cases hsmall : kz z ≤ 10
      · interval_cases kz z <;> omega
      · omega
    have htotal : S + 10 * A.card ≤ 6 * ∑ z ∈ A, kz z := by
      calc S + 10 * A.card = ∑ z ∈ A, (E z + 10) := by
            rw [hS, sum_add_distrib, sum_const, smul_eq_mul, mul_comm A.card 10]
        _ ≤ 6 * ∑ z ∈ A, kz z := by rw [mul_sum]; exact sum_le_sum hpt
    interval_cases d <;> simp_all <;> omega

lemma triangle_lower_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 82 ≤ m) (hn : m ≤ 87)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 15 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) :
    8088 * m < 936 * (G.cliqueFinset 3).card := by
  have h := hcount 29 30 (by omega) (by omega) (fun t ht => by omega)
  have h29 : (29 : ℕ).choose 3 = 3654 := by decide
  have h82 : (82 : ℕ).choose 3 = 88560 := by decide
  have h83 : (83 : ℕ).choose 3 = 91881 := by decide
  have h84 : (84 : ℕ).choose 3 = 95284 := by decide
  have h85 : (85 : ℕ).choose 3 = 98770 := by decide
  have h86 : (86 : ℕ).choose 3 = 102340 := by decide
  have h87 : (87 : ℕ).choose 3 = 105995 := by decide
  interval_cases m
  · rw [h82, h29] at h; omega
  · rw [h83, h29] at h; omega
  · rw [h84, h29] at h; omega
  · rw [h85, h29] at h; omega
  · rw [h86, h29] at h; omega
  · rw [h87, h29] at h; omega

lemma threshold_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 82 ≤ m) (hn : m ≤ 87)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 15)
    (halpha : AllHaveTriangle G)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 15 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hLower := triangle_lower_bound hm hn hcount
  have hT := sum_link_ordered_edges_eq_six_tri G
  have hS := sum_twoS_lower hG
  have hUpper : (∑ w : Fin m, (150 * twiceEdges G (univ.filter (G.Adj w)) +
      (∑ z ∈ (univ.erase w) \ univ.filter (G.Adj w),
        twiceEdges G ((univ.filter (G.Adj w)).filter (G.Adj z))) +
      12 * (univ.filter (G.Adj w)).card)) ≤ 8088 * m := by
    calc _ ≤ ∑ _w : Fin m, (8088 : ℕ) := sum_le_sum fun w _ => local_count hm hG hdegree halpha w
      _ = 8088 * m := by simp [mul_comm]
  simp_rw [sum_add_distrib, ← mul_sum] at hUpper
  dsimp only [twiceEdges] at hUpper
  dsimp only at hT hS
  omega

end Threshold16

end

namespace R316Witness

open Finset SimpleGraph
open scoped Classical

/-- Connection set mask in `ℤ/27ℤ × ℤ/3ℤ` encoded via `v = 3 * x + y`. -/
private def S_mask : ℕ := 0x9801023000a80202240

/-- Neighbor bitmasks of the 81-vertex Cayley graph on `ℤ/27ℤ × ℤ/3ℤ`. -/
private def rows : Array ℕ := #[
  0x9801023000a80202240, 0x1220200e000700404480, 0x24404015000c40801900,
  0x4c008118005401011200, 0x91010070003802022400, 0x1220200a800620400c800,
  0x600408c002a008089001, 0x8808038001c010112002, 0x110100540031020064004,
  0x100204600150040448009, 0x40401c000e0080890012, 0x80802a00188100320024,
  0x1023000a8020224004c, 0x200e000700404480091, 0x4015000c40801900122,
  0x8118005401011200260, 0x10070003802022400488, 0x200a800620400c800910,
  0x408c002a008089001300, 0x8038001c010112002440, 0x100540031020064004880,
  0x4600150040448009801, 0x1c000e0080890012202, 0x2a00188100320024404,
  0x23000a8020224004c008, 0xe000700404480091010, 0x15000c40801900122020,
  0x118005401011200260040, 0x70003802022400488080, 0xa800620400c800910100,
  0xc002a008089001300204, 0x18001c010112002440401, 0x140031020064004880802,
  0x150040448009801023, 0xe008089001220200e, 0x188100320024404015,
  0xa8020224004c008118, 0x700404480091010070, 0xc408019001220200a8,
  0x54010112002600408c0, 0x3802022400488080380, 0x620400c800910100540,
  0x2a008089001300204600, 0x1c010112002440401c00, 0x31020064004880802a00,
  0x150040448009801023000, 0xe008089001220200e000, 0x188100320024404015000,
  0x8020224004c008118005, 0x100404480091010070003, 0x408019001220200a8006,
  0x10112002600408c002a, 0x202240048808038001c, 0x400c800910100540031,
  0x8089001300204600150, 0x10112002440401c000e0, 0x20064004880802a00188,
  0x40448009801023000a80, 0x8089001220200e000700, 0x100320024404015000c40,
  0x224004c008118005401, 0x4480091010070003802, 0x19001220200a8006204,
  0x112002600408c002a008, 0x2240048808038001c010, 0xc800910100540031020,
  0x89001300204600150040, 0x112002440401c000e0080, 0x64004880802a00188100,
  0x48009801023000a80202, 0x9001220200e000700404, 0x120024404015000c40801,
  0x4004c008118005401011, 0x80091010070003802022, 0x1001220200a800620400c,
  0x2600408c002a008089, 0x48808038001c010112, 0x910100540031020064,
  0x1300204600150040448, 0x2440401c000e0080890, 0x4880802a00188100320
]

private def R (v : ℕ) : ℕ := rows[v]?.getD 0

private def t (i j : Fin 81) : Bool := (R i.val).testBit j.val

private def sub81 (a b : ℕ) : ℕ :=
  3 * ((a / 3 + 27 - b / 3) % 27) + (a % 3 + 3 - b % 3) % 3

private def add81 (a b : ℕ) : ℕ :=
  3 * ((a / 3 + b / 3) % 27) + (a % 3 + b % 3) % 3

private lemma sub81_lt (a b : ℕ) : sub81 a b < 81 := by
  unfold sub81; omega

private lemma add81_lt (a b : ℕ) : add81 a b < 81 := by
  unfold add81; omega

private lemma add81_sub81 (a d : ℕ) (ha : a < 81) (hd : d < 81) :
    add81 (sub81 a d) d = a := by
  unfold add81 sub81
  have h1 : (a / 3 + 27 - d / 3) % 27 < 27 := Nat.mod_lt _ (by omega)
  have h2 : (a % 3 + 3 - d % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hdiv : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) / 3 =
      (a / 3 + 27 - d / 3) % 27 := by omega
  have hmod : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) % 3 =
      (a % 3 + 3 - d % 3) % 3 := by omega
  rw [hdiv, hmod]
  have hx : ((a / 3 + 27 - d / 3) % 27 + d / 3) % 27 = a / 3 := by omega
  have hy : ((a % 3 + 3 - d % 3) % 3 + d % 3) % 3 = a % 3 := by omega
  rw [hx, hy]; omega

private lemma sub_mod_sub_mod (x y d m : ℕ) (hx : x < m) (hy : y < m) (hd : d < m) :
    ((x + m - d) % m + m - (y + m - d) % m) % m = (x + m - y) % m := by
  by_cases hxd : d ≤ x <;> by_cases hyd : d ≤ y
  · have h1 : (x + m - d) % m = x - d := by rw [show x + m - d = (x - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (y + m - d) % m = y - d := by rw [show y + m - d = (y - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; congr 1; omega
  · have h1 : (x + m - d) % m = x - d := by rw [show x + m - d = (x - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    rw [show x - d + m - (y + m - d) = x - y by omega]
    rw [show x + m - y = (x - y) + m by omega, Nat.add_mod_right]
  · have h1 : (x + m - d) % m = x + m - d := Nat.mod_eq_of_lt (by omega)
    have h2 : (y + m - d) % m = y - d := by rw [show y + m - d = (y - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    rw [show x + m - d + m - (y - d) = (x + m - y) + m by omega, Nat.add_mod_right]
  · have h1 : (x + m - d) % m = x + m - d := Nat.mod_eq_of_lt (by omega)
    have h2 : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; congr 1; omega

private lemma sub81_sub81 (a b d : ℕ) (ha : a < 81) (hb : b < 81) (hd : d < 81) :
    sub81 (sub81 a d) (sub81 b d) = sub81 a b := by
  unfold sub81
  have ha1 : (a / 3 + 27 - d / 3) % 27 < 27 := Nat.mod_lt _ (by omega)
  have ha2 : (a % 3 + 3 - d % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hb1 : (b / 3 + 27 - d / 3) % 27 < 27 := Nat.mod_lt _ (by omega)
  have hb2 : (b % 3 + 3 - d % 3) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hda : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) / 3 =
      (a / 3 + 27 - d / 3) % 27 := by omega
  have hma : (3 * ((a / 3 + 27 - d / 3) % 27) + (a % 3 + 3 - d % 3) % 3) % 3 =
      (a % 3 + 3 - d % 3) % 3 := by omega
  have hdb : (3 * ((b / 3 + 27 - d / 3) % 27) + (b % 3 + 3 - d % 3) % 3) / 3 =
      (b / 3 + 27 - d / 3) % 27 := by omega
  have hmb : (3 * ((b / 3 + 27 - d / 3) % 27) + (b % 3 + 3 - d % 3) % 3) % 3 =
      (b % 3 + 3 - d % 3) % 3 := by omega
  rw [hda, hma, hdb, hmb,
      sub_mod_sub_mod (a / 3) (b / 3) (d / 3) 27 (by omega) (by omega) (by omega),
      sub_mod_sub_mod (a % 3) (b % 3) (d % 3) 3 (by omega) (by omega) (by omega)]

private lemma sub81_self (a : ℕ) (_ha : a < 81) : sub81 a a = 0 := by
  unfold sub81; omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t_eq_cayley : ∀ a b : Fin 81, t a b = S_mask.testBit (sub81 a.val b.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t_symm : ∀ a b : Fin 81, t a b = t b a := by decide +kernel

private lemma t_irrefl : ∀ a : Fin 81, t a a = false := by decide +kernel

private def G : SimpleGraph (Fin 81) where
  Adj i j := t i j = true
  symm := ⟨fun i j h => by simpa [t_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t_irrefl i] at h⟩

private lemma R_adj (a b : Fin 81) : (R a.val).testBit b.val = t a b := rfl

private def shift (d : Fin 81) (x : Fin 81) : Fin 81 := ⟨sub81 x.val d.val, sub81_lt _ _⟩

private lemma shift_inj (d : Fin 81) : Function.Injective (shift d) := by
  intro x y h
  have hv : sub81 x.val d.val = sub81 y.val d.val := congrArg Fin.val h
  have := congrArg (fun z => add81 z d.val) hv
  rw [add81_sub81 x.val d.val x.isLt d.isLt, add81_sub81 y.val d.val y.isLt d.isLt] at this
  exact Fin.ext this

private lemma shift_adj (d a b : Fin 81) : t (shift d a) (shift d b) = t a b := by
  rw [t_eq_cayley, t_eq_cayley]
  simp only [shift, sub81_sub81 a.val b.val d.val a.isLt b.isLt d.isLt]

private lemma edge_zero_disjoint : ∀ b : Fin 81, t 0 b = true → (R 0 &&& R b.val) = 0 := by
  decide +kernel

private lemma triangle_free : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  let b' := shift a b
  let c' := shift a c
  have h0b : t 0 b' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub81_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hab
  have h0c : t 0 c' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub81_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hac
  have hbc' : t b' c' = true := by rw [shift_adj]; exact hbc
  have hz := congrArg (fun m : ℕ => m.testBit c'.val) (edge_zero_disjoint b' h0b)
  change (R 0).testBit c'.val = true at h0c
  change (R b'.val).testBit c'.val = true at hbc'
  simp [Nat.testBit_and, h0c, hbc'] at hz

/-- Order-6 stabilizer `H ≤ Aut(ℤ/27ℤ × ℤ/3ℤ)` preserving `S_mask`. -/
private def stabVal (k : Fin 6) (x : ℕ) : ℕ :=
  let a := x / 3
  let b := x % 3
  match k.val with
  | 0 => 3 * (a % 27) + b % 3
  | 1 => 3 * ((8 * a + 18 * b) % 27) + (2 * b) % 3
  | 2 => 3 * ((10 * a + 18 * b) % 27) + b % 3
  | 3 => 3 * ((17 * a + 9 * b) % 27) + (2 * b) % 3
  | 4 => 3 * ((19 * a + 9 * b) % 27) + b % 3
  | _ => 3 * ((26 * a) % 27) + (2 * b) % 3

private lemma stabVal_lt (k : Fin 6) (x : ℕ) : stabVal k x < 81 := by
  fin_cases k <;> simp only [stabVal] <;> omega

private def stab (k : Fin 6) (x : Fin 81) : Fin 81 := ⟨stabVal k x.val, stabVal_lt k x.val⟩

private def stabInvIdx (k : Fin 6) : Fin 6 :=
  match k.val with
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | _ => 5

private lemma stab_left_inv : ∀ k : Fin 6, ∀ x : Fin 81, stab (stabInvIdx k) (stab k x) = x := by
  decide +kernel

private lemma stab_inj (k : Fin 6) : Function.Injective (stab k) := by
  intro x y h
  have := congrArg (stab (stabInvIdx k)) h
  simpa [stab_left_inv] using this

private lemma stab_S_inv : ∀ k : Fin 6, ∀ x : Fin 81,
    S_mask.testBit (stab k x).val = S_mask.testBit x.val := by
  decide +kernel

private lemma linear_sub_mod27 (u c a1 b1 a2 b2 : ℕ) (ha1 : a1 < 27) (hb1 : b1 < 27)
    (ha2 : a2 < 3) (hb2 : b2 < 3) :
    ((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27) % 27 =
      (u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3)) % 27 := by
  have hB : (u * b1 + 9 * c * b2) % 27 < 27 := Nat.mod_lt _ (by omega)
  have h1 : (((u * a1 + 9 * c * a2 : ℕ) % 27 : ℕ) : ℤ) ≡ (u : ℤ) * a1 + 9 * c * a2 [ZMOD 27] := by
    rw [Int.natCast_emod]; push_cast; exact Int.mod_modEq _ _
  have h2 : (((u * b1 + 9 * c * b2 : ℕ) % 27 : ℕ) : ℤ) ≡ (u : ℤ) * b1 + 9 * c * b2 [ZMOD 27] := by
    rw [Int.natCast_emod]; push_cast; exact Int.mod_modEq _ _
  have h3 : (27 : ℤ) ≡ 0 [ZMOD 27] := by decide
  have hlhs : ((((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ)) ≡
      (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) [ZMOD 27] := by
    have hcast : (((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ) =
        (((u * a1 + 9 * c * a2) % 27 : ℕ) : ℤ) + 27 - (((u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ) := by omega
    rw [hcast]
    have hsub := (h1.add h3).sub h2
    have hring : ((u : ℤ) * a1 + 9 * c * a2 + 0 - ((u : ℤ) * b1 + 9 * c * b2)) =
        (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) := by ring
    rwa [hring] at hsub
  have hr1 : ((((a1 + 27 - b1 : ℕ) % 27 : ℕ) : ℤ)) ≡ (a1 : ℤ) - b1 [ZMOD 27] := by
    rw [Int.natCast_emod]
    have hcast : ((a1 + 27 - b1 : ℕ) : ℤ) = (a1 : ℤ) - b1 + 27 := by omega
    rw [hcast]
    exact (Int.mod_modEq _ _).trans (by simp [Int.ModEq])
  have hr2 : (9 : ℤ) * ((((a2 + 3 - b2 : ℕ) % 3 : ℕ) : ℤ)) ≡ 9 * ((a2 : ℤ) - b2) [ZMOD 27] := by
    have hmod : ((((a2 + 3 - b2 : ℕ) % 3 : ℕ) : ℤ)) ≡ (a2 : ℤ) - b2 [ZMOD 3] := by
      rw [Int.natCast_emod]
      have hcast : ((a2 + 3 - b2 : ℕ) : ℤ) = (a2 : ℤ) - b2 + 3 := by omega
      rw [hcast]
      have h3' : (3 : ℤ) ≡ 0 [ZMOD 3] := by decide
      exact (Int.mod_modEq _ _).trans (by simp [Int.ModEq])
    rw [Int.modEq_iff_dvd] at hmod ⊢
    obtain ⟨q, hq⟩ := hmod
    exact ⟨q, by linarith⟩
  have hrhs : (((u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3) : ℕ) : ℤ)) ≡
      (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) [ZMOD 27] := by
    have hm1 := (Int.ModEq.refl (u : ℤ)).mul hr1
    have hm2 := (Int.ModEq.refl (c : ℤ)).mul hr2
    have hadd := hm1.add hm2
    have hcast1 : (((u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3) : ℕ) : ℤ)) =
        (u : ℤ) * (((a1 + 27 - b1) % 27 : ℕ) : ℤ) + (c : ℤ) * (9 * (((a2 + 3 - b2) % 3 : ℕ) : ℤ)) := by
      push_cast; ring
    have hcast2 : (u : ℤ) * ((a1 : ℤ) - b1) + (c : ℤ) * (9 * ((a2 : ℤ) - b2)) =
        (u : ℤ) * ((a1 : ℤ) - b1) + 9 * (c : ℤ) * ((a2 : ℤ) - b2) := by ring
    rwa [← hcast1, hcast2] at hadd
  have heq : ((((u * a1 + 9 * c * a2) % 27 + 27 - (u * b1 + 9 * c * b2) % 27 : ℕ) : ℤ)) % 27 =
      (((u * ((a1 + 27 - b1) % 27) + 9 * c * ((a2 + 3 - b2) % 3) : ℕ) : ℤ)) % 27 :=
    hlhs.trans hrhs.symm
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using heq)

private lemma linear_sub_mod3 (a2 b2 : ℕ) (ha2 : a2 < 3) (hb2 : b2 < 3) :
    ((2 * a2) % 3 + 3 - (2 * b2) % 3) % 3 = (2 * ((a2 + 3 - b2) % 3)) % 3 := by
  omega

private lemma stab_sub81 (k : Fin 6) (a b : Fin 81) :
    sub81 (stab k a).val (stab k b).val = (stab k ⟨sub81 a.val b.val, sub81_lt _ _⟩).val := by
  have ha := a.isLt
  have hb := b.isLt
  have hdiv3 : ∀ x y : ℕ, y < 3 → (3 * x + y) / 3 = x := fun x y hy => by omega
  have hmod3 : ∀ x y : ℕ, y < 3 → (3 * x + y) % 3 = y := fun x y hy => by omega
  fin_cases k <;>
    simp only [stab, stabVal, sub81, hdiv3 _ _ (Nat.mod_lt _ (by omega)),
      hmod3 _ _ (Nat.mod_lt _ (by omega))]
  · rw [show a.val / 3 % 27 = a.val / 3 by omega, show b.val / 3 % 27 = b.val / 3 by omega,
        show a.val % 3 % 3 = a.val % 3 by omega, show b.val % 3 % 3 = b.val % 3 by omega,
        Nat.mod_mod, Nat.mod_mod]
  · rw [show 18 * (a.val % 3) = 9 * 2 * (a.val % 3) by ring,
        show 18 * (b.val % 3) = 9 * 2 * (b.val % 3) by ring,
        show 18 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 2 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 8 2 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        linear_sub_mod3 _ _ (by omega) (by omega)]
  · rw [show 18 * (a.val % 3) = 9 * 2 * (a.val % 3) by ring,
        show 18 * (b.val % 3) = 9 * 2 * (b.val % 3) by ring,
        show 18 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 2 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 10 2 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        show a.val % 3 % 3 = a.val % 3 by omega, show b.val % 3 % 3 = b.val % 3 by omega, Nat.mod_mod]
  · rw [show 9 * (a.val % 3) = 9 * 1 * (a.val % 3) by ring,
        show 9 * (b.val % 3) = 9 * 1 * (b.val % 3) by ring,
        show 9 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 1 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 17 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        linear_sub_mod3 _ _ (by omega) (by omega)]
  · rw [show 9 * (a.val % 3) = 9 * 1 * (a.val % 3) by ring,
        show 9 * (b.val % 3) = 9 * 1 * (b.val % 3) by ring,
        show 9 * ((a.val % 3 + 3 - b.val % 3) % 3) = 9 * 1 * ((a.val % 3 + 3 - b.val % 3) % 3) by ring,
        linear_sub_mod27 19 1 _ _ _ _ (by omega) (by omega) (by omega) (by omega),
        show a.val % 3 % 3 = a.val % 3 by omega, show b.val % 3 % 3 = b.val % 3 by omega, Nat.mod_mod]
  · have h26 := linear_sub_mod27 26 0 (a.val / 3) (b.val / 3) (a.val % 3) (b.val % 3)
      (by omega) (by omega) (by omega) (by omega)
    simp only [mul_zero, zero_mul, add_zero] at h26
    rw [h26, linear_sub_mod3 _ _ (by omega) (by omega)]

private lemma stab_adj (k : Fin 6) (a b : Fin 81) : t (stab k a) (stab k b) = t a b := by
  rw [t_eq_cayley, t_eq_cayley, stab_sub81]
  exact stab_S_inv k ⟨sub81 a.val b.val, sub81_lt _ _⟩

/- ### Pure-kernel certificate verifier for independent set upper bounds -/

private def P (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 81), (∀ x ∈ s, m.testBit x.val = true) →
    G.IsIndepSet (s : Set (Fin 81)) → s.card < k

private def clrBit (m v : ℕ) : ℕ := m ^^^ (m &&& 2 ^ v)

private def clrv (m v : ℕ) : ℕ :=
  let m' := clrBit m v
  m' ^^^ (m' &&& R v)

private def removePair (m a b : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b))

private def removeFive (m a b c d e : ℕ) : ℕ :=
  m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d ||| 2 ^ e))

private lemma tb_clrBit {m v x : ℕ} (h : m.testBit x = true) (hx : x ≠ v) :
    (clrBit m v).testBit x = true := by
  simp [clrBit, Nat.testBit_xor, Nat.testBit_and, h, Nat.testBit_two_pow_of_ne hx.symm]

private lemma tb_clear {r q x : ℕ} (h : r.testBit x = true) (hq : q.testBit x = false) :
    (r ^^^ (r &&& q)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_and, h, hq]

private lemma mem_clrv {m v x : ℕ} (hm : m.testBit x = true) (hv : x ≠ v)
    (hn : (R v).testBit x = false) : (clrv m v).testBit x = true :=
  tb_clear (tb_clrBit hm hv) hn

private lemma card_le_erase_add_one {s : Finset (Fin 81)} {a : Fin 81} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

private lemma erase_val (s : Finset (Fin 81)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 81
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

private lemma not_adj_bit {s : Finset (Fin 81)} (hs : G.IsIndepSet (s : Set (Fin 81)))
    {x y : Fin 81} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    (R x.val).testBit y.val = false :=
  Bool.eq_false_iff.mpr (hs hx hy hne)

private lemma pair_erase (s : Finset (Fin 81)) (a b : ℕ) (hind : G.IsIndepSet (s : Set (Fin 81)))
    (hab : (R a).testBit b = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b := by
  by_cases hvs : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := hvs
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    have hya : y.val ≠ a := fun h => hyx (Fin.ext (h.trans hxa.symm))
    refine ⟨hya, fun hyb => ?_⟩
    have hadj : G.Adj x y := by show t x y = true; rw [← R_adj, hxa, hyb]; exact hab
    exact hind hx hys (G.ne_of_adj hadj) hadj
  · push Not at hvs
    obtain ⟨s', hss, hc, hv⟩ := erase_val s b
    exact ⟨s', hss, hc, fun x hx => ⟨hvs x (hss hx), hv x hx⟩⟩

/-- Any independent set meets a 5-cycle `a-b-c-d-e-a` in at most 2 vertices. -/
private lemma c5_erase (s : Finset (Fin 81)) (a b c d e : ℕ)
    (hind : G.IsIndepSet (s : Set (Fin 81)))
    (hab : (R a).testBit b = true) (hbc : (R b).testBit c = true)
    (hcd : (R c).testBit d = true) (hde : (R d).testBit e = true)
    (hea : (R e).testBit a = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 2 ∧
      ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c ∧ x.val ≠ d ∧ x.val ≠ e := by
  by_cases ha : ∃ u ∈ s, u.val = a
  · obtain ⟨u, hu, hua⟩ := ha
    have hne_b : ∀ x ∈ s.erase u, x.val ≠ b := by
      intro x hx hxb
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hadj : G.Adj u x := by show t u x = true; rw [← R_adj, hua, hxb]; exact hab
      exact hind hu hxs (G.ne_of_adj hadj) hadj
    have hne_e : ∀ x ∈ s.erase u, x.val ≠ e := by
      intro x hx hxe
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hadj : G.Adj x u := by show t x u = true; rw [← R_adj, hxe, hua]; exact hea
      exact hind hxs hu (G.ne_of_adj hadj) hadj
    obtain ⟨s', hs'sub, hs'card, hs'av⟩ :=
      pair_erase (s.erase u) c d (hind.mono (coe_subset.mpr (erase_subset _ _))) hcd
    refine ⟨s', hs'sub.trans (erase_subset _ _), ?_, fun x hx => ?_⟩
    · have := card_le_erase_add_one (s := s) (a := u); omega
    · have hxu := hs'sub hx
      have hxa : x.val ≠ a := fun h => (mem_erase.mp hxu).1 (Fin.ext (h.trans hua.symm))
      exact ⟨hxa, hne_b x hxu, (hs'av x hx).1, (hs'av x hx).2, hne_e x hxu⟩
  · push Not at ha
    obtain ⟨s1, hs1sub, hs1card, hs1av⟩ := pair_erase s b c hind hbc
    obtain ⟨s2, hs2sub, hs2card, hs2av⟩ :=
      pair_erase s1 d e (hind.mono (coe_subset.mpr hs1sub)) hde
    refine ⟨s2, hs2sub.trans hs1sub, by omega, fun x hx => ?_⟩
    have hx1 := hs2sub hx
    exact ⟨ha x (hs1sub hx1), (hs1av x hx1).1, (hs1av x hx1).2, (hs2av x hx).1, (hs2av x hx).2⟩

private lemma P_branch (m v k : ℕ) (h1 : P (clrv m v) k) (h2 : P (clrBit m v) (k + 1)) :
    P m (k + 1) := by
  intro s hs hind
  by_cases hvs : ∃ a ∈ s, a.val = v
  · obtain ⟨a, ha, hav⟩ := hvs
    have hsub : ∀ x ∈ s.erase a, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxa, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun h => hxa (Fin.ext (h.trans hav.symm))
      exact mem_clrv (hs x hxs) hne (hav ▸ not_adj_bit hind ha hxs hxa.symm)
    have := h1 _ hsub (hind.mono (coe_subset.mpr (erase_subset _ _)))
    have := card_erase_add_one ha
    omega
  · push Not at hvs
    exact h2 s (fun x hx => tb_clrBit (hs x hx) (hvs x hx)) hind

private def neighborsWithinB (m v a b : ℕ) : Bool :=
  let row := m &&& R v
  row == (row &&& (2 ^ a ||| 2 ^ b))

private lemma neighbor_mem {m v a b x : ℕ} (h : neighborsWithinB m v a b = true)
    (hm : m.testBit x = true) (hx : (R v).testBit x = true) : x = a ∨ x = b := by
  simp only [neighborsWithinB, beq_iff_eq] at h
  have hb := congrArg (fun y : ℕ => y.testBit x) h
  by_contra! hn
  simp [Nat.testBit_and, Nat.testBit_or, hm, hx,
    Nat.testBit_two_pow_of_ne hn.1.symm, Nat.testBit_two_pow_of_ne hn.2.symm] at hb

private lemma P_leaf (m v a k : ℕ) (hn : neighborsWithinB m v a a = true)
    (hi : P (clrv m v) k) : P m (k + 1) := by
  intro s hs hInd
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun he => hxu (Fin.ext (he.trans huv.symm))
      exact mem_clrv (hs x hxs) hne (huv ▸ not_adj_bit hInd hu hxs hxu.symm)
    have := hi _ hmem (hInd.mono (coe_subset.mpr (erase_subset _ _)))
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      all_goals exact hav x hx h
    have := hi _ hmem (hInd.mono (coe_subset.mpr hsub)); omega

private lemma P_fold_single (m v a b k : ℕ) (hn : neighborsWithinB m v a b = true)
    (hi : P (clrv m v) (k + 1)) (s : Finset (Fin 81))
    (hs : ∀ x ∈ s, m.testBit x.val = true) (hInd : G.IsIndepSet (s : Set (Fin 81)))
    (hkeep : ∀ x ∈ s, x.val ≠ b) : s.card < k + 2 := by
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun he => hxu (Fin.ext (he.trans huv.symm))
      exact mem_clrv (hs x hxs) hne (huv ▸ not_adj_bit hInd hu hxs hxu.symm)
    have := hi _ hmem (hInd.mono (coe_subset.mpr (erase_subset _ _)))
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact hav x hx h
      · exact hkeep x (hsub hx) h
    have := hi _ hmem (hInd.mono (coe_subset.mpr hsub)); omega

private lemma P_fold (m v a b k : ℕ) (hn : neighborsWithinB m v a b = true)
    (hi : P (clrv m v) (k + 1)) (hb : P (clrv (clrv m a) b) k) : P m (k + 2) := by
  intro s hs hInd
  by_cases ha : ∃ u ∈ s, u.val = a
  · by_cases hb' : ∃ w ∈ s, w.val = b
    · obtain ⟨u, hu, hua⟩ := ha
      obtain ⟨w, hw, hwb⟩ := hb'
      let rem := (s.erase u).erase w
      have hmem : ∀ x ∈ rem, (clrv (clrv m a) b).testBit x.val = true := by
        intro x hx
        obtain ⟨hxw, hx'⟩ := mem_erase.mp hx
        obtain ⟨hxu, hxs⟩ := mem_erase.mp hx'
        have hxa : x.val ≠ a := fun he => hxu (Fin.ext (he.trans hua.symm))
        have hxb : x.val ≠ b := fun he => hxw (Fin.ext (he.trans hwb.symm))
        exact mem_clrv (mem_clrv (hs x hxs) hxa (hua ▸ not_adj_bit hInd hu hxs hxu.symm))
          hxb (hwb ▸ not_adj_bit hInd hw hxs hxw.symm)
      have hsmall := hb _ hmem (hInd.mono (coe_subset.mpr ((erase_subset _ _).trans (erase_subset _ _))))
      have hcu := card_le_erase_add_one (s := s) (a := u)
      have hcw : (s.erase u).card ≤ rem.card + 1 := card_le_erase_add_one (s := s.erase u) (a := w)
      omega
    · exact P_fold_single m v a b k hn hi s hs hInd (by simpa using hb')
  · have hsym : neighborsWithinB m v b a = true := by
      simpa [neighborsWithinB, Nat.or_comm] using hn
    exact P_fold_single m v b a k hsym hi s hs hInd (by simpa using ha)

private def top (m : ℕ) : ℕ :=
  let (a, m) := if m >>> 64 = 0 then (0, m) else (64, m >>> 64)
  let (b, m) := if m >>> 32 = 0 then (a, m) else (a + 32, m >>> 32)
  let (c, m) := if m >>> 16 = 0 then (b, m) else (b + 16, m >>> 16)
  let (d, m) := if m >>> 8 = 0 then (c, m) else (c + 8, m >>> 8)
  let (e, m) := if m >>> 4 = 0 then (d, m) else (d + 4, m >>> 4)
  let (f, m) := if m >>> 2 = 0 then (e, m) else (e + 2, m >>> 2)
  if m >>> 1 = 0 then f else f + 1

private def smallMask : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => if m = 0 then true else smallMask k (clrBit m (top m))

private lemma smallMask_sound (k m : ℕ) (h : smallMask k m = true) : P m k := by
  induction k generalizing m with
  | zero => simp [smallMask] at h
  | succ k ih =>
    intro s hs hInd
    by_cases hzero : m = 0
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa [hzero] using hs x hx)
      simp [he]
    · have ht : smallMask k (clrBit m (top m)) = true := by simpa [smallMask, hzero] using h
      obtain ⟨s', hsub, hcard, hav⟩ := erase_val s (top m)
      have hm : ∀ x ∈ s', (clrBit m (top m)).testBit x.val = true := fun x hx =>
        tb_clrBit (hs x (hsub hx)) (hav x hx)
      have := ih _ ht s' hm (hInd.mono (coe_subset.mpr hsub)); omega

private def checkEdges : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], m, k => smallMask k m
  | (a, b) :: rest, m, k =>
    match k with
    | 0 => false
    | k' + 1 => (R a).testBit b && checkEdges rest (removePair m a b) k'

private lemma checkEdges_sound (es : List (ℕ × ℕ)) :
    ∀ m k, checkEdges es m k = true → P m k := by
  induction es with
  | nil => intro m k h; exact smallMask_sound k m h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro m k h
    cases k with
    | zero => simp [checkEdges] at h
    | succ k' =>
      simp only [checkEdges, Bool.and_eq_true] at h
      obtain ⟨hab, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := pair_erase s a b hind hab
      have hm : ∀ x ∈ s', (removePair m a b).testBit x.val = true := by
        intro x hx
        obtain ⟨ha, hb⟩ := hav x hx
        simp [removePair, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm]
      have := ih _ _ hrest s' hm (hind.mono (coe_subset.mpr hsub)); omega

private def checkCover : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], es, m, k => checkEdges es m k
  | (a, b, c, d, e) :: rest, es, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      (R a).testBit b && (R b).testBit c && (R c).testBit d &&
      (R d).testBit e && (R e).testBit a &&
      checkCover rest es (removeFive m a b c d e) k'

private lemma checkCover_sound (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkCover cs es m k = true → P m k := by
  induction cs with
  | nil => exact checkEdges_sound es
  | cons q rest ih =>
    rcases q with ⟨a, b, c, d, e⟩
    intro m k h
    match k with
    | 0 | 1 => simp [checkCover] at h
    | k' + 2 =>
      simp only [checkCover, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hea⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := c5_erase s a b c d e hind hab hbc hcd hde hea
      have hm : ∀ x ∈ s', (removeFive m a b c d e).testBit x.val = true := by
        intro x hx
        obtain ⟨ha, hb, hc, hd, he⟩ := hav x hx
        simp [removeFive, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm, hd.symm, he.symm]
      have := ih _ _ hrest s' hm (hind.mono (coe_subset.mpr hsub)); omega

private inductive Cert where
  | S
  | C (c5s : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (edges : List (ℕ × ℕ))
  | L (v a : ℕ) (next : Cert)
  | F (v a b : ℕ) (take both : Cert)
  | B (v : ℕ) (take skip : Cert)

private def checkCert : Cert → ℕ → ℕ → Bool
  | .S, m, k => smallMask k m
  | .C cs es, m, k => checkCover cs es m k
  | .L v a next, m, k =>
    match k with
    | 0 => false
    | k' + 1 => neighborsWithinB m v a a && checkCert next (clrv m v) k'
  | .F v a b take both, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      neighborsWithinB m v a b &&
      checkCert take (clrv m v) (k' + 1) &&
      checkCert both (clrv (clrv m a) b) k'
  | .B v take skip, m, k =>
    match k with
    | 0 => false
    | k' + 1 => checkCert take (clrv m v) k' && checkCert skip (clrBit m v) (k' + 1)

private lemma checkCert_sound (c : Cert) : ∀ m k, checkCert c m k = true → P m k := by
  induction c with
  | S => intro m k h; exact smallMask_sound k m h
  | C cs es => intro m k h; exact checkCover_sound cs es m k h
  | L v a next ih =>
    intro m k h
    cases k with
    | zero => simp [checkCert] at h
    | succ k' =>
      simp only [checkCert, Bool.and_eq_true] at h
      exact P_leaf m v a k' h.1 (ih _ _ h.2)
  | F v a b take both ih1 ih2 =>
    intro m k h
    match k with
    | 0 | 1 => simp [checkCert] at h
    | k' + 2 =>
      simp only [checkCert, Bool.and_eq_true] at h
      exact P_fold m v a b k' h.1.1 (ih1 _ _ h.1.2) (ih2 _ _ h.2)
  | B v take skip ih1 ih2 =>
    intro m k h
    cases k with
    | zero => simp [checkCert] at h
    | succ k' =>
      simp only [checkCert, Bool.and_eq_true] at h
      exact P_branch m v k' (ih1 _ _ h.1) (ih2 _ _ h.2)

/- ### Orbit-branching reduction using the order-6 stabilizer `H` -/

private def maskStabInv (m : ℕ) : Bool :=
  (List.finRange 6).all fun k =>
    (List.finRange 81).all fun x => m.testBit (stab k x).val == m.testBit x.val

private def orbitOK (orbMask rep : ℕ) : Bool :=
  (List.finRange 81).all fun x =>
    !(orbMask.testBit x.val) || (List.finRange 6).any fun k => (stab k x).val == rep

private lemma P_orbit (m orbMask rep k : ℕ)
    (hinv : maskStabInv m = true)
    (horb : orbitOK orbMask rep = true)
    (hTake : P (clrv m rep) k)
    (hSkip : P (m ^^^ (m &&& orbMask)) (k + 1)) : P m (k + 1) := by
  intro s hs hind
  by_cases hhit : ∃ w ∈ s, orbMask.testBit w.val = true
  · obtain ⟨w, hw, hwb⟩ := hhit
    simp only [orbitOK, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      beq_iff_eq] at horb
    have hwx := horb w (List.mem_finRange w)
    rcases hwx with hfalse | ⟨g, _, hgw⟩
    · rw [hwb] at hfalse; contradiction
    let s' : Finset (Fin 81) := s.image (stab g)
    have hcard_eq : s'.card = s.card := Finset.card_image_of_injective s (stab_inj g)
    have hind' : G.IsIndepSet (s' : Set (Fin 81)) := by
      intro x hx y hy hxy hadj
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hne0 : x0 ≠ y0 := fun h => hxy (congrArg (stab g) h)
      have hadj0 : G.Adj x0 y0 := by
        show t x0 y0 = true; rw [← stab_adj g]; exact hadj
      exact hind hx0 hy0 hne0 hadj0
    have hs'm : ∀ x ∈ s', m.testBit x.val = true := by
      intro x hx
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hx
      simp only [maskStabInv, List.all_eq_true, beq_iff_eq] at hinv
      rw [hinv g (List.mem_finRange g) x0 (List.mem_finRange x0)]
      exact hs x0 hx0
    have hgw_mem : stab g w ∈ s' := Finset.mem_image_of_mem (stab g) hw
    have hsub : ∀ x ∈ s'.erase (stab g w), (clrv m rep).testBit x.val = true := by
      intro x hx
      obtain ⟨hxw, hxs'⟩ := mem_erase.mp hx
      have hne : x.val ≠ rep := fun h => hxw (Fin.ext (h.trans hgw.symm))
      exact mem_clrv (hs'm x hxs') hne (hgw ▸ not_adj_bit hind' hgw_mem hxs' hxw.symm)
    have hlt := hTake _ hsub (hind'.mono (coe_subset.mpr (erase_subset _ _)))
    have hce := card_erase_add_one hgw_mem
    omega
  · push Not at hhit
    have hsub : ∀ x ∈ s, (m ^^^ (m &&& orbMask)).testBit x.val = true := by
      intro x hx
      have hfalse : orbMask.testBit x.val = false := Bool.eq_false_iff.mpr (hhit x hx)
      exact tb_clear (hs x hx) hfalse
    exact hSkip s hsub hind

/- ### Checked certificate subtrees and orbit spine -/

private def c0 : Cert := (.C [(12,18,8,17,45),(15,36,4,54,63)] [(26,58),(27,40),(44,76),(67,80)])
private theorem h0 : checkCert c0 0x1102cc44035900c469110 15 = true := by decide +kernel

private def c1 : Cert := (.C [] [(4,36),(8,18),(12,61),(15,50),(17,63),(22,54),(23,69),(26,58),(27,62),(34,66),(42,77),(44,76),(45,80)])
private theorem h1 : checkCert c1 0x13024e44434140cc69110 14 = true := by decide +kernel

private theorem spine_6_inv : maskStabInv 0x1302ce44435940cc69190 = true := by decide +kernel
private theorem spine_6_orb : orbitOK 0x20002004000400800080 7 = true := by decide +kernel
private theorem spine_6 : P 0x1302ce44435940cc69190 15 :=
  P_orbit 0x1302ce44435940cc69190 0x20002004000400800080 7 14 spine_6_inv spine_6_orb
    (checkCert_sound c1 0x13024e44434140cc69110 14 h1)
    (checkCert_sound c0 0x1102cc44035900c469110 15 h0)

private def c2 : Cert := (.L 22 54 (.L 62 27 (.F 4 36 76 (.L 26 58 (.F 23 69 73 (.F 38 7 66 (.F 42 63 77 (.C [(15,46,40,19,50),(8,18,12,45,80)] [(65,34)]) (.L 50 19 (.C [(40,8,18,67,34)] [(65,12),(45,80)]))) (.C [(42,63,15,46,77)] [(8,80),(12,65),(19,50)])) (.C [(8,18,12,45,80)] [(7,38),(50,15),(46,77),(65,34)]))) (.C [(7,38,66,34,40)] [(18,12),(19,50),(23,73),(46,77)]))))
private theorem h2 : checkCert c2 0x1322ec44465540ccc9190 14 = true := by decide +kernel

private theorem spine_5_inv : maskStabInv 0x1322ee44475d40cce9990 = true := by decide +kernel
private theorem spine_5_orb : orbitOK 0x2020000404000080800 11 = true := by decide +kernel
private theorem spine_5 : P 0x1322ee44475d40cce9990 15 :=
  P_orbit 0x1322ee44475d40cce9990 0x2020000404000080800 11 14 spine_5_inv spine_5_orb
    (checkCert_sound c2 0x1322ec44465540ccc9190 14 h2)
    spine_6

private def c3 : Cert := (.B 67 (.C [(41,50,15,63,69),(11,39,45,12,43),(22,16,66,38,70)] [(27,40),(65,44),(68,77)]) (.F 73 40 41 (.F 80 27 45 (.L 58 26 (.B 17 (.C [(7,16,22,70,39),(15,36,69,19,68),(18,12,43,34,66)] [(54,44)]) (.F 77 44 68 (.F 19 50 69 (.F 15 36 63 (.F 4 54 76 (.B 12 (.C [(22,16,7,38,70)] [(11,39),(34,66)]) (.C [(18,39,7,16,66),(11,43,22,70,61)] [(34,65)])) (.C [(7,38,66,18,39)] [(11,61),(12,65)])) (.B 12 (.C [(22,16,7,38,70)] [(11,39),(34,66)]) (.C [(18,39,7,16,66),(11,43,22,70,61)] [(34,65)]))) (.F 4 54 76 (.B 12 (.C [(22,16,7,38,70)] [(11,39),(34,66)]) (.C [(18,39,7,16,66),(11,43,22,70,61)] [(34,65)])) (.C [(7,38,66,18,39)] [(11,61),(12,65)]))) (.C [(7,16,22,70,39),(18,12,43,34,66)] [(4,36),(63,69)])))) (.C [(7,16,22,70,38),(34,43,11,44,65),(50,15,63,69,19)] [(68,77)])) (.L 80 45 (.L 58 26 (.C [(36,4,17,63,15),(54,22,16,65,44),(11,39,18,12,43)] [(66,38),(68,77),(70,76)])))))
private theorem h3 : checkCert c3 0x1327ea4443bd40c4f9890 14 = true := by decide +kernel

private theorem spine_4_inv : maskStabInv 0x1327ee4447fd40ccfd990 = true := by decide +kernel
private theorem spine_4_orb : orbitOK 0x5000000a0000014000 14 = true := by decide +kernel
private theorem spine_4 : P 0x1327ee4447fd40ccfd990 15 :=
  P_orbit 0x1327ee4447fd40ccfd990 0x5000000a0000014000 14 14 spine_4_inv spine_4_orb
    (checkCert_sound c3 0x1327ea4443bd40c4f9890 14 h3)
    spine_5

private def c4 : Cert := (.L 22 54 (.B 17 (.C [(36,15,46,37,69),(7,20,14,74,39),(18,12,47,34,66)] [(44,76),(61,40),(62,68),(64,73)]) (.B 67 (.C [(27,40,8,14,62),(63,15,50,37,69),(11,20,26,74,39),(45,12,47,38,66)] [(64,77),(44,65)]) (.F 73 40 64 (.B 68 (.L 14 46 (.L 50 44 (.C [(7,38,66,18,39),(26,36,69,63,76)] [(11,61),(27,80),(34,65),(12,45)]))) (.F 62 14 27 (.F 77 44 46 (.F 37 50 69 (.F 15 36 63 (.B 12 (.C [(8,76,26,20,80)] [(11,39),(7,38),(34,66)]) (.F 61 11 74 (.L 65 34 (.B 20 (.C [(8,18,39,45,76)] [(38,47)]) (.C [(7,38,66,18,39),(8,76,26,47,80)] []))) (.C [(8,18,66,45,76)] [(7,38),(34,47)]))) (.C [(7,20,80,47,38),(11,39,18,12,61)] [(66,34),(65,74)])) (.B 12 (.C [(8,76,26,20,80)] [(11,39),(7,38),(34,66)]) (.F 61 11 74 (.L 65 34 (.B 20 (.C [(8,18,39,45,76)] [(38,47)]) (.C [(7,38,66,18,39),(8,76,26,47,80)] []))) (.C [(8,18,66,45,76)] [(7,38),(34,47)])))) (.C [(7,20,26,74,39),(34,47,12,18,66)] [(63,69),(8,36),(45,80)])) (.C [(7,38,44,11,39),(15,50,37,69,63),(34,65,12,45,66)] []))) (.C [(63,69,36,26,76),(11,20,66,18,39),(38,44,65,12,47)] [(45,80),(50,37),(62,68)])))))
private theorem h4 : checkCert c4 0x1363fe044f1f40c56d980 14 = true := by decide +kernel

private theorem spine_3_inv : maskStabInv 0x1367fe444fff40cdfdd90 = true := by decide +kernel
private theorem spine_3_orb : orbitOK 0x4010000802000100400 10 = true := by decide +kernel
private theorem spine_3 : P 0x1367fe444fff40cdfdd90 15 :=
  P_orbit 0x1367fe444fff40cdfdd90 0x4010000802000100400 10 14 spine_3_inv spine_3_orb
    (checkCert_sound c4 0x1363fe044f1f40c56d980 14 h4)
    spine_4

private def c5 : Cert := (.F 27 40 62 (.F 8 41 68 (.F 44 23 50 (.F 32 42 64 (.L 63 69 (.L 59 10 (.B 12 (.C [(4,52,20,66,79)] [(16,22),(70,39)]) (.C [(45,39,52,20,66),(4,25,16,47,79)] [(70,22),(43,74)])))) (.C [(20,52,39,45,66)] [(59,69),(74,25),(12,47)])) (.C [(20,52,4,79,66),(45,12,25,74,39)] [(42,63),(47,16),(22,43),(64,70)])) (.C [(12,25,4,52,43),(22,16,66,79,70)] [(23,44),(39,45),(42,63)])) (.F 44 23 50 (.F 32 42 64 (.L 63 69 (.L 59 10 (.B 12 (.C [(4,52,20,66,79)] [(16,22),(70,39)]) (.C [(45,39,52,20,66),(4,25,16,47,79)] [(70,22),(43,74)])))) (.C [(20,52,39,45,66)] [(59,69),(74,25),(12,47)])) (.C [(20,52,4,79,66),(45,12,25,74,39)] [(42,63),(47,16),(22,43),(64,70)])))
private theorem h5 : checkCert c5 0x8475c814bf810ad11510 13 = true := by decide +kernel

private def c6 : Cert := (.L 22 54 (.L 32 64 (.F 44 50 76 (.F 62 27 68 (.F 63 17 69 (.F 36 8 45 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])) (.C [(7,20,52,46,79)] [(47,34),(25,74)])) (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)]))) (.C [(7,39,45,66,79),(12,25,46,52,61)] [(63,69)])) (.L 36 69 (.L 62 68 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])))))))
private theorem h6 : checkCert c6 0x9435e054f1950a561180 13 = true := by decide +kernel

private def c7 : Cert := (.B 8 (.L 27 62 (.F 42 32 63 (.F 23 44 69 (.F 50 19 59 (.B 16 (.C [(4,52,20,70,79),(39,45,12,43,74)] []) (.F 22 43 70 (.L 64 4 (.B 12 (.C [(46,52,20,7,79)] [(34,66),(39,74)]) (.C [(45,39,7,20,66),(34,25,46,79,47)] [(52,61)]))) (.C [] [(4,25),(45,66)]))) (.L 4 64 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(45,39,7,16,66),(22,43,74,61,70)] [(34,47)])))) (.B 16 (.C [(4,52,20,70,79),(39,45,12,43,74)] []) (.F 22 43 70 (.L 64 4 (.B 12 (.C [(46,52,20,7,79)] [(34,66),(39,74)]) (.C [(45,39,7,20,66),(34,25,46,79,47)] [(52,61)]))) (.C [] [(4,25),(45,66)])))) (.L 44 50 (.L 59 46 (.B 12 (.C [(4,52,20,7,79)] [(34,66),(16,22),(70,39)]) (.F 45 39 66 (.C [(4,25,34,43,52),(20,7,16,22,70)] [(47,79),(61,74)]) (.C [] [(4,25),(22,43)]))))))) (.B 4 (.F 42 32 63 (.F 23 44 69 (.F 46 40 59 (.F 19 50 68 (.F 58 27 45 (.L 62 41 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))) (.C [(7,16,22,70,20),(34,43,74,41,47)] [])) (.C [(7,16,22,70,39),(27,18,12,45,58)] [(43,34)])) (.C [(16,22,43,12,47),(18,39,70,20,66)] [(45,58),(62,41)])) (.L 46 40 (.F 58 27 45 (.L 62 68 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))) (.C [(7,16,22,70,20),(34,43,74,68,47)] [])))) (.L 44 50 (.F 46 40 59 (.F 58 27 45 (.L 62 68 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))) (.C [(7,16,22,70,20),(34,43,74,68,47)] [])) (.C [(20,66,16,22,70),(18,12,43,74,39)] [(45,58)])))) (.B 19 (.L 46 59 (.F 23 17 44 (.F 42 36 63 (.F 54 22 45 (.F 58 27 64 (.L 62 41 (.B 12 (.C [(76,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(61,70,76,43,74)] [(34,47)]))) (.C [(7,20,41,74,39)] [(61,12),(47,34)])) (.C [] [(7,20),(18,27),(34,47),(61,74),(41,62)])) (.L 58 64 (.L 62 41 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))))) (.L 36 42 (.L 58 64 (.L 62 41 (.B 12 (.C [(22,16,7,20,70)] [(34,66),(39,74)]) (.C [(18,39,7,16,66),(22,43,74,61,70)] [(34,47)]))))))) (.B 45 (.L 18 27 (.F 42 32 63 (.F 23 44 69 (.F 50 41 59 (.L 62 68 (.C [(20,7,40,46,52),(61,70,22,43,74)] [(64,16),(25,34),(47,79)])) (.C [(25,16,7,40,34),(22,43,52,61,70)] [])) (.L 62 68 (.C [(20,7,40,46,52),(61,70,22,43,74)] [(64,16),(25,34),(47,79)]))) (.L 44 50 (.C [(59,46,25,74,68),(16,7,20,70,22),(40,34,43,52,61)] [(47,79)])))) (.B 16 (.F 34 40 43 (.F 12 18 61 (.F 54 44 63 (.C [(42,32,23,69,36),(17,27,62,41,50),(58,52,20,70,79)] [(39,74),(46,59)]) (.C [(59,46,52,20,68)] [(32,41),(36,27),(58,79),(70,39)])) (.C [(20,41,50,59,68),(17,23,32,42,63)] [(36,69),(44,54),(46,79)])) (.C [(36,42,32,23,69),(17,50,44,54,63)] [(18,39),(58,79),(59,68),(62,41),(20,70)])) (.B 27 (.F 42 32 63 (.C [(23,44,50,41,69),(59,46,25,74,68),(64,43,12,61,70)] [(22,54),(34,47),(39,52),(7,20),(66,79)]) (.C [(22,43,12,61,70),(7,20,68,74,39),(25,34,47,79,46)] [(44,50)])) (.F 36 42 69 (.F 62 41 68 (.F 32 23 64 (.F 17 50 63 (.L 59 46 (.F 44 54 76 (.F 22 43 70 (.B 7 (.C [(18,12,25,34,66)] [(58,52),(61,74)]) (.F 20 52 66 (.C [(18,12,25,74,39)] [(58,79),(47,34),(40,61)]) (.C [] [(47,12),(25,74)]))) (.C [] [(7,40),(18,66),(25,58)])) (.B 7 (.C [(18,12,25,34,66)] [(58,52),(61,74)]) (.F 20 52 66 (.C [(18,12,25,74,39)] [(58,79),(47,34),(40,61)]) (.C [] [(47,12),(25,74)]))))) (.C [(22,43,12,61,70),(18,39,7,20,66),(40,34,47,79,46)] [(52,58),(25,74)])) (.L 22 54 (.L 50 59 (.L 63 76 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])))))) (.F 17 23 63 (.C [(44,54,22,43,76),(64,58,52,39,70),(7,40,34,66,79)] [(18,12),(25,46)]) (.C [(22,43,12,61,70),(18,39,7,79,66)] [(64,58),(52,46),(25,34)]))) (.L 17 50 (.L 62 68 (.F 44 54 76 (.F 22 43 70 (.L 64 58 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)]))) (.C [] [(7,40),(18,66),(46,25)])) (.L 64 58 (.B 7 (.C [(18,12,25,34,66)] [(46,52),(61,74)]) (.C [(20,52,39,18,66),(74,25,34,40,61)] [(12,47),(46,79)])))))))))))))
private theorem h7 : checkCert c7 0x9475ec54ff950adf1190 14 = true := by decide +kernel

private theorem spine_2_inv : maskStabInv 0x1b67fec54fff50edfddb0 = true := by decide +kernel
private theorem spine_2_orb : orbitOK 0x80000810000102000020 5 = true := by decide +kernel
private theorem spine_2 : P 0x1b67fec54fff50edfddb0 15 :=
  P_orbit 0x1b67fec54fff50edfddb0 0x80000810000102000020 5 14 spine_2_inv spine_2_orb
    (P_branch 0x947dec54ff950adf1590 67 13 (checkCert_sound c5 0x8475c814bf810ad11510 13 h5) (P_branch 0x9475ec54ff950adf1590 10 13 (checkCert_sound c6 0x9435e054f1950a561180 13 h6) (checkCert_sound c7 0x9475ec54ff950adf1190 14 h7)))
    spine_3

private def c8 : Cert := (.L 30 65 (.F 7 40 67 (.F 22 54 70 (.F 66 18 45 (.B 14 (.L 77 68 (.L 15 50 (.L 80 27 (.F 26 58 76 (.F 37 4 69 (.C [(10,19,25,73,41)] []) .S) (.C [] [(19,69),(41,73)]))))) (.B 41 (.L 23 23 (.L 42 77 (.L 80 27 (.F 19 25 68 (.F 15 46 64 (.C [(4,37,58,26,76)] []) (.C [] [(26,76)])) (.C [] [(26,76)]))))) (.F 62 27 68 (.F 47 26 80 (.F 8 58 76 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)])))) (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)]))) (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))))) (.L 26 26 (.L 46 25 (.L 50 50 (.L 69 23 (.C [(4,10,42,73,64)] [])))))))) (.L 26 47 (.B 10 (.L 69 37 (.L 50 15 (.F 25 46 73 (.C [(14,62,68,77,64)] []) (.C [] [(62,68)])))) (.B 14 (.L 77 68 (.L 15 50 (.C [(4,25,19,69,37)] [(41,73)]))) (.F 23 69 73 (.L 42 77 (.F 41 50 62 (.F 19 25 68 (.C [(4,37,46,15,64)] []) .S) (.C [] [(46,25),(4,64)]))) (.C [] [(50,15),(46,77),(62,68)])))))) (.L 66 18 (.F 58 25 27 (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.C [(15,50,41,47,68)] [(69,23),(14,42)])))) (.L 22 70 (.L 25 4 (.L 26 47 (.L 45 66 (.B 14 (.C [] [(10,41),(69,37),(50,15),(68,77)]) (.F 23 10 69 (.C [(37,50,41,62,68)] [(15,64),(42,77)]) (.C [] [(50,15),(62,68),(64,77)])))))))))
private theorem h8 : checkCert c8 0x1327f4444e7204eccc590 13 = true := by decide +kernel

private def c9 : Cert := (.F 22 43 70 (.F 25 4 57 (.F 27 40 62 (.F 39 30 45 (.F 66 20 79 (.B 5 (.L 64 32 (.L 42 10 (.F 8 41 68 (.C [(23,44,50,59,69)] []) .S))) (.B 32 (.C [(15,50,44,77,68)] [(8,14),(10,59),(37,69)]) (.F 26 47 59 (.L 65 44 (.B 14 (.C [] [(10,41),(69,37),(50,15),(68,77)]) (.F 8 41 68 (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)])) .S))) (.C [] [(15,64),(23,44),(42,77)])))) (.L 8 8 (.B 5 (.L 64 32 (.L 42 10 (.C [(23,44,50,59,69)] []))) (.F 15 50 64 (.L 37 69 (.F 59 10 65 (.C [(23,32,42,77,44)] []) .S)) (.C [] [(42,10),(23,69)]))))) (.B 14 (.C [(10,41,32,26,59),(15,50,44,77,68)] [(37,69)]) (.F 8 41 68 (.L 47 26 (.B 23 (.C [] [(42,77),(59,50),(37,5),(15,64)]) (.F 10 42 59 (.C [(44,50,15,5,77)] [(32,64),(37,69)]) (.C [] [(37,5),(15,64)])))) (.C [] [(5,26),(23,44)])))) (.F 39 30 45 (.F 20 26 66 (.L 47 79 (.B 5 (.L 64 32 (.L 42 10 (.C [(23,44,50,59,69)] []))) (.F 15 50 64 (.L 37 69 (.F 59 10 65 (.C [(23,32,42,77,44)] []) .S)) (.C [] [(42,10),(23,69)])))) (.L 65 44 (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)])))) (.L 47 26 (.B 23 (.C [] [(42,77),(59,50),(37,5),(15,64)]) (.F 10 42 59 (.C [(44,50,15,5,77)] [(32,64),(37,69)]) (.C [] [(37,5),(15,64)])))))) (.L 45 39 (.F 27 40 62 (.F 30 20 65 (.B 5 (.C [(8,41,50,59,68)] [(42,32),(44,23)]) (.C [(15,50,41,8,68),(14,23,44,77,42)] [(32,26),(59,69)])) (.C [] [(15,50),(23,69),(42,77)])) (.F 15 5 50 (.C [(20,26,32,65,30)] [(42,77),(44,23),(59,69)]) (.C [] [(20,30),(42,32),(23,69)]))))) (.L 4 25 (.L 45 66 (.F 27 40 62 (.B 5 (.C [(8,41,50,59,68)] [(42,32),(44,23)]) (.C [(15,50,41,8,68),(47,14,23,32,26)] [(42,77),(44,65),(59,69)])) (.L 47 26 (.C [(15,5,65,44,50)] [(59,69),(23,32),(42,77)]))))))
private theorem h9 : checkCert c9 0xa0774a04bfa14ed0c530 13 = true := by decide +kernel

private def c10 : Cert := (.L 27 62 (.F 22 43 70 (.L 61 30 (.F 39 7 45 (.F 20 26 66 (.F 47 57 79 (.B 5 (.F 42 10 32 (.L 64 4 (.F 23 44 69 (.C [(19,25,46,59,50)] []) (.C [] [(25,46)]))) (.C [] [(25,46),(44,50)])) (.B 10 (.L 69 37 (.F 25 46 73 (.C [(15,50,44,77,64)] [(32,65)]) (.C [] [(32,65),(44,50)]))) (.B 32 (.C [(15,46,77,44,50)] [(59,69),(37,4),(25,73)]) (.F 42 73 77 (.F 23 44 69 (.L 65 59 (.F 19 25 50 (.C [(4,37,46,15,64)] []) .S)) (.C [(4,25,46,15,64)] [])) (.C [] [(4,37),(15,50),(19,69),(59,65)]))))) (.B 5 (.L 64 32 (.L 42 10 (.C [(23,44,50,59,69)] []))) (.F 15 50 64 (.L 37 69 (.F 59 10 65 (.C [(23,32,42,77,44)] []) .S)) (.C [] [(42,10),(23,69)])))) (.L 65 44 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)])))))) (.L 47 26 (.B 5 (.F 42 10 32 (.L 64 4 (.F 23 44 69 (.C [(19,25,46,59,50)] []) (.C [] [(25,46)]))) (.C [] [(25,46),(44,50)])) (.B 10 (.L 69 37 (.F 25 46 73 (.C [(15,50,44,77,64)] [(32,65)]) (.C [] [(32,65),(44,50)]))) (.B 32 (.C [(15,46,77,44,50)] [(59,69),(37,4),(25,73)]) (.F 42 73 77 (.F 23 44 69 (.L 65 59 (.F 19 25 50 (.C [(4,37,46,15,64)] []) .S)) (.C [(4,25,46,15,64)] [])) (.C [] [(4,37),(15,50),(19,69),(59,65)])))))))) (.L 4 25 (.L 7 7 (.L 45 66 (.L 47 26 (.B 5 (.L 42 32 (.C [(19,50,44,23,69)] [(46,59)])) (.F 15 46 50 (.C [(19,32,65,59,69),(23,44,77,42,73)] []) (.C [] [(65,32),(42,73),(23,69)])))))))))
private theorem h10 : checkCert c10 0xa2676a04fca14ed884b0 13 = true := by decide +kernel

private def c11 : Cert := (.L 7 40 (.L 43 30 (.F 18 27 66 (.B 5 (.L 42 32 (.F 46 25 59 (.L 58 45 (.F 4 17 54 (.C [(23,44,50,19,69)] [(41,47),(62,68)]) (.C [(19,68,47,41,69)] []))) (.C [(17,23,44,54,45)] [(47,41)]))) (.B 17 (.L 44 54 (.L 58 25 (.C [(15,46,14,47,68),(19,32,80,59,69)] [(42,73),(41,62)]))) (.F 4 25 54 (.F 45 58 80 (.B 32 (.C [(44,50,15,46,77)] [(69,59),(14,47),(62,68)]) (.F 26 47 59 (.L 65 44 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.C [(23,44,77,42,73)] []))) (.L 65 44 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)]))))) (.C [(15,50,41,47,68),(65,32,23,69,59)] [(62,14),(42,77)])))) (.F 4 25 54 (.B 5 (.C [(44,23,32,19,50),(41,47,68,59,69)] []) (.B 32 (.C [(14,46,15,68,47)] [(69,59),(50,44)]) (.F 26 47 59 (.L 65 44 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [] [(41,50),(19,68),(15,46),(42,77)]) (.C [] [(50,15),(46,77)])))) (.C [(23,44,77,42,73)] [])))) (.C [(15,5,65,59,50),(68,47,14,42,77)] [(23,32),(41,69)])))))
private theorem h11 : checkCert c11 0x122364c44ff014e8ec0b0 13 = true := by decide +kernel

private def c12 : Cert := (.F 42 10 32 (.F 64 4 58 (.B 19 (.L 46 59 (.F 23 17 44 (.F 47 41 57 (.C [(7,20,66,18,39)] [(45,76),(27,62)]) (.C [(18,27,76,45,39)] [])) (.C [(18,39,7,20,66)] [(57,47),(41,62)]))) (.F 25 46 57 (.B 41 (.C [(7,39,18,66,79),(23,17,27,76,44)] [(59,68)]) (.F 47 68 79 (.L 62 27 (.F 7 20 39 (.L 18 66 (.F 45 17 76 (.C [(23,44,50,59,69)] []) (.C [] [(59,69)]))) (.C [(17,23,69,59,50)] [(44,76)]))) (.C [(18,27,17,45,39)] [(50,44),(23,69)]))) (.F 18 27 39 (.F 20 41 68 (.L 62 62 (.L 69 23 (.C [(17,45,76,44,50)] []))) (.C [(17,23,44,76,45)] [])) (.C [(23,44,50,41,69)] [(20,68)])))) (.L 46 59 (.F 18 39 66 (.C [(7,20,41,47,57),(23,44,50,19,69)] [(62,68)]) (.C [(23,44,50,19,69)] [(41,47),(62,68)])))) (.L 69 69 (.F 25 46 57 (.F 44 50 76 (.F 17 27 45 (.C [(18,39,7,20,66)] [(62,68),(47,79)]) (.C [(7,20,68,47,79)] [])) (.C [(18,39,7,20,66)] [(62,68),(47,79)])) (.L 20 68 (.L 62 27 (.C [(17,45,76,44,50)] [(18,39)]))))))
private theorem h12 : checkCert c12 0x90354e04f6810a9e0490 11 = true := by decide +kernel

private def c13 : Cert := (.L 44 76 (.F 18 39 66 (.B 41 (.C [(7,57,25,19,79),(58,37,46,14,64)] [(15,68),(59,80)]) (.F 62 14 68 (.F 15 46 64 (.F 20 7 80 (.F 32 19 42 (.C [(10,58,37,69,59),(25,57,47,79,73)] []) (.C [] [(37,58),(47,57)])) (.C [(37,58,10,19,69)] [(25,73)])) (.C [(7,20,80,47,57)] [(42,10),(19,69)])) (.C [(7,57,25,58,79)] [(32,80)]))) (.B 41 (.C [(19,25,46,15,68)] [(37,58),(42,14),(59,80)]) (.F 62 14 68 (.L 47 80 (.F 15 46 64 (.C [(32,19,25,73,42),(10,58,37,69,59)] []) (.C [] [(42,10),(19,69)]))) (.C [] [(10,58),(25,73),(32,80)])))))
private theorem h13 : checkCert c13 0x192354e00d6a1021cc480 11 = true := by decide +kernel

private def c14 : Cert := (.F 69 37 59 (.F 10 4 58 (.F 50 15 44 (.F 73 25 79 (.F 46 14 77 (.F 47 57 68 (.C [(7,20,66,18,39)] [(45,76),(27,62)]) (.C [(18,27,76,45,39)] [])) (.C [(7,39,18,66,57)] [(27,76)])) (.C [(18,27,76,45,39)] [(77,68),(20,14)])) (.F 25 57 73 (.C [(45,39,7,20,66)] [(18,27),(62,14),(47,79)]) (.C [] [(20,14),(45,39),(18,27)]))) (.L 73 73 (.F 18 39 66 (.C [(7,20,14,47,57),(44,50,15,46,77)] [(62,68)]) (.C [(44,50,15,46,77)] [(14,47),(62,68)])))) (.L 15 15 (.L 77 44 (.F 25 57 73 (.F 47 14 79 (.C [(7,20,66,18,39)] [(45,76),(27,62)]) (.C [(18,27,76,45,39)] [])) (.C [(18,27,76,45,39)] [(20,14)])))))
private theorem h14 : checkCert c14 0xb2344e04f0a00a14c490 11 = true := by decide +kernel

private def c15 : Cert := (.F 65 44 59 (.B 58 (.L 4 76 (.F 18 39 66 (.F 7 20 57 (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.L 62 62 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])))) (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))))) (.B 14 (.L 26 76 (.L 77 68 (.L 15 50 (.F 27 18 80 (.F 37 4 69 (.F 10 19 41 (.F 25 57 73 (.C [(7,39,45,66,79)] []) (.C [] [(39,45)])) (.C [(7,39,45,66,57)] [])) (.C [(7,39,45,66,57)] [])) (.F 7 57 79 (.F 37 4 69 (.C [(10,19,25,73,41)] []) .S) (.C [] [(10,41),(37,69)])))))) (.B 41 (.L 23 23 (.L 26 76 (.L 42 77 (.F 27 18 80 (.F 39 7 45 (.F 57 25 66 (.F 19 68 79 (.C [(4,37,46,15,64)] []) .S) (.C [] [(37,68),(15,64)])) (.F 19 25 68 (.C [(4,37,46,15,64)] []) .S)) (.F 7 57 79 (.F 19 25 68 (.C [(4,37,46,15,64)] []) .S) (.C [] [(37,68),(15,64)])))))) (.F 62 27 68 (.F 18 39 66 (.F 45 76 80 (.F 20 7 26 (.F 47 57 79 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)])))) (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)]))) (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))))) (.F 7 57 79 (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))) (.F 10 23 42 (.C [] [(69,37),(50,15),(64,77)]) (.C [] [(37,50),(15,64)])))) (.L 80 47 (.L 26 76 (.B 4 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)])) (.B 19 (.C [] [(23,73),(37,46),(15,64),(42,77)]) (.F 10 23 42 (.L 69 37 (.L 50 15 (.C [(25,46,77,64,73)] []))) (.C [] [(25,46),(37,50),(15,64)]))))))) (.L 26 26 (.L 50 50 (.L 69 23 (.F 10 4 42 (.L 64 73 (.F 25 46 57 (.C [(7,39,45,66,79)] []) (.C [] [(39,45)]))) (.C [(7,39,45,66,57)] []))))))))) (.L 15 64 (.F 19 25 79 (.L 4 37 (.F 42 14 73 (.F 47 41 57 (.C [(7,20,66,18,39)] [(45,58),(27,62)]) (.C [(18,27,58,45,39)] [])) (.C [(7,39,18,66,57)] [(27,58)]))) (.C [] [(42,14),(20,41),(45,39),(18,27)]))))
private theorem h15 : checkCert c15 0x1b2374e04f6a00e9cc490 12 = true := by decide +kernel

private def c16 : Cert := (.L 18 66 (.F 57 25 47 (.B 5 (.F 42 10 32 (.F 58 45 64 (.C [(4,17,23,44,76),(50,41,62,68,59)] []) (.C [(23,44,50,41,69)] [(59,68)])) (.C [(17,45,76,44,50)] [(62,68)])) (.B 10 (.L 69 37 (.F 14 62 64 (.C [(15,50,17,77,68),(26,32,80,45,76)] []) (.C [(26,17,50,44,76)] [(45,80)]))) (.B 17 (.C [(15,64,14,62,68),(41,32,80,59,69)] [(37,58),(44,76)]) (.B 32 (.C [(4,37,50,44,76)] [(14,62),(15,68),(45,58),(59,69)]) (.F 42 14 77 (.F 23 44 69 (.F 41 50 62 (.C [(15,64,4,37,68),(58,26,59,80,45)] []) (.C [(4,64,58,26,76)] [(45,80)])) (.C [] [(4,64),(15,68),(26,58),(45,80)])) (.C [(4,37,58,26,76)] [(15,50),(41,69),(45,80)])))))) (.L 62 62 (.F 45 17 76 (.B 23 (.C [] [(42,77),(59,50),(37,5),(15,64)]) (.F 10 42 59 (.C [(44,50,15,5,77)] [(32,64),(37,69)]) (.C [] [(37,5),(15,64)]))) (.F 5 15 37 (.C [] [(64,32),(42,10),(59,69)]) (.C [] [(32,42),(10,59)]))))))
private theorem h16 : checkCert c16 0x130354e04b6210686c430 11 = true := by decide +kernel

private def c17 : Cert := (.L 61 40 (.F 39 7 18 (.B 14 (.F 15 50 68 (.L 77 17 (.F 27 58 80 (.C [(57,25,19,79,66),(32,41,69,59,65)] []) (.C [] [(19,69),(41,73),(57,66)]))) (.C [(57,25,58,79,66)] [(27,80),(32,65)])) (.B 41 (.L 23 17 (.L 42 77 (.F 27 58 80 (.C [(5,15,46,59,65),(25,19,79,66,57)] []) (.C [] [(19,68),(15,46),(57,66)])))) (.F 62 27 68 (.F 20 66 80 (.F 47 57 79 (.L 58 25 (.B 5 (.L 42 32 (.C [(17,23,69,19,50)] [(46,59)])) (.F 15 46 50 (.C [(19,32,65,59,69),(17,23,73,42,77)] []) (.C [] [(65,32),(42,73),(23,69)])))) (.C [(15,5,65,17,50)] [(59,69),(23,32),(42,77)])) (.L 58 25 (.L 65 17 (.F 15 46 50 (.C [] [(19,69),(23,73),(42,77)]) (.C [] [(42,73),(23,69)]))))) (.C [(5,65,32,23,73),(25,46,79,66,57)] [])))) (.L 58 25 (.B 5 (.L 42 32 (.C [(17,23,69,19,50)] [(46,59),(41,47),(62,68)])) (.B 32 (.C [(17,50,15,46,77)] [(69,59),(14,47),(62,68)]) (.F 65 17 59 (.L 80 47 (.B 14 (.C [] [(73,41),(69,19),(50,15),(68,77)]) (.F 23 69 73 (.C [(19,50,41,62,68)] [(15,46),(42,77)]) (.C [] [(50,15),(46,77),(62,68)])))) (.C [(42,14,47,41,73)] [])))))))
private theorem h17 : checkCert c17 0x1a2366e04c7810a9ec0a0 12 = true := by decide +kernel

private theorem spine_1_inv : maskStabInv 0x1f67fee5cfff54fdfddb8 = true := by decide +kernel
private theorem spine_1_orb : orbitOK 0x40000208000041000008 3 = true := by decide +kernel
private theorem spine_1 : P 0x1f67fee5cfff54fdfddb8 15 :=
  P_orbit 0x1f67fee5cfff54fdfddb8 0x40000208000041000008 3 14 spine_1_inv spine_1_orb
    (P_branch 0x1b27f6e44ffa14edecdb0 11 13 (checkCert_sound c8 0x1327f4444e7204eccc590 13 h8) (P_branch 0x1b27f6e44ffa14edec5b0 67 13 (checkCert_sound c9 0xa0774a04bfa14ed0c530 13 h9) (P_branch 0x1b2776e44ffa14edec5b0 8 13 (checkCert_sound c10 0xa2676a04fca14ed884b0 13 h10) (P_branch 0x1b2776e44ffa14edec4b0 70 13 (checkCert_sound c11 0x122364c44ff014e8ec0b0 13 h11) (P_fold 0x1b2376e44ffa14edec4b0 22 43 54 12 (by decide +kernel) (P_fold 0x1b2376e04f7a14e9ec4b0 61 30 40 11 (by decide +kernel) (P_branch 0x1b2374e04f6a10e9ec4b0 5 11 (checkCert_sound c12 0x90354e04f6810a9e0490 11 h12) (P_branch 0x1b2374e04f6a10e9ec490 17 11 (checkCert_sound c13 0x192354e00d6a1021cc480 11 h13) (P_branch 0x1b2374e04f6a10e9cc490 32 11 (checkCert_sound c14 0xb2344e04f0a00a14c490 11 h14) (checkCert_sound c15 0x1b2374e04f6a00e9cc490 12 h15)))) (checkCert_sound c16 0x130354e04b6210686c430 11 h16)) (checkCert_sound c17 0x1a2366e04c7810a9ec0a0 12 h17))))))
    spine_2

private def c18 : Cert := (.F 42 63 77 (.F 67 19 46 (.B 3 (.F 25 4 57 (.F 45 39 66 (.F 47 26 79 (.B 5 (.C [(20,30,43,64,70)] [(28,59)]) (.F 15 28 64 (.F 37 43 70 (.C [(11,20,30,65,59)] []) (.C [] [(59,65)])) (.C [] [(11,20),(30,65)]))) (.C [(15,28,37,43,64)] [])) (.L 47 26 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)])))) (.L 43 30 (.L 20 26 (.C [(5,15,28,59,65)] [(39,45)])))) (.B 11 (.F 26 47 74 (.F 52 4 65 (.F 12 25 45 (.F 30 24 78 (.F 15 28 64 (.C [(16,37,70,38,66)] []) (.C [] [(38,66)])) (.C [(16,64,70,38,66)] [])) (.C [(15,28,37,70,64)] [])) (.C [(15,24,45,78,28)] [(66,38)])) (.L 52 4 (.L 66 45 (.F 30 24 78 (.C [(15,28,37,70,64)] []) (.C [] [(64,70)]))))) (.B 30 (.L 52 4 (.F 45 12 66 (.F 74 25 26 (.F 57 47 70 (.F 16 37 64 (.C [(5,15,28,59,38)] []) (.C [] [(38,59)])) (.C [] [(5,15),(28,59)])) (.C [(15,28,37,70,64)] [])) (.L 74 26 (.C [(5,15,64,70,37)] [(28,59)])))) (.B 37 (.L 15 64 (.F 78 45 57 (.F 39 52 74 (.F 20 26 66 (.C [(25,12,65,59,38)] [(47,79)]) (.C [] [(25,12)])) (.C [] [(12,47),(59,38),(66,79)])) (.L 38 59 (.C [(20,26,74,65,52)] [])))) (.B 25 (.F 43 52 64 (.F 39 45 70 (.C [(20,26,47,79,66),(5,15,24,59,65)] [(28,78)]) (.C [(15,5,26,59,28)] [])) (.C [(24,45,78,28,59)] [(5,26),(47,79)])) (.B 47 (.F 4 52 64 (.C [(5,15,24,59,65),(20,66,45,39,70)] [(28,78),(43,74)]) (.C [(24,45,78,28,59)] [])) (.B 65 (.L 26 20 (.L 43 64 (.L 4 79 (.F 15 24 28 (.C [(38,66,45,39,70)] [(57,78)]) (.C [] [(39,70),(38,66)]))))) (.F 12 43 45 (.F 16 64 66 (.F 4 52 79 (.F 20 26 70 (.L 39 74 (.F 5 15 38 (.C [(24,57,78,28,59)] []) (.C [] [(57,78)]))) (.C [] [(24,15),(28,78)])) (.L 74 26 (.F 5 15 38 (.C [(24,57,78,28,59)] []) (.C [] [(57,78)])))) (.C [] [(5,26),(24,59),(28,78),(52,39)])) (.L 4 79 (.L 16 16 (.L 57 70 (.L 20 26 (.C [(5,15,28,59,38)] []))))))))))))) (.L 4 64 (.B 3 (.F 43 11 30 (.L 65 5 (.F 26 20 47 (.C [(39,45,66,57,70)] []) (.C [] [(39,45)]))) (.C [] [(26,47),(45,66)])) (.B 11 (.L 70 38 (.F 24 30 45 (.C [(12,47,26,74,65)] [(16,66)]) (.C [] [(16,47),(26,74)]))) (.B 30 (.C [(12,45,66,16,47)] [(57,70),(38,5),(26,74)]) (.F 24 45 57 (.F 39 70 74 (.L 43 12 (.F 20 26 66 (.C [(5,38,47,16,65)] []) .S)) (.C [] [(12,47),(16,66)])) (.C [] [(16,65),(20,26),(5,38),(43,74)]))))))) (.L 67 19 (.L 78 45 (.B 11 (.F 26 47 74 (.C [(12,25,4,52,65),(16,37,70,38,66)] []) (.C [] [(52,4),(37,70)])) (.B 16 (.L 12 43 (.F 4 52 79 (.C [(20,26,59,38,70)] [(39,74)]) (.C [] [(38,59),(26,74)]))) (.B 38 (.C [(20,26,74,39,52)] [(65,12),(43,37),(4,79)]) (.F 59 26 65 (.F 47 12 79 (.L 66 20 (.F 25 4 74 (.C [(37,43,52,39,70)] []) .S)) (.C [] [(20,52),(39,74)])) (.C [] [(25,4),(39,70),(37,43),(66,79)]))))))))
private theorem h18 : checkCert c18 0xe44f8a10ece057199838 11 = true := by decide +kernel

private def c19 : Cert := (.L 67 19 (.F 15 28 63 (.L 59 26 (.B 3 (.F 25 4 57 (.L 47 79 (.F 37 43 70 (.C [(20,30,39,45,66)] []) (.C [] [(45,66)]))) (.C [] [(20,30),(39,45)])) (.B 25 (.L 47 79 (.F 37 43 70 (.C [(52,20,66,45,39)] [(30,78)]) (.C [] [(66,45)]))) (.F 74 39 43 (.F 12 45 47 (.F 16 37 66 (.F 4 52 79 (.C [(20,30,78,57,70)] []) (.C [] [(57,78)])) (.C [] [(30,78)])) (.C [(4,37,70,20,52)] [])) (.C [] [(4,79),(20,66),(16,47),(57,78)]))))) (.B 12 (.C [(4,52,20,66,79)] [(26,74),(39,70)]) (.C [(43,52,4,25,74),(16,47,26,20,66)] [(45,39),(70,79)]))))
private theorem h19 : checkCert c19 0xc44c8a10a8a056199018 10 = true := by decide +kernel

private def c20 : Cert := (.L 23 55 (.F 15 36 63 (.F 40 19 27 (.L 62 41 (.B 12 (.F 16 37 66 (.F 38 59 70 (.F 57 11 78 (.B 20 (.C [(4,54,67,58,79)] [(39,74)]) (.F 30 39 79 (.F 4 52 54 (.C [(26,58,67,80,74)] []) (.C [] [(74,80)])) (.C [] [(26,54),(67,80)]))) (.F 4 52 54 (.C [(26,58,67,80,74)] []) (.C [] [(74,80)]))) (.C [(4,52,58,67,54)] [(30,78)])) (.L 52 39 (.L 11 59 (.C [(26,54,67,80,74)] [(30,78)])))) (.B 20 (.F 43 37 74 (.F 39 18 45 (.F 54 4 67 (.F 58 25 79 (.F 57 47 78 (.C [(3,16,65,59,38)] []) (.C [] [(59,65)])) (.C [] [(3,78),(59,65)])) (.F 57 47 78 (.C [(3,16,65,59,38)] []) (.C [] [(59,65)]))) (.C [(3,16,65,59,38),(4,25,57,47,79)] [])) (.C [(18,67,54,45,78)] [(57,47),(38,59)])) (.B 39 (.L 43 37 (.F 65 16 59 (.F 3 38 78 (.F 66 57 79 (.F 4 25 54 (.C [(26,47,80,67,58)] []) (.C [] [(47,80)])) (.C [] [(26,54),(67,80)])) (.C [(4,54,26,58,79)] [(67,80)])) (.C [(4,54,67,58,79)] [(57,78)]))) (.B 58 (.L 4 54 (.F 18 66 78 (.F 30 43 65 (.F 11 57 59 (.C [(16,3,74,80,47)] [(38,70)]) (.C [] [(16,3)])) (.C [] [(3,38),(70,57),(47,80)])) (.C [(11,43,74,65,59)] [(47,80)]))) (.B 16 (.F 18 67 78 (.C [(30,43,52,4,79),(11,57,70,38,59),(26,54,45,80,74)] []) (.C [(4,52,43,11,79)] [(70,38),(59,26)])) (.B 38 (.F 18 67 78 (.L 57 11 (.C [(26,54,45,80,74),(37,4,79,30,43)] [(52,65)])) (.C [(11,43,37,4,79)] [(26,74),(52,65)])) (.B 57 (.C [(37,4,79,30,43),(45,54,26,59,80)] [(18,67),(3,52),(65,74)]) (.F 25 4 74 (.F 3 52 78 (.F 18 66 67 (.F 37 43 70 (.F 11 59 79 (.C [(26,47,80,45,54)] [(30,65)]) .S) (.C [(45,54,26,47,80)] [(59,65)])) (.C [(11,43,30,65,59)] [(26,47),(37,70)])) (.L 37 70 (.L 66 79 (.C [(47,26,54,67,80)] [(11,59)])))) (.C [] [(11,59),(30,78),(45,66),(18,67)])))))))))) (.F 4 37 54 (.B 20 (.C [(39,45,12,3,74),(16,47,38,59,65)] [(57,78)]) (.F 41 47 74 (.L 26 59 (.B 3 (.L 65 30 (.L 43 11 (.C [(39,45,66,57,70)] []))) (.F 16 65 66 (.L 38 70 (.F 12 43 45 (.C [(11,39,30,78,57)] []) .S)) (.C [] [(43,11),(39,70)])))) (.C [] [(11,59),(30,78),(45,66)]))) (.B 3 (.C [(39,11,59,65,30),(20,41,47,57,66)] []) (.C [(12,47,38,59,65),(41,20,11,39,74)] [(30,78),(57,66)])))) (.L 40 19 (.L 62 41 (.L 78 18 (.B 11 (.F 52 58 65 (.C [(12,25,74,80,47),(16,37,70,38,66)] []) (.C [] [(66,38),(47,80)])) (.B 16 (.L 12 43 (.F 38 59 70 (.C [(20,52,39,74,80)] [(58,79)]) (.C [] [(52,58)]))) (.B 38 (.C [(20,52,39,74,80)] [(65,12),(43,37),(58,79)]) (.F 59 65 80 (.F 47 12 79 (.L 66 20 (.F 25 58 74 (.C [(37,43,52,39,70)] []) .S)) (.C [] [(20,52),(39,74)])) (.C [] [(25,58),(39,70),(37,43),(66,79)]))))))))))
private theorem h20 : checkCert c20 0x1c44eced0abf04e9d9818 13 = true := by decide +kernel

private def c21 : Cert := (.L 23 29 (.L 30 65 (.F 66 18 45 (.F 70 37 64 (.F 4 25 54 (.F 26 47 58 (.F 41 28 62 (.F 15 46 68 (.C [(19,40,27,80,67)] []) (.C [] [(27,80)])) (.C [] [(40,46),(67,80)])) (.C [(15,28,19,40,46)] [])) (.L 40 27 (.L 80 47 (.C [(15,28,41,62,68)] [])))) (.C [(26,47,80,67,54)] [(25,19),(40,27),(41,62)])) (.L 26 47 (.F 40 19 46 (.L 25 4 (.F 41 28 62 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)]))) (.C [] [(4,64),(41,62)]))))))
private theorem h21 : checkCert c21 0x1005f4440e3207e8c8010 11 = true := by decide +kernel

private def c22 : Cert := (.L 25 57 (.L 40 27 (.F 2 23 62 (.F 18 39 67 (.F 41 20 28 (.F 43 37 64 (.F 15 5 68 (.F 44 54 65 (.C [(17,26,59,80,45)] []) .S) (.C [] [(17,45),(44,54)])) (.F 44 54 65 (.C [(17,26,59,80,45)] []) .S)) (.C [(17,45,54,44,65)] [(43,64)])) (.L 44 65 (.F 41 20 28 (.F 26 5 59 (.C [(15,64,43,37,68)] []) (.C [] [(43,64)])) (.C [] [(43,64)])))) (.F 18 39 67 (.F 20 26 80 (.L 45 54 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)]))) (.C [(15,28,37,43,64)] [])) (.L 20 26 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)])))))))
private theorem h22 : checkCert c22 0x1001b4a403ba01e968024 11 = true := by decide +kernel

private def c23 : Cert := (.B 20 (.L 47 57 (.F 2 23 62 (.F 39 18 45 (.F 43 37 64 (.F 5 15 65 (.L 44 54 (.F 4 17 25 (.F 27 40 58 (.C [(19,28,59,46,67)] []) (.C [] [(28,59)])) (.C [] [(28,59)]))) (.C [(4,25,19,67,54)] [(40,27)])) (.C [(27,17,67,19,40)] [(54,44),(59,65)])) (.L 44 65 (.F 5 15 37 (.L 43 64 (.L 4 25 (.C [(19,28,59,46,40)] []))) (.C [] [(25,19)])))) (.F 18 39 67 (.F 40 19 46 (.F 25 4 58 (.L 45 54 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)]))) (.C [(5,15,28,59,65)] [])) (.C [(4,54,45,58,64)] [(5,65)])) (.L 25 4 (.L 40 40 (.F 43 37 64 (.C [(5,15,28,59,65)] []) (.C [] [(59,65)]))))))) (.B 37 (.L 15 64 (.F 25 19 57 (.L 40 27 (.F 41 47 62 (.F 2 23 30 (.L 29 39 (.F 18 66 67 (.F 44 54 65 (.C [(17,26,59,80,45)] []) .S) (.C [] [(26,59),(44,65)]))) (.C [(18,66,45,54,67)] [(26,59)])) (.L 59 65 (.L 30 39 (.F 18 66 67 (.C [(17,23,44,54,45)] []) (.C [] [(23,44)])))))) (.C [(18,27,17,45,39),(23,2,30,65,44)] [(41,62),(54,26),(59,80)]))) (.F 43 30 64 (.B 17 (.L 44 54 (.L 58 25 (.F 2 62 70 (.F 5 15 80 (.F 18 39 66 (.L 29 57 (.F 40 19 46 (.C [(28,41,47,68,59)] []) (.C [] [(41,47)]))) (.F 40 19 46 (.C [(28,41,47,68,59)] []) (.C [] [(41,47)]))) (.C [(18,39,29,57,66)] [(19,40)])) (.L 18 66 (.L 47 80 (.L 5 15 (.C [(19,28,59,46,40)] []))))))) (.F 4 25 54 (.F 44 23 65 (.F 2 62 70 (.F 29 39 57 (.F 41 28 47 (.F 66 18 45 (.B 46 (.C [(5,26,58,27,80)] [(19,68)]) (.F 15 5 68 (.F 19 40 67 (.C [(26,58,27,80,59)] []) (.C [] [(26,59)])) (.C [] [(40,27),(58,67)]))) (.F 5 15 26 (.C [(19,40,46,59,68)] []) (.C [] [(19,40)]))) (.L 5 5 (.F 40 27 46 (.C [(18,66,45,58,67)] []) (.C [] [(45,66)])))) (.L 41 28 (.B 46 (.C [(5,26,58,27,80)] [(19,68)]) (.F 15 5 68 (.F 19 40 67 (.C [(26,58,27,80,59)] []) (.C [] [(26,59)])) (.C [] [(40,27),(58,67)]))))) (.F 18 66 67 (.F 19 28 40 (.C [(15,5,26,59,46)] [(47,80),(45,58)]) (.C [(5,26,58,45,80)] [])) (.C [(5,15,28,59,26)] []))) (.F 26 47 58 (.F 41 28 62 (.F 15 46 68 (.F 19 40 67 (.F 27 18 80 (.C [(39,45,66,57,70)] []) (.C [] [(57,70)])) (.C [(39,45,66,57,70)] [])) (.F 27 18 80 (.C [(39,45,66,57,70)] []) (.C [] [(57,70)]))) (.L 40 46 (.F 57 66 70 (.C [(18,39,45,80,67)] []) (.C [] [(67,80)])))) (.C [(15,28,19,40,46)] [(66,18),(39,70)]))) (.L 40 27 (.L 66 18 (.F 23 2 29 (.L 39 70 (.F 62 41 68 (.C [(15,5,65,59,28)] [(47,80)]) (.C [] [(65,5)]))) (.C [(41,28,15,68,47)] [(5,65),(59,80)])))))) (.F 5 26 80 (.F 44 23 54 (.F 29 57 62 (.F 25 19 46 (.L 40 27 (.C [(17,45,66,18,67),(28,41,47,68,59)] [])) (.C [(17,27,18,66,45)] [(41,47)])) (.C [(28,19,40,46,59)] [(18,67),(17,45)])) (.F 18 27 66 (.C [(40,19,28,59,46)] [(25,57),(41,47),(62,68)]) (.C [(25,19,28,59,46)] [(41,47)]))) (.C [(28,19,68,62,41)] [(18,66),(40,46),(25,57),(29,23)])))))
private theorem h23 : checkCert c23 0x1005f4e40fba07e9e8034 12 = true := by decide +kernel

private def c24 : Cert := (.L 40 27 (.L 52 65 (.F 23 29 55 (.F 42 36 63 (.F 26 47 54 (.F 30 24 78 (.F 18 66 67 (.L 45 80 (.F 41 28 62 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)]))) (.F 41 28 62 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)]))) (.C [] [(41,62),(64,70),(67,80)])) (.L 62 62 (.L 66 18 (.F 30 24 78 (.C [(15,28,37,70,64)] []) (.C [] [(64,70)]))))) (.L 64 70 (.L 66 18 (.L 24 37 (.L 80 47 (.C [(28,41,62,68,78)] [])))))) (.L 70 37 (.F 41 28 47 (.C [(15,36,26,54,63),(66,18,67,80,45)] [(30,78)]) (.C [(18,66,45,36,67)] [(30,63)]))))))
private theorem h24 : checkCert c24 0x1405fc0d0a7307d848000 12 = true := by decide +kernel

private def c25 : Cert := (.B 36 (.L 54 63 (.F 40 19 46 (.F 52 58 65 (.F 12 18 47 (.L 80 74 (.F 24 37 55 (.F 23 29 56 (.C [(16,64,70,38,66),(28,41,62,68,78)] []) (.C [] [(41,28),(64,70),(68,78)])) (.C [(29,38,66,56,62)] []))) (.C [] [(28,37),(62,29),(23,55),(64,70)])) (.L 70 38 (.L 66 18 (.L 24 55 (.L 23 29 (.L 80 47 (.C [(28,41,62,68,78)] []))))))) (.L 24 18 (.L 58 64 (.L 70 38 (.F 12 47 65 (.C [(16,29,23,56,66)] [(62,41),(74,80)]) (.C [] [(23,29)]))))))) (.F 42 55 63 (.F 23 29 56 (.B 37 (.L 15 64 (.F 30 65 78 (.L 52 19 (.L 40 27 (.L 62 41 (.F 38 47 66 (.F 12 18 45 (.C [(26,54,67,80,74)] []) (.C [] [(26,74)])) (.C [] [(54,67)]))))) (.C [(19,40,27,80,67)] [(54,26),(62,41),(47,38)]))) (.F 70 38 64 (.F 4 52 54 (.B 18 (.L 30 65 (.L 16 47 (.F 26 58 74 (.L 45 80 (.F 40 19 46 (.C [(15,28,41,62,68)] []) (.C [] [(41,62)]))) (.C [(15,28,19,40,46)] [])))) (.F 66 16 45 (.F 12 47 65 (.F 24 15 30 (.F 26 58 74 (.F 41 28 62 (.F 27 40 80 (.C [(19,67,46,78,68)] []) (.C [] [(68,78)])) (.C [] [(40,46),(67,80)])) (.C [(19,28,78,46,40)] [])) (.F 19 40 67 (.C [(26,58,27,80,74)] [(41,62)]) (.C [] [(26,74),(41,62)]))) (.L 24 15 (.C [(28,19,40,46,78)] [(62,27),(58,67)]))) (.L 26 74 (.L 30 30 (.F 27 40 62 (.L 41 28 (.C [(15,46,67,19,68)] [])) (.C [] [(15,28)])))))) (.L 40 27 (.F 12 18 47 (.L 16 66 (.L 80 74 (.F 24 15 30 (.C [(28,41,62,68,78)] []) (.C [] [(41,62)])))) (.C [] [(15,28)])))) (.F 26 54 74 (.F 41 28 62 (.F 68 19 78 (.F 30 24 65 (.L 52 46 (.L 40 27 (.C [(12,18,67,80,45)] []))) (.C [(27,40,46,67,80)] [])) (.C [] [(12,65),(27,80)])) (.L 40 46 (.L 52 65 (.C [(12,18,67,80,45)] [(24,30)])))) (.C [(28,19,40,46,78)] [(12,18),(24,30),(27,62)])))) (.F 12 18 45 (.F 30 24 78 (.F 41 28 74 (.F 26 54 58 (.F 27 40 80 (.F 67 19 46 (.L 52 4 (.C [(15,64,70,37,68)] [])) (.C [] [(4,64)])) (.L 52 4 (.C [(15,64,70,37,68)] []))) (.C [(15,46,40,19,68)] [])) (.C [(27,40,46,52,58)] [(67,54),(4,64)])) (.L 41 74 (.C [(26,54,4,52,58),(19,40,27,80,67)] [(64,70)]))) (.L 26 74 (.L 30 30 (.L 41 28 (.F 40 19 46 (.L 52 4 (.C [(15,64,70,37,68)] [])) (.C [] [(4,64)]))))))) (.F 4 37 52 (.L 70 38 (.F 29 16 62 (.F 40 19 27 (.F 28 41 78 (.B 12 (.C [(26,58,67,80,74)] [(56,66)]) (.C [(18,66,45,58,67),(26,47,56,65,74)] [])) (.C [] [(12,65),(26,58),(56,66),(67,80)])) (.C [(26,47,12,65,74)] [(56,66),(45,78)])) (.C [(12,18,67,58,45)] [(26,74),(40,19),(28,78)]))) (.L 40 27 (.C [(29,38,47,41,62),(12,18,67,80,45)] [(26,74),(56,66)])))))
private theorem h25 : checkCert c25 0x1445fc5d0e7707d8d9010 13 = true := by decide +kernel

private def c26 : Cert := (.L 40 27 (.B 30 (.L 42 55 (.L 52 52 (.F 18 66 67 (.F 29 23 62 (.L 44 54 (.F 17 26 45 (.F 41 28 47 (.F 59 68 80 (.C [(5,15,64,70,37)] []) (.C [] [(64,70)])) (.C [] [(64,70)])) (.L 41 28 (.C [(15,64,70,37,68)] [])))) (.F 45 54 80 (.L 47 26 (.C [(5,15,64,70,37)] [(28,59)])) (.C [(15,28,37,70,64)] []))) (.L 44 23 (.L 29 62 (.F 41 28 47 (.F 26 5 59 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)])) (.C [] [(64,70)]))))))) (.B 20 (.L 47 79 (.L 62 2 (.F 39 18 45 (.L 78 28 (.F 43 37 64 (.F 59 24 65 (.F 5 15 55 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])) (.C [] [(17,67),(44,54)])) (.C [(36,42,63,54,67)] [])) (.L 59 65 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)]))))) (.C [(23,44,65,5,55),(37,28,15,64,43)] [(42,63)])))) (.B 45 (.L 18 67 (.F 42 55 63 (.F 44 23 65 (.F 29 62 79 (.F 2 52 70 (.C [(41,28,15,68,47)] [(59,26),(5,37),(43,64)]) (.C [(5,15,28,59,26)] [(41,47)])) (.C [(26,5,15,28,59)] [(37,43)])) (.C [(43,37,28,15,64)] [(26,47),(41,62),(70,79)])) (.C [(26,47,41,28,59),(29,62,2,70,79)] [(37,43),(44,65)]))) (.F 66 18 79 (.F 78 28 68 (.F 41 47 62 (.F 29 23 39 (.F 2 52 70 (.F 43 37 64 (.F 44 54 65 (.B 5 (.C [(17,63,42,36,67)] [(24,59)]) (.F 55 24 42 (.F 15 36 63 (.C [(17,26,59,80,67)] []) (.C [] [(59,80)])) (.C [] [(26,17),(67,80)]))) (.C [(15,24,55,42,36)] [])) (.F 42 36 63 (.F 44 54 65 (.C [(17,26,59,80,67)] []) .S) (.C [] [(44,65),(59,80)]))) (.L 44 54 (.B 5 (.C [(17,63,42,36,67)] [(24,59)]) (.F 55 24 42 (.F 15 36 63 (.C [(17,26,59,80,67)] []) (.C [] [(59,80)])) (.C [] [(26,17),(67,80)]))))) (.F 42 36 63 (.F 43 37 64 (.F 15 5 24 (.C [(26,54,67,80,59)] []) .S) (.C [(26,54,67,80,59)] [])) (.C [(24,37,5,65,59)] [(43,64)]))) (.F 39 52 70 (.F 43 37 64 (.F 59 24 65 (.F 5 15 55 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])) (.C [] [(17,67),(44,54)])) (.C [(36,42,63,54,67)] [])) (.L 59 65 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])))) (.L 59 24 (.F 5 15 55 (.F 23 17 44 (.C [(36,42,63,54,67)] []) (.C [] [(36,42)])) (.C [] [(17,67),(44,54)]))))) (.L 24 24 (.F 29 23 39 (.F 2 52 70 (.L 43 64 (.F 42 36 63 (.F 44 54 65 (.C [(5,26,17,67,80)] []) .S) (.C [] [(44,65),(5,80)]))) (.L 44 54 (.F 5 26 80 (.C [(17,63,42,36,67)] []) (.C [] [(42,63)])))) (.C [(42,36,26,54,63)] [(43,64),(65,5),(67,80)])))) (.F 41 28 62 (.F 2 23 52 (.F 43 37 64 (.C [(44,54,26,5,65),(36,15,68,55,42)] [(17,63),(59,80)]) (.C [(36,26,17,63,42)] [(54,44),(65,59)])) (.C [(37,5,26,59,68)] [(54,63),(42,36),(15,64)])) (.C [(36,26,5,55,42),(23,17,63,54,44)] [(64,43),(52,65)])))))))
private theorem h26 : checkCert c26 0x1c05fc8d0bfb07d968024 13 = true := by decide +kernel

private def c27 : Cert := (.L 42 55 (.B 47 (.L 74 74 (.F 5 15 37 (.L 70 64 (.F 28 19 59 (.F 29 23 62 (.L 44 54 (.F 4 17 52 (.F 40 27 46 (.C [(18,66,45,58,67)] []) (.C [] [(45,66)])) (.C [] [(18,66)]))) (.L 40 46 (.F 4 52 54 (.C [(18,66,45,58,67)] []) (.C [] [(18,66)])))) (.C [(4,17,23,44,54),(18,27,58,45,66)] [(29,62)]))) (.L 52 19 (.L 40 27 (.L 59 59 (.L 62 29 (.F 18 66 67 (.C [(17,23,44,54,45)] []) (.C [] [(23,44)])))))))) (.F 12 18 45 (.B 37 (.L 15 64 (.L 52 19 (.L 40 27 (.F 41 62 74 (.F 56 23 66 (.L 57 29 (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(26,54,67,80,59)] [])) (.C [(23,17,67,54,44)] [(57,66),(38,59)]))))) (.B 38 (.L 16 64 (.L 23 56 (.L 57 57 (.F 4 52 54 (.F 26 58 74 (.F 41 28 62 (.F 15 46 68 (.C [(19,40,27,80,67)] []) (.C [] [(27,80)])) (.C [] [(40,46),(67,80)])) (.C [(15,28,19,40,46)] [])) (.C [(15,28,41,62,68)] [(40,27),(74,80)]))))) (.F 44 23 54 (.F 56 62 66 (.F 16 29 64 (.L 57 70 (.F 4 17 52 (.F 41 28 74 (.B 46 (.C [(5,26,58,27,80)] [(19,68)]) (.F 15 5 68 (.F 19 40 67 (.C [(26,58,27,80,59)] []) (.C [] [(26,59)])) (.C [] [(40,27),(58,67)]))) (.C [(27,40,46,67,58)] [])) (.L 40 40 (.F 5 15 80 (.C [(28,41,74,68,59)] []) .S)))) (.F 5 26 80 (.C [(17,27,40,19,67),(28,41,74,68,59)] [(46,52)]) (.C [] [(41,28),(68,19),(40,46)]))) (.L 70 64 (.F 4 17 52 (.F 40 19 46 (.C [(15,5,26,59,28)] [(58,67),(74,80)]) (.C [] [(58,26),(5,80)])) (.C [(5,15,28,59,80)] [])))) (.F 5 15 80 (.F 16 64 66 (.L 57 70 (.F 58 27 52 (.C [(40,19,28,59,46)] [(41,62),(68,74)]) (.C [(28,41,74,68,59)] []))) (.C [(27,40,19,68,62)] [(52,46),(59,28),(41,74)])) (.C [] [(16,66),(40,19),(41,62),(52,58),(57,70)]))))) (.F 40 19 46 (.L 52 4 (.F 44 23 38 (.L 56 62 (.F 29 16 57 (.F 41 28 74 (.F 26 5 59 (.C [(15,64,70,37,68)] []) (.C [] [(64,70)])) (.C [] [(64,70)])) (.F 5 15 26 (.C [(28,41,74,68,59)] []) .S))) (.L 26 74 (.L 57 57 (.F 16 37 64 (.C [(15,28,41,62,68)] []) (.C [] [(41,62)])))))) (.L 4 64 (.L 16 29 (.L 57 70 (.F 5 26 38 (.C [] [(44,23),(56,62),(41,74)]) (.C [] [(23,56),(41,62)])))))))))
private theorem h27 : checkCert c27 0x1045d4fd0f7603c8f9030 13 = true := by decide +kernel

private def c28 : Cert := (.F 40 19 27 (.F 64 15 55 (.F 42 36 63 (.B 47 (.L 59 65 (.F 44 23 54 (.F 17 45 67 (.C [(62,2,52,20,29)] [(66,18),(39,74)]) (.C [(20,29,62,2,52)] [])) (.C [(20,52,39,18,66)] []))) (.F 79 29 66 (.L 57 78 (.B 65 (.L 23 2 (.L 38 38 (.L 62 41 (.F 18 39 67 (.C [(20,26,54,45,80)] []) (.C [] [(20,26)]))))) (.F 56 23 62 (.F 41 20 74 (.F 2 12 52 (.F 18 39 67 (.F 44 38 54 (.C [(17,26,59,80,45)] []) .S) (.C [] [(26,59),(38,44)])) (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(12,18,67,17,45)] [(54,44),(38,59)])) (.L 38 59 (.F 12 18 45 (.F 39 52 74 (.C [(20,26,54,67,80)] []) (.C [] [(54,67)])) (.C [] [(52,20),(26,74)])))))) (.L 41 74 (.L 78 78 (.F 2 12 52 (.C [(44,54,26,17,65)] [(59,80)]) (.C [(17,26,59,80,67)] [(44,54)])))))) (.L 78 18 (.B 29 (.C [(41,47,12,2,74)] [(44,65),(56,66),(59,80)]) (.F 39 52 74 (.F 79 47 66 (.F 12 2 65 (.F 20 41 80 (.C [] [(59,38),(44,23),(56,62)]) (.C [] [(38,44),(23,56)])) (.C [] [(41,20)])) (.C [] [(59,65),(44,23),(2,62)])) (.C [] [(12,47),(23,44),(38,59),(56,62),(66,79)]))))) (.B 47 (.L 59 65 (.L 44 54 (.F 17 45 67 (.C [(62,2,52,20,29)] [(66,18),(39,74)]) (.C [(20,29,62,2,52)] [])))) (.F 79 29 66 (.L 57 78 (.F 56 62 65 (.F 41 20 74 (.F 2 12 52 (.F 18 39 67 (.F 44 38 54 (.C [(17,26,59,80,45)] []) .S) (.C [] [(26,59),(38,44)])) (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(12,18,67,17,45)] [(54,44),(38,59)])) (.C [(18,39,45,54,67)] [(26,20)]))) (.L 41 74 (.L 78 78 (.F 2 12 52 (.C [(44,54,26,17,65)] [(59,80)]) (.C [(17,26,59,80,67)] [(44,54)]))))))) (.F 15 63 64 (.L 42 55 (.F 78 45 57 (.F 39 29 74 (.F 2 12 23 (.C [(41,20,66,38,47),(26,54,44,65,59)] []) (.C [(38,59,26,20,66)] [])) (.C [] [(12,47),(44,54),(56,66)])) (.C [(2,23,44,65,74)] [(38,59),(26,20)]))) (.C [(2,12,47,56,23),(41,20,29,39,74)] [(26,59),(65,44),(38,66),(45,78)])))
private theorem h28 : checkCert c28 0x1c40fcbd0b7d02c9e9004 13 = true := by decide +kernel

private def c29 : Cert := (.F 18 27 67 (.F 40 19 46 (.F 42 55 63 (.B 47 (.C [(4,52,2,70,64),(5,15,28,59,65)] [(20,29),(23,44),(43,74)]) (.F 57 29 70 (.L 79 4 (.F 16 64 65 (.F 44 23 38 (.F 5 15 26 (.F 28 41 59 (.F 20 52 68 (.C [(2,62,56,43,74)] []) .S) (.C [] [(2,52),(43,56)])) (.C [(2,52,43,56,62)] [])) (.F 15 28 68 (.C [(26,20,52,43,74)] [(41,62)]) (.C [] [(43,52)]))) (.C [] [(23,2),(26,20),(28,41),(62,68)]))) (.C [(41,28,15,68,74)] [(4,52),(43,56),(44,65),(5,26)]))) (.F 4 52 79 (.F 28 41 59 (.C [(43,56,47,26,74),(2,62,29,20,70)] [(16,65),(38,44)]) (.C [] [(2,70),(16,29),(43,56)])) (.C [(26,59,28,41,74)] [(38,44),(56,62)]))) (.L 4 64 (.L 42 63 (.F 43 56 74 (.B 29 (.C [] [(2,70),(41,47),(26,5),(44,65)]) (.F 16 47 65 (.L 57 70 (.F 2 23 62 (.C [] [(41,20),(26,5),(38,44)]) (.C [] [(20,26),(5,38)]))) (.C [] [(20,70),(23,2)]))) (.C [] [(5,38),(16,29),(20,70)]))))) (.F 42 55 63 (.B 47 (.C [(4,52,2,70,64),(5,15,28,59,65)] [(20,29),(23,44),(43,74)]) (.F 57 29 70 (.L 79 4 (.F 16 64 65 (.F 44 23 38 (.L 56 43 (.F 2 52 74 (.F 5 15 26 (.C [(20,41,28,59,68)] []) .S) (.C [] [(5,15),(28,59)]))) (.C [(15,28,41,20,68)] [(26,74),(43,52)])) (.C [] [(2,23),(26,20),(28,41)]))) (.C [(41,28,15,68,74)] [(4,52),(43,56),(44,65),(5,26)]))) (.C [(4,52,2,70,79),(28,41,20,26,59),(29,16,65,44,38)] [(47,56),(43,74)])))
private theorem h29 : checkCert c29 0x845bcb90df403c9d8034 13 = true := by decide +kernel

private def c30 : Cert := (.F 66 18 20 (.F 78 28 46 (.F 40 19 27 (.F 59 24 65 (.F 5 15 55 (.F 42 36 63 (.F 44 23 54 (.F 17 4 67 (.F 29 39 62 (.C [(58,52,2,70,64)] [(43,74)]) (.C [] [(43,64)])) (.C [(29,39,70,2,62)] [(43,74)])) (.C [(58,52,39,70,64)] [(43,74)])) (.L 44 23 (.F 29 39 62 (.C [(58,52,2,70,64)] [(43,74)]) (.C [] [(43,64)])))) (.C [(17,4,52,58,67),(29,39,70,2,62)] [(43,74),(44,54)])) (.C [(23,2,70,39,29),(42,36,4,54,63)] [(43,64),(58,67)])) (.F 4 54 64 (.C [(29,23,2,70,39),(42,55,5,15,63)] [(24,59),(43,74),(44,65)]) (.C [(2,23,29,39,74)] [(5,65),(24,59)]))) (.L 5 65 (.L 24 24 (.F 42 36 63 (.F 43 64 74 (.C [(4,17,23,44,54),(2,62,29,39,70)] [(27,58)]) (.C [(17,23,29,62,27)] [(44,54)])) (.L 44 23 (.C [(29,39,70,2,62)] [(58,64),(43,74)])))))) (.L 58 64 (.L 43 74 (.L 62 2 (.F 19 28 40 (.C [(59,46,15,5,65),(36,4,17,63,42)] [(54,44),(23,55)]) (.C [(5,55,23,17,65),(4,36,42,63,54)] []))))))
private theorem h30 : checkCert c30 0x444fccd05d90399e8034 13 = true := by decide +kernel

private def c31 : Cert := (.L 12 18 (.L 40 27 (.B 15 (.L 42 55 (.L 78 57 (.F 16 29 66 (.L 79 70 (.F 41 62 74 (.L 56 23 (.F 44 38 54 (.C [(17,26,59,80,67)] []) .S)) (.C [(23,17,67,54,44)] [(38,59)]))) (.C [(17,26,59,80,67)] [(41,74),(44,54)])))) (.B 38 (.L 16 64 (.L 79 79 (.F 23 55 56 (.L 24 57 (.F 28 41 78 (.L 62 68 (.F 42 36 63 (.C [(26,54,67,80,74)] []) (.C [] [(74,80)]))) (.C [(26,36,42,63,54)] [(67,80)]))) (.C [(63,54,26,36,57)] [(67,80),(74,41),(28,78)])))) (.F 44 23 54 (.F 56 62 66 (.F 16 29 64 (.L 79 70 (.F 41 28 74 (.F 78 57 68 (.F 24 55 59 (.F 5 26 80 (.C [(17,63,42,36,67)] []) (.C [] [(42,63)])) (.C [] [(36,67),(17,63)])) (.C [(5,26,17,67,80)] [])) (.C [(17,63,42,36,67)] [(5,55),(24,57)]))) (.L 24 59 (.F 5 26 80 (.C [(17,63,42,36,67),(28,41,74,68,78)] []) (.C [] [(41,28),(42,63),(68,78)])))) (.C [(24,55,5,26,59),(17,63,42,36,67)] [(28,78),(64,70),(74,80)])) (.L 5 80 (.L 42 36 (.F 16 64 66 (.C [(24,57,78,28,59)] [(70,79),(41,62),(68,74)]) (.C [] [(24,59),(28,78),(41,62),(68,74)])))))))))
private theorem h31 : checkCert c31 0x1c45dcbc017503d879020 13 = true := by decide +kernel

private def c32 : Cert := (.L 42 55 (.F 40 19 27 (.F 78 18 57 (.B 29 (.C [(4,17,65,44,54),(58,26,59,80,67)] [(41,74),(66,56),(43,12),(2,70)]) (.F 16 65 66 (.F 12 2 43 (.F 39 70 74 (.F 41 20 62 (.L 56 23 (.F 44 38 54 (.F 4 17 79 (.C [(26,58,67,80,59)] []) (.C [] [(59,80)])) (.C [] [(58,79)]))) (.L 59 38 (.F 23 17 44 (.C [(4,54,67,58,79)] []) (.C [] [(58,79)])))) (.C [(4,17,23,44,54)] [(56,62),(58,67)])) (.L 39 39 (.L 41 20 (.F 44 38 54 (.F 4 17 79 (.C [(26,58,67,80,59)] []) (.C [] [(59,80)])) (.C [] [(58,79)]))))) (.C [] [(4,54),(23,2),(26,58),(39,70),(41,62),(67,80)]))) (.L 16 65 (.F 43 56 74 (.F 2 23 62 (.L 41 20 (.L 80 59 (.F 38 17 44 (.C [(4,54,26,58,79)] []) (.C [] [(58,79)])))) (.C [(4,54,26,58,79)] [(20,80),(38,59)])) (.C [(17,4,54,44,38)] [(58,79)])))) (.L 4 54 (.L 78 57 (.F 41 20 74 (.L 26 59 (.F 39 29 70 (.C [(2,12,43,56,23),(16,65,44,38,66)] []) (.C [] [(44,65),(12,43),(56,66)]))) (.C [] [(56,23),(44,38)]))))))
private theorem h32 : checkCert c32 0x1c44e4fc01fc02c9f1014 13 = true := by decide +kernel

private def c33 : Cert := (.L 44 54 (.F 5 55 80 (.L 42 36 (.F 40 19 46 (.F 58 64 79 (.F 16 29 66 (.F 56 43 62 (.F 12 2 18 (.F 24 57 59 (.F 28 41 78 (.C [(20,68,74,39,70)] []) (.C [] [(39,70)])) (.C [] [(20,41),(39,74)])) (.C [(20,41,28,59,68)] [])) (.L 20 70 (.L 39 18 (.C [(24,57,78,28,59)] [])))) (.L 24 59 (.C [(28,41,74,68,78)] [(43,12),(2,70)]))) (.L 56 62 (.F 2 12 74 (.L 39 18 (.F 20 41 68 (.C [(24,57,78,28,59)] []) (.C [] [(24,57)]))) (.C [(24,57,78,28,59)] [])))) (.L 58 64 (.F 16 29 66 (.F 20 41 70 (.L 57 24 (.F 18 12 39 (.C [(2,62,56,43,74)] []) (.C [] [(56,62)]))) (.C [] [(24,18),(12,43)])) (.C [] [(41,74),(43,12),(2,70)]))))) (.L 36 57 (.L 40 19 (.L 58 79 (.F 16 29 66 (.C [(39,18,12,2,70)] [(43,56),(62,41),(28,78)]) (.C [] [(41,28),(43,12),(2,70)])))))))
private theorem h33 : checkCert c33 0x1c4554fc05f90311d1024 13 = true := by decide +kernel

private def c34 : Cert := (.F 41 28 74 (.F 2 12 70 (.F 43 56 64 (.L 66 18 (.F 4 36 54 (.L 44 65 (.L 63 42 (.F 24 55 59 (.F 5 26 80 (.F 27 40 58 (.C [(19,67,46,78,68)] []) (.C [] [(68,78)])) (.C [(19,40,46,78,68)] [])) (.C [(19,40,27,58,67)] [])))) (.L 58 58 (.F 19 40 68 (.C [(24,55,5,65,59)] [(46,78)]) (.C [] [(65,5)]))))) (.C [(5,26,36,27,80),(24,18,67,46,59)] [(40,19),(42,63),(44,54),(68,78)])) (.L 44 54 (.L 4 36 (.L 56 66 (.L 63 42 (.F 24 55 59 (.F 5 26 80 (.F 27 40 58 (.C [(19,67,46,78,68)] []) (.C [] [(68,78)])) (.C [(19,40,46,78,68)] [])) (.C [(19,40,27,58,67)] []))))))) (.L 5 55 (.L 12 18 (.L 24 24 (.L 44 54 (.L 56 66 (.L 63 42 (.L 70 64 (.L 4 36 (.C [(27,40,46,67,58)] []))))))))))
private theorem h34 : checkCert c34 0x1445f8dc05f101d0c1034 13 = true := by decide +kernel

private def c35 : Cert := (.B 59 (.L 5 55 (.F 16 64 66 (.F 20 41 70 (.F 39 18 74 (.L 78 57 (.F 12 2 43 (.F 23 44 56 (.L 62 27 (.L 40 19 (.F 42 36 63 (.C [(4,54,67,58,79)] []) (.C [] [(58,79)])))) (.L 63 42 (.F 4 36 79 (.C [(19,40,27,58,67)] []) .S))) (.L 44 54 (.L 63 42 (.F 4 36 79 (.C [(19,40,27,58,67)] []) .S))))) (.C [(42,36,4,54,63)] [(40,19),(44,23),(56,62),(58,79)])) (.L 78 18 (.C [(4,36,42,63,54),(19,40,27,58,67)] [(12,43),(44,23)]))) (.C [(19,40,27,36,67)] [(12,2),(23,44),(39,74),(41,62),(42,63)]))) (.B 74 (.L 12 18 (.F 5 38 55 (.L 24 57 (.F 16 64 66 (.L 20 70 (.F 23 44 56 (.L 62 27 (.F 28 19 78 (.L 40 46 (.F 42 36 63 (.C [(4,54,67,58,79)] []) (.C [] [(58,79)]))) (.C [(4,36,42,63,54)] []))) (.L 63 42 (.F 4 36 79 (.F 27 40 58 (.C [(19,28,78,46,67)] []) (.C [] [(28,78)])) (.C [] [(28,78)]))))) (.C [(28,19,40,46,78),(42,36,67,54,63)] [(23,44),(27,62)]))) (.C [(40,19,67,36,27)] [(28,78),(56,62),(57,63),(54,4),(58,79)]))) (.F 39 18 70 (.F 24 55 57 (.F 42 36 63 (.B 19 (.L 46 78 (.F 4 54 64 (.F 16 65 66 (.F 12 2 43 (.F 23 44 56 (.C [(41,20,80,27,62)] [(38,5),(26,58)]) (.C [(5,26,58,27,80)] [(20,41)])) (.C [(27,58,26,5,80)] [(20,41),(38,44)])) (.C [] [(23,2),(26,58),(41,62),(27,80)])) (.C [(12,2,23,56,65),(5,38,66,20,80)] [(27,62)]))) (.F 28 41 78 (.F 40 27 46 (.F 68 20 62 (.F 2 12 23 (.F 43 56 64 (.F 4 54 79 (.F 16 65 66 (.C [(26,5,80,67,58)] [(38,44)]) (.C [] [(26,58),(67,80)])) (.C [] [(16,65),(38,5)])) (.C [(26,5,38,44,54)] [(67,80)])) (.F 16 64 66 (.C [(4,54,26,58,79)] [(38,5),(67,80)]) (.C [(5,26,54,67,80)] []))) (.C [(12,43,64,16,65),(4,54,67,58,79)] [(5,38),(23,44)])) (.L 68 20 (.F 2 12 23 (.F 4 54 64 (.L 26 5 (.C [(16,65,44,38,66)] [(43,56)])) (.C [(5,38,66,56,65)] [])) (.C [] [(4,54),(26,5),(38,66),(16,64)])))) (.L 40 27 (.F 2 12 23 (.F 43 56 64 (.F 4 54 79 (.F 16 65 66 (.C [(26,5,80,67,58)] [(38,44)]) (.C [] [(26,58),(67,80)])) (.C [] [(16,65),(38,5)])) (.C [(26,5,38,44,54)] [(67,80)])) (.F 16 64 66 (.C [(4,54,26,58,79)] [(38,5),(67,80)]) (.C [(5,26,54,67,80)] [])))))) (.F 40 19 46 (.F 28 41 78 (.F 58 64 79 (.F 16 65 66 (.F 5 38 80 (.L 20 68 (.L 44 23 (.C [(2,12,43,56,62)] []))) (.C [(12,2,23,56,43)] [(62,68)])) (.C [] [(23,2),(62,68)])) (.F 12 2 65 (.F 5 38 80 (.C [] [(20,68),(44,23),(56,62)]) (.C [] [(23,56),(62,68)])) (.C [] [(68,20)]))) (.L 80 5 (.F 2 12 23 (.F 38 44 66 (.C [(16,64,43,56,65)] [(58,79)]) (.C [] [(43,64)])) (.C [(16,64,58,79,66)] [])))) (.L 58 64 (.F 16 65 66 (.F 5 38 80 (.L 20 41 (.L 44 23 (.C [(2,12,43,56,62)] []))) (.C [(12,2,23,56,43)] [(41,62)])) (.C [] [(23,2),(41,62)]))))) (.C [(2,12,43,56,62),(4,54,26,58,79),(27,40,19,67,80)] [(16,65),(20,41),(38,44)])) (.C [(4,36,42,63,54),(28,19,68,62,41),(44,23,55,5,65)] [(26,58),(40,46),(43,56)]))))
private theorem h35 : checkCert c35 0x1c45fcfc05fd01d9d1034 14 = true := by decide +kernel

private theorem spine_0_inv : maskStabInv 0x1f67fefdcfff57fdfddbe = true := by decide +kernel
private theorem spine_0_orb : orbitOK 0x180000030000006 1 = true := by decide +kernel
private theorem spine_0 : P 0x1f67fefdcfff57fdfddbe 15 :=
  P_orbit 0x1f67fefdcfff57fdfddbe 0x180000030000006 1 14 spine_0_inv spine_0_orb
    (P_branch 0x1e45fcfd0fff07f9f993c 8 13 (P_leaf 0xe44fca90fce05f999838 27 62 12 (by decide +kernel) (P_fold 0xe44f8a90fce057999838 23 44 55 10 (by decide +kernel) (checkCert_sound c18 0xe44f8a10ece057199838 11 h18) (checkCert_sound c19 0xc44c8a10a8a056199018 10 h19))) (P_branch 0x1e45fcfd0fff07f9f983c 77 13 (checkCert_sound c20 0x1c44eced0abf04e9d9818 13 h20) (P_branch 0x1c45fcfd0fff07f9f983c 3 13 (P_leaf 0x1805f4ec0ffa07e9e8834 42 55 12 (by decide +kernel) (P_branch 0x1805f4e40fba07e9e8834 11 11 (checkCert_sound c21 0x1005f4440e3207e8c8010 11 h21) (P_branch 0x1805f4e40fba07e9e8034 79 11 (checkCert_sound c22 0x1001b4a403ba01e968024 11 h22) (checkCert_sound c23 0x1005f4e40fba07e9e8034 12 h23)))) (P_branch 0x1c45fcfd0fff07f9f9834 11 13 (P_branch 0x1445fc5d0e7707f8d9010 25 12 (checkCert_sound c24 0x1405fc0d0a7307d848000 12 h24) (checkCert_sound c25 0x1445fc5d0e7707d8d9010 13 h25)) (P_branch 0x1c45fcfd0fff07f9f9034 25 13 (checkCert_sound c26 0x1c05fc8d0bfb07d968024 13 h26) (P_branch 0x1c45fcfd0fff07d9f9034 30 13 (checkCert_sound c27 0x1045d4fd0f7603c8f9030 13 h27) (P_branch 0x1c45fcfd0fff03d9f9034 37 13 (checkCert_sound c28 0x1c40fcbd0b7d02c9e9004 13 h28) (P_branch 0x1c45fcfd0ffd03d9f9034 45 13 (checkCert_sound c29 0x845bcb90df403c9d8034 13 h29) (P_branch 0x1c45fcfd0dfd03d9f9034 47 13 (checkCert_sound c30 0x444fccd05d90399e8034 13 h30) (P_branch 0x1c45fcfd05fd03d9f9034 52 13 (checkCert_sound c31 0x1c45dcbc017503d879020 13 h31) (P_branch 0x1c45fcfc05fd03d9f9034 15 13 (checkCert_sound c32 0x1c44e4fc01fc02c9f1014 13 h32) (P_branch 0x1c45fcfc05fd03d9f1034 17 13 (checkCert_sound c33 0x1c4554fc05f90311d1024 13 h33) (P_branch 0x1c45fcfc05fd03d9d1034 29 13 (checkCert_sound c34 0x1445f8dc05f101d0c1034 13 h34) (checkCert_sound c35 0x1c45fcfc05fd01d9d1034 14 h35))))))))))))))
    spine_1


private lemma nonNbrs_bound : P 0x1f67fefdcfff57fdfddbe 15 := spine_0

private lemma indep_le_15 (s : Finset (Fin 81)) (hind : G.IsIndepSet (s : Set (Fin 81))) :
    s.card ≤ 15 := by
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    let s' : Finset (Fin 81) := s.image (shift v)
    have hcard_eq : s'.card = s.card := Finset.card_image_of_injective s (shift_inj v)
    have h0_mem : (0 : Fin 81) ∈ s' := by
      have h0 : shift v v = 0 := Fin.ext (sub81_self v.val v.isLt)
      exact h0 ▸ Finset.mem_image_of_mem (shift v) hv
    have hind' : G.IsIndepSet (s' : Set (Fin 81)) := by
      intro x hx y hy hxy hadj
      obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hne0 : x0 ≠ y0 := fun h => hxy (congrArg (shift v) h)
      have hadj0 : G.Adj x0 y0 := by
        show t x0 y0 = true; rw [← shift_adj v]; exact hadj
      exact hind hx0 hy0 hne0 hadj0
    have hcand : ∀ x : Fin 81, x ≠ 0 → (R 0).testBit x.val = false →
        (0x1f67fefdcfff57fdfddbe : ℕ).testBit x.val = true := by
      decide +kernel
    have hsub : ∀ x ∈ s'.erase 0, (0x1f67fefdcfff57fdfddbe : ℕ).testBit x.val = true := by
      intro x hx
      obtain ⟨hx0, hxs'⟩ := mem_erase.mp hx
      exact hcand x hx0 (not_adj_bit hind' h0_mem hxs' hx0.symm)
    have hlt := nonNbrs_bound _ hsub (hind'.mono (coe_subset.mpr (erase_subset _ _)))
    have hce := card_erase_add_one h0_mem
    omega
  · simp [not_nonempty_iff_eq_empty.mp hs]

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact (hne.csSup_mem hfin) F hF

theorem H_le_15_of_le_81 {n : ℕ} (hn : n ≤ 81) : Erdos151.H n ≤ 15 := by
  let e := Fin.castLEEmb hn
  let F := G.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G).isContained
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map e : Finset (Fin 81)) : Set (Fin 81)) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg e h)) hab
  simpa [hI.card_eq] using indep_le_15 (s.map e) hi

theorem R316_ge_82 (n : ℕ) (hH : Erdos151.H n = 16) : 82 ≤ n := by
  by_contra hlt
  have hle := H_le_15_of_le_81 (n := n) (by omega)
  omega


end R316Witness

open Finset SimpleGraph
open scoped Classical

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 17` (entire `H(n) = 16`
pure-triangle case unconditionally eliminated). -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 17 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (let k := Erdos151.H n - 1
     Erdos151.H n ≤ n →
     2 * (n - 1) * (n - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * n) ((k - 4) ^ 2 / 2)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Residual pure-triangle `K_4`-free graphs at `18 ≤ Erdos151.H n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 18 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (let k := Erdos151.H n - 1
     Erdos151.H n ≤ n →
     2 * (n - 1) * (n - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * n) ((k - 4) ^ 2 / 2)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1.H3 := by
  intro h17 hge18 n hH16 hle87 G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel
  by_cases hEq16 : Erdos151.H n = 16
  · have h82 : 82 ≤ n := R316Witness.R316_ge_82 n hEq16
    have h87 : n ≤ 87 := hle87 hEq16
    rw [hEq16]
    by_contra hfail
    have halpha : Threshold16.AllHaveTriangle G := by
      intro U hU
      by_contra hfree
      push Not at hfree
      have htr := Threshold16.transversal_of_free U
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => hfree a ha b hb c hc hab hac hbc)
        (fun a _ b _ hab => hcovered a b hab)
      rw [hU] at htr
      exact hfail htr
    have hdeg15 : ∀ v, (univ.filter (G.Adj v)).card ≤ 15 := fun v => by
      have := hdeg v; omega
    have hkns16 : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 15 + 6 * t → t0 ≤ t) →
        t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := fun m0 t0 hm3 hmn ht0 =>
      hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega))
    exact Threshold16.threshold_bound h82 h87 h4 hdeg15 halpha hkns16
  · by_cases hEq17 : Erdos151.H n = 17
    · exact h17 n hEq17 G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel
    · exact hge18 n (by omega) G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1
