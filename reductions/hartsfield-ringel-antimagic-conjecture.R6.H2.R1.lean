import OMAReductions.R_hartsfield_ringel_antimagic_conjecture_R6

namespace OMA.R_hartsfield_ringel_antimagic_conjecture_R6_H2_R1

open SimpleGraph
open OMA.S_hartsfield_ringel_antimagic_conjecture

/-- Non-star tree regime (`4 ≤ n`): every non-star finite tree on `Fin n` with at least `4`
vertices and at least `3` edges is antimagic. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → 3 ≤ G.edgeFinset.card →
    G.IsTree → ¬ (∃ c : Fin n, G = starGraph c) →
    (∀ v : Fin n, 1 ≤ G.degree v) → (∃ v : Fin n, 2 ≤ G.degree v) →
    Antimagic G

/-- Non-star cyclic regime (`4 ≤ n`): every finite connected non-star graph on `Fin n` with at
least `4` vertices, at least `3` edges, and at least one cycle is antimagic. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    4 ≤ n → 3 ≤ G.edgeFinset.card →
    G.Connected → ¬ G.IsAcyclic → ¬ (∃ c : Fin n, G = starGraph c) →
    (∀ v : Fin n, 1 ≤ G.degree v) → (∃ v : Fin n, 2 ≤ G.degree v) →
    Antimagic G

section

/-- In any connected graph on `n ≥ 2` vertices, every vertex has degree at least `1`. -/
private lemma one_le_degree_of_connected {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) (v : Fin n) :
    1 ≤ G.degree v := by
  rcases Fintype.exists_ne_of_one_lt_card (by simpa using (by omega : 1 < n)) v with ⟨u, huv⟩
  rcases hconn v u with ⟨w⟩
  cases w with
  | nil => exact absurd rfl huv.symm
  | @cons _ x _ hadj _ =>
    have hx : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hadj
    have hpos : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨x, hx⟩
    rw [G.card_neighborFinset_eq_degree] at hpos
    omega

/-- In any connected graph on `n ≥ 3` vertices, some vertex has degree at least `2`. -/
private lemma exists_deg_ge_two_of_connected {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) :
    ∃ v : Fin n, 2 ≤ G.degree v := by
  by_contra hall
  push Not at hall
  have hdeg1 : ∀ v : Fin n, G.degree v = 1 := fun v => by
    have h1 := one_le_degree_of_connected (by omega) hconn v
    have h2 := hall v
    omega
  let v0 : Fin n := ⟨0, by omega⟩
  have hcard1 : (G.neighborFinset v0).card = 1 := by
    rw [G.card_neighborFinset_eq_degree]; exact hdeg1 v0
  rcases Finset.card_eq_one.mp hcard1 with ⟨v1, hv1_eq⟩
  have hv01 : G.Adj v0 v1 := (G.mem_neighborFinset v0 v1).mp (hv1_eq ▸ Finset.mem_singleton_self v1)
  have hnb_v1 : G.neighborFinset v1 = {v0} := by
    have hmem : v0 ∈ G.neighborFinset v1 := (G.mem_neighborFinset v1 v0).mpr (G.symm.symm _ _ hv01)
    have hc1 : (G.neighborFinset v1).card = 1 := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg1 v1
    rcases Finset.card_eq_one.mp hc1 with ⟨w, hw_eq⟩
    rw [hw_eq, Finset.mem_singleton] at hmem
    rw [hw_eq, hmem]
  have hpair_lt : ({v0, v1} : Finset (Fin n)).card < n := by
    have : ({v0, v1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    omega
  have hne_univ : ({v0, v1} : Finset (Fin n)) ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hpair_lt; omega
  have hex : ∃ u : Fin n, u ≠ v0 ∧ u ≠ v1 := by
    by_contra hnone
    push Not at hnone
    apply hne_univ
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases h0 : u = v0
    · exact Or.inl h0
    · exact Or.inr (hnone u h0)
  rcases hex with ⟨u, hu0, hu1⟩
  rcases hconn v0 u with ⟨w⟩
  have hstay : ∀ {a b : Fin n} (p : G.Walk a b), (a = v0 ∨ a = v1) → (b = v0 ∨ b = v1) := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a' c b' hadj _ ih =>
      intro ha'
      apply ih
      rcases ha' with ha0 | ha1
      · right
        have hc : c ∈ G.neighborFinset v0 := (G.mem_neighborFinset v0 c).mpr (ha0 ▸ hadj)
        rw [hv1_eq, Finset.mem_singleton] at hc
        exact hc
      · left
        have hc : c ∈ G.neighborFinset v1 := (G.mem_neighborFinset v1 c).mpr (ha1 ▸ hadj)
        rw [hnb_v1, Finset.mem_singleton] at hc
        exact hc
  rcases hstay w (Or.inl rfl) with h0 | h1
  · exact hu0 h0
  · exact hu1 h1

/-- Any connected graph on `n ≥ 4` vertices has at least `3` edges. -/
private lemma three_le_card_edges_of_connected {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected) :
    3 ≤ G.edgeFinset.card := by
  have hshake : ∑ v : Fin n, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  rcases exists_deg_ge_two_of_connected (by omega) hconn with ⟨v0, hv0⟩
  have hsum_gt : (∑ _v : Fin n, 1) < ∑ v : Fin n, G.degree v := by
    refine Finset.sum_lt_sum (fun v _ => one_le_degree_of_connected (by omega) hconn v)
      ⟨v0, Finset.mem_univ v0, by omega⟩
  have hconst : (∑ _v : Fin n, 1) = n := by simp
  omega

open Classical in
/-- The complete graph `K_3` on `Fin 3` is antimagic via the edge labels `1, 2, 3`. -/
private lemma top_fin3_antimagic_aux (G : SimpleGraph (Fin 3)) (hG : G = ⊤) : Antimagic G := by
  let e01 : Sym2 (Fin 3) := s((0 : Fin 3), (1 : Fin 3))
  let e02 : Sym2 (Fin 3) := s((0 : Fin 3), (2 : Fin 3))
  let e12 : Sym2 (Fin 3) := s((1 : Fin 3), (2 : Fin 3))
  let l : Sym2 (Fin 3) → ℕ := fun e =>
    if e = e01 then 1 else if e = e02 then 2 else 3
  have hne01_02 : e01 ≠ e02 := by decide
  have hne01_12 : e01 ≠ e12 := by decide
  have hne02_12 : e02 ≠ e12 := by decide
  have hl01 : l e01 = 1 := by simp [l]
  have hl02 : l e02 = 2 := by simp [l, hne01_02.symm]
  have hl12 : l e12 = 3 := by simp [l, hne01_12.symm, hne02_12.symm]
  have hmem_iff : ∀ e : Sym2 (Fin 3), e ∈ G.edgeSet ↔
      e = e01 ∨ e = e02 ∨ e = e12 := by
    intro e
    rw [hG]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      fin_cases a <;> fin_cases b <;> simp [e01, e02, e12]
  refine ⟨l, ?_, ?_⟩
  · have hcard_eq : ∀ (E : Finset (Sym2 (Fin 3))),
        (∀ e, e ∈ E ↔ e ∈ G.edgeSet) → E.card = 3 := by
      intro E hE
      have hset : E = {e01, e02, e12} := by
        ext e
        rw [hE e, hmem_iff]
        simp
      rw [hset]
      simp [hne01_02, hne01_12, hne02_12]
    suffices h : Set.BijOn l G.edgeSet (Set.Icc 1 3) by
      convert h using 2
      exact hcard_eq _ (fun _ => SimpleGraph.mem_edgeFinset)
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases (hmem_iff e).mp he with rfl | rfl | rfl
      · rw [hl01]; exact ⟨by omega, by omega⟩
      · rw [hl02]; exact ⟨by omega, by omega⟩
      · rw [hl12]; exact ⟨by omega, by omega⟩
    · intro a ha b hb hab
      rcases (hmem_iff a).mp ha with rfl | rfl | rfl <;>
      rcases (hmem_iff b).mp hb with rfl | rfl | rfl <;>
      simp [hl01, hl02, hl12] at hab ⊢
    · intro y hy
      rcases hy with ⟨hy1, hy3⟩
      have hy_cases : y = 1 ∨ y = 2 ∨ y = 3 := by omega
      rcases hy_cases with rfl | rfl | rfl
      · exact ⟨e01, (hmem_iff e01).mpr (Or.inl rfl), hl01⟩
      · exact ⟨e02, (hmem_iff e02).mpr (Or.inr (Or.inl rfl)), hl02⟩
      · exact ⟨e12, (hmem_iff e12).mpr (Or.inr (Or.inr rfl)), hl12⟩
  · intro u v huv heq
    have hsum_val : ∀ (x : Fin 3) (S : Finset (Sym2 (Fin 3))),
        (∀ e, e ∈ S ↔ e ∈ G.incidenceSet x) →
        (∑ e ∈ S, l e) = x.1 + 3 := by
      intro x S hS
      match x with
      | ⟨0, _⟩ =>
        have hSeq : S = {e01, e02} := by
          ext e
          rw [hS e, hG]
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
              SimpleGraph.top_adj, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            fin_cases a <;> fin_cases b <;> simp [e01, e02]
        rw [hSeq, Finset.sum_pair hne01_02, hl01, hl02]
      | ⟨1, _⟩ =>
        have hSeq : S = {e01, e12} := by
          ext e
          rw [hS e, hG]
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
              SimpleGraph.top_adj, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            fin_cases a <;> fin_cases b <;> simp [e01, e12]
        rw [hSeq, Finset.sum_pair hne01_12, hl01, hl12]
      | ⟨2, _⟩ =>
        have hSeq : S = {e02, e12} := by
          ext e
          rw [hS e, hG]
          induction e using Sym2.ind with
          | _ a b =>
            simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
              SimpleGraph.top_adj, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
            fin_cases a <;> fin_cases b <;> simp [e02, e12]
        rw [hSeq, Finset.sum_pair hne02_12, hl02, hl12]
    have hu_eq : _ = u.1 + 3 := hsum_val u _ (fun e => SimpleGraph.mem_incidenceFinset G u e)
    have hv_eq : _ = v.1 + 3 := hsum_val v _ (fun e => SimpleGraph.mem_incidenceFinset G v e)
    have heq' : u.1 + 3 = v.1 + 3 := hu_eq.symm.trans (heq.trans hv_eq)
    exact huv (Fin.ext (by omega))

private lemma top_fin3_antimagic : Antimagic (⊤ : SimpleGraph (Fin 3)) :=
  top_fin3_antimagic_aux ⊤ rfl

/-- Every connected non-star graph on `Fin 3` is `⊤` (`K_3`), hence antimagic. -/
private lemma fin3_nonstar_antimagic (G : SimpleGraph (Fin 3))
    (hconn : G.Connected) (hnotstar : ¬ ∃ c : Fin 3, G = starGraph c) : Antimagic G := by
  by_cases htop : G = ⊤
  · subst htop; exact top_fin3_antimagic
  · exfalso
    have hnotall : ¬ ∀ u v : Fin 3, u ≠ v → G.Adj u v := by
      intro hall
      apply htop
      ext u v
      simp only [SimpleGraph.top_adj]
      exact ⟨G.ne_of_adj, hall u v⟩
    push Not at hnotall
    rcases hnotall with ⟨a, b, hab, hnadj⟩
    have h3 : ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := by
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨2, by decide, by decide, fun x => by fin_cases x <;> simp⟩
      · exact ⟨1, by decide, by decide, fun x => by fin_cases x <;> simp⟩
      · exact ⟨2, by decide, by decide, fun x => by fin_cases x <;> simp⟩
      · exact absurd rfl hab
      · exact ⟨0, by decide, by decide, fun x => by fin_cases x <;> simp⟩
      · exact ⟨1, by decide, by decide, fun x => by fin_cases x <;> simp⟩
      · exact ⟨0, by decide, by decide, fun x => by fin_cases x <;> simp⟩
      · exact absurd rfl hab
    rcases h3 with ⟨c, hca, hcb, hpart⟩
    have hadj_ac : G.Adj a c := by
      rcases hconn a b with ⟨w⟩
      cases w with
      | nil => exact absurd rfl hab
      | @cons _ x _ hax _ =>
        rcases hpart x with rfl | rfl | rfl
        · exact absurd hax (G.loopless.irrefl _)
        · exact absurd hax hnadj
        · exact hax
    have hadj_bc : G.Adj b c := by
      rcases hconn b a with ⟨w⟩
      cases w with
      | nil => exact absurd rfl hab.symm
      | @cons _ x _ hbx _ =>
        rcases hpart x with rfl | rfl | rfl
        · exact absurd (G.symm.symm _ _ hbx) hnadj
        · exact absurd hbx (G.loopless.irrefl _)
        · exact hbx
    have hnadj_ba : ¬ G.Adj b a := fun h => hnadj (G.symm.symm _ _ h)
    apply hnotstar
    refine ⟨c, ?_⟩
    ext u v
    rw [SimpleGraph.starGraph_adj]
    rcases hpart u with rfl | rfl | rfl <;> rcases hpart v with rfl | rfl | rfl
    · simp
    · simp [hnadj, hca.symm, hcb.symm]
    · simp [hadj_ac, hca.symm]
    · simp [hnadj_ba, hca.symm, hcb.symm]
    · simp
    · simp [hadj_bc, hcb.symm]
    · simp [G.symm.symm _ _ hadj_ac, hca]
    · simp [G.symm.symm _ _ hadj_bc, hcb]
    · simp

end

theorem main : H1 → H2 → OMA.R_hartsfield_ringel_antimagic_conjecture_R6.H2 := by
  intro h1 h2 n G hdec hconn hnotK2 hnotstar
  by_cases hn4 : 4 ≤ n
  · have hedge3 := three_le_card_edges_of_connected hn4 hconn
    have hdeg1 := one_le_degree_of_connected (by omega) hconn
    have hdeg2 := exists_deg_ge_two_of_connected (by omega) hconn
    by_cases hacyc : G.IsAcyclic
    · exact h1 n G hn4 hedge3 ⟨hconn, hacyc⟩ hnotstar hdeg1 hdeg2
    · exact h2 n G hn4 hedge3 hconn hacyc hnotstar hdeg1 hdeg2
  · have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl
    · exact (Fin.elim0 (Classical.choice hconn.nonempty))
    · exfalso
      apply hnotstar
      refine ⟨⟨0, by omega⟩, ?_⟩
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp
    · exfalso
      apply hnotK2
      have htop : G = ⊤ := by
        ext u v
        simp only [SimpleGraph.top_adj]
        refine ⟨G.ne_of_adj, fun huv => ?_⟩
        rcases hconn u v with ⟨w⟩
        cases w with
        | nil => exact absurd rfl huv
        | @cons _ x _ hux _ =>
          have hxv : x = v := by
            have hne : u ≠ x := G.ne_of_adj hux
            fin_cases u <;> fin_cases v <;> fin_cases x <;> simp_all
          rwa [← hxv]
      subst htop
      exact ⟨SimpleGraph.Iso.refl⟩
    · exact fin3_nonstar_antimagic G hconn hnotstar

end OMA.R_hartsfield_ringel_antimagic_conjecture_R6_H2_R1
