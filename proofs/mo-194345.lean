-- Credit: @zhibuzhibu
import OMAStatements.S_mo_194345

namespace OMA.Work

open OMA.S_mo_194345

theorem filter_partition_card {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases h : P a <;> simp [Finset.filter_insert, h, ha] <;> omega

theorem pair_compl {n : ℕ} (G : SimpleGraph (Fin n))
    {p : Finset (Fin n)} (hp : p.card = 2) :
    (∀ a ∈ p, ∀ b ∈ p, a ≠ b → Gᶜ.Adj a b) ↔
      ¬ (∀ a ∈ p, ∀ b ∈ p, a ≠ b → G.Adj a b) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
  have hpair (H : SimpleGraph (Fin n)) :
      (∀ x ∈ ({a, b} : Finset (Fin n)),
        ∀ y ∈ ({a, b} : Finset (Fin n)), x ≠ y → H.Adj x y) ↔ H.Adj a b := by
    constructor
    · intro h
      exact h a (by simp) b (by simp) hab
    · intro h x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact h
      · exact (H.adj_comm _ _).mp h
      · exact (hxy rfl).elim
  rw [hpair, hpair]
  simp [SimpleGraph.compl_adj, hab]

theorem inner_add_compl {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) :
    inner G s + inner Gᶜ s = s.card.choose 2 := by
  classical
  unfold OMA.S_mo_194345.inner
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.card_powersetCard]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p ∈ s.powersetCard 2
    · have hc := pair_compl G (Finset.mem_powersetCard.mp hp).2
      tauto
    · tauto
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [Finset.mem_filter] at hp hq
    exact (pair_compl G (Finset.mem_powersetCard.mp hp.1).2).mp hq.2 hp.2

theorem numEdges_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    numEdges Gᶜ = n.choose 2 - numEdges G := by
  have h := inner_add_compl G Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold numEdges
  omega

theorem odd_compl {n : ℕ} (G : SimpleGraph (Fin n))
    {s : Finset (Fin n)} (hs : s.card = 3) :
    Odd (inner Gᶜ s) ↔ ¬ Odd (inner G s) := by
  have h := inner_add_compl G s
  rw [hs] at h
  norm_num at h
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

theorem oddTriples_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    oddTriples Gᶜ = n.choose 3 - oddTriples G := by
  classical
  have hf :
      (Finset.univ.powersetCard 3).filter (fun s => Odd (inner Gᶜ s)) =
      (Finset.univ.powersetCard 3).filter (fun s => ¬ Odd (inner G s)) := by
    apply Finset.filter_congr
    intro s hs
    exact odd_compl G (Finset.mem_powersetCard.mp hs).2
  have h : oddTriples G + oddTriples Gᶜ = n.choose 3 := by
    unfold oddTriples
    rw [hf, filter_partition_card, Finset.card_powersetCard]
    simp
  omega

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
  classical
  intro n e t he ht
  unfold OMA.S_mo_194345.count
  refine Finset.card_bij (fun G _ => Gᶜ) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
    rw [OMA.Work.numEdges_compl, OMA.Work.oddTriples_compl, hG.1, hG.2]
    exact ⟨rfl, rfl⟩
  · intro G hG H hH h
    simpa only [compl_compl] using congrArg (fun K : SimpleGraph (Fin n) => Kᶜ) h
  · intro G hG
    refine ⟨Gᶜ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      rw [OMA.Work.numEdges_compl, OMA.Work.oddTriples_compl, hG.1, hG.2]
      exact ⟨Nat.sub_sub_self he, Nat.sub_sub_self ht⟩
    · simp only [compl_compl]
