import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1
import Mathlib

-- Reduction Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.H2.R1 of step Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H3.R1.H2
-- Credit: @lee-pedri

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1

/-- Residual finite-range step: K4-free edge-Folkman graphs with 10 <= H(n) <= 13,
no independent set of size H(n), and all accumulated degree/matching/coloring bounds. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ Erdos151.H n → Erdos151.H n ≤ 13 → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    let b := (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)).card
    (∀ q : ℕ, 2 ≤ q → G.Colorable q →
      (q - 1) * n ≤ q.choose 2 * (Erdos151.H n - 1) + b) →
    (G.Colorable 8 → 28 ≤ b) →
    (∀ A B : Finset (Fin n), Disjoint A B → G.IsIndepSet (A : Set (Fin n)) →
      G.IsIndepSet (B : Set (Fin n)) → Erdos151.H n ≤ A.card + B.card →
      ∃ (M : Finset (Fin n)) (f : Fin n → Fin n), M ⊆ A ∧
        A.card + B.card < Erdos151.H n + M.card ∧ Set.InjOn f (M : Set (Fin n)) ∧
        ∀ a ∈ M, f a ∈ B ∧ G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) →
    (¬ ∃ S : Finset (Fin n), G.IsNIndepSet (Erdos151.H n) S) →
    (∀ c : Fin n → Fin n → Bool, (∀ u v, c u v = c v u) →
      ∃ a b d, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧ c a b = c a d ∧ c a b = c b d) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- Residual high-range step: K4-free edge-Folkman graphs with 14 <= H(n),
no independent set of size H(n), and all accumulated degree/matching/coloring bounds. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    let b := (univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ ¬ ∃ z, G.Adj e.1 z ∧ G.Adj e.2 z)).card
    (∀ q : ℕ, 2 ≤ q → G.Colorable q →
      (q - 1) * n ≤ q.choose 2 * (Erdos151.H n - 1) + b) →
    (G.Colorable 8 → 28 ≤ b) →
    (∀ A B : Finset (Fin n), Disjoint A B → G.IsIndepSet (A : Set (Fin n)) →
      G.IsIndepSet (B : Set (Fin n)) → Erdos151.H n ≤ A.card + B.card →
      ∃ (M : Finset (Fin n)) (f : Fin n → Fin n), M ⊆ A ∧
        A.card + B.card < Erdos151.H n + M.card ∧ Set.InjOn f (M : Set (Fin n)) ∧
        ∀ a ∈ M, f a ∈ B ∧ G.Adj a (f a) ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj (f a) z) →
    (¬ ∃ S : Finset (Fin n), G.IsNIndepSet (Erdos151.H n) S) →
    (∀ c : Fin n → Fin n → Bool, (∀ u v, c u v = c v u) →
      ∃ a b d, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧ c a b = c a d ∧ c a b = c b d) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

lemma exists_isNIndepSet_H (n : ℕ) (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ S : Finset (Fin n), F.IsNIndepSet (Erdos151.H n) S := by
  have hne : {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}.Nonempty := by
    refine ⟨0, fun G _ => ⟨∅, ?_⟩⟩
    rw [SimpleGraph.isNIndepSet_iff]
    exact ⟨by simp [SimpleGraph.isIndepSet_iff], rfl⟩
  have hbdd : BddAbove {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
    refine ⟨n, fun k hk => ?_⟩
    have hbot : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
      intro t ht
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := ht.2; omega : 1 < t.card)
      exact ht.1 ha hb hab
    obtain ⟨s, hs⟩ := hk ⊥ hbot
    rw [SimpleGraph.isNIndepSet_iff] at hs
    calc
      k = s.card := hs.2.symm
      _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ s
      _ = n := by simp
  exact Nat.sSup_mem hne hbdd F hF

lemma cliqueTransversalNumber_le_of_free_set (n : ℕ) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hfree : ∀ s, G.IsBigMaximalClique s → ¬ s ⊆ S) :
    G.cliqueTransversalNumber ≤ n - S.card := by
  let T : Finset (Fin n) := univ \ S
  have hT : G.IsCliqueTransversal T := by
    intro s hs
    have hnot : ¬ s ⊆ S := hfree s hs
    rw [Finset.not_subset] at hnot
    obtain ⟨v, hvs, hvS⟩ := hnot
    exact ⟨v, hvs, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩⟩
  have hcard : T.card = n - S.card := by
    simp [T, Finset.card_sdiff]
  exact Nat.sInf_le ⟨T, hT, hcard⟩

lemma isBigMaximalClique_triangle_or_bare (n : ℕ) (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (hs : G.IsBigMaximalClique s) :
    (∃ a b d, a ∈ s ∧ b ∈ s ∧ d ∈ s ∧ G.Adj a b ∧ G.Adj a d ∧ G.Adj b d) ∨
    (∃ a b, a ∈ s ∧ b ∈ s ∧ G.Adj a b ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj b z) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := hs.2; omega : 1 < s.card)
  have hadj : G.Adj a b := hs.1.1 ha hb hab
  by_cases hcn : ∃ z, G.Adj a z ∧ G.Adj b z
  · left
    obtain ⟨z, haz, hbz⟩ := hcn
    by_cases hz : z ∈ s
    · exact ⟨a, b, z, ha, hb, hz, hadj, haz, hbz⟩
    · by_cases hcard3 : 3 ≤ s.card
      · have hsub : {a, b} ⊆ s := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hlt : ({a, b} : Finset (Fin n)).card < s.card := by
          rw [Finset.card_pair hab]
          omega
        obtain ⟨d, hds, hdab⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdab
        exact ⟨a, b, d, ha, hb, hds, hadj, hs.1.1 ha hds (Ne.symm hdab.1),
          hs.1.1 hb hds (Ne.symm hdab.2)⟩
      · exfalso
        have hse : s = {a, b} := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            by_contra hxab
            have h3 : ({a, b, x} : Finset (Fin n)) ⊆ s := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxab
            have hc3 : ({a, b, x} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [Ne.symm hxab.2]
              · simp [hab, Ne.symm hxab.1]
            have := Finset.card_le_card h3
            omega
          · rw [Finset.card_pair hab]
            exact hs.2
        have hcl : G.IsClique ((insert z s : Finset (Fin n)) : Set (Fin n)) := by
          intro u hu v hv huv
          rw [Finset.mem_coe, Finset.mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · exact (huv rfl).elim
          · rw [hse] at hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact haz.symm
            · exact hbz.symm
          · rw [hse] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact haz
            · exact hbz
          · exact hs.1.1 hu hv huv
        have hle : insert z s ≤ s := hs.1.2 hcl (Finset.subset_insert z s)
        exact hz (hle (Finset.mem_insert_self z s))
  · right
    exact ⟨a, b, ha, hb, hadj, hcn⟩

lemma cliqueTransversalNumber_le_of_indepSet (n : ℕ) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hS : G.IsNIndepSet (Erdos151.H n) S) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  rw [SimpleGraph.isNIndepSet_iff] at hS
  rw [← hS.2]
  apply cliqueTransversalNumber_le_of_free_set
  intro s hs hsub
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := hs.2; omega : 1 < s.card)
  exact hS.1 (hsub ha) (hsub hb) hab (hs.1.1 ha hb hab)

lemma cliqueTransversalNumber_le_of_edge_two_coloring (n : ℕ) (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Bool) (hc_sym : ∀ u v, c u v = c v u)
    (hc_notri : ∀ a b d, G.Adj a b → G.Adj a d → G.Adj b d → ¬ (c a b = c a d ∧ c a b = c b d)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ (c u v = true ∨ ¬ ∃ z, G.Adj u z ∧ G.Adj v z)
      symm := ⟨by
        intro u v ⟨huv, hor⟩
        exact ⟨huv.symm, hor.imp (fun h => by rw [hc_sym]; exact h) (fun h ⟨z, hvz, huz⟩ => h ⟨z, huz, hvz⟩)⟩⟩
      loopless := ⟨fun v ⟨hvv, _⟩ => G.loopless.irrefl v hvv⟩ }
  have hF3 : F.CliqueFree 3 := by
    intro t ht
    rw [SimpleGraph.isNClique_iff] at ht
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := ht.2; omega : 1 < t.card)
    have hlt : ({a, b} : Finset (Fin n)).card < t.card := by
      rw [Finset.card_pair hab]
      omega
    obtain ⟨d, hd, hdab⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hdab
    have habF : F.Adj a b := ht.1 ha hb hab
    have hadF : F.Adj a d := ht.1 ha hd (Ne.symm hdab.1)
    have hbdF : F.Adj b d := ht.1 hb hd (Ne.symm hdab.2)
    have cab : c a b = true := habF.2.resolve_right (fun h => h ⟨d, hadF.1, hbdF.1⟩)
    have cad : c a d = true := hadF.2.resolve_right (fun h => h ⟨b, habF.1, hbdF.1.symm⟩)
    have cbd : c b d = true := hbdF.2.resolve_right (fun h => h ⟨a, habF.1.symm, hadF.1.symm⟩)
    exact hc_notri a b d habF.1 hadF.1 hbdF.1 ⟨by rw [cab, cad], by rw [cab, cbd]⟩
  obtain ⟨S, hS⟩ := exists_isNIndepSet_H n F hF3
  rw [SimpleGraph.isNIndepSet_iff] at hS
  rw [← hS.2]
  apply cliqueTransversalNumber_le_of_free_set
  intro s hs hsub
  rcases isBigMaximalClique_triangle_or_bare n G s hs with
    ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ | ⟨a, b, ha, hb, hab, hbare⟩
  · have hnot := hc_notri a b d hab had hbd
    cases hcab : c a b
    · cases hcad : c a d
      · cases hcbd : c b d
        · exact hnot ⟨by rw [hcab, hcad], by rw [hcab, hcbd]⟩
        · exact hS.1 (hsub hb) (hsub hd) hbd.ne ⟨hbd, Or.inl hcbd⟩
      · exact hS.1 (hsub ha) (hsub hd) had.ne ⟨had, Or.inl hcad⟩
    · exact hS.1 (hsub ha) (hsub hb) hab.ne ⟨hab, Or.inl hcab⟩
  · exact hS.1 (hsub ha) (hsub hb) hab.ne ⟨hab, Or.inr hbare⟩

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 n hH10 G h4 hdeg hcodeg b hcol hcol8 hmatch
  by_cases hInd : ∃ S : Finset (Fin n), G.IsNIndepSet (Erdos151.H n) S
  · obtain ⟨S, hS⟩ := hInd
    exact cliqueTransversalNumber_le_of_indepSet n G S hS
  by_cases hFolk : ∀ c : Fin n → Fin n → Bool, (∀ u v, c u v = c v u) →
      ∃ a b d, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧ c a b = c a d ∧ c a b = c b d
  · by_cases hH13 : Erdos151.H n ≤ 13
    · exact h1 n hH10 hH13 G h4 hdeg hcodeg hcol hcol8 hmatch hInd hFolk
    · exact h2 n (by omega) G h4 hdeg hcodeg hcol hcol8 hmatch hInd hFolk
  · push Not at hFolk
    obtain ⟨c, hcsym, hcnotri⟩ := hFolk
    exact cliqueTransversalNumber_le_of_edge_two_coloring n G c hcsym
      (fun a b d hab had hbd ⟨h12, h13⟩ => hcnotri a b d hab had hbd h12 h13)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R3_H3_R1_H2_R1
