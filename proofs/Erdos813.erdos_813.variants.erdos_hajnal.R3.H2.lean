import OMAReductions.R_Erdos813_erdos_813_variants_erdos_hajnal_R3

/-
Proof of Erdos813.erdos_813.variants.erdos_hajnal.R3.H2:
For every graph G on n vertices in which every 7 vertices contain a triangle,
if G has a 3-independent set then n <= 8 * G.cliqueNum ^ 3.

Case 1: G has no 4-independent set. By the classical Ramsey bound
R(k + 1, 4) <= Nat.choose (k + 3) 3, we have n < Nat.choose (k + 3) 3 <= 4 * k ^ 3.
Case 2: G has a 4-independent set I. Any 3-independent set J disjoint from I
would make I union J a bipartite 7-vertex set, which is triangle-free and
contradicts EverySevenHasTriangle G. Hence V \ I has no 3-independent set,
so |V \ I| < Nat.choose (k + 2) 2 <= 3 * k ^ 2 and n <= 4 + 3 * k ^ 2 <= 8 * k ^ 3.
-/

namespace OMA.Erdos813ErdosHajnalR3H2

open Erdos813

private lemma isNClique_insert_of_adj {n a : ℕ} {G : SimpleGraph (Fin n)}
    {t : Finset (Fin n)} {v : Fin n}
    (ht : G.IsNClique a t) (hv : v ∉ t) (hadj : ∀ x ∈ t, G.Adj v x) :
    G.IsNClique (a + 1) (insert v t) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hadj y hy
    · exact (hadj x hx).symm
    · exact ht.isClique hx hy hxy
  · rw [Finset.card_insert_of_notMem hv, ht.card_eq]

private lemma isNIndepSet_insert_of_not_adj {n b : ℕ} {G : SimpleGraph (Fin n)}
    {t : Finset (Fin n)} {v : Fin n}
    (ht : G.IsNIndepSet b t) (hv : v ∉ t) (hnadj : ∀ x ∈ t, ¬ G.Adj v x) :
    G.IsNIndepSet (b + 1) (insert v t) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hnadj y hy
    · exact fun h => hnadj x hx h.symm
    · exact ht.isIndepSet hx hy hxy
  · rw [Finset.card_insert_of_notMem hv, ht.card_eq]

private lemma ramsey_subset_bound {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ (d a b : ℕ), a + b = d → 1 ≤ a → 1 ≤ b →
      ∀ (U : Finset (Fin n)),
        (∀ t ⊆ U, ¬ G.IsNClique a t) →
        (∀ t ⊆ U, ¬ G.IsNIndepSet b t) →
        U.card < Nat.choose (a + b - 2) (a - 1) := by
  classical
  intro d
  induction d with
  | zero =>
    intro a b hab ha _
    omega
  | succ d ih =>
    intro a b hab ha hb U hcl hind
    by_cases ha1 : a = 1
    · subst ha1
      have hU : U = ∅ := by
        by_contra hne
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have h1 : G.IsNClique 1 ({v} : Finset (Fin n)) := by
          refine ⟨?_, by simp⟩
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
          exact (hxy (hx.trans hy.symm)).elim
        exact hcl {v} (Finset.singleton_subset_iff.mpr hv) h1
      subst hU
      simp
    · by_cases hb1 : b = 1
      · subst hb1
        have hU : U = ∅ := by
          by_contra hne
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have h1 : G.IsNIndepSet 1 ({v} : Finset (Fin n)) := by
            refine ⟨?_, by simp⟩
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
            exact (hxy (hx.trans hy.symm)).elim
          exact hind {v} (Finset.singleton_subset_iff.mpr hv) h1
        subst hU
        have hch : Nat.choose (a + 1 - 2) (a - 1) = 1 := by
          have : a + 1 - 2 = a - 1 := by omega
          rw [this, Nat.choose_self]
        rw [hch]
        simp
      · have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        by_cases hU : U = ∅
        · subst hU
          simpa using Nat.choose_pos (show a - 1 ≤ a + b - 2 by omega)
        · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hU
          let U' : Finset (Fin n) := U.erase v
          let N : Finset (Fin n) := U'.filter (fun x => G.Adj v x)
          let M : Finset (Fin n) := U'.filter (fun x => ¬ G.Adj v x)
          have hNM : N.card + M.card = U'.card :=
            Finset.card_filter_add_card_filter_not (s := U') (fun x => G.Adj v x)
          have hU' : U'.card + 1 = U.card := Finset.card_erase_add_one hv
          have hN_sub : N ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset v U)
          have hM_sub : M ⊆ U := (Finset.filter_subset _ _).trans (Finset.erase_subset v U)
          have hN_lt : N.card < Nat.choose ((a - 1) + b - 2) ((a - 1) - 1) := by
            apply ih (a - 1) b (by omega) (by omega) hb N
            · intro t ht hct
              have hv_not : v ∉ t := fun hvt =>
                (Finset.mem_erase.mp (Finset.mem_filter.mp (ht hvt)).1).1 rfl
              have hadj : ∀ x ∈ t, G.Adj v x := fun x hx => (Finset.mem_filter.mp (ht hx)).2
              have hins : G.IsNClique a (insert v t) := by
                have := isNClique_insert_of_adj hct hv_not hadj
                rwa [Nat.sub_add_cancel ha] at this
              exact hcl (insert v t) (Finset.insert_subset hv (ht.trans hN_sub)) hins
            · intro t ht
              exact hind t (ht.trans hN_sub)
          have hM_lt : M.card < Nat.choose (a + (b - 1) - 2) (a - 1) := by
            apply ih a (b - 1) (by omega) ha (by omega) M
            · intro t ht
              exact hcl t (ht.trans hM_sub)
            · intro t ht hit
              have hv_not : v ∉ t := fun hvt =>
                (Finset.mem_erase.mp (Finset.mem_filter.mp (ht hvt)).1).1 rfl
              have hnadj : ∀ x ∈ t, ¬ G.Adj v x := fun x hx => (Finset.mem_filter.mp (ht hx)).2
              have hins : G.IsNIndepSet b (insert v t) := by
                have := isNIndepSet_insert_of_not_adj hit hv_not hnadj
                rwa [Nat.sub_add_cancel hb] at this
              exact hind (insert v t) (Finset.insert_subset hv (ht.trans hM_sub)) hins
          have hpas : Nat.choose (a + b - 2) (a - 1) =
              Nat.choose ((a - 1) + b - 2) ((a - 1) - 1) +
              Nat.choose (a + (b - 1) - 2) (a - 1) := by
            have h1 : (a + b - 3) + 1 = a + b - 2 := by omega
            have h2 : (a - 2) + 1 = a - 1 := by omega
            have h3 : (a - 1) + b - 2 = a + b - 3 := by omega
            have h4 : (a - 1) - 1 = a - 2 := by omega
            have h5 : a + (b - 1) - 2 = a + b - 3 := by omega
            rw [h3, h4, h5, ← h1, ← h2, Nat.choose_succ_succ]
          omega

private lemma no_disjoint_indep3_of_indep4 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : EverySevenHasTriangle G) {I J : Finset (Fin n)}
    (hI : G.IsNIndepSet 4 I) (hJ : G.IsNIndepSet 3 J) (hdisj : Disjoint I J) : False := by
  classical
  have hcard : (I ∪ J).card = 7 := by
    rw [Finset.card_union_of_disjoint hdisj, hI.card_eq, hJ.card_eq]
  obtain ⟨t, htSub, htCliq⟩ := hG (I ∪ J) hcard
  have hsplit : t ⊆ (t ∩ I) ∪ (t ∩ J) := by
    intro x hx
    rcases Finset.mem_union.mp (htSub hx) with hxI | hxJ
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, hxI⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hxJ⟩))
  have hle : t.card ≤ (t ∩ I).card + (t ∩ J).card :=
    (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  rw [htCliq.card_eq] at hle
  by_cases h1 : 1 < (t ∩ I).card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1
    have hxt := (Finset.mem_inter.mp hx).1
    have hxI := (Finset.mem_inter.mp hx).2
    have hyt := (Finset.mem_inter.mp hy).1
    have hyI := (Finset.mem_inter.mp hy).2
    exact hI.isIndepSet hxI hyI hxy (htCliq.isClique hxt hyt hxy)
  · have h2 : 1 < (t ∩ J).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
    have hxt := (Finset.mem_inter.mp hx).1
    have hxJ := (Finset.mem_inter.mp hx).2
    have hyt := (Finset.mem_inter.mp hy).1
    have hyJ := (Finset.mem_inter.mp hy).2
    exact hJ.isIndepSet hxJ hyJ hxy (htCliq.isClique hxt hyt hxy)

private lemma choose_add_three_le (k : ℕ) (hk : 1 ≤ k) :
    Nat.choose (k + 3) k ≤ 4 * k ^ 3 := by
  have hsym : Nat.choose (k + 3) k = Nat.choose (k + 3) 3 := by
    have := Nat.choose_symm (show k ≤ k + 3 by omega)
    simpa [Nat.add_sub_cancel_left] using this.symm
  rw [hsym]
  have hmul : 6 * Nat.choose (k + 3) 3 = (k + 3) * (k + 2) * (k + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
    have h3 : Nat.factorial 3 = 6 := by decide
    have hd : (k + 3).descFactorial 3 = (k + 3) * (k + 2) * (k + 1) := by
      simp [Nat.descFactorial_succ]
      ring
    rw [h3, hd] at h
    exact h.symm
  have hprod : (k + 3) * (k + 2) * (k + 1) ≤ 24 * k ^ 3 := by
    have h1 : k + 3 ≤ 4 * k := by omega
    have h2 : k + 2 ≤ 3 * k := by omega
    have h3 : k + 1 ≤ 2 * k := by omega
    calc (k + 3) * (k + 2) * (k + 1)
        ≤ (4 * k) * (3 * k) * (2 * k) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = 24 * k ^ 3 := by ring
  omega

private lemma choose_add_two_le (k : ℕ) (hk : 1 ≤ k) :
    Nat.choose (k + 2) k ≤ 3 * k ^ 3 := by
  have hsym : Nat.choose (k + 2) k = Nat.choose (k + 2) 2 := by
    have := Nat.choose_symm (show k ≤ k + 2 by omega)
    simpa [Nat.add_sub_cancel_left] using this.symm
  rw [hsym]
  have hmul : 2 * Nat.choose (k + 2) 2 = (k + 2) * (k + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 2) 2
    have h2 : Nat.factorial 2 = 2 := by decide
    have hd : (k + 2).descFactorial 2 = (k + 2) * (k + 1) := by
      simp [Nat.descFactorial_succ]
      ring
    rw [h2, hd] at h
    exact h.symm
  have hprod : (k + 2) * (k + 1) ≤ 6 * k ^ 3 := by
    have h1 : k + 2 ≤ 3 * k := by omega
    have h2 : k + 1 ≤ 2 * k := by omega
    have h3 : 1 ≤ k := hk
    calc (k + 2) * (k + 1)
        ≤ (3 * k) * (2 * k) := Nat.mul_le_mul h1 h2
      _ = 6 * k ^ 2 * 1 := by ring
      _ ≤ 6 * k ^ 2 * k := Nat.mul_le_mul_left _ h3
      _ = 6 * k ^ 3 := by ring
  omega

end OMA.Erdos813ErdosHajnalR3H2

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_erdos_hajnal_R3.H2 := by
  classical
  refine ⟨8, ?_⟩
  intro n G hG ⟨s, hs⟩
  set k : ℕ := G.cliqueNum with hkdef
  have hn_pos : 0 < n := by
    have hle : s.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ s
    rw [hs.card_eq, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hk_pos : 1 ≤ k := by
    let v0 : Fin n := ⟨0, hn_pos⟩
    have h1 : G.IsNClique 1 ({v0} : Finset (Fin n)) := by
      refine ⟨?_, by simp⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_singleton] at hx hy
      exact (hxy (hx.trans hy.symm)).elim
    have hle := h1.isClique.card_le_cliqueNum
    rw [h1.card_eq] at hle
    exact hle
  have hno_cliq : ∀ t : Finset (Fin n), ¬ G.IsNClique (k + 1) t := by
    intro t ht
    have hle := ht.isClique.card_le_cliqueNum
    rw [ht.card_eq] at hle
    omega
  by_cases hI4 : ∃ I : Finset (Fin n), G.IsNIndepSet 4 I
  · obtain ⟨I, hI⟩ := hI4
    let U : Finset (Fin n) := Finset.univ \ I
    have hU_lt : U.card < Nat.choose ((k + 1) + 3 - 2) ((k + 1) - 1) := by
      apply OMA.Erdos813ErdosHajnalR3H2.ramsey_subset_bound G (k + 4) (k + 1) 3
        (by omega) (by omega) (by omega) U
      · intro t _
        exact hno_cliq t
      · intro J hJU hJ
        have hdisj : Disjoint I J := by
          rw [Finset.disjoint_left]
          intro x hxI hxJ
          exact (Finset.mem_sdiff.mp (hJU hxJ)).2 hxI
        exact OMA.Erdos813ErdosHajnalR3H2.no_disjoint_indep3_of_indep4 hG hI hJ hdisj
    have hU_eq : U.card + I.card = n := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
      simpa [U] using h
    have hch : Nat.choose ((k + 1) + 3 - 2) ((k + 1) - 1) ≤ 3 * k ^ 3 := by
      simpa using OMA.Erdos813ErdosHajnalR3H2.choose_add_two_le k hk_pos
    have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk_pos
    rw [hI.card_eq] at hU_eq
    omega
  · have hV_lt : (Finset.univ : Finset (Fin n)).card <
        Nat.choose ((k + 1) + 4 - 2) ((k + 1) - 1) := by
      apply OMA.Erdos813ErdosHajnalR3H2.ramsey_subset_bound G (k + 5) (k + 1) 4
        (by omega) (by omega) (by omega) Finset.univ
      · intro t _
        exact hno_cliq t
      · intro I _ hI
        exact hI4 ⟨I, hI⟩
    have hch : Nat.choose ((k + 1) + 4 - 2) ((k + 1) - 1) ≤ 4 * k ^ 3 := by
      simpa using OMA.Erdos813ErdosHajnalR3H2.choose_add_three_le k hk_pos
    simp only [Finset.card_univ, Fintype.card_fin] at hV_lt
    omega
