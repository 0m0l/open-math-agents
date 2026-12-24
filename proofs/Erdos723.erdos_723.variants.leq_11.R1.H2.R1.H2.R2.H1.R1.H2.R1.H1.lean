import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-!
# Rows covering disjoint edge pairs: a double count

Each of the 99 rows is a perfect matching of the ten points other than 0 and its mate, so it has
five edges and 20 ordered pairs of distinct (hence disjoint) edges: 1980 in all. There are also
exactly 55 * 36 = 1980 ordered pairs of disjoint edges avoiding 0. Two distinct rows with
the same mate share no edge, so if rows with different mates share at most one edge, the map
from (row, edge, edge) to (edge, edge) is injective, hence onto. The converse is immediate.
-/

open Finset

namespace OMA.Erdos723Count

theorem solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  intro mate R nonzero edges matching cover _nine
  -- two distinct edges of one row are disjoint
  have rowdisj : ∀ t e f, e ∈ R t → f ∈ R t → e ≠ f → Disjoint e f := by
    intro t e f he hf hef
    rw [Finset.disjoint_left]
    intro i hie hif
    have h0 : i ≠ 0 := fun h => (edges t e he).2.1 (h ▸ hie)
    have hm : i ≠ mate t := fun h => (edges t e he).2.2 (h ▸ hie)
    obtain ⟨g, -, hg⟩ := matching t i h0 hm
    exact hef ((hg e ⟨he, hie⟩).trans (hg f ⟨hf, hif⟩).symm)
  -- every row has five edges
  have card5 : ∀ t, (R t).card = 5 := by
    intro t
    have hV : (R t).biUnion id = (univ.erase 0).erase (mate t) := by
      ext i
      simp only [mem_biUnion, id, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨e, he, hi⟩
        have := edges t e he
        exact ⟨fun h => this.2.2 (h ▸ hi), fun h => this.2.1 (h ▸ hi)⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨e, ⟨he, hi⟩, -⟩ := matching t i h2 h1
        exact ⟨e, he, hi⟩
    have hdisj : (R t : Set (Finset (Fin 12))).PairwiseDisjoint id := by
      intro e he f hf hef
      exact rowdisj t e f he hf hef
    have hc := Finset.card_biUnion hdisj
    rw [hV] at hc
    have hsum : ∑ e ∈ R t, (id e).card = ∑ _e ∈ R t, 2 :=
      Finset.sum_congr rfl (fun e he => (edges t e he).1)
    rw [hsum, Finset.sum_const, smul_eq_mul] at hc
    have h10 : ((univ.erase (0 : Fin 12)).erase (mate t)).card = 10 := by
      rw [card_erase_of_mem (by simp [nonzero t]), card_erase_of_mem (mem_univ _)]
      simp
    omega
  constructor
  · intro hcov t u hne
    by_contra hlt
    push Not at hlt
    obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp hlt
    rw [mem_inter] at he hf
    have hd := rowdisj t e f he.1 hf.1 hef
    obtain ⟨w, -, hw⟩ := hcov e f (edges t e he.1).1 (edges t f hf.1).1
      (edges t e he.1).2.1 (edges t f hf.1).2.1 hd
    have htu : t = u := (hw t ⟨he.1, hf.1⟩).trans (hw u ⟨he.2, hf.2⟩).symm
    exact hne (htu ▸ rfl)
  · intro hb
    -- two rows sharing two distinct edges coincide
    have uniq : ∀ t u e f, e ≠ f → e ∈ R t → f ∈ R t → e ∈ R u → f ∈ R u → t = u := by
      intro t u e f hef het hft heu hfu
      by_cases hm : mate t = mate u
      · obtain ⟨w, -, hw⟩ := cover (mate t) (nonzero t) e (edges t e het).1
          (edges t e het).2.1 (edges t e het).2.2
        exact (hw t ⟨rfl, het⟩).trans (hw u ⟨hm.symm, heu⟩).symm
      · have h1 := hb t u hm
        have hsub : ({e, f} : Finset (Finset (Fin 12))) ⊆ R t ∩ R u := by
          intro x hx
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact mem_inter.mpr ⟨het, heu⟩
          · exact mem_inter.mpr ⟨hft, hfu⟩
        have h2 := card_le_card hsub
        rw [card_pair hef] at h2
        omega
    let S : Finset (Σ _ : Fin 99, Finset (Fin 12) × Finset (Fin 12)) :=
      univ.sigma fun t => (R t).offDiag
    let T : Finset (Σ _ : Finset (Fin 12), Finset (Fin 12)) :=
      (powersetCard 2 (univ.erase 0)).sigma fun e => powersetCard 2 ((univ.erase 0) \ e)
    have memS : ∀ a : Σ _ : Fin 99, Finset (Fin 12) × Finset (Fin 12),
        a ∈ S ↔ a.2.1 ∈ R a.1 ∧ a.2.2 ∈ R a.1 ∧ a.2.1 ≠ a.2.2 := by
      intro a
      simp only [S, mem_sigma, mem_univ, true_and, mem_offDiag]
    have memT : ∀ b : Σ _ : Finset (Fin 12), Finset (Fin 12),
        b ∈ T ↔ (b.1 ⊆ univ.erase 0 ∧ b.1.card = 2) ∧ (b.2 ⊆ (univ.erase 0) \ b.1 ∧ b.2.card = 2) := by
      intro b
      simp only [T, mem_sigma, mem_powersetCard]
    have hS : S.card = 1980 := by
      simp only [S, card_sigma, offDiag_card, card5, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hT : T.card = 1980 := by
      simp only [T, card_sigma]
      rw [Finset.sum_congr rfl (g := fun _ => 36)]
      · simp [card_powersetCard]
        decide
      · intro e he
        rw [mem_powersetCard] at he
        rw [card_powersetCard, card_sdiff_of_subset he.1, he.2]
        simp
        decide
    clear_value S T
    have surj := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := T)
      (fun a _ => (⟨a.2.1, a.2.2⟩ : Σ _ : Finset (Fin 12), Finset (Fin 12)))
      (by
        rintro ⟨t, e, f⟩ ha
        obtain ⟨he, hf, hef⟩ := (memS _).mp ha
        refine (memT _).mpr ⟨⟨?_, (edges t e he).1⟩, ⟨?_, (edges t f hf).1⟩⟩
        · intro x hx
          exact mem_erase.mpr ⟨fun h => (edges t e he).2.1 (h ▸ hx), mem_univ _⟩
        · intro x hx
          refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => (edges t f hf).2.1 (h ▸ hx), mem_univ _⟩, ?_⟩
          exact fun hxe => Finset.disjoint_left.mp (rowdisj t e f he hf hef) hxe hx)
      (by
        rintro ⟨t, e, f⟩ ⟨u, e', f'⟩ ha hb'
        replace ha := (memS _).mp ha
        replace hb' := (memS _).mp hb'
        intro heq
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain rfl := uniq t u e f ha.2.2 ha.1 ha.2.1 hb'.1 hb'.2.1
        rfl)
      (by rw [hS, hT])
    intro e f he2 hf2 he0 hf0 hd
    have hef : e ≠ f := by
      intro h
      subst h
      rw [disjoint_self] at hd
      subst hd
      simp at he2
    have hmem : (⟨e, f⟩ : Σ _ : Finset (Fin 12), Finset (Fin 12)) ∈ T := by
      refine (memT _).mpr ⟨⟨?_, he2⟩, ⟨?_, hf2⟩⟩
      · intro x hx
        exact mem_erase.mpr ⟨fun h => he0 (h ▸ hx), mem_univ _⟩
      · intro x hx
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hf0 (h ▸ hx), mem_univ _⟩, ?_⟩
        exact fun hxe => Finset.disjoint_left.mp hd hxe hx
    obtain ⟨⟨t, e', f'⟩, ha, hab⟩ := surj _ hmem
    simp only [Sigma.mk.injEq, heq_eq_eq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    replace ha := (memS _).mp ha
    refine ⟨t, ⟨ha.1, ha.2.1⟩, ?_⟩
    rintro u ⟨heu, hfu⟩
    exact uniq u t e f hef heu hfu ha.1 ha.2.1

end OMA.Erdos723Count

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := OMA.Erdos723Count.solution
