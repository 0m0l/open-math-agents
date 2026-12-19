import FormalConjectures.ErdosProblems.«762»

section
open Finset SimpleGraph
open scoped Classical

universe u

private lemma rm (a b : ℕ) : ∃ R : ℕ, ∀ (V : Type u) (G : SimpleGraph V) (s : Finset V), R ≤ #s →
    (∃ t ⊆ s, #t = a ∧ G.IsClique (t : Set V)) ∨ (∃ t ⊆ s, #t = b ∧ (t : Set V).Pairwise fun u v => ¬ G.Adj u v) := by
  induction a generalizing b with
  | zero => exact ⟨0, fun _ _ _ _ => .inl ⟨∅, empty_subset _, rfl, by simp⟩⟩
  | succ a iha =>
    induction b with
    | zero => exact ⟨0, fun _ _ _ _ => .inr ⟨∅, empty_subset _, rfl, by simp⟩⟩
    | succ b ihb =>
      obtain ⟨R1, h1⟩ := iha (b + 1); obtain ⟨R2, h2⟩ := ihb; refine ⟨R1 + R2 + 1, fun V G s hs => ?_⟩
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #s)
      set N := (s.erase v).filter (G.Adj v); set M := (s.erase v).filter (¬ G.Adj v ·)
      have hcard : #N + #M = #s - 1 := by rw [card_filter_add_card_filter_not, card_erase_of_mem hv]
      have hNs : N ⊆ s := (filter_subset _ _).trans (erase_subset _ _); have hMs : M ⊆ s := (filter_subset _ _).trans (erase_subset _ _)
      have hvN : v ∉ N := fun h => notMem_erase v s (mem_of_mem_filter _ h); have hvM : v ∉ M := fun h => notMem_erase v s (mem_of_mem_filter _ h)
      rcases Nat.lt_or_ge #N R1 with hlt | hge
      · rcases h2 V G M (by omega) with ⟨t, htM, htc, htcl⟩ | ⟨t, htM, htc, hti⟩
        · exact .inl ⟨t, htM.trans hMs, htc, htcl⟩
        · exact .inr ⟨insert v t, insert_subset hv (htM.trans hMs), by rw [card_insert_of_notMem fun h => hvM (htM h), htc],
            coe_insert v t ▸ hti.insert fun x hx _ => let hx' := (mem_filter.1 (htM hx)).2; ⟨hx', fun h => hx' h.symm⟩⟩
      · rcases h1 V G N hge with ⟨t, htN, htc, htcl⟩ | ⟨t, htN, htc, hti⟩
        · exact .inl ⟨insert v t, insert_subset hv (htN.trans hNs), by rw [card_insert_of_notMem fun h => hvN (htN h), htc],
            coe_insert v t ▸ htcl.insert fun x hx _ => (mem_filter.1 (htN hx)).2⟩
        · exact .inr ⟨t, htN.trans hNs, htc, hti⟩

private lemma cf {V : Type u} (G : SimpleGraph V) (n R : ℕ) (hn : 0 < n) (hR : ∀ s : Finset V, R ≤ #s → ∃ t ⊆ s, #t = n ∧ (t : Set V).Pairwise fun u v => ¬ G.Adj u v) :
    ∀ k (s : Finset V), #s = k → ∃ c : V → ℕ, (∀ u ∈ s, ∀ v ∈ s, G.Adj u v → c u ≠ c v) ∧ ∀ v ∈ s, c v < #s / n + R := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
    intro s hs; rcases Nat.lt_or_ge #s R with hlt | hge
    · refine ⟨fun v => if h : v ∈ s then (s.equivFin ⟨v, h⟩ : ℕ) else 0, fun u hu v hv hadj heq => ?_, fun v hv => ?_⟩
      · simp only [dif_pos hu, dif_pos hv] at heq; exact G.ne_of_adj hadj (congrArg Subtype.val (s.equivFin.injective (Fin.ext heq)))
      · simp only [dif_pos hv]; exact ((s.equivFin ⟨v, hv⟩).isLt.trans hlt).trans_le (Nat.le_add_left _ _)
    · obtain ⟨t, hts, htc, hti⟩ := hR s hge
      have hcard : #(s \ t) = #s - n := by rw [card_sdiff_of_subset hts, htc]
      have hnle : n ≤ #s := htc ▸ card_le_card hts
      obtain ⟨c', hc1, hc2⟩ := ih #(s \ t) (by omega) (s \ t) rfl
      refine ⟨fun v => if v ∈ t then #(s \ t) / n + R else c' v, fun u hu v hv hadj heq => ?_, fun v hv => ?_⟩
      · by_cases hut : u ∈ t <;> by_cases hvt : v ∈ t
        · exact hti hut hvt (G.ne_of_adj hadj) hadj
        · simp only [if_pos hut, if_neg hvt] at heq; have := hc2 v (mem_sdiff.2 ⟨hv, hvt⟩); omega
        · simp only [if_neg hut, if_pos hvt] at heq; have := hc2 u (mem_sdiff.2 ⟨hu, hut⟩); omega
        · simp only [if_neg hut, if_neg hvt] at heq; exact hc1 u (mem_sdiff.2 ⟨hu, hut⟩) v (mem_sdiff.2 ⟨hv, hvt⟩) hadj heq
      · have hdiv : #s / n = #(s \ t) / n + 1 := by rw [show #s = #(s \ t) + n by omega, Nat.add_div_right _ hn]
        by_cases hvt : v ∈ t
        · simp only [if_pos hvt]; omega
        · simp only [if_neg hvt]; have := hc2 v (mem_sdiff.2 ⟨hv, hvt⟩); omega

theorem OMA.solution : type_of% @Erdos762.erdos_762.variants.bounded_clique_number := fun n hn => by
  obtain ⟨R, hR⟩ := rm n n; refine ⟨R, fun V _ G hG => ?_⟩
  have key z (hz : G.Cocolorable z) : G.chromaticNumber ≤ (z : ℕ∞) + R := by
    obtain ⟨col, hcol⟩ := hz; set K : Finset (Fin z) := univ.filter fun i => G.induce {v | col v = i} ≠ ⊥
    have hind u v (huv : col u = col v) (hu : col u ∉ K) (hadj : G.Adj u v) : False := by
      have hbot : G.induce {w | col w = col u} = ⊥ := by_contra fun h => hu (mem_filter.2 ⟨mem_univ _, h⟩)
      have h1 : (G.induce {w | col w = col u}).Adj ⟨u, rfl⟩ ⟨v, huv.symm⟩ := hadj; rw [hbot] at h1; exact h1
    have hcl u v (huv : col u = col v) (hu : col u ∈ K) (hne : u ≠ v) : G.Adj u v := by
      have htop : G.induce {w | col w = col u} = ⊤ := (hcol (col u)).resolve_left (mem_filter.1 hu).2
      change (G.induce {w | col w = col u}).Adj ⟨u, rfl⟩ ⟨v, huv.symm⟩; rw [htop, top_adj]; exact fun h => hne (congrArg Subtype.val h)
    have hsz i (hi : i ∈ K) : #(univ.filter (col · = i)) < n := by
      by_contra! hge; obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hge
      exact hG t ⟨fun u hu v hv hne => hcl u v ((mem_filter.1 (ht hu)).2.trans (mem_filter.1 (ht hv)).2.symm) ((mem_filter.1 (ht hu)).2 ▸ hi) hne, htc⟩
    set W : Finset V := univ.filter (col · ∈ K)
    have hWcard : #W ≤ n * #K := ((card_le_card (t := K.biUnion fun i => univ.filter (col · = i)) fun v hv => mem_biUnion.2 ⟨col v, (mem_filter.1 hv).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩).trans card_biUnion_le).trans
      ((sum_le_sum fun i hi => (hsz i hi).le).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm]))
    have hWdiv : #W / n ≤ #K := Nat.div_le_of_le_mul hWcard
    obtain ⟨c, hc1, hc2⟩ := cf G n R (by omega) (fun s hs => (hR V G s hs).resolve_left fun ⟨t, _, htc, hcl⟩ => hG t ⟨hcl, htc⟩) #W W rfl
    have hW v (h : col v ∈ K) : v ∈ W := mem_filter.2 ⟨mem_univ _, h⟩
    let fcol : V → {i : Fin z // i ∉ K} ⊕ Fin (#K + R) := fun v => if h : col v ∈ K then .inr ⟨c v, by have := hc2 v (hW v h); omega⟩ else .inl ⟨col v, h⟩
    have hcolable := (Coloring.mk fcol fun {u v} hadj heq => by
      by_cases hu : col u ∈ K <;> by_cases hv : col v ∈ K
      · simp only [fcol, dif_pos hu, dif_pos hv, Sum.inr.injEq, Fin.mk.injEq] at heq; exact hc1 u (hW u hu) v (hW v hv) hadj heq
      · simp [fcol, dif_pos hu, dif_neg hv] at heq
      · simp [fcol, dif_neg hu, dif_pos hv] at heq
      · simp only [fcol, dif_neg hu, dif_neg hv, Sum.inl.injEq, Subtype.mk.injEq] at heq; exact hind u v heq hu hadj).colorable
    have hcard : Fintype.card ({i : Fin z // i ∉ K} ⊕ Fin (#K + R)) = z + R := by
      have : #K ≤ z := by simpa using card_le_univ K
      rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Fintype.card_fin]; omega
    rw [hcard] at hcolable; exact_mod_cast hcolable.chromaticNumber_le
  rcases eq_or_ne G.cochromaticNumber ⊤ with htop | hfin
  · rw [htop]; simp
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hfin
    have hlt : G.cochromaticNumber < ((k + 1 : ℕ) : ℕ∞) := by rw [← hk]; exact_mod_cast Nat.lt_succ_self k
    unfold cochromaticNumber at hlt; rw [iInf_lt_iff] at hlt; obtain ⟨z, hz⟩ := hlt; rw [iInf_lt_iff] at hz; obtain ⟨hzc, hzk⟩ := hz
    have : z ≤ k := by
      have : z < k + 1 := by exact_mod_cast hzk
      omega
    calc G.chromaticNumber ≤ (z : ℕ∞) + R := key z hzc
      _ ≤ (k : ℕ∞) + R := by gcongr
      _ = G.cochromaticNumber + R := by rw [hk]

end
