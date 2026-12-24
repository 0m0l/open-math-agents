import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1

-- Step opg-gaos-theorem-for-nonabelian-groups.R1.H2: hypothesis H2 of reduction opg-gaos-theorem-for-nonabelian-groups.R1
-- Credit: @LordMike

open OMA.S_opg_gaos_theorem_for_nonabelian_groups

theorem H2_egz (G : Type) [Group G] [Fintype G] (hc : IsCyclic G)
    (a : Fin (2 * Fintype.card G - 1) → G) : HasProdOneSubseq a (Fintype.card G) := by
  have e : G ≃* Multiplicative (ZMod (Fintype.card G)) := by
    rw [← Nat.card_eq_fintype_card]; exact (zmodCyclicMulEquiv hc).symm
  obtain ⟨t, -, ht, hs⟩ := ZMod.erdos_ginzburg_ziv (n := Fintype.card G) (s := Finset.univ)
    (fun i => Multiplicative.toAdd (e (a i))) (by simp)
  refine ⟨t.orderEmbOfFin ht, (t.orderEmbOfFin ht).injective, ?_⟩
  apply e.injective
  rw [map_one, map_list_prod, List.map_ofFn, List.prod_ofFn]
  have himg : Finset.image (t.orderEmbOfFin ht) Finset.univ = t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (Set.ext_iff.mp (Finset.range_orderEmbOfFin t ht) x).trans Finset.mem_coe
  have : ∑ i : Fin (Fintype.card G), Multiplicative.toAdd (e (a (t.orderEmbOfFin ht i))) = 0 := by
    have h := Finset.sum_image (f := fun x => Multiplicative.toAdd (e (a x))) (s := Finset.univ)
      (g := t.orderEmbOfFin ht) (fun x _ y _ h => (t.orderEmbOfFin ht).injective h)
    rw [himg] at h
    exact h.symm.trans hs
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  simpa using this

theorem H2_lower (G : Type) [Group G] [Fintype G] (hc : IsCyclic G) :
    Fintype.card G ≤ s G := by
  have hn : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨g, hg⟩ := hc
  have hord : orderOf g = Fintype.card G := (orderOf_eq_card_of_forall_mem_zpowers hg).trans (Nat.card_eq_fintype_card)
  have hmem : 2 * Fintype.card G - 1 ∈ {m : ℕ | ∀ a : Fin m → G, ∃ l, 0 < l ∧ HasProdOneSubseq a l} :=
    fun a => ⟨Fintype.card G, hn, H2_egz G ⟨g, hg⟩ a⟩
  apply le_csInf ⟨_, hmem⟩
  intro m hm
  by_contra hlt
  push Not at hlt
  obtain ⟨l, hl, j, hj, hp⟩ := hm (fun _ => g)
  have hlm : l ≤ m := by simpa using Fintype.card_le_of_injective j hj
  simp only [List.ofFn_const, List.prod_replicate] at hp
  have := orderOf_dvd_of_pow_eq_one hp
  rw [hord] at this
  have := Nat.le_of_dvd hl this
  omega

theorem OMA.solution : OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H2 := by
  intro G _ _ hc
  have h1 := H2_lower G hc
  have h2 : s' G ≤ 2 * Fintype.card G - 1 :=
    Nat.sInf_le (fun a => H2_egz G hc a)
  omega
