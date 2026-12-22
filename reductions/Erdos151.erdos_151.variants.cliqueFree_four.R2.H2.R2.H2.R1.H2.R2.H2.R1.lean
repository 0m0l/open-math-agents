import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2

/-!
# Erdős 151, four-clique-free variant: all-order structural reduction for `R2.H2.R2.H2.R1.H2.R2.H2`

We reduce the all-order `14 ≤ Erdos151.H n`, `K_4`-free, `Δ < H n`, `codeg ≥ 3` obligation
`R2.H2.R2.H2.R1.H2.R2.H2` to two residual subgoals (`H1` without lone edges and `H2` with at
least one lone edge), establishing the following exact all-order necessary conditions on any
counterexample `G`:

1. Zero lone-codegree duality and bipartite free-set bound (in `H2`): for every edge `x y` of `G`
   and every lone-edge-free subset `S` of the union of lone neighborhoods `N_lone(x) ∪ N_lone(y)`,
   the union `S ∪ C_{xy}` with the common neighborhood `C_{xy}` is free of triangles and lone edges,
   forcing `S.card + C_{xy}.card < Erdos151.H n`.
2. Folkman / lone-edge-compatible non-2-edge-colorability: `G` admits no triangle-free
   subgraph `R ≤ G` meeting every triangle of `G` (since adding all lone edges of `G`
   to `R` preserves triangle-freeness and yields an `R`-independent free set of size `H n`).
3. `τ_2`-deletion: whenever `Erdos151.H (n - 1) = Erdos151.H n`, no vertex deletion `G - v`
   admits a triangle-free subgraph `R ≤ G` meeting every triangle avoiding `v`.
4. de Caen (1983) 3-uniform Turán lower bound: in `H1` (no lone edges),
   `n * (n - 1) * (n - (Erdos151.H n - 1)) ≤ 3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) * (G.cliqueFinset 3).card`,
   and in `H2` (with lone edges), the analogous bound with `2 * t(G) + (n - 2) * L_ord(G)`.
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1

private lemma H_indep (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.CliqueFree 3) :
    ∃ I : Finset (Fin n), T.IsIndepSet (I : Set (Fin n)) ∧ I.card = Erdos151.H n := by
  have hmem : Erdos151.H n ∈
      {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :=
    Nat.sSup_mem ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
      ⟨Fintype.card (Fin n), fun _ hk => let ⟨s, hs⟩ := hk T hT; hs.2 ▸ s.card_le_univ⟩
  obtain ⟨I, hI⟩ := hmem T hT
  exact ⟨I, hI.1, hI.2⟩

private lemma H_le_n (n : ℕ) : Erdos151.H n ≤ n := by
  have hbot : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := fun s hs => by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by rw [hs.2]; omega : 1 < s.card)
    exact hs.1 ha hb hab
  obtain ⟨I, _, hcard⟩ := H_indep n ⊥ hbot
  rw [← hcard]
  simpa [Fintype.card_fin] using I.card_le_univ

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

private lemma lone_bipartite_bound {n : ℕ} {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n)
    (x y : Fin n) (hxy : G.Adj x y) (S : Finset (Fin n))
    (hS : ∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                   (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u))
    (hSnolone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) :
    S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n := by
  let C := univ.filter fun z => G.Adj x z ∧ G.Adj y z
  have hC_disj : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro u huS huC
    have ⟨hxu, hyu⟩ := (mem_filter.mp huC).2
    rcases hS u huS with ⟨_, hLx⟩ | ⟨_, hLy⟩
    · exact hLx ⟨y, hxy.symm, hyu⟩
    · exact hLy ⟨x, hxy, hxu⟩
  have hC_no_edge_C : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b := by
    intro a ha b hb hab
    have ⟨hxa, hya⟩ := (mem_filter.mp ha).2
    have ⟨hxb, hyb⟩ := (mem_filter.mp hb).2
    have hcl : G.IsNClique 4 {x, y, a, b} := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · exact absurd rfl huv
        · exact hxy
        · exact hxa
        · exact hxb
        · exact hxy.symm
        · exact absurd rfl huv
        · exact hya
        · exact hyb
        · exact hxa.symm
        · exact hya.symm
        · exact absurd rfl huv
        · exact hab
        · exact hxb.symm
        · exact hyb.symm
        · exact hab.symm
        · exact absurd rfl huv
      · rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hab.ne]
        · simp [hya.ne, hyb.ne]
        · simp [hxy.ne, hxa.ne, hxb.ne]
    exact h4 {x, y, a, b} hcl
  have hC_no_edge_S : ∀ z ∈ C, ∀ u ∈ S, ¬ G.Adj z u := by
    intro z hz u hu hzu
    have ⟨hxz, hyz⟩ := (mem_filter.mp hz).2
    rcases hS u hu with ⟨_, hLx⟩ | ⟨_, hLy⟩
    · exact hLx ⟨z, hxz.symm, hzu⟩
    · exact hLy ⟨z, hyz.symm, hzu⟩
  have hS_no_tri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
    intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases hS a ha with ⟨hxa, hLxa⟩ | ⟨hya, hLya⟩ <;>
    rcases hS b hb with ⟨hxb, hLxb⟩ | ⟨hyb, hLyb⟩ <;>
    rcases hS c hc with ⟨hxc, hLxc⟩ | ⟨hyc, hLyc⟩
    · exact hLxa ⟨b, hxb.symm, hab.symm⟩
    · exact hLxa ⟨b, hxb.symm, hab.symm⟩
    · exact hLxa ⟨c, hxc.symm, hac.symm⟩
    · exact hLyb ⟨c, hyc.symm, hbc.symm⟩
    · exact hLxb ⟨c, hxc.symm, hbc.symm⟩
    · exact hLya ⟨c, hyc.symm, hac.symm⟩
    · exact hLya ⟨b, hyb.symm, hab.symm⟩
    · exact hLya ⟨b, hyb.symm, hab.symm⟩
  have hfree : cliqueTransversalNumber G ≤ n - (S ∪ C).card := by
    apply transversal_of_free (S ∪ C)
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      rcases mem_union.mp ha with haS | haC
      · rcases mem_union.mp hb with hbS | hbC
        · rcases mem_union.mp hc with hcS | hcC
          · exact hS_no_tri a haS b hbS c hcS ⟨hab, hac, hbc⟩
          · exact hC_no_edge_S c hcC a haS hac.symm
        · exact hC_no_edge_S b hbC a haS hab.symm
      · rcases mem_union.mp hb with hbS | hbC
        · exact hC_no_edge_S a haC b hbS hab
        · exact hC_no_edge_C a haC b hbC hab
    · intro a ha b hb hab
      rcases mem_union.mp ha with haS | haC
      · rcases mem_union.mp hb with hbS | hbC
        · exact hSnolone a haS b hbS hab
        · exact absurd hab.symm (hC_no_edge_S b hbC a haS)
      · rcases mem_union.mp hb with hbS | hbC
        · exact absurd hab (hC_no_edge_S a haC b hbS)
        · exact absurd hab (hC_no_edge_C a haC b hbC)
  rw [card_union_of_disjoint hC_disj] at hfree
  by_contra hge
  push Not at hge
  exact hfail (le_trans hfree (Nat.sub_le_sub_left hge n))

private lemma folkman_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (R₀ : SimpleGraph (Fin n)) (hsub : R₀ ≤ G) (hR₀ : R₀.CliqueFree 3)
    (hcov : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      R₀.Adj a b ∨ R₀.Adj a c ∨ R₀.Adj b c) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  let R : SimpleGraph (Fin n) :=
    { Adj := fun u v => R₀.Adj u v ∨ (G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v)
      symm := ⟨fun u v h => by
        rcases h with h | ⟨hG, hL⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨hG.symm, fun ⟨z, h1, h2⟩ => hL ⟨z, h2, h1⟩⟩⟩
      loopless := ⟨fun u h => by
        rcases h with h | ⟨hG, _⟩
        · exact R₀.loopless.irrefl u h
        · exact G.loopless.irrefl u hG⟩ }
  have hR3 : R.CliqueFree 3 := by
    intro T ⟨hTcl, hTcard⟩
    apply hR₀ T
    refine ⟨?_, hTcard⟩
    intro a ha b hb hab
    have hR_ab : R.Adj a b := hTcl ha hb hab
    rcases hR_ab with h | ⟨_, hL⟩
    · exact h
    · have hpos : 0 < ((T.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha, hTcard]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcT : c ∈ T := (mem_erase.mp (mem_erase.mp hc).2).2
      have hG_ca : G.Adj c a := by
        rcases hTcl hcT ha hca with h | ⟨h, _⟩
        · exact hsub h
        · exact h
      have hG_cb : G.Adj c b := by
        rcases hTcl hcT hb hcb with h | ⟨h, _⟩
        · exact hsub h
        · exact h
      exact absurd ⟨c, hG_ca, hG_cb⟩ hL
  obtain ⟨I, hIind, hIcard⟩ := H_indep n R hR3
  have htr := transversal_of_free (G := G) I
    (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
      rcases hcov a b c hab hac hbc with h | h | h
      · exact hIind ha hb hab.ne (Or.inl h)
      · exact hIind ha hc hac.ne (Or.inl h)
      · exact hIind hb hc hbc.ne (Or.inl h))
    (fun a ha b hb hab => by
      by_contra hL
      exact hIind ha hb hab.ne (Or.inr ⟨hab, hL⟩))
  rwa [hIcard] at htr

private lemma tau2_deletion_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hH : Erdos151.H (n - 1) = Erdos151.H n) (v : Fin n)
    (R₀ : SimpleGraph (Fin n)) (hsub : R₀ ≤ G) (hR₀ : R₀.CliqueFree 3)
    (hcov : ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
      G.Adj a b → G.Adj a c → G.Adj b c → R₀.Adj a b ∨ R₀.Adj a c ∨ R₀.Adj b c) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  cases n with
  | zero => omega
  | succ m =>
    have hHm : Erdos151.H m = Erdos151.H (m + 1) := by simpa using hH
    let f : Fin m ↪ Fin (m + 1) := ⟨v.succAbove, Fin.succAbove_right_injective⟩
    let R : SimpleGraph (Fin m) :=
      { Adj := fun i j =>
          R₀.Adj (f i) (f j) ∨ (G.Adj (f i) (f j) ∧ ¬ ∃ z, G.Adj z (f i) ∧ G.Adj z (f j))
        symm := ⟨fun i j h => by
          rcases h with h | ⟨hG, hL⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨hG.symm, fun ⟨z, h1, h2⟩ => hL ⟨z, h2, h1⟩⟩⟩
        loopless := ⟨fun i h => by
          rcases h with h | ⟨hG, _⟩
          · exact R₀.loopless.irrefl (f i) h
          · exact G.loopless.irrefl (f i) hG⟩ }
    have hR3 : R.CliqueFree 3 := by
      intro T ⟨hTcl, hTcard⟩
      apply hR₀ (T.map f)
      refine ⟨?_, by rw [card_map, hTcard]⟩
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      have hij : i ≠ j := fun h => hxy (congrArg f h)
      rcases hTcl hi hj hij with h | ⟨_, hL⟩
      · exact h
      · have hpos : 0 < ((T.erase i).erase j).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi, hTcard]
          omega
        obtain ⟨k, hk⟩ := card_pos.mp hpos
        have hkj : k ≠ j := (mem_erase.mp hk).1
        have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
        have hkT : k ∈ T := (mem_erase.mp (mem_erase.mp hk).2).2
        have hG_ki : G.Adj (f k) (f i) := by
          rcases hTcl hkT hi hki with h | ⟨h, _⟩
          · exact hsub h
          · exact h
        have hG_kj : G.Adj (f k) (f j) := by
          rcases hTcl hkT hj hkj with h | ⟨h, _⟩
          · exact hsub h
          · exact h
        exact absurd ⟨f k, hG_ki, hG_kj⟩ hL
    obtain ⟨I₀, hIind, hIcard⟩ := H_indep m R hR3
    let I : Finset (Fin (m + 1)) := I₀.map f
    have htr := transversal_of_free (G := G) I
      (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
        obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
        have hiv : f i ≠ v := Fin.succAbove_ne v i
        have hjv : f j ≠ v := Fin.succAbove_ne v j
        have hkv : f k ≠ v := Fin.succAbove_ne v k
        rcases hcov (f i) (f j) (f k) hiv hjv hkv hab hac hbc with h | h | h
        · exact hIind hi hj (fun hij => hab.ne (congrArg f hij)) (Or.inl h)
        · exact hIind hi hk (fun hik => hac.ne (congrArg f hik)) (Or.inl h)
        · exact hIind hj hk (fun hjk => hbc.ne (congrArg f hjk)) (Or.inl h))
      (fun a ha b hb hab => by
        obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
        by_contra hL
        exact hIind hi hj (fun hij => hab.ne (congrArg f hij)) (Or.inr ⟨hab, hL⟩))
    have hIcard' : I.card = Erdos151.H (m + 1) := by
      rw [card_map, hIcard, hHm]
    rwa [hIcard'] at htr

private lemma de_caen_step {n r : ℕ} (E : Finset (Finset (Fin n)))
    (hE3 : ∀ T ∈ E, T.card = 3) (hr3 : 3 ≤ r) (hrn : r ≤ n) :
    let ind : ℕ → Finset (Finset (Fin n)) :=
      fun s => (univ.powersetCard s).filter (fun S => ∀ T ∈ E, ¬ T ⊆ S)
    r ^ 2 * (ind r).card ^ 2 ≤
      (ind (r - 1)).card *
        ((r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card) := by
  intro ind
  have hind_sub : ∀ {s : ℕ} {S T : Finset (Fin n)}, S ∈ ind s → T ⊆ S →
      ∀ U ∈ E, ¬ U ⊆ T := fun hS hTS U hU hUT => (mem_filter.mp hS).2 U hU (hUT.trans hTS)
  let deg : Finset (Fin n) → ℕ :=
    fun B => (univ.filter (fun v => v ∉ B ∧ insert v B ∈ ind r)).card
  let m : Finset (Fin n) → ℕ :=
    fun S => (S.filter (fun x => S.erase x ∈ ind r)).card
  have hsum_deg : ∑ B ∈ ind (r - 1), deg B = r * (ind r).card := by
    have h1 : ∑ B ∈ ind (r - 1), deg B =
        ∑ B ∈ ind (r - 1), ((ind r).filter (fun A => B ⊆ A)).card := by
      apply sum_congr rfl
      intro B hB
      have hBc : B.card = r - 1 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
      apply Finset.card_bij (fun v _ => insert v B)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨hv.2, subset_insert v B⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
        have h1 : v₁ ∈ insert v₂ B := heq ▸ mem_insert_self v₁ B
        exact (mem_insert.mp h1).resolve_right hv₁.1
      · intro A hA
        simp only [mem_filter] at hA
        have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA.1).1).2
        have hsd : (A \ B).card = 1 := by
          rw [card_sdiff_of_subset hA.2, hAc, hBc]; omega
        obtain ⟨v, hv⟩ := card_eq_one.mp hsd
        have hvA : v ∈ A := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
        have hvB : v ∉ B := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2
        have hEq : insert v B = A := by
          apply Finset.eq_of_subset_of_card_le
          · exact insert_subset hvA hA.2
          · rw [card_insert_of_notMem hvB, hBc, hAc]; omega
        exact ⟨v, mem_filter.mpr ⟨mem_univ _, hvB, hEq ▸ hA.1⟩, hEq⟩
    rw [h1]
    trans (∑ A ∈ ind r, ((ind (r - 1)).filter (fun B => B ⊆ A)).card)
    · simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    · calc ∑ A ∈ ind r, ((ind (r - 1)).filter (fun B => B ⊆ A)).card
          = ∑ A ∈ ind r, r := by
            apply sum_congr rfl
            intro A hA
            have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
            have hEq : (ind (r - 1)).filter (fun B => B ⊆ A) = A.powersetCard (r - 1) := by
              ext B
              simp only [ind, mem_filter, mem_powersetCard, subset_univ, true_and]
              constructor
              · intro ⟨⟨hBc, _⟩, hBA⟩; exact ⟨hBA, hBc⟩
              · intro ⟨hBA, hBc⟩; exact ⟨⟨hBc, hind_sub hA hBA⟩, hBA⟩
            rw [hEq, card_powersetCard, hAc]
            rw [← Nat.choose_symm (by omega : r - 1 ≤ r), Nat.sub_sub_self (by omega : 1 ≤ r),
              Nat.choose_one_right]
        _ = r * (ind r).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_deg2 : ∑ B ∈ ind (r - 1), deg B * (deg B - 1) =
      ∑ S ∈ univ.powersetCard (r + 1), m S * (m S - 1) := by
    let P1 := (ind (r - 1)).sigma fun B =>
      ((univ.filter (fun v => v ∉ B ∧ insert v B ∈ ind r)).offDiag)
    let P2 := (univ.powersetCard (r + 1)).sigma fun S =>
      ((S.filter (fun x => S.erase x ∈ ind r)).offDiag)
    have hcard1 : P1.card = ∑ B ∈ ind (r - 1), deg B * (deg B - 1) := by
      rw [card_sigma]
      apply sum_congr rfl
      intro B _
      rw [offDiag_card]
      change deg B * deg B - deg B = deg B * (deg B - 1)
      cases deg B with
      | zero => simp
      | succ d => simp [Nat.mul_succ]
    have hcard2 : P2.card = ∑ S ∈ univ.powersetCard (r + 1), m S * (m S - 1) := by
      rw [card_sigma]
      apply sum_congr rfl
      intro S _
      rw [offDiag_card]
      change m S * m S - m S = m S * (m S - 1)
      cases m S with
      | zero => simp
      | succ d => simp [Nat.mul_succ]
    rw [← hcard1, ← hcard2]
    apply Finset.card_bij (fun p _ => ⟨insert p.2.1 (insert p.2.2 p.1), (p.2.1, p.2.2)⟩)
    · intro ⟨B, u, v⟩ hp
      simp only [P1, mem_sigma, mem_offDiag, mem_filter, mem_univ, true_and] at hp
      rcases hp with ⟨hB, ⟨huB, huI⟩, ⟨hvB, hvI⟩, huv⟩
      have hBc : B.card = r - 1 := (mem_powersetCard.mp (mem_filter.mp hB).1).2
      have hSc : (insert u (insert v B)).card = r + 1 := by
        rw [card_insert_of_notMem (by simp [huv, huB]), card_insert_of_notMem hvB, hBc]; omega
      have he1 : (insert u (insert v B)).erase u = insert v B := by
        rw [erase_insert (by simp [huv, huB])]
      have he2 : (insert u (insert v B)).erase v = insert u B := by
        rw [insert_comm, erase_insert (by simp [Ne.symm huv, hvB])]
      simp only [P2, mem_sigma, mem_powersetCard, subset_univ, true_and, mem_offDiag, mem_filter]
      exact ⟨hSc, ⟨mem_insert_self u _, by rw [he1]; exact hvI⟩,
        ⟨mem_insert_of_mem (mem_insert_self v B), by rw [he2]; exact huI⟩, huv⟩
    · intro ⟨B₁, u₁, v₁⟩ hp₁ ⟨B₂, u₂, v₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      rcases heq with ⟨hS, rfl, rfl⟩
      simp only [P1, mem_sigma, mem_offDiag, mem_filter, mem_univ, true_and] at hp₁ hp₂
      have hB1 : ((insert u₁ (insert v₁ B₁)).erase u₁).erase v₁ = B₁ := by
        rw [erase_insert (by simp [hp₁.2.2.2, hp₁.2.1.1]), erase_insert hp₁.2.2.1.1]
      have hB2 : ((insert u₁ (insert v₁ B₂)).erase u₁).erase v₁ = B₂ := by
        rw [erase_insert (by simp [hp₂.2.2.2, hp₂.2.1.1]), erase_insert hp₂.2.2.1.1]
      have hBeq : B₁ = B₂ := by rw [← hB1, ← hB2, hS]
      subst hBeq; rfl
    · intro ⟨S, u, v⟩ hp
      simp only [P2, mem_sigma, mem_powersetCard, subset_univ, true_and, mem_offDiag, mem_filter] at hp
      rcases hp with ⟨hSc, ⟨huS, huI⟩, ⟨hvS, hvI⟩, huv⟩
      let B := (S.erase u).erase v
      have hBc : B.card = r - 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huv, hvS⟩), card_erase_of_mem huS, hSc]
        omega
      have hB_ind : B ∈ ind (r - 1) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hBc⟩,
          hind_sub huI (erase_subset v (S.erase u))⟩
      have hvB : v ∉ B := notMem_erase v (S.erase u)
      have huB : u ∉ B := fun h => notMem_erase u S (erase_subset v _ h)
      have h1 : insert v B = S.erase u := insert_erase (mem_erase.mpr ⟨Ne.symm huv, hvS⟩)
      have h2 : insert u B = S.erase v := by
        rw [show B = (S.erase v).erase u from erase_right_comm]
        exact insert_erase (mem_erase.mpr ⟨huv, huS⟩)
      have hS_eq : insert u (insert v B) = S := by
        rw [h1, insert_erase huS]
      refine ⟨⟨B, u, v⟩, ?_, ?_⟩
      · simp only [P1, mem_sigma, mem_offDiag, mem_filter, mem_univ, true_and]
        exact ⟨hB_ind, ⟨huB, h2 ▸ hvI⟩, ⟨hvB, h1 ▸ huI⟩, huv⟩
      · simp [hS_eq]
  have hsum_m : ∑ S ∈ univ.powersetCard (r + 1), m S = (n - r) * (ind r).card := by
    have h1 : ∑ S ∈ univ.powersetCard (r + 1), m S =
        ∑ S ∈ univ.powersetCard (r + 1), ((ind r).filter (fun A => A ⊆ S)).card := by
      apply sum_congr rfl
      intro S hS
      have hSc : S.card = r + 1 := (mem_powersetCard.mp hS).2
      apply Finset.card_bij (fun x _ => S.erase x)
      · intro x hx
        simp only [mem_filter] at hx ⊢
        exact ⟨hx.2, erase_subset x S⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [mem_filter] at hx₁ hx₂
        by_contra hne
        have h1 : x₁ ∈ S.erase x₂ := mem_erase.mpr ⟨hne, hx₁.1⟩
        rw [← heq] at h1
        exact notMem_erase x₁ S h1
      · intro A hA
        simp only [mem_filter] at hA
        have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA.1).1).2
        have hsd : (S \ A).card = 1 := by rw [card_sdiff_of_subset hA.2, hSc, hAc]; omega
        obtain ⟨x, hx⟩ := card_eq_one.mp hsd
        have hxS : x ∈ S := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
        have hxA : x ∉ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
        have hEq : S.erase x = A := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro y hy; exact mem_erase.mpr ⟨fun h => hxA (h ▸ hy), hA.2 hy⟩
          · rw [card_erase_of_mem hxS, hSc, hAc]; omega
        exact ⟨x, mem_filter.mpr ⟨hxS, hEq ▸ hA.1⟩, hEq⟩
    rw [h1]
    trans (∑ A ∈ ind r, ((univ.powersetCard (r + 1)).filter (fun S => A ⊆ S)).card)
    · simp_rw [card_eq_sum_ones, sum_filter]
      exact sum_comm
    · calc ∑ A ∈ ind r, ((univ.powersetCard (r + 1)).filter (fun S => A ⊆ S)).card
          = ∑ A ∈ ind r, (n - r) := by
            apply sum_congr rfl
            intro A hA
            have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
            rw [show n - r = Aᶜ.card by simp [card_compl, Fintype.card_fin, hAc]]
            symm
            apply Finset.card_bij (fun v _ => insert v A)
            · intro v hv
              have hvA : v ∉ A := mem_compl.mp hv
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
              exact ⟨by rw [card_insert_of_notMem hvA, hAc], subset_insert v A⟩
            · intro v₁ hv₁ v₂ hv₂ heq
              have hv₁A : v₁ ∉ A := mem_compl.mp hv₁
              exact (mem_insert.mp (heq ▸ mem_insert_self v₁ A)).resolve_right hv₁A
            · intro S hS
              simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
              have hsd : (S \ A).card = 1 := by rw [card_sdiff_of_subset hS.2, hS.1, hAc]; omega
              obtain ⟨v, hv⟩ := card_eq_one.mp hsd
              have hvS : v ∈ S := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
              have hvA : v ∉ A := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2
              refine ⟨v, mem_compl.mpr hvA, ?_⟩
              apply Finset.eq_of_subset_of_card_le (insert_subset hvS hS.2)
              rw [card_insert_of_notMem hvA, hAc, hS.1]
        _ = (n - r) * (ind r).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsplit_sub : ind (r + 1) ⊆ univ.powersetCard (r + 1) := filter_subset _ _
  have hm_ind : ∀ S ∈ ind (r + 1), m S = r + 1 := by
    intro S hS
    have hSc : S.card = r + 1 := (mem_powersetCard.mp (mem_filter.mp hS).1).2
    have hEq : S.filter (fun x => S.erase x ∈ ind r) = S := by
      apply filter_true_of_mem
      intro x hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_erase_of_mem hx, hSc]; omega⟩, hind_sub hS (erase_subset x S)⟩
    rw [show m S = (S.filter (fun x => S.erase x ∈ ind r)).card from rfl, hEq, hSc]
  have hm_bad : ∀ S ∈ (univ.powersetCard (r + 1)) \ ind (r + 1), m S ≤ 3 := by
    intro S hS
    obtain ⟨hSp, hnotI⟩ := mem_sdiff.mp hS
    have hT : ∃ T ∈ E, T ⊆ S := by
      by_contra h
      push Not at h
      exact hnotI (mem_filter.mpr ⟨hSp, h⟩)
    obtain ⟨T, hTE, hTS⟩ := hT
    have hsub : S.filter (fun x => S.erase x ∈ ind r) ⊆ T := by
      intro x hx
      by_contra hxT
      have hTsub : T ⊆ S.erase x := fun y hy => mem_erase.mpr ⟨fun h => hxT (h ▸ hy), hTS hy⟩
      exact (mem_filter.mp (mem_filter.mp hx).2).2 T hTE hTsub
    exact (card_le_card hsub).trans (hE3 T hTE).le
  have hsum_m_split :
      (r + 1) * (ind (r + 1)).card +
        ∑ S ∈ (univ.powersetCard (r + 1)) \ ind (r + 1), m S =
      (n - r) * (ind r).card := by
    rw [← hsum_m, ← sum_sdiff hsplit_sub, add_comm]
    congr 1
    symm
    calc ∑ S ∈ ind (r + 1), m S = ∑ _ ∈ ind (r + 1), (r + 1) := sum_congr rfl hm_ind
      _ = (r + 1) * (ind (r + 1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum_m2_le :
      ∑ S ∈ univ.powersetCard (r + 1), m S * (m S - 1) ≤
      (r + 1) * r * (ind (r + 1)).card +
        2 * ∑ S ∈ (univ.powersetCard (r + 1)) \ ind (r + 1), m S := by
    rw [← sum_sdiff hsplit_sub, add_comm]
    apply add_le_add
    · apply le_of_eq
      calc ∑ S ∈ ind (r + 1), m S * (m S - 1)
          = ∑ _ ∈ ind (r + 1), ((r + 1) * r) := by
            apply sum_congr rfl
            intro S hS
            rw [hm_ind S hS, Nat.add_sub_cancel]
        _ = (r + 1) * r * (ind (r + 1)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    · rw [mul_sum]
      apply sum_le_sum
      intro S hS
      have hle := hm_bad S hS
      rcases (by omega : m S = 0 ∨ m S = 1 ∨ m S = 2 ∨ m S = 3) with h | h | h | h <;> simp [h]
  have hdeg2_bound :
      ∑ B ∈ ind (r - 1), deg B * (deg B - 1) ≤
      (r + 1) * (r - 2) * (ind (r + 1)).card + 2 * (n - r) * (ind r).card := by
    rw [hsum_deg2]
    have h1 : (r + 1) * r = (r + 1) * (r - 2) + 2 * (r + 1) := by
      calc (r + 1) * r = (r + 1) * ((r - 2) + 2) := by congr 1; omega
        _ = (r + 1) * (r - 2) + 2 * (r + 1) := by ring
    nlinarith [hsum_m_split, hsum_m2_le]
  have hsum_sq : ∑ B ∈ ind (r - 1), deg B ^ 2 =
      ∑ B ∈ ind (r - 1), deg B * (deg B - 1) + ∑ B ∈ ind (r - 1), deg B := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    cases deg B with
    | zero => simp
    | succ d => simp only [Nat.add_sub_cancel]; ring
  have hcs : (∑ B ∈ ind (r - 1), deg B) ^ 2 ≤
      (ind (r - 1)).card * ∑ B ∈ ind (r - 1), deg B ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := ind (r - 1)) (f := fun B => (deg B : ℤ))
    exact_mod_cast h
  have h1 : 2 * (n - r) + r = 2 * n - r := by omega
  have h2 : ∑ B ∈ ind (r - 1), deg B ^ 2 ≤
      (r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card := by
    rw [hsum_sq, hsum_deg]
    nlinarith [hdeg2_bound, h1]
  have h3 : (r * (ind r).card) ^ 2 = r ^ 2 * (ind r).card ^ 2 := by ring
  rw [hsum_deg, h3] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ h2)

private lemma de_caen_hypergraph {n k : ℕ} (E : Finset (Finset (Fin n)))
    (hE3 : ∀ T ∈ E, T.card = 3) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hno : ∀ S : Finset (Fin n), S.card = k + 1 → ∃ T ∈ E, T ⊆ S) :
    n * (n - 1) * (n - k) ≤ 3 * k * (k - 1) * E.card := by
  by_cases hnk : n = k
  · subst hnk; simp
  have hk_lt_n : k < n := lt_of_le_of_ne hkn (Ne.symm hnk)
  have hn3 : 3 ≤ n := by omega
  let ind : ℕ → Finset (Finset (Fin n)) :=
    fun r => (univ.powersetCard r).filter (fun S => ∀ T ∈ E, ¬ T ⊆ S)
  have hind_sub : ∀ {r : ℕ} {S T : Finset (Fin n)}, S ∈ ind r → T ⊆ S →
      ∀ U ∈ E, ¬ U ⊆ T := fun hS hTS U hU hUT => (mem_filter.mp hS).2 U hU (hUT.trans hTS)
  have hN2 : (ind 2).card = n.choose 2 := by
    have hEq : ind 2 = univ.powersetCard 2 := by
      ext S
      simp only [ind, mem_filter, mem_powersetCard, subset_univ, true_and, and_iff_left_iff_imp]
      intro hSc T hT hTS
      have := card_le_card hTS
      rw [hE3 T hT, hSc] at this
      omega
    rw [hEq, card_powersetCard, card_univ, Fintype.card_fin]
  have hN3 : (ind 3).card + E.card = n.choose 3 := by
    have hEsub : E ⊆ univ.powersetCard 3 := fun T hT =>
      mem_powersetCard.mpr ⟨subset_univ T, hE3 T hT⟩
    have hEq : ind 3 = (univ.powersetCard 3) \ E := by
      ext S
      simp only [ind, mem_filter, mem_sdiff, mem_powersetCard, subset_univ, true_and]
      constructor
      · intro ⟨hSc, hnoT⟩
        exact ⟨hSc, fun hSE => hnoT S hSE Subset.rfl⟩
      · intro ⟨hSc, hnotE⟩
        refine ⟨hSc, fun T hT hTS => hnotE ?_⟩
        rwa [Finset.eq_of_subset_of_card_le hTS (by rw [hE3 T hT, hSc])] at hT
    rw [hEq, card_sdiff_add_card_eq_card hEsub, card_powersetCard, card_univ, Fintype.card_fin]
  have hNk1 : (ind (k + 1)).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hSc, hnoT⟩ := mem_filter.mp hS
    obtain ⟨T, hT, hTS⟩ := hno S (mem_powersetCard.mp hSc).2
    exact hnoT T hT hTS
  let N : ℕ → ℚ := fun r => ((ind r).card : ℚ)
  let Phi : ℕ → ℚ := fun r =>
    ((r : ℚ) / (((r : ℚ) - 1) * ((r : ℚ) - 2))) * (N r / N (r - 1))
  have hstep : ∀ r, 3 ≤ r → r ≤ k →
      Phi r - Phi (r + 1) ≤ (2 * (n : ℚ) - (r : ℚ)) / ((r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2)) := by
    intro r hr3 hrk
    by_cases hNr0 : (ind r).card = 0
    · have hNrq : N r = 0 := by dsimp only [N]; rw [hNr0]; norm_num
      have hP1 : Phi r = 0 := by dsimp only [Phi]; rw [hNrq, zero_div, mul_zero]
      have hP2 : Phi (r + 1) = 0 := by
        dsimp only [Phi]; rw [Nat.add_sub_cancel, hNrq, div_zero, mul_zero]
      rw [hP1, hP2, sub_zero]
      apply div_nonneg
      · have : (r : ℚ) ≤ 2 * (n : ℚ) := by exact_mod_cast (by omega : r ≤ 2 * n)
        linarith
      · have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr3
        have h0 : (0 : ℚ) ≤ (r : ℚ) := by linarith
        have h1 : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
        have h2 : (0 : ℚ) ≤ (r : ℚ) - 2 := by linarith
        positivity
    have hNr_pos : 0 < (ind r).card := Nat.pos_of_ne_zero hNr0
    have hNr1_pos : 0 < (ind (r - 1)).card := by
      obtain ⟨A, hA⟩ := card_pos.mp hNr_pos
      have hAc : A.card = r := (mem_powersetCard.mp (mem_filter.mp hA).1).2
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < A.card)
      refine card_pos.mpr ⟨A.erase x, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_erase_of_mem hx, hAc]⟩, hind_sub hA (erase_subset x A)⟩⟩
    have hnat : r ^ 2 * (ind r).card ^ 2 ≤
        (ind (r - 1)).card *
          ((r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card) :=
      de_caen_step E hE3 hr3 (by omega)
    have hq : ((r : ℚ) ^ 2) * (N r) ^ 2 ≤
        N (r - 1) * (((r : ℚ) + 1) * ((r : ℚ) - 2) * N (r + 1) +
          (2 * (n : ℚ) - (r : ℚ)) * N r) := by
      have hr2 : (2 : ℕ) ≤ r := by omega
      have hr2n : r ≤ 2 * n := by omega
      have hcast : (((r ^ 2 * (ind r).card ^ 2 : ℕ) : ℚ)) ≤
          (((ind (r - 1)).card *
            ((r + 1) * (r - 2) * (ind (r + 1)).card + (2 * n - r) * (ind r).card) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hr2, Nat.cast_sub hr2n] at hcast
      simpa [N] using hcast
    have hNr_q : (0 : ℚ) < N r := by dsimp only [N]; exact_mod_cast hNr_pos
    have hNr1_q : (0 : ℚ) < N (r - 1) := by dsimp only [N]; exact_mod_cast hNr1_pos
    have hrq : (3 : ℚ) ≤ r := by exact_mod_cast hr3
    have hr0 : (0 : ℚ) < (r : ℚ) := by linarith
    have hr1 : (0 : ℚ) < (r : ℚ) - 1 := by linarith
    have hr2 : (0 : ℚ) < (r : ℚ) - 2 := by linarith
    have hden_pos : (0 : ℚ) < N (r - 1) * N r * (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2) := by
      positivity
    have hPhi_r : Phi r = ((r : ℚ) / (((r : ℚ) - 1) * ((r : ℚ) - 2))) * (N r / N (r - 1)) := rfl
    have hPhi_r1 : Phi (r + 1) =
        (((r : ℚ) + 1) / ((r : ℚ) * ((r : ℚ) - 1))) * (N (r + 1) / N r) := by
      dsimp only [Phi]
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    rw [hPhi_r, hPhi_r1, sub_le_iff_le_add]
    have hne1 : (r : ℚ) ≠ 0 := ne_of_gt hr0
    have hne2 : (r : ℚ) - 1 ≠ 0 := ne_of_gt hr1
    have hne3 : (r : ℚ) - 2 ≠ 0 := ne_of_gt hr2
    have hne4 : N (r - 1) ≠ 0 := ne_of_gt hNr1_q
    have hne5 : N r ≠ 0 := ne_of_gt hNr_q
    rw [← sub_nonneg]
    have hnum : (0 : ℚ) ≤
        (N (r - 1) * (((r : ℚ) + 1) * ((r : ℚ) - 2) * N (r + 1) +
          (2 * (n : ℚ) - (r : ℚ)) * N r) - (r : ℚ) ^ 2 * (N r) ^ 2) /
          (N (r - 1) * N r * (r : ℚ) * ((r : ℚ) - 1) * ((r : ℚ) - 2)) :=
      div_nonneg (by linarith) hden_pos.le
    convert hnum using 1
    field_simp
    ring
  have htele : ∀ m, 2 ≤ m → m ≤ k →
      Phi 3 - Phi (m + 1) ≤ ((n : ℚ) - 2) / 2 - ((n : ℚ) - (m : ℚ)) / ((m : ℚ) * ((m : ℚ) - 1)) := by
    intro m hm2
    induction m with
    | zero => omega
    | succ m ih =>
      intro hmk
      by_cases hm2' : m = 1
      · subst hm2'
        have : Phi 3 - Phi (1 + 1 + 1) = 0 := by norm_num
        rw [this]
        have : ((n : ℚ) - 2) / 2 - ((n : ℚ) - ((1 + 1 : ℕ) : ℚ)) /
            (((1 + 1 : ℕ) : ℚ) * (((1 + 1 : ℕ) : ℚ) - 1)) = 0 := by
          push_cast; ring
        linarith
      · have hm_ge2 : 2 ≤ m := by omega
        have hprev := ih hm_ge2 (by omega)
        have hcur := hstep (m + 1) (by omega) hmk
        have hmq : (2 : ℚ) ≤ m := by exact_mod_cast hm_ge2
        have hne1 : (m : ℚ) ≠ 0 := by linarith
        have hne2 : (m : ℚ) - 1 ≠ 0 := by linarith
        have hne3 : (m : ℚ) + 1 ≠ 0 := by linarith
        have hid : (((n : ℚ) - 2) / 2 - ((n : ℚ) - (m : ℚ)) / ((m : ℚ) * ((m : ℚ) - 1))) +
            (2 * (n : ℚ) - ((m + 1 : ℕ) : ℚ)) /
              (((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) - 1) * (((m + 1 : ℕ) : ℚ) - 2)) =
            ((n : ℚ) - 2) / 2 -
              ((n : ℚ) - ((m + 1 : ℕ) : ℚ)) / (((m + 1 : ℕ) : ℚ) * (((m + 1 : ℕ) : ℚ) - 1)) := by
          push_cast
          rw [show (m : ℚ) + 1 - 1 = (m : ℚ) by ring,
              show (m : ℚ) + 1 - 2 = (m : ℚ) - 1 by ring]
          field_simp
          ring
        linarith
  have hfinal := htele k hk2 le_rfl
  have hPhik : Phi (k + 1) = 0 := by
    dsimp only [Phi, N]; rw [hNk1]; norm_num
  rw [hPhik, sub_zero] at hfinal
  have hN2q : N 2 = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    simp only [N, hN2, Nat.choose_two_right]
    have h1 : 1 ≤ n := by omega
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact ⟨c * (c + c - 1), by ring⟩
      · exact ⟨(2 * c + 1) * c, by simp; ring⟩
    rw [Nat.cast_div hdiv (by norm_num)]
    push_cast [Nat.cast_sub h1]
    ring
  have hN3q : N 3 = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 - (E.card : ℚ) := by
    have hch3 : (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
      have hfact : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose n 3
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
          Nat.factorial_zero, Nat.sub_zero, mul_one] at h
        have h' : n * (n - 1) * (n - 2) = (n - 2) * ((n - 1) * n) := by ring
        linarith
      have hcast : ((n.choose 3 * 6 : ℕ) : ℚ) = ((n * (n - 1) * (n - 2) : ℕ) : ℚ) := by
        exact_mod_cast hfact
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
      linarith
    have hcast : ((ind 3).card : ℚ) + (E.card : ℚ) = (n.choose 3 : ℚ) := by
      exact_mod_cast hN3
    simp only [N]
    linarith
  have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn3
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk2
  have hPhi3 : Phi 3 = ((n : ℚ) - 2) / 2 - 3 * (E.card : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)) := by
    dsimp only [Phi]
    rw [show (3 - 1 : ℕ) = 2 by rfl, hN2q, hN3q]
    have hne1 : (n : ℚ) ≠ 0 := by linarith
    have hne2 : (n : ℚ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  rw [hPhi3] at hfinal
  have hratio : ((n : ℚ) - (k : ℚ)) / ((k : ℚ) * ((k : ℚ) - 1)) ≤
      3 * (E.card : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)) := by linarith
  have hpos1 : (0 : ℚ) < (k : ℚ) * ((k : ℚ) - 1) := by nlinarith
  have hpos2 : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := by nlinarith
  have hcross : (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - (k : ℚ)) ≤
      3 * (k : ℚ) * ((k : ℚ) - 1) * (E.card : ℚ) := by
    rw [div_le_div_iff₀ hpos1 hpos2] at hratio
    linarith
  have hcast : ((n * (n - 1) * (n - k) : ℕ) : ℚ) ≤ ((3 * k * (k - 1) * E.card : ℕ) : ℚ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hkn,
      Nat.cast_sub (by omega : 1 ≤ k)]
    linarith
  exact_mod_cast hcast

private lemma de_caen_no_lone {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNoLone : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v)
    (hH3 : 3 ≤ Erdos151.H n)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n) :
    n * (n - 1) * (n - (Erdos151.H n - 1)) ≤
      3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) * (G.cliqueFinset 3).card := by
  have hHn : Erdos151.H n ≤ n := H_le_n n
  have hbound := de_caen_hypergraph (n := n) (k := Erdos151.H n - 1) (G.cliqueFinset 3)
    (fun T hT => (mem_cliqueFinset_iff.mp hT).2)
    (by omega) (by omega)
    (fun S hSc => by
      by_contra hno
      push Not at hno
      have htr := transversal_of_free (G := G) S
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
          have hcl : G.IsNClique 3 {a, b, c} := by
            refine ⟨?_, ?_⟩
            · intro x hx y hy hxy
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
            · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]
          have hmem : {a, b, c} ∈ G.cliqueFinset 3 := mem_cliqueFinset_iff.mpr hcl
          have hsub : ({a, b, c} : Finset (Fin n)) ⊆ S := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact hno {a, b, c} hmem hsub)
        (fun a _ b _ hab => hNoLone a b hab)
      have hSc' : S.card = Erdos151.H n := by omega
      rw [hSc'] at htr
      exact hfail htr)
  have hsub2 : Erdos151.H n - 1 - 1 = Erdos151.H n - 2 := by omega
  rwa [hsub2] at hbound

private lemma de_caen_with_lone {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH3 : 3 ≤ Erdos151.H n)
    (hfail : ¬ cliqueTransversalNumber G ≤ n - Erdos151.H n) :
    2 * n * (n - 1) * (n - (Erdos151.H n - 1)) ≤
      3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) *
        (2 * (G.cliqueFinset 3).card +
          (n - 2) * (univ.filter (fun p : Fin n × Fin n =>
            G.Adj p.1 p.2 ∧ ¬ ∃ z, G.Adj z p.1 ∧ G.Adj z p.2)).card) := by
  have hHn : Erdos151.H n ≤ n := H_le_n n
  let E : Finset (Finset (Fin n)) :=
    (univ.powersetCard 3).filter (fun T =>
      G.IsClique (T : Set (Fin n)) ∨
        ∃ u ∈ T, ∃ v ∈ T, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v)
  have hbound := de_caen_hypergraph (n := n) (k := Erdos151.H n - 1) E
    (fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2)
    (by omega) (by omega)
    (fun S hSc => by
      by_contra hno
      push Not at hno
      have hSc' : S.card = Erdos151.H n := by omega
      have htr := transversal_of_free (G := G) S
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
          have hcl : G.IsClique (({a, b, c} : Finset (Fin n)) : Set (Fin n)) := by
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
          have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]
          have hmem : {a, b, c} ∈ E :=
            mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, Or.inl hcl⟩
          have hsub : ({a, b, c} : Finset (Fin n)) ⊆ S := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact hno {a, b, c} hmem hsub)
        (fun a ha b hb hab => by
          by_contra hL
          have hpos : 0 < ((S.erase a).erase b).card := by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hab.ne.symm, hb⟩), card_erase_of_mem ha, hSc']
            omega
          obtain ⟨c, hc⟩ := card_pos.mp hpos
          have hcb : c ≠ b := (mem_erase.mp hc).1
          have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
          have hcS : c ∈ S := (mem_erase.mp (mem_erase.mp hc).2).2
          have hcard : ({a, b, c} : Finset (Fin n)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hab.ne, hca.symm]), card_pair hcb.symm]
          have hmem : {a, b, c} ∈ E :=
            mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
              Or.inr ⟨a, mem_insert_self a _, b, mem_insert_of_mem (mem_insert_self b _), hab, hL⟩⟩
          have hsub : ({a, b, c} : Finset (Fin n)) ⊆ S := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact hno {a, b, c} hmem hsub)
      rw [hSc'] at htr
      exact hfail htr)
  let L := univ.filter (fun p : Fin n × Fin n =>
    G.Adj p.1 p.2 ∧ ¬ ∃ z, G.Adj z p.1 ∧ G.Adj z p.2)
  have hE_card : 2 * E.card ≤ 2 * (G.cliqueFinset 3).card + (n - 2) * L.card := by
    have hsplit : E.card ≤ (G.cliqueFinset 3).card + (E \ G.cliqueFinset 3).card := by
      calc E.card ≤ (G.cliqueFinset 3 ∪ (E \ G.cliqueFinset 3)).card :=
            card_le_card (fun T hT => by
              by_cases h : T ∈ G.cliqueFinset 3
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_sdiff.mpr ⟨hT, h⟩))
        _ ≤ (G.cliqueFinset 3).card + (E \ G.cliqueFinset 3).card := card_union_le _ _
    let Q := L.sigma fun p => (univ.filter (fun w : Fin n => w ≠ p.1 ∧ w ≠ p.2))
    have hQ_card : Q.card = (n - 2) * L.card := by
      rw [card_sigma]
      calc ∑ p ∈ L, (univ.filter (fun w : Fin n => w ≠ p.1 ∧ w ≠ p.2)).card
          = ∑ p ∈ L, (n - 2) := by
            apply sum_congr rfl
            intro p hp
            have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2.1.ne
            have hEq : univ.filter (fun w : Fin n => w ≠ p.1 ∧ w ≠ p.2) =
                (univ.erase p.1).erase p.2 := by
              ext w; simp [and_comm]
            rw [hEq, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
              card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
            omega
        _ = (n - 2) * L.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2bad : 2 * (E \ G.cliqueFinset 3).card ≤ Q.card := by
      let R := (E \ G.cliqueFinset 3).sigma fun T =>
        (L.filter (fun p => p.1 ∈ T ∧ p.2 ∈ T))
      have hR_ge : 2 * (E \ G.cliqueFinset 3).card ≤ R.card := by
        rw [card_sigma]
        calc 2 * (E \ G.cliqueFinset 3).card
            = ∑ _ ∈ E \ G.cliqueFinset 3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ T ∈ E \ G.cliqueFinset 3, (L.filter (fun p => p.1 ∈ T ∧ p.2 ∈ T)).card := by
              apply sum_le_sum
              intro T hT
              obtain ⟨hTE, hTnot⟩ := mem_sdiff.mp hT
              obtain ⟨hTp, hcond⟩ := mem_filter.mp hTE
              have hT3 : T.card = 3 := (mem_powersetCard.mp hTp).2
              have hlon : ∃ u ∈ T, ∃ v ∈ T, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v :=
                hcond.resolve_left (fun hcl => hTnot (mem_cliqueFinset_iff.mpr ⟨hcl, hT3⟩))
              obtain ⟨u, hu, v, hv, huv, hLuv⟩ := hlon
              have hLvu : ¬ ∃ z, G.Adj z v ∧ G.Adj z u := fun ⟨z, h1, h2⟩ => hLuv ⟨z, h2, h1⟩
              have hsub : ({(u, v), (v, u)} : Finset (Fin n × Fin n)) ⊆
                  L.filter (fun p => p.1 ∈ T ∧ p.2 ∈ T) := by
                intro p hp
                simp only [mem_insert, mem_singleton] at hp
                rcases hp with rfl | rfl
                · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv, hLuv⟩, hu, hv⟩
                · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, huv.symm, hLvu⟩, hv, hu⟩
              have hpair : ({(u, v), (v, u)} : Finset (Fin n × Fin n)).card = 2 :=
                card_pair (fun h => huv.ne (congrArg Prod.fst h))
              exact hpair ▸ card_le_card hsub
      have hR_le : R.card ≤ Q.card := by
        let g : (Σ _ : Finset (Fin n), Fin n × Fin n) → (Σ _ : Fin n × Fin n, Fin n) :=
          fun x =>
            if h : ((x.1.erase x.2.1).erase x.2.2).Nonempty then
              ⟨x.2, h.choose⟩
            else ⟨x.2, x.2.1⟩
        apply Finset.card_le_card_of_injOn g
        · intro ⟨T, p⟩ hTp
          simp only [mem_coe, R, mem_sigma, mem_filter] at hTp
          obtain ⟨hTs, hpL, hp1, hp2⟩ := hTp
          have hT3 : T.card = 3 :=
            (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp hTs).1).1).2
          have hpne : p.1 ≠ p.2 := (mem_filter.mp hpL).2.1.ne
          have hne : ((T.erase p.1).erase p.2).Nonempty := card_pos.mp (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hpne.symm, hp2⟩), card_erase_of_mem hp1, hT3]
            omega)
          simp only [g, dif_pos hne, mem_coe, Q, mem_sigma, mem_filter, mem_univ, true_and]
          have hw := hne.choose_spec
          exact ⟨hpL, (mem_erase.mp (mem_erase.mp hw).2).1, (mem_erase.mp hw).1⟩
        · intro ⟨T₁, p₁⟩ h₁ ⟨T₂, p₂⟩ h₂ heq
          simp only [mem_coe, R, mem_sigma, mem_filter] at h₁ h₂
          have hT1 : T₁.card = 3 :=
            (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp h₁.1).1).1).2
          have hT2 : T₂.card = 3 :=
            (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp h₂.1).1).1).2
          have hp1ne : p₁.1 ≠ p₁.2 := (mem_filter.mp h₁.2.1).2.1.ne
          have hp2ne : p₂.1 ≠ p₂.2 := (mem_filter.mp h₂.2.1).2.1.ne
          have hne1 : ((T₁.erase p₁.1).erase p₁.2).Nonempty := card_pos.mp (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hp1ne.symm, h₁.2.2.2⟩),
              card_erase_of_mem h₁.2.2.1, hT1]; omega)
          have hne2 : ((T₂.erase p₂.1).erase p₂.2).Nonempty := card_pos.mp (by
            rw [card_erase_of_mem (mem_erase.mpr ⟨hp2ne.symm, h₂.2.2.2⟩),
              card_erase_of_mem h₂.2.2.1, hT2]; omega)
          simp only [g, dif_pos hne1, dif_pos hne2, Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨rfl, hw⟩
          have hEq1 : T₁ = {p₁.1, p₁.2, hne1.choose} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact h₁.2.2.1
              · exact h₁.2.2.2
              · exact (mem_erase.mp (mem_erase.mp hne1.choose_spec).2).2
            · have h1 := hne1.choose_spec
              rw [hT1, card_insert_of_notMem, card_pair]
              · exact (mem_erase.mp h1).1.symm
              · simp [hp1ne, (mem_erase.mp (mem_erase.mp h1).2).1.symm]
          have hEq2 : T₂ = {p₁.1, p₁.2, hne2.choose} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact h₂.2.2.1
              · exact h₂.2.2.2
              · exact (mem_erase.mp (mem_erase.mp hne2.choose_spec).2).2
            · have h2 := hne2.choose_spec
              rw [hT2, card_insert_of_notMem, card_pair]
              · exact (mem_erase.mp h2).1.symm
              · simp [hp1ne, (mem_erase.mp (mem_erase.mp h2).2).1.symm]
          have hTeq : T₁ = T₂ := by rw [hEq1, hEq2, hw]
          subst hTeq; rfl
      exact hR_ge.trans hR_le
    omega
  have hsub2 : Erdos151.H n - 1 - 1 = Erdos151.H n - 2 := by omega
  rw [hsub2] at hbound
  calc 2 * n * (n - 1) * (n - (Erdos151.H n - 1))
      = 2 * (n * (n - 1) * (n - (Erdos151.H n - 1))) := by ring
    _ ≤ 2 * (3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) * E.card) := Nat.mul_le_mul_left 2 hbound
    _ = 3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) * (2 * E.card) := by ring
    _ ≤ 3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) * (2 * (G.cliqueFinset 3).card + (n - 2) * L.card) :=
        Nat.mul_le_mul_left _ hE_card

/-- Residual case 1: `K_4`-free graphs with `14 ≤ H n`, `Δ < H n`, `codeg ≥ 3`, and no lone edges,
satisfying Folkman, `τ_2`-deletion, and de Caen triangle-count lower bounds. -/
def H1 : Prop :=
  ∀ (n : ℕ), 14 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    n * (n - 1) * (n - (Erdos151.H n - 1)) ≤
      3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) * (G.cliqueFinset 3).card →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Residual case 2: `K_4`-free graphs with `14 ≤ H n`, `Δ < H n`, `codeg ≥ 3`, and at least one
lone edge, satisfying the zero lone-codegree bipartite free-set bound, Folkman, `τ_2`-deletion,
and generalized de Caen bounds. -/
def H2 : Prop :=
  ∀ (n : ℕ), 14 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    2 * n * (n - 1) * (n - (Erdos151.H n - 1)) ≤
      3 * (Erdos151.H n - 1) * (Erdos151.H n - 2) *
        (2 * (G.cliqueFinset 3).card +
          (n - 2) * (univ.filter (fun p : Fin n × Fin n =>
            G.Adj p.1 p.2 ∧ ¬ ∃ z, G.Adj z p.1 ∧ G.Adj z p.2)).card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2 n hH14 G h4 hdeg hcodeg
  by_contra hfail
  have hH3 : 3 ≤ Erdos151.H n := by omega
  have hn1 : 1 ≤ n := by
    have := H_le_n n
    omega
  have hfolk : ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c := by
    rintro ⟨R, hsub, hR3, hcov⟩
    exact hfail (folkman_bound R hsub hR3 hcov)
  have htau2 : Erdos151.H (n - 1) = Erdos151.H n → ∀ v,
      ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
        ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
          G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c := by
    intro hH v ⟨R, hsub, hR3, hcov⟩
    exact hfail (tau2_deletion_bound hn1 hH v R hsub hR3 hcov)
  by_cases hNoLone : ∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v
  · exact hfail (h1 n hH14 G h4 hdeg hcodeg hNoLone hfolk htau2
      (de_caen_no_lone hNoLone hH3 hfail))
  · have hHasLone : ∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v := by
      push Not at hNoLone
      obtain ⟨u, v, huv, hz⟩ := hNoLone
      exact ⟨u, v, huv, fun ⟨z, h1, h2⟩ => hz z h1 h2⟩
    have hbip := lone_bipartite_bound h4 hfail
    exact hfail (h2 n hH14 G h4 hdeg hcodeg hHasLone hbip hfolk htau2
      (de_caen_with_lone hH3 hfail))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1
