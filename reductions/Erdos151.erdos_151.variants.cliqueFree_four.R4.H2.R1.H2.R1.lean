import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R4_H2_R1

/-!
All-order K_4-free lone-edge reduction for
Erdos151.erdos_151.variants.cliqueFree_four.R4.H2.R1.H2.

We prove unconditionally from first principles (no computer search, no axioms):
1. Zero Lone-Codegree Duality and Bipartite Free-Set Bound (all orders): for every
   edge xy and every set S of lone-neighbors of x or y inducing no lone edges of G,
   |S| + |N(x) inter N(y)| < H(n).
2. Vertex-Cover Deletion at H(n) = 13: every lone-edge vertex cover C satisfies
   |C| >= n - 58.
3. Vertex-Cover Deletion at H(n) = 14: every lone-edge vertex cover C satisfies
   |C| >= n - 66 (closing boundary orders 67 and 68 on the lone-edge-free complement).
4. Vertex-Cover Deletion at H(n) >= 15: every lone-edge vertex cover C with
   H(n) <= m := n - |C| satisfies the all-order Full-Link Peeling + de Caen (1983)
   inequality on m vertices with k = H(n) - 1.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4_H2_R1_H2_R1


private lemma filter_adj_card_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (univ.filter (G.Adj v)).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp [SimpleGraph.mem_neighborFinset]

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

private lemma full_link_peeling {m k r4 : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m)
    (hram : ∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = k + 1 - (univ.filter (G.Adj w)).card ∧
        ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    let N := univ.filter (G.Adj w)
    2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ N.card * (k + 1) + 2 * r4 := by
  intro N
  set d := N.card
  have hdk : d ≤ k := hdeg w
  let R := (univ.erase w) \ N
  have hwN : w ∉ N := by simp [N]
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hRcard : R.card + d + 1 = m := by
    have hsub : N ⊆ univ.erase w := by
      intro x hx
      have hwx : G.Adj w x := (mem_filter.mp hx).2
      exact mem_erase.mpr ⟨hwx.ne.symm, mem_univ x⟩
    have h1 : R.card = (univ.erase w).card - N.card := card_sdiff_of_subset hsub
    have h2 : (univ.erase w).card = m - 1 := by simp [card_erase_of_mem]
    have h3 : 1 ≤ m := by have := w.isLt; omega
    have h4' : d ≤ m - 1 := by
      have := Finset.card_le_card hsub
      omega
    omega
  let A := R.filter (fun u => ∃ a ∈ N, ∃ b ∈ N, G.Adj a b ∧ G.Adj u a ∧ G.Adj u b)
  have hRA : (R \ A).card < r4 := by
    by_contra hge
    push Not at hge
    obtain ⟨I, hIRA, hIcard, hIind⟩ := hram (R \ A) hge
    have hNI_disj : Disjoint N I :=
      Disjoint.mono_right (hIRA.trans sdiff_subset) hNR_disj
    have hUcard : (N ∪ I).card = k + 1 := by
      rw [card_union_of_disjoint hNI_disj, hIcard]
      omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha (N ∪ I) hUcard
    have hN3 := no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2)
    rcases mem_union.mp ha with haN | haI <;>
    rcases mem_union.mp hb with hbN | hbI <;>
    rcases mem_union.mp hc with hcN | hcI
    · exact hN3 a haN b hbN c hcN ⟨hab, hac, hbc⟩
    · have hcR := (mem_sdiff.mp (hIRA hcI)).1
      have hcnotA := (mem_sdiff.mp (hIRA hcI)).2
      exact hcnotA (mem_filter.mpr ⟨hcR, a, haN, b, hbN, hab, hac.symm, hbc.symm⟩)
    · have hbR := (mem_sdiff.mp (hIRA hbI)).1
      have hbnotA := (mem_sdiff.mp (hIRA hbI)).2
      exact hbnotA (mem_filter.mpr ⟨hbR, a, haN, c, hcN, hac, hab.symm, hbc⟩)
    · exact hIind b hbI c hcI hbc
    · have haR := (mem_sdiff.mp (hIRA haI)).1
      have hanotA := (mem_sdiff.mp (hIRA haI)).2
      exact hanotA (mem_filter.mpr ⟨haR, b, hbN, c, hcN, hbc, hab, hac⟩)
    · exact hIind a haI c hcI hac
    · exact hIind a haI b hbI hab
    · exact hIind a haI b hbI hab
  have hAcard : m ≤ d + A.card + r4 := by
    have hAs : A ⊆ R := filter_subset _ _
    have hsd : (R \ A).card = R.card - A.card := card_sdiff_of_subset hAs
    have hAle : A.card ≤ R.card := Finset.card_le_card hAs
    omega
  have hAdeg : ∀ u ∈ A, 2 ≤ (N.filter (G.Adj u)).card := by
    intro u hu
    obtain ⟨a, haN, b, hbN, hab, hua, hub⟩ := (mem_filter.mp hu).2
    have hsub : ({a, b} : Finset (Fin m)) ⊆ N.filter (G.Adj u) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨haN, hua⟩
      · exact mem_filter.mpr ⟨hbN, hub⟩
    calc 2 = ({a, b} : Finset (Fin m)).card := (card_pair hab.ne).symm
      _ ≤ (N.filter (G.Adj u)).card := Finset.card_le_card hsub
  have hcross1 : 2 * A.card ≤ ∑ u ∈ R, (N.filter (G.Adj u)).card := by
    calc 2 * A.card
        = ∑ _u ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ A, (N.filter (G.Adj u)).card := Finset.sum_le_sum hAdeg
      _ ≤ ∑ u ∈ R, (N.filter (G.Adj u)).card :=
          Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hcross2 : ∑ u ∈ R, (N.filter (G.Adj u)).card = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro u _
    by_cases h : G.Adj u a
    · simp [h, h.symm]
    · have h' : ¬ G.Adj a u := fun hau => h hau.symm
      simp [h, h']
  have hNdeg : ∀ a ∈ N,
      (R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card + 1 ≤ k := by
    intro a haN
    have hwa : G.Adj w a := (mem_filter.mp haN).2
    have hdisj1 : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) hNR_disj.symm
    have hw_not_mem : w ∉ R.filter (G.Adj a) ∪ N.filter (G.Adj a) := by
      simp only [mem_union, mem_filter, not_or]
      exact ⟨fun h => (mem_erase.mp (mem_sdiff.mp h.1).1).1 rfl, fun h => hwN h.1⟩
    have hsub : insert w (R.filter (G.Adj a) ∪ N.filter (G.Adj a)) ⊆ univ.filter (G.Adj a) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
      · rcases mem_union.mp hx' with h1 | h2
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1).2⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h2).2⟩
    have hle := Finset.card_le_card hsub
    rw [card_insert_of_notMem hw_not_mem, card_union_of_disjoint hdisj1] at hle
    exact hle.trans (hdeg a)
  have hsumN : ∑ a ∈ N, (R.filter (G.Adj a)).card +
      ∑ a ∈ N, (N.filter (G.Adj a)).card + d ≤ d * k := by
    have h := Finset.sum_le_sum hNdeg
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h
    exact h
  have hdk1 : d * (k + 1) = d * k + d := by ring
  omega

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
    rw [card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
      card_pair (by simp [hab])]
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma all_order_full_link_peeling_de_caen {m k : ℕ} (hk : 11 ≤ k) (hm : k + 1 ≤ m)
    (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :
    2 * (m - 1) * (m - k) ≤
      k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
  have hlink : ∀ w : Fin m,
      ∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card ≤
        max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
    intro w
    set N := univ.filter (G.Adj w)
    set d := N.card
    have hdk : d ≤ k := hdeg w
    by_cases hd4 : d ≤ k - 4
    · have hmantel := mantel_ordered_edges G N
        (no_tri_of_adj_cliqueFree4 h4 w (fun x hx => (mem_filter.mp hx).2))
      have hd2 : d ^ 2 ≤ (k - 4) ^ 2 := Nat.pow_le_pow_left hd4 2
      have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ (k - 4) ^ 2 / 2 := by
        change 2 * ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d ^ 2 at hmantel
        omega
      exact hle.trans (le_max_right _ _)
    · have hd_cases : d = k - 3 ∨ d = k - 2 ∨ d = k - 1 ∨ d = k := by omega
      rcases hd_cases with hd | hd | hd | hd
      · have hp := full_link_peeling (k := k) (r4 := 18) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 4 := by
              change k + 1 - d = 4; omega
            rw [hsub]; exact ramsey_4_4 h4 S hS)
        have hcmp : d * (k + 1) + 36 ≤ k * (k + 1) + 2 := by
          have hk3 : 3 ≤ k := by omega
          zify [hk3] at hd ⊢
          nlinarith
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 36 at hp
          omega
        exact hle.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := k) (r4 := 9) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 3 := by
              change k + 1 - d = 3; omega
            rw [hsub]; exact ramsey_4_3 h4 S hS)
        have hcmp : d * (k + 1) + 18 ≤ k * (k + 1) + 2 := by
          have hk2 : 2 ≤ k := by omega
          zify [hk2] at hd ⊢
          nlinarith
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 18 at hp
          omega
        exact hle.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := k) (r4 := 4) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 2 := by
              change k + 1 - d = 2; omega
            rw [hsub]; exact ramsey_4_2 h4 S hS)
        have hcmp : d * (k + 1) + 8 ≤ k * (k + 1) + 2 := by
          have hk1 : 1 ≤ k := by omega
          zify [hk1] at hd ⊢
          nlinarith
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 8 at hp
          omega
        exact hle.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := k) (r4 := 1) h4 hdeg halpha w
          (fun S hS => by
            have hsub : k + 1 - (univ.filter (G.Adj w)).card = 1 := by
              change k + 1 - d = 1; omega
            rw [hsub]; exact ramsey_4_1 G S hS)
        have hle : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ k * (k + 1) + 2 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * (k + 1) + 2 at hp
          rw [hd] at hp
          omega
        exact hle.trans (le_max_left _ _)
  have hsum_ub : 6 * (G.cliqueFinset 3).card ≤
      m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
    rw [← sum_link_ordered_edges_eq_six_tri G]
    calc ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
            ((univ.filter (G.Adj w)).filter (G.Adj a)).card
        ≤ ∑ _w : Fin m, max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) :=
            Finset.sum_le_sum fun w _ => hlink w
      _ = m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by simp [Finset.sum_const]
  have hdc := de_caen_hypergraph (n := m) (k := k) (G.cliqueFinset 3)
    (fun T hT => (mem_cliqueFinset_iff.mp hT).2) (by omega) (by omega)
    (fun S hSc => by
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha S hSc
      refine ⟨{a, b, c}, mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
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
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
  have hcomb : 2 * m * (m - 1) * (m - k) ≤
      k * (k - 1) * (m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2)) := by
    have h1 : 2 * (m * (m - 1) * (m - k)) ≤ 2 * (3 * k * (k - 1) * (G.cliqueFinset 3).card) :=
      Nat.mul_le_mul_left 2 hdc
    have h2 : k * (k - 1) * (6 * (G.cliqueFinset 3).card) ≤
        k * (k - 1) * (m * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2)) :=
      Nat.mul_le_mul_left (k * (k - 1)) hsum_ub
    linarith
  have hmpos : 0 < m := by omega
  exact Nat.le_of_mul_le_mul_left (by linarith : m * (2 * (m - 1) * (m - k)) ≤
    m * (k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2))) hmpos

private lemma lone_cover_bound_all_order {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH12 : 12 ≤ Erdos151.H n)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (S : Finset (Fin n))
    (hS : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ S ∨ v ∈ S)
    (hm : Erdos151.H n ≤ n - S.card) :
    let m := n - S.card
    let k := Erdos151.H n - 1
    2 * (m - 1) * (m - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2) := by
  let W : Finset (Fin n) := univ \ S
  have hWcard : W.card = n - S.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  have hres := all_order_full_link_peeling_de_caen
    (m := W.card) (k := Erdos151.H n - 1) (by omega) (by omega) G'
    (fun T hT => by
      apply h4 (T.map emb)
      refine ⟨?_, by rw [card_map, hT.2]⟩
      intro x hx y hy hxy
      simp only [coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have hij : i ≠ j := fun h => hxy (congrArg emb h)
      exact hT.1 hi hj hij)
    (fun i => by
      have hsub : (univ.filter (G'.Adj i)).map emb ⊆ univ.filter (G.Adj (emb i)) := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
      have hle : (univ.filter (G'.Adj i)).card ≤ (univ.filter (G.Adj (emb i))).card := by
        simpa [card_map] using Finset.card_le_card hsub
      have hlt := hdeg (emb i)
      omega)
    (fun U hUcard => by
      by_contra hno
      push Not at hno
      have htr := transversal_of_free (G := G) (U.map emb)
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
          obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
          obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
          exact hno i hi j hj k hk hab hac hbc)
        (fun a ha b hb hab => by
          by_contra hnolone
          obtain ⟨i, _, rfl⟩ := mem_map.mp ha
          obtain ⟨j, _, rfl⟩ := mem_map.mp hb
          have hiW : (e.symm i).val ∈ W := (e.symm i).property
          have hjW : (e.symm j).val ∈ W := (e.symm j).property
          rcases hS (emb i) (emb j) hab hnolone with hiS | hjS
          · exact (mem_sdiff.mp hiW).2 hiS
          · exact (mem_sdiff.mp hjW).2 hjS)
      have hU' : (U.map emb).card = Erdos151.H n := by rw [card_map, hUcard]; omega
      rw [hU'] at htr
      exact hfail htr)
  simpa [hWcard] using hres


private lemma no_k4free_k12 {m : ℕ} (hm : 59 ≤ m) (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 12)
    (halpha : ∀ U : Finset (Fin m), U.card = 13 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) : False := by
  have hlink : ∀ w : Fin m,
      ∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card ≤
        max (158 - 2 * m) 32 := by
    intro w
    set N := univ.filter (G.Adj w)
    set d := N.card
    have hdk : d ≤ 12 := hdeg w
    by_cases hd8 : d ≤ 8
    · have hmantel := mantel_ordered_edges G N
        (no_tri_of_adj_cliqueFree4 h4 w (fun x hx => (mem_filter.mp hx).2))
      have hd2 : d ^ 2 ≤ 64 := by nlinarith
      have hle32 : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ 32 := by
        change 2 * ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d ^ 2 at hmantel
        omega
      exact hle32.trans (le_max_right _ _)
    · have hd_cases : d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
      rcases hd_cases with hd | hd | hd | hd
      · have hp := full_link_peeling (k := 12) (r4 := 18) h4 hdeg halpha w
          (fun S hS => by
            have hsub : 12 + 1 - (univ.filter (G.Adj w)).card = 4 := by change 12 + 1 - d = 4; omega
            rw [hsub]; exact ramsey_4_4 h4 S hS)
        have : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ 158 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * 13 + 36 at hp
          omega
        exact this.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := 12) (r4 := 9) h4 hdeg halpha w
          (fun S hS => by
            have hsub : 12 + 1 - (univ.filter (G.Adj w)).card = 3 := by change 12 + 1 - d = 3; omega
            rw [hsub]; exact ramsey_4_3 h4 S hS)
        have : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ 158 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * 13 + 18 at hp
          omega
        exact this.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := 12) (r4 := 4) h4 hdeg halpha w
          (fun S hS => by
            have hsub : 12 + 1 - (univ.filter (G.Adj w)).card = 2 := by change 12 + 1 - d = 2; omega
            rw [hsub]; exact ramsey_4_2 h4 S hS)
        have : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ 158 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * 13 + 8 at hp
          omega
        exact this.trans (le_max_left _ _)
      · have hp := full_link_peeling (k := 12) (r4 := 1) h4 hdeg halpha w
          (fun S hS => by
            have hsub : 12 + 1 - (univ.filter (G.Adj w)).card = 1 := by change 12 + 1 - d = 1; omega
            rw [hsub]; exact ramsey_4_1 G S hS)
        have : ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ 158 - 2 * m := by
          change 2 * m + ∑ a ∈ N, (N.filter (G.Adj a)).card ≤ d * 13 + 2 at hp
          omega
        exact this.trans (le_max_left _ _)
  have hsum_ub : 6 * (G.cliqueFinset 3).card ≤ m * max (158 - 2 * m) 32 := by
    rw [← sum_link_ordered_edges_eq_six_tri G]
    calc ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
            ((univ.filter (G.Adj w)).filter (G.Adj a)).card
        ≤ ∑ _w : Fin m, max (158 - 2 * m) 32 := Finset.sum_le_sum fun w _ => hlink w
      _ = m * max (158 - 2 * m) 32 := by simp [Finset.sum_const]
  have hdc := de_caen_hypergraph (n := m) (k := 12) (G.cliqueFinset 3)
    (fun T hT => (mem_cliqueFinset_iff.mp hT).2) (by omega) (by omega)
    (fun S hSc => by
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha S hSc
      refine ⟨{a, b, c}, mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩, ?_⟩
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
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
  have hcomb : 2 * m * (m - 1) * (m - 12) ≤ 132 * m * max (158 - 2 * m) 32 := by
    nlinarith
  have hcancel : 2 * (m - 1) * (m - 12) ≤ 132 * max (158 - 2 * m) 32 := by
    nlinarith
  rcases le_total (158 - 2 * m) 32 with hmax | hmax
  · rw [max_eq_right hmax] at hcancel
    have h1 : 1 ≤ m := by omega
    have h12 : 12 ≤ m := by omega
    zify [h1, h12] at hcancel
    nlinarith
  · rw [max_eq_left hmax] at hcancel
    have h1 : 1 ≤ m := by omega
    have h12 : 12 ≤ m := by omega
    have hm79 : 2 * m ≤ 158 := by omega
    zify [h1, h12, hm79] at hcancel
    nlinarith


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
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13)
    (halpha : ∀ U : Finset (Fin m), U.card = 14 →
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
    ((∑ z ∈ R, k z) + twoT ≤ 12 * N.card) ∧
    (∀ z ∈ A, 2 ≤ k z) ∧
    (∀ z ∈ R, 2 * twoE z ≤ k z * k z) ∧
    (∀ z ∈ R, twoE z ≤ twoT) ∧
    (∀ z ∈ R, Even (twoE z)) ∧
    (∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
        ∃ I ⊆ S, I.card = 14 - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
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
  have hsum_k : (∑ z ∈ R, k z) + twoT ≤ 12 * N.card := by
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
        ≤ ∑ _a ∈ N, 12 := by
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
      _ = 12 * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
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
      ∃ I ⊆ S, I.card = 14 - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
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
      have hUcard : (N ∪ I).card = 14 := by
        rw [card_union_of_disjoint hNI_disj, hIcard]
        have hNw : N.card ≤ 13 := hdeg w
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

private lemma local_bound_m68 {G : SimpleGraph (Fin 68)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13)
    (halpha : ∀ U : Finset (Fin 68), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 68) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let twoS := ∑ z ∈ R,
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    6 * twoT + twoS + 12 * N.card ≤ 552 := by
  intro N0 R0 twoT0 twoS0
  obtain ⟨hMantelT, hEvenT, htwoS_eq, _, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩ :=
    local_peeling_setup h4 hdeg halpha w
  dsimp only [N0, R0, twoT0, twoS0] at *
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set d := N.card
  have hd13 : d ≤ 13 := hdeg w
  by_cases hd8 : d ≤ 8
  · have hpt : ∀ z ∈ R,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        4 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz : (N.filter (G.Adj z)).card ≤ d := Finset.card_le_card (filter_subset _ _)
      have hM := hMantelE z hz
      nlinarith
    have hS : twoS ≤ 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := by
      calc twoS ≤ ∑ z ∈ R, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    nlinarith
  · have hd9 : 9 ≤ d := by omega
    set A := R.filter (fun z =>
      0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
    have hA_bound : 10 * A.card + 84 * (13 - d) ≥ 540 := by
      -- Prove exact A_min per d in {9, 10, 11, 12, 13}: 84*d - 10*A <= 552
      have hAmin : (d = 9 → 27 ≤ A.card) ∧ (d = 10 → 40 ≤ A.card) ∧
          (d = 11 → 48 ≤ A.card) ∧ (d = 12 → 52 ≤ A.card) ∧ (d = 13 → 54 ≤ A.card) := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
        · have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
        · have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
        · have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
        · have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
      omega
    have h2A : 2 * A.card ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc 2 * A.card = ∑ _z ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := Finset.sum_le_sum hA2
    have hsumA : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    have htwoT48 : twoT ≤ 48 := by
      have h1 : 2 * A.card + twoT ≤ 12 * d := by omega
      have hAmin : (d = 9 → 27 ≤ A.card) ∧ (d = 10 → 40 ≤ A.card) ∧
          (d = 11 → 48 ≤ A.card) ∧ (d = 12 → 52 ≤ A.card) ∧ (d = 13 → 54 ≤ A.card) := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
        · have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
        · have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
        · have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
        · have := hRam 1 (fun S hS => by rw [h]; exact ramsey_4_1 G S hS); omega
      interval_cases d <;> omega
    have hpt : ∀ z ∈ A,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
        6 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hzR : z ∈ R := (mem_filter.mp hz).1
      have hkz2 := hA2 z hz
      have hM := hMantelE z hzR
      have hle := hEleT z hzR
      set kz := (N.filter (G.Adj z)).card
      set ez := ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
      by_cases hkz9 : kz ≤ 9
      · interval_cases kz <;> omega
      · omega
    have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc twoS + 10 * A.card
          = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              ∑ _z ∈ A, 10 := by
            rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
            (Finset.sum_add_distrib).symm
        _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    omega

private lemma no_k4free_k13_m68 (G : SimpleGraph (Fin 68))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13) :
    ∃ I : Finset (Fin 68), I.card = 14 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have halpha : ∀ U : Finset (Fin 68), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := hno
  let Tset := (univ.powersetCard 3).filter (fun t => G.IsNClique 3 t)
  have hdeCaen : 68 * (68 - 1) * (68 - 13) ≤ 3 * 13 * (13 - 1) * Tset.card := by
    refine de_caen_hypergraph Tset (fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2)
      (by omega) (by omega) ?_
    intro S hScard
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha S hScard
    refine ⟨{a, b, c}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, ?_⟩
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
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  have hTeq : Tset = G.cliqueFinset 3 := by
    ext t
    simp [Tset, SimpleGraph.mem_cliqueFinset_iff, mem_powersetCard, SimpleGraph.isNClique_iff]
  have ht536 : 536 ≤ (G.cliqueFinset 3).card := by rw [← hTeq]; omega
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 68,
      (6 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 552 * 68 := by
    calc _ ≤ ∑ _w : Fin 68, 552 := Finset.sum_le_sum fun w _ => local_bound_m68 h4 hdeg halpha w
      _ = 552 * 68 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 6 * _ + _ + 12 * _ ≤ 552 * 68 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma tri_k4free_20_14 (G : SimpleGraph (Fin 20))
    (h4 : G.CliqueFree 4)
    (halpha : ∀ U : Finset (Fin 20), U.card = 14 →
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
  have hno_trans : ∀ X : Finset (Fin 20), X.card ≤ 6 →
      (∀ T ∈ E, ∃ x ∈ X, x ∈ T) → False := by
    intro X hX6 hhit
    have hcomp : 14 ≤ (univ \ X).card := by
      rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin]; omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcomp
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha U hUcard
    have hTmem : ({a, b, c} : Finset (Fin 20)) ∈ E := by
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
  have hhit_sub : ∀ F : Finset (Finset (Fin 20)), F ⊆ E →
      ∃ Y : Finset (Fin 20), Y.card ≤ F.card ∧ ∀ T ∈ F, ∃ y ∈ Y, y ∈ T := by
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
  have hdeg2 : ∀ v : Fin 20, (E.filter (fun T => v ∈ T)).card ≤ 2 := by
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
  have hpair3 : ∀ u v : Fin 20, (E.filter (fun T => u ∈ T ∨ v ∈ T)).card ≤ 3 := by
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
  have hex_v1 : ∃ v1 : Fin 20, (E.filter (fun T => v1 ∈ T)).card = 2 := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ v : Fin 20, (E.filter (fun T => v ∈ T)).card ≤ 1 := by
      intro v; have := hdeg2 v; have := hall v; omega
    have hsum1 : ∑ v : Fin 20, (E.filter (fun T => v ∈ T)).card ≤ 20 := by
      calc _ ≤ ∑ _v : Fin 20, 1 := Finset.sum_le_sum fun v _ => hle1 v
        _ = 20 := by simp
    have hsum2 : ∑ v : Fin 20, (E.filter (fun T => v ∈ T)).card = 3 * E.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      calc ∑ T ∈ E, ∑ v : Fin 20, (if v ∈ T then 1 else 0)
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
  have hE'disj : (E' : Set (Finset (Fin 20))).PairwiseDisjoint id := by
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
  let V' : Finset (Fin 20) := E'.biUnion id
  have hV'card : V'.card = 18 := by
    rw [Finset.card_biUnion hE'disj]
    calc ∑ U ∈ E', U.card = ∑ _U ∈ E', 3 := Finset.sum_congr rfl fun U hU => hE3 U (mem_filter.mp hU).1
      _ = 18 := by rw [Finset.sum_const, smul_eq_mul, hE'card]
  have hv1_notV' : v1 ∉ V' := by
    intro h
    obtain ⟨U, hU, hvU⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hU).2 hvU
  -- Exactly one vertex w outside insert v1 V'
  have hrem1 : (univ \ insert v1 V').card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_insert_of_notMem hv1_notV', hV'card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem1
  have hw_not_v1 : w ≠ v1 := by
    have hwm : w ∈ univ \ insert v1 V' := by rw [hw_eq]; exact mem_singleton_self w
    exact fun h => (mem_sdiff.mp hwm).2 (h ▸ mem_insert_self v1 V')
  have hw_not_V' : w ∉ V' := by
    have hwm : w ∈ univ \ insert v1 V' := by rw [hw_eq]; exact mem_singleton_self w
    exact fun h => (mem_sdiff.mp hwm).2 (mem_insert_of_mem h)
  have hcover : ∀ x : Fin 20, x ≠ v1 → x ≠ w → x ∈ V' := by
    intro x hxv hxw
    by_contra hxV
    have hxm : x ∈ univ \ insert v1 V' := mem_sdiff.mpr ⟨mem_univ x, by simp [hxv, hxV]⟩
    rw [hw_eq, mem_singleton] at hxm
    exact hxw hxm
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
    have hsub : ({T1, T2, U1, U2} : Finset (Finset (Fin 20))) ⊆
        E.filter (fun T => x ∈ T ∨ y ∈ T) := by
      intro T hT
      simp only [mem_insert, mem_singleton] at hT
      rcases hT with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hT1E, Or.inl (mem_of_mem_erase hx1)⟩
      · exact mem_filter.mpr ⟨hT2E, Or.inr (mem_of_mem_erase hy2)⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hU1).1, Or.inl hxU1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hU2).1, Or.inr hyU2⟩
    have hcard4 : ({T1, T2, U1, U2} : Finset (Finset (Fin 20))).card = 4 := by
      rw [card_insert_of_notMem (by simp [hT12, hT1neU1, hT1neU2]),
          card_insert_of_notMem (by simp [hT2neU1, hT2neU2]),
          card_pair hUne]
    have hle := Finset.card_le_card hsub
    have := hpair3 x y
    omega
  -- Both T1.erase v1 and T2.erase v1 have size 2, so each has a vertex in V'
  have hT1e : (T1.erase v1).card = 2 := by rw [card_erase_of_mem hv1T1, hE3 T1 hT1E]
  have hT2e : (T2.erase v1).card = 2 := by rw [card_erase_of_mem hv1T2, hE3 T2 hT2E]
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by
    have : ((T1.erase v1).erase w).card ≥ 1 := by
      have := card_erase_le (s := T1.erase v1) (a := w)
      by_cases hw : w ∈ T1.erase v1
      · rw [card_erase_of_mem hw, hT1e]
      · rw [erase_eq_of_notMem hw, hT1e]; omega
    omega : 0 < ((T1.erase v1).erase w).card)
  have hx1V : x1 ∈ V' := hcover x1 (mem_erase.mp (mem_of_mem_erase hx1)).1 (mem_erase.mp hx1).1
  obtain ⟨U, hU, hx1U⟩ := mem_biUnion.mp hx1V
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by
    by_cases hw : w ∈ T2.erase v1
    · rw [card_erase_of_mem hw, hT2e]; omega
    · rw [erase_eq_of_notMem hw, hT2e]; omega : 0 < ((T2.erase v1).erase w).card)
  have hy1V : y1 ∈ V' := hcover y1 (mem_erase.mp (mem_of_mem_erase hy1)).1 (mem_erase.mp hy1).1
  obtain ⟨U', hU', hy1U'⟩ := mem_biUnion.mp hy1V
  have hUU' : U = U' := hsameU x1 (mem_of_mem_erase hx1) U hU hx1U y1 (mem_of_mem_erase hy1) U' hU' hy1U'
  subst hUU'
  -- Every vertex of (T1.erase v1) \ {w} and (T2.erase v1) \ {w} lies in U
  have hT1sub : (T1.erase v1).erase w ⊆ U := by
    intro z hz
    have hzV : z ∈ V' := hcover z (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1
    obtain ⟨Uz, hUz, hzUz⟩ := mem_biUnion.mp hzV
    have hEq := hsameU z (mem_of_mem_erase hz) Uz hUz hzUz y1 (mem_of_mem_erase hy1) U hU hy1U'
    rwa [← hEq]
  have hT2sub : (T2.erase v1).erase w ⊆ U := by
    intro z hz
    have hzV : z ∈ V' := hcover z (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1
    obtain ⟨Uz, hUz, hzUz⟩ := mem_biUnion.mp hzV
    have hEq := hsameU x1 (mem_of_mem_erase hx1) U hU hx1U z (mem_of_mem_erase hz) Uz hUz hzUz
    rwa [hEq]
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
  -- Case split on whether w ∈ T1 and/or w ∈ T2
  by_cases hw1 : w ∈ T1 <;> by_cases hw2 : w ∈ T2
  · -- Subcase 2a: w ∈ T1 and w ∈ T2
    have hxy : x1 ≠ y1 := by
      intro h; subst h
      have hT1eq : T1 = {v1, w, x1} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hv1T1
          · exact hw1
          · exact mem_of_mem_erase (mem_of_mem_erase hx1)
        · rw [hE3 T1 hT1E,
            card_insert_of_notMem (by simp [hw_not_v1.symm, (mem_erase.mp (mem_of_mem_erase hx1)).1.symm]),
            card_pair (mem_erase.mp hx1).1.symm]
      have hT2eq : T2 = {v1, w, x1} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hv1T2
          · exact hw2
          · exact mem_of_mem_erase (mem_of_mem_erase hy1)
        · rw [hE3 T2 hT2E,
            card_insert_of_notMem (by simp [hw_not_v1.symm, (mem_erase.mp (mem_of_mem_erase hy1)).1.symm]),
            card_pair (mem_erase.mp hy1).1.symm]
      exact hT12 (hT1eq.trans hT2eq.symm)
    -- {v1, x1, y1} is a 3rd triangle containing v1!
    have hv1x1 : G.Adj v1 x1 :=
      (hEcl T1 hT1E).1 hv1T1 (mem_of_mem_erase (mem_of_mem_erase hx1)) (mem_erase.mp (mem_of_mem_erase hx1)).1.symm
    have hv1y1 : G.Adj v1 y1 :=
      (hEcl T2 hT2E).1 hv1T2 (mem_of_mem_erase (mem_of_mem_erase hy1)) (mem_erase.mp (mem_of_mem_erase hy1)).1.symm
    have hx1y1 : G.Adj x1 y1 := (hEcl U (mem_filter.mp hU).1).1 hx1U hy1U' hxy
    have hT3E : ({v1, x1, y1} : Finset (Fin 20)) ∈ E1 := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, mem_insert_self v1 _⟩
      · rw [card_insert_of_notMem (by simp [hv1x1.ne, hv1y1.ne]), card_pair hx1y1.ne]
      · refine ⟨?_, by rw [card_insert_of_notMem (by simp [hv1x1.ne, hv1y1.ne]), card_pair hx1y1.ne]⟩
        intro a ha b hb hab
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hv1x1
        · exact hv1y1
        · exact hv1x1.symm
        · exact absurd rfl hab
        · exact hx1y1
        · exact hv1y1.symm
        · exact hx1y1.symm
        · exact absurd rfl hab
    rw [hE1_eq] at hT3E
    simp only [mem_insert, mem_singleton] at hT3E
    have hw_not_T3 : w ∉ ({v1, x1, y1} : Finset (Fin 20)) := by
      simp [hw_not_v1, (mem_erase.mp hx1).1.symm, (mem_erase.mp hy1).1.symm]
    rcases hT3E with h | h
    · exact hw_not_T3 (h ▸ hw1)
    · exact hw_not_T3 (h ▸ hw2)
  · -- Subcase 2b: w ∈ T1, w ∉ T2
    have hT2sub' : T2.erase v1 ⊆ U := by
      rwa [erase_eq_of_notMem (fun h => hw2 (mem_of_mem_erase h))] at hT2sub
    by_cases hx1in2 : x1 ∈ T2.erase v1
    · -- x1 lies in T1, T2, and U (3 distinct triangles!)
      have hT1neU : T1 ≠ U := fun h => (mem_filter.mp hU).2 (h ▸ hv1T1)
      have hT2neU : T2 ≠ U := fun h => (mem_filter.mp hU).2 (h ▸ hv1T2)
      have hsub : ({T1, T2, U} : Finset (Finset (Fin 20))) ⊆ E.filter (fun T => x1 ∈ T) := by
        intro T hT
        simp only [mem_insert, mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hT1E, mem_of_mem_erase (mem_of_mem_erase hx1)⟩
        · exact mem_filter.mpr ⟨hT2E, mem_of_mem_erase hx1in2⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hU).1, hx1U⟩
      have hcard3 : ({T1, T2, U} : Finset (Finset (Fin 20))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hT12, hT1neU]), card_pair hT2neU]
      have := Finset.card_le_card hsub
      have := hdeg2 x1
      omega
    · -- insert x1 (T2.erase v1) ⊆ U and has size 3, so equals U!
      have hsubU : insert x1 (T2.erase v1) ⊆ U := insert_subset hx1U hT2sub'
      have hEqU : insert x1 (T2.erase v1) = U :=
        Finset.eq_of_subset_of_card_le hsubU (by rw [card_insert_of_notMem hx1in2, hT2e, hE3 U (mem_filter.mp hU).1])
      apply hnoK4
      rw [← hEqU]
      exact insert_subset (mem_union_left _ (mem_of_mem_erase hx1)) subset_union_right
  · -- Subcase 2c: w ∉ T1, w ∈ T2
    have hT1sub' : T1.erase v1 ⊆ U := by
      rwa [erase_eq_of_notMem (fun h => hw1 (mem_of_mem_erase h))] at hT1sub
    by_cases hy1in1 : y1 ∈ T1.erase v1
    · have hT1neU : T1 ≠ U := fun h => (mem_filter.mp hU).2 (h ▸ hv1T1)
      have hT2neU : T2 ≠ U := fun h => (mem_filter.mp hU).2 (h ▸ hv1T2)
      have hsub : ({T1, T2, U} : Finset (Finset (Fin 20))) ⊆ E.filter (fun T => y1 ∈ T) := by
        intro T hT
        simp only [mem_insert, mem_singleton] at hT
        rcases hT with rfl | rfl | rfl
        · exact mem_filter.mpr ⟨hT1E, mem_of_mem_erase hy1in1⟩
        · exact mem_filter.mpr ⟨hT2E, mem_of_mem_erase (mem_of_mem_erase hy1)⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp hU).1, hy1U'⟩
      have hcard3 : ({T1, T2, U} : Finset (Finset (Fin 20))).card = 3 := by
        rw [card_insert_of_notMem (by simp [hT12, hT1neU]), card_pair hT2neU]
      have := Finset.card_le_card hsub
      have := hdeg2 y1
      omega
    · have hsubU : insert y1 (T1.erase v1) ⊆ U := insert_subset hy1U' hT1sub'
      have hEqU : insert y1 (T1.erase v1) = U :=
        Finset.eq_of_subset_of_card_le hsubU (by rw [card_insert_of_notMem hy1in1, hT1e, hE3 U (mem_filter.mp hU).1])
      apply hnoK4
      rw [← hEqU]
      exact insert_subset (mem_union_right _ (mem_of_mem_erase hy1)) subset_union_left
  · -- Subcase 2d: w ∉ T1 and w ∉ T2
    have hT1sub' : T1.erase v1 ⊆ U := by
      rwa [erase_eq_of_notMem (fun h => hw1 (mem_of_mem_erase h))] at hT1sub
    have hT2sub' : T2.erase v1 ⊆ U := by
      rwa [erase_eq_of_notMem (fun h => hw2 (mem_of_mem_erase h))] at hT2sub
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

private lemma kns_ge_521 (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (halpha : ∀ U : Finset (Fin 67), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :
    521 ≤ ((univ.powersetCard 3).filter (fun t => G.IsNClique 3 t)).card := by
  let kns : ℕ → ℕ := Nat.rec 9 (fun j b => ((21 + j) * b + (17 + j)) / (18 + j))
  have hind : ∀ j : ℕ, ∀ H : SimpleGraph (Fin (20 + j)),
      H.CliqueFree 4 →
      (∀ U : Finset (Fin (20 + j)), U.card = 14 →
        ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) →
      kns j ≤ ((univ.powersetCard 3).filter (fun t => H.IsNClique 3 t)).card := by
    intro j
    induction j with
    | zero =>
      intro H hH4 hHalpha
      exact tri_k4free_20_14 H hH4 hHalpha
    | succ j ih =>
      intro H hH4 hHalpha
      let E := (univ.powersetCard 3).filter (fun t => H.IsNClique 3 t)
      have hE3 : ∀ T ∈ E, T.card = 3 := fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2
      have hsub : ∀ v : Fin (20 + (j + 1)), kns j ≤ (E.filter (fun T => v ∉ T)).card := by
        intro v
        let e : Fin (20 + j) ↪ Fin (20 + (j + 1)) := v.succAboveEmb
        let H' : SimpleGraph (Fin (20 + j)) :=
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
        have hH'alpha : ∀ U : Finset (Fin (20 + j)), U.card = 14 →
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
        have hinj : Set.InjOn (fun T : Finset (Fin (20 + j)) => T.map e) (E' : Set _) :=
          fun _ _ _ _ hEq => Finset.map_injective e hEq
        have hcard_le : E'.card ≤ (E.filter (fun T => v ∉ T)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hmap_sub
        exact hbase.trans hcard_le
      have hstep := kns_step (n := 20 + (j + 1)) (by omega) E hE3 (kns j) hsub
      change ((21 + j) * kns j + (17 + j)) / (18 + j) ≤ E.card
      have hmul : (21 + j) * kns j ≤ (18 + j) * E.card := by
        calc (21 + j) * kns j = (20 + (j + 1)) * kns j := by ring
          _ ≤ (20 + (j + 1) - 3) * E.card := hstep
          _ = (18 + j) * E.card := by congr 1; omega
      have hdiv : ((21 + j) * kns j + (17 + j)) / (18 + j) ≤
          ((18 + j) * E.card + (17 + j)) / (18 + j) :=
        Nat.div_le_div_right (Nat.add_le_add_right hmul (17 + j))
      have hsimp : ((18 + j) * E.card + (17 + j)) / (18 + j) = E.card := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      omega
  have h47 : kns 47 = 521 := by decide
  rw [← h47]
  exact hind 47 G h4 halpha

private lemma local_bound_m67 {G : SimpleGraph (Fin 67)}
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13)
    (halpha : ∀ U : Finset (Fin 67), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin 67) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let twoS := ∑ z ∈ R,
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    5 * twoT + twoS + 12 * N.card ≤ 512 := by
  intro N0 R0 twoT0 twoS0
  obtain ⟨hMantelT, hEvenT, htwoS_eq, hEvenS, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩ :=
    local_peeling_setup h4 hdeg halpha w
  dsimp only [N0, R0, twoT0, twoS0] at *
  set N := univ.filter (G.Adj w)
  set R := (univ.erase w) \ N
  set twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
  set twoS := ∑ z ∈ R, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
  set d := N.card
  have hd13 : d ≤ 13 := hdeg w
  by_cases hd8 : d ≤ 8
  · have hpt : ∀ z ∈ R,
        (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) ≤
        4 * (N.filter (G.Adj z)).card := by
      intro z hz
      have hkz : (N.filter (G.Adj z)).card ≤ d := Finset.card_le_card (filter_subset _ _)
      have hM := hMantelE z hz
      nlinarith
    have hS : twoS ≤ 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := by
      calc twoS ≤ ∑ z ∈ R, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
        _ = 4 * ∑ z ∈ R, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
    nlinarith
  · set A := R.filter (fun z =>
      0 < ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card)
    have h2A : 2 * A.card ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := by
      calc 2 * A.card = ∑ _z ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ A, (N.filter (G.Adj z)).card := Finset.sum_le_sum hA2
    have hsumA : ∑ z ∈ A, (N.filter (G.Adj z)).card ≤ ∑ z ∈ R, (N.filter (G.Adj z)).card :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    by_cases hd12 : d ≤ 12
    · have hAmin : (d = 9 → 26 ≤ A.card) ∧ (d = 10 → 39 ≤ A.card) ∧
          (d = 11 → 47 ≤ A.card) ∧ (d = 12 → 51 ≤ A.card) := by
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have := hRam 32 (fun S hS => by rw [h]; exact ramsey_4_5 h4 S hS); omega
        · have := hRam 18 (fun S hS => by rw [h]; exact ramsey_4_4 h4 S hS); omega
        · have := hRam 9 (fun S hS => by rw [h]; exact ramsey_4_3 h4 S hS); omega
        · have := hRam 4 (fun S hS => by rw [h]; exact ramsey_4_2 h4 S hS); omega
      have htwoT48 : twoT ≤ 48 := by
        have h1 : 2 * A.card + twoT ≤ 12 * d := by omega
        interval_cases d <;> omega
      have hpt : ∀ z ∈ A,
          (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10 ≤
          6 * (N.filter (G.Adj z)).card := by
        intro z hz
        have hzR : z ∈ R := (mem_filter.mp hz).1
        have hkz2 := hA2 z hz
        have hM := hMantelE z hzR
        have hle := hEleT z hzR
        set kz := (N.filter (G.Adj z)).card
        by_cases hkz9 : kz ≤ 9
        · interval_cases kz <;> omega
        · omega
      have hS : twoS + 10 * A.card ≤ 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
        calc twoS + 10 * A.card
            = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
                ∑ _z ∈ A, 10 := by
              rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 10) :=
              (Finset.sum_add_distrib).symm
          _ ≤ ∑ z ∈ A, 6 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
          _ = 6 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
      interval_cases d <;> omega
    · -- d = 13: need 5 * twoT + twoS <= 356
      have hd_eq : d = 13 := by omega
      have hA53 : 53 ≤ A.card := by
        have := hRam 1 (fun S hS => by rw [hd_eq]; exact ramsey_4_1 G S hS)
        omega
      by_cases hall : ∀ z ∈ A,
          (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8 ≤
          5 * (N.filter (G.Adj z)).card
      · have hS : twoS + 8 * A.card ≤ 5 * ∑ z ∈ A, (N.filter (G.Adj z)).card := by
          calc twoS + 8 * A.card
              = (∑ z ∈ A, ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
                  ∑ _z ∈ A, 8 := by
                rw [htwoS_eq, Finset.sum_const, smul_eq_mul, mul_comm]
            _ = ∑ z ∈ A, ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8) :=
                (Finset.sum_add_distrib).symm
            _ ≤ ∑ z ∈ A, 5 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hall
            _ = 5 * ∑ z ∈ A, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
        omega
      · push Not at hall
        obtain ⟨z0, hz0A, hbad⟩ := hall
        have hz0R : z0 ∈ R := (mem_filter.mp hz0A).1
        have hkz0_2 := hA2 z0 hz0A
        have hMz0 := hMantelE z0 hz0R
        have hEz0_le := hEleT z0 hz0R
        have hEz0_even := hEvenE z0 hz0R
        set kz0 := (N.filter (G.Adj z0)).card
        set ez0 := ∑ a ∈ N.filter (G.Adj z0), ((N.filter (G.Adj z0)).filter (G.Adj a)).card
        have hkz0_ge9 : 9 ≤ kz0 := by
          by_contra hlt9
          interval_cases kz0 <;> omega
        have hez0_ge38 : 38 ≤ ez0 := by
          obtain ⟨t0, ht0⟩ := hEz0_even
          omega
        have hsum_er : kz0 + ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card =
            ∑ z ∈ A, (N.filter (G.Adj z)).card :=
          Finset.add_sum_erase A (fun z => (N.filter (G.Adj z)).card) hz0A
        have hsum_er_lb : 2 * (A.card - 1) ≤ ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
          calc 2 * (A.card - 1) = ∑ _z ∈ A.erase z0, 2 := by
                rw [Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
            _ ≤ ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card :=
                Finset.sum_le_sum fun z hz => hA2 z (mem_of_mem_erase hz)
        have htwoT_range : 38 ≤ twoT ∧ twoT ≤ 42 := by
          obtain ⟨tT, htT⟩ := hEvenT
          omega
        have hkz0_eq9 : kz0 = 9 := by omega
        have hkz_other : ∀ z ∈ A.erase z0, (N.filter (G.Adj z)).card + twoT ≤ 45 := by
          intro z hz
          have h1 := Finset.add_sum_erase (A.erase z0) (fun u => (N.filter (G.Adj u)).card) hz
          have h2 : 2 * (A.card - 2) ≤ ∑ u ∈ (A.erase z0).erase z, (N.filter (G.Adj u)).card := by
            calc 2 * (A.card - 2) = ∑ _u ∈ (A.erase z0).erase z, 2 := by
                  rw [Finset.sum_const, card_erase_of_mem hz, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
                  omega
              _ ≤ ∑ u ∈ (A.erase z0).erase z, (N.filter (G.Adj u)).card :=
                  Finset.sum_le_sum fun u hu => hA2 u (mem_of_mem_erase (mem_of_mem_erase hu))
          omega
        have htwoS_split : twoS = ez0 + ∑ z ∈ A.erase z0,
            ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
          rw [htwoS_eq, ← Finset.add_sum_erase A _ hz0A]
        obtain ⟨tT, htT⟩ := hEvenT
        have htT_cases : twoT = 38 ∨ twoT = 40 ∨ twoT = 42 := by omega
        rcases htT_cases with h38 | h40 | h42
        · -- twoT = 38
          have hpt : ∀ z ∈ A.erase z0,
              (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8 ≤
              5 * (N.filter (G.Adj z)).card := by
            intro z hz
            have hzA := mem_of_mem_erase hz
            have hkz2 := hA2 z hzA
            have hkz7 : (N.filter (G.Adj z)).card ≤ 7 := by have := hkz_other z hz; omega
            have hM := hMantelE z (mem_filter.mp hzA).1
            set kz := (N.filter (G.Adj z)).card
            interval_cases kz <;> omega
          have hSrem : (∑ z ∈ A.erase z0,
              ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              8 * (A.card - 1) ≤ 5 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
            calc _ = ∑ z ∈ A.erase z0,
                  ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 8) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ A.erase z0, 5 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
              _ = 5 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
          obtain ⟨tS, htS⟩ := hEvenS
          omega
        · -- twoT = 40
          have hpt : ∀ z ∈ A.erase z0,
              (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 6 ≤
              4 * (N.filter (G.Adj z)).card := by
            intro z hz
            have hzA := mem_of_mem_erase hz
            have hkz2 := hA2 z hzA
            have hkz5 : (N.filter (G.Adj z)).card ≤ 5 := by have := hkz_other z hz; omega
            have hM := hMantelE z (mem_filter.mp hzA).1
            set kz := (N.filter (G.Adj z)).card
            interval_cases kz <;> omega
          have hSrem : (∑ z ∈ A.erase z0,
              ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              6 * (A.card - 1) ≤ 4 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
            calc _ = ∑ z ∈ A.erase z0,
                  ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 6) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ A.erase z0, 4 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
              _ = 4 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
          omega
        · -- twoT = 42
          have hez0_40 : ez0 ≤ 40 := by rw [hkz0_eq9] at hMz0; omega
          have hpt : ∀ z ∈ A.erase z0,
              (∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 2 ≤
              2 * (N.filter (G.Adj z)).card := by
            intro z hz
            have hzA := mem_of_mem_erase hz
            have hkz2 := hA2 z hzA
            have hkz3 : (N.filter (G.Adj z)).card ≤ 3 := by have := hkz_other z hz; omega
            have hM := hMantelE z (mem_filter.mp hzA).1
            set kz := (N.filter (G.Adj z)).card
            interval_cases kz <;> omega
          have hSrem : (∑ z ∈ A.erase z0,
              ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
              2 * (A.card - 1) ≤ 2 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := by
            calc _ = ∑ z ∈ A.erase z0,
                  ((∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) + 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, card_erase_of_mem hz0A, smul_eq_mul, mul_comm]
              _ ≤ ∑ z ∈ A.erase z0, 2 * (N.filter (G.Adj z)).card := Finset.sum_le_sum hpt
              _ = 2 * ∑ z ∈ A.erase z0, (N.filter (G.Adj z)).card := (Finset.mul_sum _ _ _).symm
          omega

private lemma no_k4free_k13_m67 (G : SimpleGraph (Fin 67))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13) :
    ∃ I : Finset (Fin 67), I.card = 14 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_contra hno
  push Not at hno
  have halpha : ∀ U : Finset (Fin 67), U.card = 14 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := hno
  have ht521' := kns_ge_521 G h4 halpha
  have hTeq : (univ.powersetCard 3).filter (fun t => G.IsNClique 3 t) = G.cliqueFinset 3 := by
    ext t
    simp [SimpleGraph.mem_cliqueFinset_iff, mem_powersetCard, SimpleGraph.isNClique_iff]
  have ht521 : 521 ≤ (G.cliqueFinset 3).card := by rwa [← hTeq]
  have hTsum := sum_link_ordered_edges_eq_six_tri G
  have hSsum := sum_twoS_lower h4
  have hloc : ∑ w : Fin 67,
      (5 * (∑ a ∈ univ.filter (G.Adj w), ((univ.filter (G.Adj w)).filter (G.Adj a)).card) +
       (∑ z ∈ (univ.erase w) \ (univ.filter (G.Adj w)),
          ∑ a ∈ (univ.filter (G.Adj w)).filter (G.Adj z),
            (((univ.filter (G.Adj w)).filter (G.Adj z)).filter (G.Adj a)).card) +
       12 * (univ.filter (G.Adj w)).card) ≤ 512 * 67 := by
    calc _ ≤ ∑ _w : Fin 67, 512 := Finset.sum_le_sum fun w _ => local_bound_m67 h4 hdeg halpha w
      _ = 512 * 67 := by simp [mul_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hloc
  change 5 * _ + _ + 12 * _ ≤ 512 * 67 at hloc
  dsimp only at hTsum hSsum
  omega

private lemma no_k4free_k13 {m : ℕ} (hm : 67 ≤ m) (G : SimpleGraph (Fin m))
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 13) :
    ∃ I : Finset (Fin m), I.card = 14 ∧
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  by_cases hm67 : m = 67
  · subst hm67; exact no_k4free_k13_m67 G h4 hdeg
  by_cases hm68 : m = 68
  · subst hm68; exact no_k4free_k13_m68 G h4 hdeg
  have hm69 : 69 ≤ m := by omega
  by_contra hno
  push Not at hno
  have hbound := all_order_full_link_peeling_de_caen (m := m) (k := 13)
    (by omega) (by omega) G h4 hdeg hno
  change 2 * (m - 1) * (m - 13) ≤ 13 * 12 * max (184 - 2 * m) 40 at hbound
  rcases le_total (184 - 2 * m) 40 with hmax | hmax
  · rw [max_eq_right hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h13 : 13 ≤ m := by omega
    zify [h1, h13] at hbound
    nlinarith
  · rw [max_eq_left hmax] at hbound
    have h1 : 1 ≤ m := by omega
    have h13 : 13 ≤ m := by omega
    have hm92 : 2 * m ≤ 184 := by omega
    zify [h1, h13, hm92] at hbound
    nlinarith

private lemma lone_vertex_cover_ge_k12 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : Erdos151.H n = 13)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (S : Finset (Fin n))
    (hS : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ S ∨ v ∈ S) :
    n - 58 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  let W : Finset (Fin n) := univ \ S
  have hWcard : 59 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]; omega
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  exact no_k4free_k12 hWcard G'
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
    (fun U hUcard => by
      by_contra hno
      push Not at hno
      have htr := transversal_of_free (G := G) (U.map emb)
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
          obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
          obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
          exact hno i hi j hj k hk hab hac hbc)
        (fun a ha b hb hab => by
          by_contra hnolone
          obtain ⟨i, _, rfl⟩ := mem_map.mp ha
          obtain ⟨j, _, rfl⟩ := mem_map.mp hb
          rcases hS (emb i) (emb j) hab hnolone with hiS | hjS
          · exact (mem_sdiff.mp (e.symm i).property).2 hiS
          · exact (mem_sdiff.mp (e.symm j).property).2 hjS)
      rw [card_map, hUcard, ← hH] at htr
      exact hfail htr)

private lemma lone_vertex_cover_ge_k13_66 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : Erdos151.H n = 14)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (S : Finset (Fin n))
    (hS : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ S ∨ v ∈ S) :
    n - 66 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  let W : Finset (Fin n) := univ \ S
  have hWcard : 67 ≤ W.card := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]; omega
  let e : {x : Fin n // x ∈ W} ≃ Fin W.card := W.equivFin
  let emb : Fin W.card ↪ Fin n :=
    ⟨fun i => (e.symm i).val, fun i j hij => e.symm.injective (Subtype.ext hij)⟩
  let G' : SimpleGraph (Fin W.card) :=
    { Adj := fun i j => G.Adj (emb i) (emb j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (emb i) h⟩ }
  obtain ⟨I, hIcard, hItri⟩ := no_k4free_k13 hWcard G'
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
  have htr := transversal_of_free (G := G) (I.map emb)
    (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => by
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hc
      exact hItri i hi j hj k hk ⟨hab, hac, hbc⟩)
    (fun a ha b hb hab => by
      by_contra hnolone
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      obtain ⟨j, _, rfl⟩ := mem_map.mp hb
      rcases hS (emb i) (emb j) hab hnolone with hiS | hjS
      · exact (mem_sdiff.mp (e.symm i).property).2 hiS
      · exact (mem_sdiff.mp (e.symm j).property).2 hjS)
  rw [card_map, hIcard, ← hH] at htr
  exact hfail htr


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



/-- Residual R4.H2.R1.H2 at H(n) <= 12, equipped with the Zero Lone-Codegree Duality
and Bipartite Free-Set Bound. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    ¬ G.CliqueFree 3 →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    3 ≤ Erdos151.H n →
    Erdos151.H n ≤ 12 →
    (∀ v, G.degree v < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ x y : Fin n, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Residual R4.H2.R1.H2 at H(n) = 13, equipped with the Bipartite Free-Set Bound and
the lone-edge vertex-cover bound tau(G_lone) >= n - 58. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    ¬ G.CliqueFree 3 →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    Erdos151.H n = 13 →
    (∀ v, G.degree v < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ x y : Fin n, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 58 ≤ C.card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Residual R4.H2.R1.H2 at H(n) = 14, equipped with the Bipartite Free-Set Bound and
the complete k = 13 lone-edge vertex-cover bound tau(G_lone) >= n - 66. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    ¬ G.CliqueFree 3 →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    Erdos151.H n = 14 →
    (∀ v, G.degree v < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ x y : Fin n, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 66 ≤ C.card) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Residual R4.H2.R1.H2 at H(n) >= 15, equipped with the Bipartite Free-Set Bound and
the all-order Full-Link Peeling + de Caen bound on every lone-edge vertex-cover complement. -/
def H4 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    ¬ G.CliqueFree 3 →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    15 ≤ Erdos151.H n →
    (∀ v, G.degree v < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ x y : Fin n, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      Erdos151.H n ≤ n - C.card →
      let m := n - C.card
      let k := Erdos151.H n - 1
      2 * (m - 1) * (m - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4_H2_R1.H2 := by
  intro h1_goal h2_goal h3_goal h4_goal n G h4 h3 hHasLone hH3 hdeg hfolk htau2 _hdc
  by_contra hfail
  have hdeg' : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n := fun v => by
    rw [filter_adj_card_eq_degree]; exact hdeg v
  have hbip : ∀ x y : Fin n, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n :=
    fun x y hxy S hS hSnolone => lone_bipartite_bound h4 hfail x y hxy S hS hSnolone
  by_cases hH12 : Erdos151.H n ≤ 12
  · exact hfail (h1_goal n G h4 h3 hHasLone hH3 hH12 hdeg hfolk htau2 hbip)
  by_cases hH13 : Erdos151.H n = 13
  · exact hfail (h2_goal n G h4 h3 hHasLone hH13 hdeg hfolk hbip
      (fun C hC => lone_vertex_cover_ge_k12 hH13 h4 hdeg' hfail C hC))
  by_cases hH14 : Erdos151.H n = 14
  · exact hfail (h3_goal n G h4 h3 hHasLone hH14 hdeg hfolk hbip
      (fun C hC => lone_vertex_cover_ge_k13_66 hH14 h4 hdeg' hfail C hC))
  have hH15 : 15 ≤ Erdos151.H n := by omega
  exact hfail (h4_goal n G h4 h3 hHasLone hH15 hdeg hfolk hbip
    (fun C hC hm => lone_cover_bound_all_order (by omega) h4 hdeg' hfail C hC hm))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R4_H2_R1_H2_R1
