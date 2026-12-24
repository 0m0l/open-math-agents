import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1

/-!
All-order Full-Link Peeling + de Caen (1983) + Vertex-Cover Deletion reduction for
Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R2.H2.R1.H4.

We prove unconditionally from first principles (elementary Ramsey upper bounds
R(4,1) = 1, R(4,2) = 4, R(3,3) = 6, R(4,3) = 9, R(3,4) = 9, R(4,4) = 18,
Mantel's theorem, the Full-Link Peeling inequality, and de Caen's 1983
3-uniform hypergraph Turan bound) that for every k >= 11, any K_4-free graph
on m >= k + 1 vertices with maximum degree <= k and triangle-free independence
number <= k satisfies:
  2 * (m - 1) * (m - k) <= k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4)^2 / 2).

At H(n) = 14 (k = 13), this yields m <= 68, unconditionally closing all
no-lone-edge graphs of order n >= 69 and forcing every vertex cover S of the
lone edges to satisfy n - 68 <= S.card. For H(n) >= 15, the exact all-order
inequality is injected on every lone-edge vertex-cover complement.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1_H4_R1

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

private lemma lone_vertex_cover_ge_k13 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : Erdos151.H n = 14)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n)
    (hfail : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n)
    (S : Finset (Fin n))
    (hS : ∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ S ∨ v ∈ S) :
    n - 68 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  set m := n - S.card
  have hm69 : 69 ≤ m := by omega
  have hbound := lone_cover_bound_all_order (by omega) h4 hdeg hfail S hS (by omega)
  simp only [hH] at hbound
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

/-- Threshold H(n) = 14 jump with the lone-edge vertex-cover bound tau(G_lone) >= n - 68. -/
def H1 : Prop :=
  ∀ n, Erdos151.H n = 14 → Erdos151.H (n - 1) < Erdos151.H n →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ S : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ S ∨ v ∈ S) →
      n - 68 ≤ S.card) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

/-- Higher jumps (15 <= H(n)) with the all-order Full-Link Peeling + de Caen bound. -/
def H2 : Prop :=
  ∀ n, 15 ≤ Erdos151.H n → Erdos151.H (n - 1) < Erdos151.H n →
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ S : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ S ∨ v ∈ S) →
      Erdos151.H n ≤ n - S.card →
      let m := n - S.card
      let k := Erdos151.H n - 1
      2 * (m - 1) * (m - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2)) →
    G.cliqueTransversalNumber ≤ n - Erdos151.H n

theorem main : H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1.H4 := by
  intro h14 h15 n hH14 hjump G hG hdeg hcommon
  by_cases hEq : Erdos151.H n = 14
  · by_contra hfail
    exact hfail (h14 n hEq hjump G hG hdeg hcommon
      (fun S hS => lone_vertex_cover_ge_k13 hEq hG hdeg hfail S hS))
  · by_contra hfail
    exact hfail (h15 n (by omega) hjump G hG hdeg hcommon
      (fun S hS hm => lone_cover_bound_all_order (by omega) hG hdeg hfail S hS hm))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R2_H2_R1_H4_R1
