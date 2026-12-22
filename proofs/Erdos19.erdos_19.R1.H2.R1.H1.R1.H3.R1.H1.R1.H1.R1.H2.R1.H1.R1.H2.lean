import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Proof of Erdos19 `n = 21`, `|K| = 67` (`Q.H1.H2.H1.R1.H2`)

We prove `21`-edge-colorability of every `3`-uniform linear hypergraph `K` on `Fin 21` with `|K| = 67`:
1. Peel a maximal `5`-matching `M1` (`exists_maximal_m5_n21`): if `|K1| <= 60`, close via
   `E19N21K6465.close_k20_le60_of_drop`.
2. Otherwise `61 <= |K1| <= 62` and `|D10(K1)| <= 6`. We prove `nu_le_2_r3_card_le_18_u15`
   (`|K'| <= 18` on `<= 15` vertices when `nu(K') <= 2`, via `r3_tbc_le_8_of_no3` and the
   non-star `>= 5` bound) and an active-vertex hitCount bound (`61 -> 37 -> 19`), yielding a
   `5`-matching in `K1` (`exists_m5_n21_ge61`).
3. Choosing a `5`-matching `M2 ⊆ K1` maximizing `|V(M2) ∩ D10(K1)|` leaves `|K2| <= 57` and
   `|D10(K2)| <= 2` (`exists_m5_d10_cov_n21`).
4. Close `K2` on `Fin 19` via `close_k19_le57_deg10_le2`: when `50 <= |K| <= 57` and `|D10| <= 2`,
   we choose `T ∈ K` disjoint from any block containing `D10` (and disjoint from `D10`), so
   every block hitting `T` has a vertex of degree `<= 9` outside `T`, and the `Fin 19`
   Kempe-Bridge + 2-blocker boost engine closes all obstructions.
-/

namespace E19N21K67

open Finset
open scoped Classical

private def U {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 19) (v : Fin n) : Finset (Fin 19) :=
  univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ

private def H {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 19)
    (γ : Fin 19) : Finset (Fin n) :=
  T.filter fun v => γ ∈ U K' c v

private def M {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 19) (γ : Fin 19) :
    Finset (Finset (Fin n)) :=
  K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ

private def Aset {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 19)
    (v : Fin n) : Finset (Fin 19) :=
  univ.filter fun γ => H K' T c γ = {v}

private def Proper19 {n : ℕ} (K : Finset (Finset (Fin n))) (c : {A // A ∈ K} → Fin 19) : Prop :=
  ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma no_free_of_uncolorable {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    (γ : Fin 19) : ¬ ∀ B : {A // A ∈ K.erase T}, c B = γ → Disjoint T B.1 := by
  intro hγ
  apply hfull
  refine ⟨fun A => if h : A.1 = T then γ else c ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
  intro A B hAB hmeet heq
  dsimp only at heq
  by_cases hA : A.1 = T <;> by_cases hB : B.1 = T
  · exact hAB (Subtype.ext (hA.trans hB.symm))
  · rw [dif_pos hA, dif_neg hB] at heq
    exact not_disjoint_iff_nonempty_inter.mpr (hA ▸ hmeet) (hγ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩ heq.symm)
  · rw [dif_neg hA, dif_pos hB] at heq
    have hm' : (T ∩ A.1).Nonempty := by rw [← hB, inter_comm]; exact hmeet
    exact not_disjoint_iff_nonempty_inter.mpr hm' (hγ ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ heq)
  · rw [dif_neg hA, dif_neg hB] at heq
    exact hc ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
      (fun e => hAB (Subtype.ext (by injection e))) hmeet heq

private lemma no_one_move_of_uncolorable {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (unif : ∀ A ∈ K, A.card = 3)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c) :
    ¬ ∃ (α : Fin 19) (B : {A // A ∈ K.erase T}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K.erase T}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin 19, ∀ E : {A // A ∈ K.erase T}, c E = γ → Disjoint B.1 E.1 := by
  rintro ⟨α, B0, hcB0, _, hB0uniq, γ, hγ⟩
  apply hfull
  refine ⟨fun A => if h : A.1 = T then α else if A.1 = B0.1 then γ else c ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
  intro A B hAB hmeet heq
  dsimp only at heq
  by_cases hAT : A.1 = T <;> by_cases hBT : B.1 = T
  · exact hAB (Subtype.ext (hAT.trans hBT.symm))
  · rw [dif_pos hAT, dif_neg hBT] at heq
    by_cases hBB0 : B.1 = B0.1
    · rw [if_pos hBB0] at heq
      have hemp : B0.1 = ∅ := disjoint_self.mp (hγ B0 (hcB0.trans heq))
      have hc3 := unif B0.1 (erase_subset _ _ B0.2); rw [hemp] at hc3; simp at hc3
    · rw [if_neg hBB0] at heq
      exact hBB0 (congrArg Subtype.val (hB0uniq ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩ heq.symm (hAT ▸ hmeet)))
  · rw [dif_neg hAT, dif_pos hBT] at heq
    by_cases hAB0 : A.1 = B0.1
    · rw [if_pos hAB0] at heq
      have hemp : B0.1 = ∅ := disjoint_self.mp (hγ B0 (hcB0.trans heq.symm))
      have hc3 := unif B0.1 (erase_subset _ _ B0.2); rw [hemp] at hc3; simp at hc3
    · rw [if_neg hAB0] at heq
      have hm' : (T ∩ A.1).Nonempty := by rw [← hBT, inter_comm]; exact hmeet
      exact hAB0 (congrArg Subtype.val (hB0uniq ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ heq hm'))
  · rw [dif_neg hAT, dif_neg hBT] at heq
    by_cases hAB0 : A.1 = B0.1 <;> by_cases hBB0 : B.1 = B0.1
    · exact hAB (Subtype.ext (hAB0.trans hBB0.symm))
    · rw [if_pos hAB0, if_neg hBB0] at heq
      exact not_disjoint_iff_nonempty_inter.mpr (hAB0 ▸ hmeet)
        (hγ ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩ heq.symm)
    · rw [if_neg hAB0, if_pos hBB0] at heq
      have hm' : (B0.1 ∩ A.1).Nonempty := by rw [← hBB0, inter_comm]; exact hmeet
      exact not_disjoint_iff_nonempty_inter.mpr hm' (hγ ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ heq)
    · rw [if_neg hAB0, if_neg hBB0] at heq
      exact hc ⟨A.1, mem_erase.mpr ⟨hAT, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩
        (fun e => hAB (Subtype.ext (by injection e))) hmeet heq

private lemma M_pairwiseDisjoint {n : ℕ} {K' : Finset (Finset (Fin n))}
    {c : {A // A ∈ K'} → Fin 19} (hc : Proper19 K' c) (γ : Fin 19) :
    (M K' c γ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro E₁ h1 E₂ h2 hne
  obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1
  obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2
  by_contra hnd
  exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
    (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)

private lemma U_card_eq {n : ℕ} {K' : Finset (Finset (Fin n))}
    {c : {A // A ∈ K'} → Fin 19} (hc : Proper19 K' c) (v : Fin n) :
    (U K' c v).card = (K'.filter fun B => v ∈ B).card := by
  let inc : Finset {A // A ∈ K'} := univ.filter fun B => v ∈ B.1
  have hinc_c : inc.card = (K'.filter fun B => v ∈ B).card := by
    refine card_bij (fun B _ => B.1) (fun B hB => mem_filter.mpr ⟨B.2, (mem_filter.mp hB).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
  rw [← hinc_c]
  have hU_img : U K' c v = inc.image c := by
    ext γ; simp only [U, inc, mem_filter, mem_univ, true_and, mem_image]
  rw [hU_img, card_image_of_injOn]
  intro B₁ h1 B₂ h2 heq
  by_contra hne
  exact hc B₁ B₂ hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq

private lemma deg_avoid_T_le_9 {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    {v : Fin n} (hvT : v ∈ T) :
    ((K.erase T).filter fun B => v ∈ B).card ≤ 9 := by
  have heq : (K.erase T).filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
    ext B; simp only [mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
  have := hdeg10 v; omega

private lemma H_nonempty {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c) (γ : Fin 19) :
    (H (K.erase T) T c γ).Nonempty := by
  by_contra hne
  apply no_free_of_uncolorable hfull hc γ
  intro B hcB
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩

private lemma H_card_le_M_card {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {c : {A // A ∈ K.erase T} → Fin 19} (γ : Fin 19) :
    (H (K.erase T) T c γ).card ≤ (M (K.erase T) c γ).card := by
  have hex : ∀ v : {x // x ∈ H (K.erase T) T c γ}, ∃ B ∈ M (K.erase T) c γ, v.1 ∈ B := fun v => by
    obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp (mem_filter.mp v.2).2).2
    exact ⟨B.1, mem_filter.mpr ⟨B.2, B.2, hcB⟩, hvB⟩
  choose f hfM hvf using hex
  have hinj : Function.Injective (fun v : {x // x ∈ H (K.erase T) T c γ} =>
      (⟨f v, hfM v⟩ : {B // B ∈ M (K.erase T) c γ})) := by
    intro u v heq; by_contra hne
    have hfeq : f u = f v := congrArg Subtype.val heq
    have hfK' : f u ∈ K.erase T := (mem_filter.mp (hfM u)).1
    have hsub : ({u.1, v.1} : Finset (Fin n)) ⊆ f u ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvf u, (mem_filter.mp u.2).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfeq ▸ hvf v, (mem_filter.mp v.2).1⟩))
    have hle := (card_le_card hsub).trans (linear (f u) (erase_subset _ _ hfK') T hTK (mem_erase.mp hfK').1)
    rw [card_pair (fun e => hne (Subtype.ext e))] at hle; omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

private lemma one_move_bound {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    (γ : Fin 19) {v : Fin n} (hvT : v ∈ T) (hγv : γ ∉ U (K.erase T) c v) :
    (Aset (K.erase T) T c v).card + (H (K.erase T) T c γ).card ≤ 3 * (M (K.erase T) c γ).card := by
  let K' := K.erase T
  have hbiU_card : ((M K' c γ).biUnion id).card = 3 * (M K' c γ).card := by
    rw [card_biUnion (M_pairwiseDisjoint hc γ)]
    calc ∑ E ∈ M K' c γ, E.card = ∑ _E ∈ M K' c γ, 3 :=
          sum_congr rfl fun E hE => unif E (erase_subset _ _ (mem_filter.mp hE).1)
      _ = 3 * (M K' c γ).card := by rw [sum_const, smul_eq_mul, mul_comm]
  let W := ((M K' c γ).biUnion id) \ T
  have hbiU_inter : ((M K' c γ).biUnion id) ∩ T = H K' T c γ := by
    ext u; simp only [mem_inter, mem_biUnion, id_eq, H, U, M, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨E, ⟨hEK', _, hcE⟩, huE⟩, huT⟩; exact ⟨huT, ⟨E, hEK'⟩, huE, hcE⟩
    · rintro ⟨huT, E, huE, hcE⟩; exact ⟨⟨E.1, ⟨E.2, E.2, hcE⟩, huE⟩, huT⟩
  have hW_card : W.card + (H K' T c γ).card = 3 * (M K' c γ).card := by
    have h1' : W.card = ((M K' c γ).biUnion id).card - (((M K' c γ).biUnion id) ∩ T).card := by
      dsimp only [W]; rw [← sdiff_inter_self_left, card_sdiff_of_subset inter_subset_left]
    rw [h1', hbiU_inter, hbiU_card]
    have hHM : (H K' T c γ).card ≤ (M K' c γ).card := H_card_le_M_card hTK linear (c := c) γ
    omega
  have hex_hit : ∀ α : {x // x ∈ Aset K' T c v}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ v ∈ B.1 ∧ ∃ w ∈ W, w ∈ B.1 ∧ w ≠ v := by
    intro α
    have hHα : H K' T c α.1 = {v} := (mem_filter.mp α.2).2
    have hvH : v ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self v
    have hαU : α.1 ∈ U K' c v := (mem_filter.mp hvH).2
    obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp hαU).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα] at huH
      have huv : u = v := mem_singleton.mp huH
      by_contra hne
      exact hc E B hne ⟨v, mem_inter.mpr ⟨huv ▸ (mem_inter.mp hu).2, hvB⟩⟩ (hcE.trans hcB.symm)
    have hnotfree : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨v, mem_inter.mpr ⟨hvT, hvB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnotfree
    obtain ⟨E, hcE, hnd⟩ := hnotfree
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hwv : w ≠ v := fun heq => hγv (mem_filter.mpr ⟨mem_univ _, E, heq ▸ hwE, hcE⟩)
    have hwT : w ∉ T := fun hmem => by
      have hsub : ({v, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvB, hvT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hmem⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwv.symm] at hle; omega
    exact ⟨B, hcB, hvB, w, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hwE⟩, hwT⟩, hwB, hwv⟩
  choose B_of hBc hBv w_of hwW hwB hwv using hex_hit
  have hwinj : Function.Injective (fun α : {x // x ∈ Aset K' T c v} => (⟨w_of α, hwW α⟩ : {x // x ∈ W})) := by
    intro α₁ α₂ heq; by_contra hne
    have hweq : w_of α₁ = w_of α₂ := congrArg Subtype.val heq
    have hBne : (B_of α₁).1 ≠ (B_of α₂).1 := fun e =>
      hne (Subtype.ext ((hBc α₁).symm.trans (by rw [Subtype.ext e]; exact hBc α₂)))
    have hsub : ({v, w_of α₁} : Finset (Fin n)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
      insert_subset (mem_inter.mpr ⟨hBv α₁, hBv α₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
    rw [card_pair (hwv α₁).symm] at hle; omega
  have hcard_le := Fintype.card_le_of_injective _ hwinj
  simp only [Fintype.card_coe] at hcard_le
  change (Aset K' T c v).card + (H K' T c γ).card ≤ 3 * (M K' c γ).card
  omega

set_option maxHeartbeats 1600000 in
private lemma kempe_bridge_bound {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (_hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 19} (hαA : α ∈ Aset (K.erase T) T c vi) :
    (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi).card ≤
      4 + 6 * ((M (K.erase T) c α).card - 1) := by
  let K' := K.erase T
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hHα : H K' T c α = {vi} := (mem_filter.mp hαA).2
  have hviH : vi ∈ H K' T c α := by rw [hHα]; exact mem_singleton_self vi
  have hαU : α ∈ U K' c vi := (mem_filter.mp hviH).2
  obtain ⟨Bα, hviBα, hcBα⟩ := (mem_filter.mp hαU).2
  have hBα_uniq : ∀ E : {A // A ∈ K'}, c E = α → (T ∩ E.1).Nonempty → E = Bα := by
    intro E hcE ⟨u, hu⟩
    have huH : u ∈ H K' T c α := mem_filter.mpr
      ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
    rw [hHα] at huH
    have huvi : u = vi := mem_singleton.mp huH
    by_contra hne
    exact hc E Bα hne ⟨vi, mem_inter.mpr ⟨huvi ▸ (mem_inter.mp hu).2, hviBα⟩⟩ (hcE.trans hcBα.symm)
  let Bα_out : Finset (Fin n) := Bα.1.erase vi
  have hBα_out_card : Bα_out.card = 2 := by
    rw [card_erase_of_mem hviBα, unif Bα.1 (erase_subset _ _ Bα.2)]
  have hBα_out_notT : ∀ u ∈ Bα_out, u ∉ T := by
    intro u hu huT
    have hne : u ≠ vi := (mem_erase.mp hu).1
    have hsub : ({vi, u} : Finset (Fin n)) ⊆ Bα.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hviBα, hviT⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bα.1 (erase_subset _ _ Bα.2) T hTK (mem_erase.mp Bα.2).1)
    rw [card_pair hne.symm] at hle; omega
  let Rα : Finset (Finset (Fin n)) := (M K' c α).erase Bα.1
  have hBαM : Bα.1 ∈ M K' c α := mem_filter.mpr ⟨Bα.2, Bα.2, hcBα⟩
  have hRα_card : Rα.card = (M K' c α).card - 1 := card_erase_of_mem hBαM
  let VR : Finset (Fin n) := Rα.biUnion id
  have hRα_pw : (Rα : Set (Finset (Fin n))).PairwiseDisjoint id :=
    (M_pairwiseDisjoint hc α).subset (erase_subset _ _)
  have hVR_card : VR.card = 3 * ((M K' c α).card - 1) := by
    rw [card_biUnion hRα_pw, ← hRα_card]
    calc ∑ E ∈ Rα, E.card = ∑ _E ∈ Rα, 3 := sum_congr rfl fun E hE =>
          unif E (erase_subset _ _ (mem_filter.mp (erase_subset _ _ hE)).1)
      _ = 3 * Rα.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdisj_out_VR : Disjoint Bα_out VR := by
    refine disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨E, hER, huE⟩ := mem_biUnion.mp hu2
    exact disjoint_left.mp (M_pairwiseDisjoint hc α (erase_subset _ _ hER) hBαM (mem_erase.mp hER).1)
      huE (mem_erase.mp hu1).2
  let Copp : Finset (Fin 19) := univ.filter fun γ => γ ∉ U K' c vi
  have hdich : ∀ γ ∈ Copp,
      (∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1) ∨
      (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ w ∈ E.1) := by
    intro γ hγ
    have hγU : γ ∉ U K' c vi := (mem_filter.mp hγ).2
    have hγα : γ ≠ α := fun h => hγU (h ▸ hαU)
    let kstep : {A // A ∈ K'} → {A // A ∈ K'} → Prop := fun E₁ E₂ =>
      (c E₁ = α ∨ c E₁ = γ) ∧ (c E₂ = α ∨ c E₂ = γ) ∧ (E₁.1 ∩ E₂.1).Nonempty
    let kreach := Relation.ReflTransGen kstep
    have hkreach_col : ∀ E, kreach Bα E → c E = α ∨ c E = γ := by
      intro E hr; induction hr with
      | refl => exact Or.inl hcBα
      | tail _ hst _ => exact hst.2.1
    have hexBγ : ∃ Bγ : {A // A ∈ K'}, c Bγ = γ ∧ (T ∩ Bγ.1).Nonempty ∧ kreach Bα Bγ := by
      by_contra hno; push Not at hno
      let c' : {A // A ∈ K'} → Fin 19 := fun E =>
        if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
      have hc' : Proper19 K' c' := by
        intro E₁ E₂ hne hmeet heq
        dsimp only [c'] at heq
        by_cases hr1 : kreach Bα E₁ <;> by_cases hr2 : kreach Bα E₂
        · rw [if_pos hr1, if_pos hr2] at heq
          rcases hkreach_col E₁ hr1 with h1' | h1' <;> rcases hkreach_col E₂ hr2 with h2' | h2'
          · exact hc E₁ E₂ hne hmeet (h1'.trans h2'.symm)
          · rw [if_pos h1', if_neg (fun h => hγα (h2'.symm.trans h)), if_pos h2'] at heq; exact hγα heq
          · rw [if_neg (fun h => hγα (h1'.symm.trans h)), if_pos h1', if_pos h2'] at heq; exact hγα heq.symm
          · exact hc E₁ E₂ hne hmeet (h1'.trans h2'.symm)
        · rw [if_pos hr1, if_neg hr2] at heq
          have hc2 : c E₂ = α ∨ c E₂ = γ := by
            rcases hkreach_col E₁ hr1 with h1' | h1'
            · rw [if_pos h1'] at heq; exact Or.inr heq.symm
            · rw [if_neg (fun h => hγα (h1'.symm.trans h)), if_pos h1'] at heq; exact Or.inl heq.symm
          exact hr2 (hr1.tail ⟨hkreach_col E₁ hr1, hc2, hmeet⟩)
        · rw [if_neg hr1, if_pos hr2] at heq
          have hc1 : c E₁ = α ∨ c E₁ = γ := by
            rcases hkreach_col E₂ hr2 with h2' | h2'
            · rw [if_pos h2'] at heq; exact Or.inr heq
            · rw [if_neg (fun h => hγα (h2'.symm.trans h)), if_pos h2'] at heq; exact Or.inl heq
          exact hr1 (hr2.tail ⟨hkreach_col E₂ hr2, hc1, by rw [inter_comm]; exact hmeet⟩)
        · rw [if_neg hr1, if_neg hr2] at heq; exact hc E₁ E₂ hne hmeet heq
      apply no_free_of_uncolorable hfull hc' α
      intro E hcE
      dsimp only [c'] at hcE
      by_contra hnd
      have hmeet := not_disjoint_iff_nonempty_inter.mp hnd
      by_cases hr : kreach Bα E
      · rw [if_pos hr] at hcE
        rcases hkreach_col E hr with h1' | h1'
        · rw [if_pos h1'] at hcE; exact hγα hcE
        · exact hno E h1' hmeet hr
      · rw [if_neg hr] at hcE
        exact hr ((hBα_uniq E hcE hmeet) ▸ Relation.ReflTransGen.refl)
    obtain ⟨Bγ, hcBγ, hTBγ, hreach⟩ := hexBγ
    let P : {A // A ∈ K'} → Prop := fun E =>
      E = Bα ∨ (c E = γ ∧ ∃ u ∈ Bα_out, u ∈ E.1) ∨
      (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ X : {A // A ∈ K'}, c X = γ ∧ u ∈ X.1 ∧ w ∈ X.1)
    have hP_all : ∀ E, kreach Bα E → P E := by
      intro E hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail E₁ E₂ _ hst ih =>
        rcases ih with hE1_eq | ⟨hc1, u, hu_out, hu1⟩ | hbr
        · rw [hE1_eq] at hst
          rcases hst.2.1 with hc2 | hc2
          · by_cases hEq : E₂ = Bα
            · exact Or.inl hEq
            · exact (hc E₂ Bα hEq (by rw [inter_comm]; exact hst.2.2) (hc2.trans hcBα.symm)).elim
          · obtain ⟨u, hu⟩ := hst.2.2
            have huvi : u ≠ vi := fun heq => hγU (mem_filter.mpr ⟨mem_univ _, E₂, heq ▸ (mem_inter.mp hu).2, hc2⟩)
            exact Or.inr (Or.inl ⟨hc2, u, mem_erase.mpr ⟨huvi, (mem_inter.mp hu).1⟩, (mem_inter.mp hu).2⟩)
        · rcases hst.2.1 with hc2 | hc2
          · by_cases hEq : E₂ = Bα
            · exact Or.inl hEq
            · refine Or.inr (Or.inr ⟨u, hu_out, ?_⟩)
              obtain ⟨w, hw⟩ := hst.2.2
              have h2R : E₂.1 ∈ Rα :=
                mem_erase.mpr ⟨fun e => hEq (Subtype.ext e), mem_filter.mpr ⟨E₂.2, E₂.2, hc2⟩⟩
              exact ⟨w, mem_biUnion.mpr ⟨E₂.1, h2R, (mem_inter.mp hw).2⟩, E₁, hc1, hu1, (mem_inter.mp hw).1⟩
          · by_cases hEq : E₁ = E₂
            · subst hEq; exact Or.inr (Or.inl ⟨hc1, u, hu_out, hu1⟩)
            · exact (hc E₁ E₂ hEq hst.2.2 (hc1.trans hc2.symm)).elim
        · exact Or.inr (Or.inr hbr)
    rcases hP_all Bγ hreach with hEq | ⟨_, u, hu_out, huBγ⟩ | hbr
    · exact (hγα (hcBγ.symm.trans (by rw [hEq]; exact hcBα))).elim
    · left
      obtain ⟨z, hz⟩ := hTBγ
      have hzT : z ∈ T := (mem_inter.mp hz).1
      have hzB : z ∈ Bγ.1 := (mem_inter.mp hz).2
      have hzvi : z ≠ vi := fun heq => hγU (mem_filter.mpr ⟨mem_univ _, Bγ, heq ▸ hzB, hcBγ⟩)
      rw [hT3] at hzT; simp only [mem_insert, mem_singleton] at hzT
      rcases hzT with rfl | rfl | rfl
      · exact (hzvi rfl).elim
      · exact ⟨u, hu_out, true, Bγ, hcBγ, huBγ, hzB⟩
      · exact ⟨u, hu_out, false, Bγ, hcBγ, huBγ, hzB⟩
    · exact Or.inr hbr
  let C1 := Copp.filter fun γ =>
    ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1
  let C2 := Copp \ C1
  have hC1_le : C1.card ≤ 4 := by
    have hex1 : ∀ γ : {x // x ∈ C1}, ∃ p : {x // x ∈ Bα_out} × Bool,
        ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ (if p.2 then vj else vk) ∈ E.1 := fun γ => by
      obtain ⟨u, hu, b, E, hcE, huE, hbE⟩ := (mem_filter.mp γ.2).2
      exact ⟨(⟨u, hu⟩, b), E, hcE, huE, hbE⟩
    choose f E1 hEc1 hEu1 hEb1 using hex1
    have hinj1 : Function.Injective f := by
      intro γ₁ γ₂ heq; by_contra hne
      have hEne : (E1 γ₁).1 ≠ (E1 γ₂).1 := fun e =>
        hne (Subtype.ext ((hEc1 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc1 γ₂)))
      let z := if (f γ₁).2 then vj else vk
      have hzT : z ∈ T := by dsimp only [z]; cases (f γ₁).2 <;> rw [hT3] <;> simp
      have huz : (f γ₁).1.1 ≠ z := fun h => hBα_out_notT (f γ₁).1.1 (f γ₁).1.2 (h ▸ hzT)
      have hu2 : (f γ₁).1.1 ∈ (E1 γ₂).1 := by rw [heq]; exact hEu1 γ₂
      have hz2 : z ∈ (E1 γ₂).1 := by dsimp only [z]; rw [heq]; exact hEb1 γ₂
      have hsub : ({(f γ₁).1.1, z} : Finset (Fin n)) ⊆ (E1 γ₁).1 ∩ (E1 γ₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEu1 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEb1 γ₁, hz2⟩))
      have hle := (card_le_card hsub).trans
        (linear (E1 γ₁).1 (erase_subset _ _ (E1 γ₁).2) (E1 γ₂).1 (erase_subset _ _ (E1 γ₂).2) hEne)
      rw [card_pair huz] at hle; omega
    have hc1 := Fintype.card_le_of_injective f hinj1
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc1
    rw [hBα_out_card] at hc1; omega
  have hC2_le : C2.card ≤ 6 * ((M K' c α).card - 1) := by
    have hex2 : ∀ γ : {x // x ∈ C2}, ∃ p : {x // x ∈ Bα_out} × {x // x ∈ VR},
        ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ p.2.1 ∈ E.1 := fun γ => by
      have hmem := mem_sdiff.mp γ.2
      rcases hdich γ.1 hmem.1 with h1' | ⟨u, hu, w, hw, E, hcE, huE, hwE⟩
      · exact (hmem.2 (mem_filter.mpr ⟨hmem.1, h1'⟩)).elim
      · exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), E, hcE, huE, hwE⟩
    choose g E2 hEc2 hEu2 hEw2 using hex2
    have hinj2 : Function.Injective g := by
      intro γ₁ γ₂ heq; by_contra hne
      have hEne : (E2 γ₁).1 ≠ (E2 γ₂).1 := fun e =>
        hne (Subtype.ext ((hEc2 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc2 γ₂)))
      have huw : (g γ₁).1.1 ≠ (g γ₁).2.1 := fun h =>
        disjoint_left.mp hdisj_out_VR (g γ₁).1.2 (h ▸ (g γ₁).2.2)
      have hu2 : (g γ₁).1.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEu2 γ₂
      have hw2 : (g γ₁).2.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEw2 γ₂
      have hsub : ({(g γ₁).1.1, (g γ₁).2.1} : Finset (Fin n)) ⊆ (E2 γ₁).1 ∩ (E2 γ₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEu2 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEw2 γ₁, hw2⟩))
      have hle := (card_le_card hsub).trans
        (linear (E2 γ₁).1 (erase_subset _ _ (E2 γ₁).2) (E2 γ₂).1 (erase_subset _ _ (E2 γ₂).2) hEne)
      rw [card_pair huw] at hle; omega
    have hc2 := Fintype.card_le_of_injective g hinj2
    simp only [Fintype.card_prod, Fintype.card_coe] at hc2
    rw [hBα_out_card, hVR_card] at hc2; omega
  have hCopp_card : Copp.card = C1.card + C2.card := by
    have hcs := card_sdiff_add_card_eq_card (filter_subset (fun γ =>
      ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1) Copp)
    change C2.card + C1.card = Copp.card at hcs
    omega
  change Copp.card ≤ 4 + 6 * ((M K' c α).card - 1)
  omega

private lemma triple_swap12 {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {b, a, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap23 {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {a, c, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot2 {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {c, a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rev {n : ℕ} {a b c : Fin n} : ({a, b, c} : Finset (Fin n)) = {c, b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma pair_swap {α : Type*} [DecidableEq α] {a b : α} : ({a, b} : Finset α) = {b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma singleton_card_ge_3 {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hdeg9_vi : (K.filter fun B => vi ∈ B).card ≤ 9)
    (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 19} (hαA : α ∈ Aset (K.erase T) T c vi) :
    3 ≤ (M (K.erase T) c α).card := by
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hU8 : (U (K.erase T) c vi).card ≤ 8 := by
    rw [U_card_eq hc vi]
    have heq : (K.erase T).filter (fun B => vi ∈ B) = (K.filter fun B => vi ∈ B).erase T := by
      ext B; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hviT⟩)]; omega
  have hcomp : 11 ≤ (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi).card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U (K.erase T) c vi) = univ \ U (K.erase T) c vi := by
      ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hkb := kempe_bridge_bound hTK unif linear hfull hc hvij hvik hvjk hT3 hαA
  have hpos : 1 ≤ (M (K.erase T) c α).card := by
    have h1 := H_card_le_M_card hTK linear (c := c) α
    rw [(mem_filter.mp hαA).2, card_singleton] at h1; exact h1
  omega

set_option maxHeartbeats 1600000 in
private lemma two_blocker_kempe_transfer {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hdeg9_vi : (K.filter fun B => vi ∈ B).card ≤ 9) (hdeg9_vk : (K.filter fun B => vk ∈ B).card ≤ 9)
    (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    {β : Fin 19} (hβvj : β ∉ U (K.erase T) c vj)
    (hno1 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1))
    (hno2 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (E.1 ∩ Bk.1.erase vk).Nonempty) :
    ((M (K.erase T) c β).filter fun E => (E ∩ Bj.1.erase vj).Nonempty).card = 2 ∧
    (β ∈ Aset (K.erase T) T c vi → (Aset (K.erase T) T c vk).card + 6 ≤ 3 * (M (K.erase T) c β).card) := by
  let K' := K.erase T
  let P := Bj.1.erase vj
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  have hγU_vj : γ ∈ U K' c vj := mem_filter.mpr ⟨mem_univ _, Bj, hvjBj, hcBj⟩
  have hβneγ : β ≠ γ := fun h => hβvj (h ▸ hγU_vj)
  have hBj_notT : ∀ z ∈ T, z ∈ Bj.1 → z = vj := by
    intro z hzT hzBj; by_contra hne
    have hsub : ({vj, z} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBj, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hBk_notT : ∀ z ∈ T, z ∈ Bk.1 → z = vk := by
    intro z hzT hzBk; by_contra hne
    have hsub : ({vk, z} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBk, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hPcard : P.card = 2 := by rw [card_erase_of_mem hvjBj, unif Bj.1 (erase_subset _ _ Bj.2)]
  let c' : {A // A ∈ K'} → Fin 19 := fun E =>
    if E = Bj then β else if c E = β ∧ (E.1 ∩ P).Nonempty then γ else c E
  have hCβ_disj_Bk : ∀ E : {A // A ∈ K'}, c E = β → (E.1 ∩ P).Nonempty → Disjoint E.1 Bk.1 := by
    intro E hcE hEP
    refine disjoint_left.mpr fun w hwE hwBk => ?_
    by_cases hwvk : w = vk
    · exact hno1 ⟨E, hcE, hEP, Or.inr (hwvk ▸ hwE)⟩
    · exact hno2 ⟨E, hcE, hEP, ⟨w, mem_inter.mpr ⟨hwE, mem_erase.mpr ⟨hwvk, hwBk⟩⟩⟩⟩
  have hc' : Proper19 K' c' := by
    intro E₁ E₂ hne hmeet heq
    dsimp only [c'] at heq
    by_cases h1j : E₁ = Bj <;> by_cases h2j : E₂ = Bj
    · exact hne (h1j.trans h2j.symm)
    · rw [if_pos h1j, if_neg h2j] at heq
      by_cases h2c : c E₂ = β ∧ (E₂.1 ∩ P).Nonempty
      · rw [if_pos h2c] at heq; exact hβneγ heq
      · rw [if_neg h2c] at heq
        apply h2c; refine ⟨heq.symm, ?_⟩
        obtain ⟨w, hw⟩ := hmeet
        have hwBj : w ∈ Bj.1 := h1j ▸ (mem_inter.mp hw).1
        have hw2 : w ∈ E₂.1 := (mem_inter.mp hw).2
        have hwvj : w ≠ vj := fun h => hβvj (mem_filter.mpr ⟨mem_univ _, E₂, h ▸ hw2, heq.symm⟩)
        exact ⟨w, mem_inter.mpr ⟨hw2, mem_erase.mpr ⟨hwvj, hwBj⟩⟩⟩
    · rw [if_neg h1j, if_pos h2j] at heq
      by_cases h1c : c E₁ = β ∧ (E₁.1 ∩ P).Nonempty
      · rw [if_pos h1c] at heq; exact hβneγ heq.symm
      · rw [if_neg h1c] at heq
        apply h1c; refine ⟨heq, ?_⟩
        obtain ⟨w, hw⟩ := hmeet
        have hw1 : w ∈ E₁.1 := (mem_inter.mp hw).1
        have hwBj : w ∈ Bj.1 := h2j ▸ (mem_inter.mp hw).2
        have hwvj : w ≠ vj := fun h => hβvj (mem_filter.mpr ⟨mem_univ _, E₁, h ▸ hw1, heq⟩)
        exact ⟨w, mem_inter.mpr ⟨hw1, mem_erase.mpr ⟨hwvj, hwBj⟩⟩⟩
    · rw [if_neg h1j, if_neg h2j] at heq
      by_cases h1c : c E₁ = β ∧ (E₁.1 ∩ P).Nonempty <;> by_cases h2c : c E₂ = β ∧ (E₂.1 ∩ P).Nonempty
      · exact hc E₁ E₂ hne hmeet (h1c.1.trans h2c.1.symm)
      · rw [if_pos h1c, if_neg h2c] at heq
        have h2M : E₂.1 ∈ M K' c γ := mem_filter.mpr ⟨E₂.2, E₂.2, heq.symm⟩
        rw [hMγ, mem_insert, mem_singleton] at h2M
        rcases h2M with hEq | hEq
        · exact h2j (Subtype.ext hEq)
        · exact not_disjoint_iff_nonempty_inter.mpr (hEq ▸ hmeet) (hCβ_disj_Bk E₁ h1c.1 h1c.2)
      · rw [if_neg h1c, if_pos h2c] at heq
        have h1M : E₁.1 ∈ M K' c γ := mem_filter.mpr ⟨E₁.2, E₁.2, heq⟩
        rw [hMγ, mem_insert, mem_singleton] at h1M
        rcases h1M with hEq | hEq
        · exact h1j (Subtype.ext hEq)
        · exact not_disjoint_iff_nonempty_inter.mpr
            (by rw [inter_comm]; exact hEq ▸ hmeet) (hCβ_disj_Bk E₂ h2c.1 h2c.2)
      · rw [if_neg h1c, if_neg h2c] at heq; exact hc E₁ E₂ hne hmeet heq
  let S_hit := (M K' c β).filter fun E => (E ∩ P).Nonempty
  have hBk_not_Shit : Bk.1 ∉ S_hit := by
    intro hmem
    obtain ⟨_, _, hcB⟩ := mem_filter.mp (mem_filter.mp hmem).1
    exact hβneγ (hcB.symm.trans hcBk)
  have hM'γ : M K' c' γ = insert Bk.1 S_hit := by
    ext E; simp only [M, S_hit, mem_filter, mem_insert]
    constructor
    · rintro ⟨hEK', _, hcE'⟩
      dsimp only [c'] at hcE'
      by_cases hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) = Bj
      · rw [if_pos hEj] at hcE'; exact (hβneγ hcE').elim
      · rw [if_neg hEj] at hcE'
        by_cases hEc : c ⟨E, hEK'⟩ = β ∧ (E ∩ P).Nonempty
        · exact Or.inr ⟨⟨hEK', hEK', hEc.1⟩, hEc.2⟩
        · rw [if_neg hEc] at hcE'
          have hEM : E ∈ M K' c γ := mem_filter.mpr ⟨hEK', hEK', hcE'⟩
          rw [hMγ, mem_insert, mem_singleton] at hEM
          rcases hEM with hEq | hEq
          · exact (hEj (Subtype.ext hEq)).elim
          · exact Or.inl hEq
    · rintro (rfl | ⟨⟨hEK', _, hcE⟩, hEP⟩)
      · refine ⟨Bk.2, Bk.2, ?_⟩
        dsimp only [c']; rw [if_neg hBj_ne_Bk.symm, if_neg (fun h => hβneγ (h.1.symm.trans hcBk))]; exact hcBk
      · refine ⟨hEK', hEK', ?_⟩
        have hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) ≠ Bj := fun h => hβneγ (hcE.symm.trans (by rw [h]; exact hcBj))
        dsimp only [c']; rw [if_neg hEj, if_pos ⟨hcE, hEP⟩]
  have hH'γ : H K' T c' γ = {vk} := by
    ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨huT, E, huE, hcE'⟩
      have hEM : E.1 ∈ M K' c' γ := mem_filter.mpr ⟨E.2, E.2, hcE'⟩
      rw [hM'γ, mem_insert] at hEM
      rcases hEM with hEq | hmem
      · exact hBk_notT u huT (hEq ▸ huE)
      · obtain ⟨h1M, hEP⟩ := mem_filter.mp hmem
        obtain ⟨_, _, hcE⟩ := mem_filter.mp h1M
        rw [hT3] at huT; simp only [mem_insert, mem_singleton] at huT
        rcases huT with rfl | rfl | rfl
        · exact (hno1 ⟨E, hcE, hEP, Or.inl huE⟩).elim
        · exact (hβvj (mem_filter.mpr ⟨mem_univ _, E, huE, hcE⟩)).elim
        · exact (hno1 ⟨E, hcE, hEP, Or.inr huE⟩).elim
    · rintro rfl
      refine ⟨hvkT, Bk, hvkBk, ?_⟩
      dsimp only [c']; rw [if_neg hBj_ne_Bk.symm, if_neg (fun h => hβneγ (h.1.symm.trans hcBk))]; exact hcBk
  have hγA' : γ ∈ Aset K' T c' vk := mem_filter.mpr ⟨mem_univ _, hH'γ⟩
  have hM'γ_ge3 : 3 ≤ (M K' c' γ).card :=
    singleton_card_ge_3 hTK unif linear hfull hc' hdeg9_vk hvjk.symm hvik.symm hvij.symm
      (hT3.trans triple_rev) hγA'
  have hShit_le2 : S_hit.card ≤ 2 := by
    have hex : ∀ E : {X // X ∈ S_hit}, ∃ w : {x // x ∈ P}, w.1 ∈ E.1 := fun E => by
      obtain ⟨w, hw⟩ := (mem_filter.mp E.2).2
      exact ⟨⟨w, (mem_inter.mp hw).2⟩, (mem_inter.mp hw).1⟩
    choose f hfE using hex
    have hinj : Function.Injective f := by
      intro E₁ E₂ heq; by_contra hne
      have hdisj := M_pairwiseDisjoint hc β (mem_filter.mp E₁.2).1 (mem_filter.mp E₂.2).1
        (fun e => hne (Subtype.ext e))
      exact disjoint_left.mp hdisj (hfE E₁) (heq ▸ hfE E₂)
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe] at hle; rw [hPcard] at hle; exact hle
  have hShit_eq2 : S_hit.card = 2 := by
    rw [hM'γ, card_insert_of_notMem hBk_not_Shit] at hM'γ_ge3; omega
  refine ⟨hShit_eq2, ?_⟩
  intro hβAi
  have hHβ : H K' T c β = {vi} := (mem_filter.mp hβAi).2
  have hβM_ge3 : 3 ≤ (M K' c β).card :=
    singleton_card_ge_3 hTK unif linear hfull hc hdeg9_vi hvij hvik hvjk hT3 hβAi
  have hBj_not_Mβ : Bj.1 ∉ M K' c β := by
    intro hmem; obtain ⟨_, _, hcB⟩ := mem_filter.mp hmem; exact hβneγ (hcB.symm.trans hcBj)
  have hM'β : M K' c' β = insert Bj.1 ((M K' c β) \ S_hit) := by
    ext E; simp only [M, S_hit, mem_filter, mem_insert, mem_sdiff]
    constructor
    · rintro ⟨hEK', _, hcE'⟩
      dsimp only [c'] at hcE'
      by_cases hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) = Bj
      · exact Or.inl (congrArg Subtype.val hEj)
      · rw [if_neg hEj] at hcE'
        by_cases hEc : c ⟨E, hEK'⟩ = β ∧ (E ∩ P).Nonempty
        · rw [if_pos hEc] at hcE'; exact (hβneγ hcE'.symm).elim
        · rw [if_neg hEc] at hcE'
          refine Or.inr ⟨⟨hEK', hEK', hcE'⟩, fun h => hEc ⟨hcE', h.2⟩⟩
    · rintro (rfl | ⟨⟨hEK', _, hcE⟩, hnot⟩)
      · refine ⟨Bj.2, Bj.2, ?_⟩; dsimp only [c']; rw [if_pos rfl]
      · refine ⟨hEK', hEK', ?_⟩
        have hEj : (⟨E, hEK'⟩ : {A // A ∈ K'}) ≠ Bj := fun h => hβneγ (hcE.symm.trans (by rw [h]; exact hcBj))
        dsimp only [c']; rw [if_neg hEj, if_neg (fun h => hnot ⟨⟨hEK', hEK', hcE⟩, h.2⟩)]; exact hcE
  have hM'β_card : (M K' c' β).card = (M K' c β).card - 1 := by
    have hnot : Bj.1 ∉ (M K' c β) \ S_hit := fun h => hBj_not_Mβ (mem_sdiff.mp h).1
    rw [hM'β, card_insert_of_notMem hnot, card_sdiff_of_subset (filter_subset _ _), hShit_eq2]
    omega
  have hH'β : H K' T c' β = {vi, vj} := by
    ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨huT, E, huE, hcE'⟩
      have hEM : E.1 ∈ M K' c' β := mem_filter.mpr ⟨E.2, E.2, hcE'⟩
      rw [hM'β, mem_insert, mem_sdiff] at hEM
      rcases hEM with hEq | ⟨hEMβ, _⟩
      · exact Or.inr (hBj_notT u huT (hEq ▸ huE))
      · obtain ⟨_, _, hcE⟩ := mem_filter.mp hEMβ
        have huH : u ∈ H K' T c β := mem_filter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, E, huE, hcE⟩⟩
        rw [hHβ, mem_singleton] at huH; exact Or.inl huH
    · rintro (hu | hu)
      · rw [hu]
        have hviH : vi ∈ H K' T c β := by rw [hHβ]; exact mem_singleton_self vi
        obtain ⟨Bβ, hviBβ, hcBβ⟩ := (mem_filter.mp (mem_filter.mp hviH).2).2
        refine ⟨hviT, Bβ, hviBβ, ?_⟩
        have hne : Bβ ≠ Bj := fun h => hβneγ (hcBβ.symm.trans (h ▸ hcBj))
        dsimp only [c']; rw [if_neg hne, if_neg (fun h => hno1 ⟨Bβ, h.1, h.2, Or.inl hviBβ⟩)]; exact hcBβ
      · rw [hu]; refine ⟨hvjT, Bj, hvjBj, ?_⟩; dsimp only [c']; rw [if_pos rfl]
  have hβ_not_U'vk : β ∉ U K' c' vk := by
    intro hmem
    have hvkH : vk ∈ H K' T c' β := mem_filter.mpr ⟨hvkT, hmem⟩
    rw [hH'β, mem_insert, mem_singleton] at hvkH
    rcases hvkH with h | h
    · exact hvik h.symm
    · exact hvjk h.symm
  have hAset_sub : insert γ (Aset K' T c vk) ⊆ Aset K' T c' vk := by
    intro δ hδ
    rw [mem_insert] at hδ
    rcases hδ with rfl | hδAk
    · exact hγA'
    · have hHδ : H K' T c δ = {vk} := (mem_filter.mp hδAk).2
      have hδneγ : δ ≠ γ := by
        intro h; rw [h] at hHδ
        have hvjH : vj ∈ H K' T c γ := mem_filter.mpr ⟨hvjT, hγU_vj⟩
        rw [hHδ, mem_singleton] at hvjH; exact hvjk hvjH
      have hδneβ : δ ≠ β := by
        intro h; rw [h] at hHδ
        have hviH : vi ∈ H K' T c β := by rw [hHβ]; exact mem_singleton_self vi
        rw [hHδ, mem_singleton] at hviH; exact hvik hviH
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext u; simp only [H, U, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨huT, E, huE, hcE'⟩
        dsimp only [c'] at hcE'
        by_cases hEj : E = Bj
        · rw [if_pos hEj] at hcE'; exact (hδneβ hcE'.symm).elim
        · rw [if_neg hEj] at hcE'
          by_cases hEc : c E = β ∧ (E.1 ∩ P).Nonempty
          · rw [if_pos hEc] at hcE'; exact (hδneγ hcE'.symm).elim
          · rw [if_neg hEc] at hcE'
            have huH : u ∈ H K' T c δ := mem_filter.mpr ⟨huT, mem_filter.mpr ⟨mem_univ _, E, huE, hcE'⟩⟩
            rw [hHδ, mem_singleton] at huH; exact huH
      · intro hu; rw [hu]
        have hvkH : vk ∈ H K' T c δ := by rw [hHδ]; exact mem_singleton_self vk
        obtain ⟨E, hvkE, hcE⟩ := (mem_filter.mp (mem_filter.mp hvkH).2).2
        refine ⟨hvkT, E, hvkE, ?_⟩
        have hEj : E ≠ Bj := fun h => hδneγ (hcE.symm.trans (h ▸ hcBj))
        dsimp only [c']; rw [if_neg hEj, if_neg (fun h => hδneβ (hcE.symm.trans h.1))]; exact hcE
  have hγ_not_Ak : γ ∉ Aset K' T c vk := by
    intro hmem
    have hHγ : H K' T c γ = {vk} := (mem_filter.mp hmem).2
    have hvjH : vj ∈ H K' T c γ := mem_filter.mpr ⟨hvjT, hγU_vj⟩
    rw [hHγ, mem_singleton] at hvjH; exact hvjk hvjH
  have hAk_lt : (Aset K' T c vk).card + 1 ≤ (Aset K' T c' vk).card := by
    have hle := card_le_card hAset_sub
    rw [card_insert_of_notMem hγ_not_Ak] at hle; exact hle
  have h1m := one_move_bound hTK unif linear hfull hc' β hvkT hβ_not_U'vk
  change (Aset K' T c' vk).card + (H K' T c' β).card ≤ 3 * (M K' c' β).card at h1m
  rw [hH'β, card_pair hvij, hM'β_card] at h1m
  change (Aset K' T c vk).card + 6 ≤ 3 * (M K' c β).card
  omega

set_option maxHeartbeats 2400000 in
/-- **2-Blocker Boost on `Fin 19`**:
If `M(γ) = {Bj, Bk}`, `deg_K(vj) <= 9`, `deg_K(vk) <= 9`, `|Aset vi| = 4`, and `Bj \ {vj}` contains
a vertex of degree `<= 9` in `K`, then some `α ∈ Aset vi` hits `Bj \ {vj}` and satisfies
`|Aset vj| + 6 <= 3 * |M(α)|`. -/
private lemma two_blocker_boost_k19 {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n}
    (hdeg9_vi : (K.filter fun B => vi ∈ B).card ≤ 9)
    (hdeg9_vj : (K.filter fun B => vj ∈ B).card ≤ 9)
    (hdeg9_vk : (K.filter fun B => vk ∈ B).card ≤ 9)
    (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    (hPdrop : ∃ w ∈ Bj.1.erase vj, (K.filter fun A => w ∈ A).card ≤ 9)
    (hAi4 : (Aset (K.erase T) T c vi).card = 4) :
    ∃ α ∈ Aset (K.erase T) T c vi,
      (∃ E ∈ M (K.erase T) c α, vi ∈ E ∧ (E ∩ Bj.1.erase vj).Nonempty) ∧
      (Aset (K.erase T) T c vj).card + 6 ≤ 3 * (M (K.erase T) c α).card := by
  let K' := K.erase T
  let P := Bj.1.erase vj
  let Q := Bk.1.erase vk
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  have hPcard : P.card = 2 := by rw [card_erase_of_mem hvjBj, unif Bj.1 (erase_subset _ _ Bj.2)]
  have hQcard : Q.card = 2 := by rw [card_erase_of_mem hvkBk, unif Bk.1 (erase_subset _ _ Bk.2)]
  have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := by
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    exact hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
  have hPQ_disj : Disjoint P Q := hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)
  have hP_notT : ∀ u ∈ P, u ∉ T := by
    intro u hu huT
    have hsub : ({vj, u} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hQ_notT : ∀ u ∈ Q, u ∉ T := by
    intro u hu huT
    have hsub : ({vk, u} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hγ_not_Uvi : γ ∉ U K' c vi := by
    intro hmem; obtain ⟨E, hviE, hcE⟩ := (mem_filter.mp hmem).2
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    rcases hEM with hEq | hEq
    · have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
      rw [card_pair hvij.symm] at hle; omega
    · have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
      rw [card_pair hvik.symm] at hle; omega
  let Si := Aset K' T c vi
  have hSi_hit : ∀ α : {x // x ∈ Si}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ vi ∈ B.1 ∧ ∃ w ∈ P ∪ Q, w ∈ B.1 := by
    intro α
    have hHα : H K' T c α.1 = {vi} := (mem_filter.mp α.2).2
    have hviH : vi ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self vi
    have hαU : α.1 ∈ U K' c vi := (mem_filter.mp hviH).2
    obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp hαU).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα, mem_singleton] at huH
      by_contra hne
      exact hc E B hne ⟨vi, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hviB⟩⟩ (hcE.trans hcB.symm)
    have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨vi, mem_inter.mpr ⟨hviT, hviB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnf
    obtain ⟨E, hcE, hnd⟩ := hnf
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    have hw_notT : w ∉ T := fun hwT => by
      have hwvi : w ≠ vi := fun h => hγ_not_Uvi (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
      have hsub : ({vi, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hviB, hviT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwvi.symm] at hle; omega
    rcases hEM with hEq | hEq
    · exact ⟨B, hcB, hviB, w, mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvjT), hEq ▸ hwE⟩), hwB⟩
    · exact ⟨B, hcB, hviB, w, mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvkT), hEq ▸ hwE⟩), hwB⟩
  choose B_of hBc hBvi w_of hwPQ hwB using hSi_hit
  have hwinj : Function.Injective (fun α : {x // x ∈ Si} => (⟨w_of α, hwPQ α⟩ : {x // x ∈ P ∪ Q})) := by
    intro α₁ α₂ heq; by_contra hne
    have hweq : w_of α₁ = w_of α₂ := congrArg Subtype.val heq
    have hBne : (B_of α₁).1 ≠ (B_of α₂).1 := fun e =>
      hne (Subtype.ext ((hBc α₁).symm.trans (by rw [Subtype.ext e]; exact hBc α₂)))
    have hwvi : w_of α₁ ≠ vi := fun h => by
      rcases mem_union.mp (hwPQ α₁) with hp | hq
      · exact hP_notT _ hp (h ▸ hviT)
      · exact hQ_notT _ hq (h ▸ hviT)
    have hsub : ({vi, w_of α₁} : Finset (Fin n)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
      insert_subset (mem_inter.mpr ⟨hBvi α₁, hBvi α₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
    rw [card_pair hwvi.symm] at hle; omega
  have hPQ_card : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint hPQ_disj, hPcard, hQcard]
  have hwbij : Function.Bijective (fun α : {x // x ∈ Si} => (⟨w_of α, hwPQ α⟩ : {x // x ∈ P ∪ Q})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hwinj, ?_⟩
    simp only [Fintype.card_coe]; rw [hAi4, hPQ_card]
  have h_vi_w_uniq : ∀ (E : {A // A ∈ K'}) (w : Fin n) (hw : w ∈ P ∪ Q),
      vi ∈ E.1 → w ∈ E.1 → ∃ α : {x // x ∈ Si}, E = B_of α ∧ w_of α = w := by
    intro E w hw hviE hwE
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    refine ⟨α, ?_, hwa⟩
    by_contra hne
    have hwvi : w ≠ vi := fun h => by
      rcases mem_union.mp hw with hp | hq
      · exact hP_notT _ hp (h ▸ hviT)
      · exact hQ_notT _ hq (h ▸ hviT)
    have hsub : ({vi, w} : Finset (Fin n)) ⊆ E.1 ∩ (B_of α).1 :=
      insert_subset (mem_inter.mpr ⟨hviE, hBvi α⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE, hwa ▸ hwB α⟩))
    have hle := (card_le_card hsub).trans
      (linear E.1 (erase_subset _ _ E.2) (B_of α).1 (erase_subset _ _ (B_of α).2) (fun e => hne (Subtype.ext e)))
    rw [card_pair hwvi.symm] at hle; omega
  let Si_j := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ P).Nonempty
  let Si_k := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ Q).Nonempty
  have hSij_iff : ∀ α : {x // x ∈ Si}, α.1 ∈ Si_j ↔ w_of α ∈ P := by
    intro α; constructor
    · intro hmem
      obtain ⟨E, hEM, hviE, u, hu⟩ := (mem_filter.mp hmem).2
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp hEM
      obtain ⟨α', hEeq, hw'⟩ := h_vi_w_uniq ⟨E, hEK'⟩ u (mem_union_left _ (mem_inter.mp hu).2) hviE (mem_inter.mp hu).1
      have hαeq : α' = α := Subtype.ext ((hBc α').symm.trans (hEeq ▸ hcE))
      rw [← hαeq, hw']; exact (mem_inter.mp hu).2
    · intro hwP
      exact mem_filter.mpr ⟨α.2, (B_of α).1, mem_filter.mpr ⟨(B_of α).2, (B_of α).2, hBc α⟩,
        hBvi α, w_of α, mem_inter.mpr ⟨hwB α, hwP⟩⟩
  have hSik_iff : ∀ α : {x // x ∈ Si}, α.1 ∈ Si_k ↔ w_of α ∈ Q := by
    intro α; constructor
    · intro hmem
      obtain ⟨E, hEM, hviE, u, hu⟩ := (mem_filter.mp hmem).2
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp hEM
      obtain ⟨α', hEeq, hw'⟩ := h_vi_w_uniq ⟨E, hEK'⟩ u (mem_union_right _ (mem_inter.mp hu).2) hviE (mem_inter.mp hu).1
      have hαeq : α' = α := Subtype.ext ((hBc α').symm.trans (hEeq ▸ hcE))
      rw [← hαeq, hw']; exact (mem_inter.mp hu).2
    · intro hwQ
      exact mem_filter.mpr ⟨α.2, (B_of α).1, mem_filter.mpr ⟨(B_of α).2, (B_of α).2, hBc α⟩,
        hBvi α, w_of α, mem_inter.mpr ⟨hwB α, hwQ⟩⟩
  have hSij_disj_Sik : Disjoint Si_j Si_k := by
    refine disjoint_left.mpr fun α h1 h2 => ?_
    have hαSi : α ∈ Si := (mem_filter.mp h1).1
    exact disjoint_left.mp hPQ_disj ((hSij_iff ⟨α, hαSi⟩).mp h1) ((hSik_iff ⟨α, hαSi⟩).mp h2)
  have hSij_card : Si_j.card = 2 := by
    refine (card_bij (fun α h => w_of ⟨α, (mem_filter.mp h).1⟩)
      (fun α h => (hSij_iff ⟨α, (mem_filter.mp h).1⟩).mp h)
      (fun α₁ h1 α₂ h2 heq => congrArg Subtype.val (hwinj (Subtype.ext heq)))
      (fun w hw => ?_)).trans hPcard
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, mem_union_left _ hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    exact ⟨α.1, (hSij_iff α).mpr (hwa ▸ hw), hwa⟩
  have hSik_card : Si_k.card = 2 := by
    refine (card_bij (fun α h => w_of ⟨α, (mem_filter.mp h).1⟩)
      (fun α h => (hSik_iff ⟨α, (mem_filter.mp h).1⟩).mp h)
      (fun α₁ h1 α₂ h2 heq => congrArg Subtype.val (hwinj (Subtype.ext heq)))
      (fun w hw => ?_)).trans hQcard
    obtain ⟨α, hαeq⟩ := hwbij.2 ⟨w, mem_union_right _ hw⟩
    have hwa : w_of α = w := congrArg Subtype.val hαeq
    exact ⟨α.1, (hSik_iff α).mpr (hwa ▸ hw), hwa⟩
  let Br := K'.filter fun E => (E ∩ P).Nonempty ∧ (E ∩ Q).Nonempty
  have hBr_le4 : Br.card ≤ 4 := by
    have hex : ∀ E : {X // X ∈ Br}, ∃ pq : {x // x ∈ P} × {x // x ∈ Q}, pq.1.1 ∈ E.1 ∧ pq.2.1 ∈ E.1 := fun E => by
      obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := (mem_filter.mp E.2).2
      exact ⟨(⟨p, (mem_inter.mp hp).2⟩, ⟨q, (mem_inter.mp hq).2⟩), (mem_inter.mp hp).1, (mem_inter.mp hq).1⟩
    choose g hg1 hg2 using hex
    have hinj : Function.Injective g := by
      intro E₁ E₂ heq; by_contra hne
      have hpq : (g E₁).1.1 ≠ (g E₁).2.1 := fun h => disjoint_left.mp hPQ_disj (g E₁).1.2 (h ▸ (g E₁).2.2)
      have h12 : (g E₁).1.1 ∈ E₂.1 := by rw [heq]; exact hg1 E₂
      have h22 : (g E₁).2.1 ∈ E₂.1 := by rw [heq]; exact hg2 E₂
      have hsub : ({(g E₁).1.1, (g E₁).2.1} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 :=
        insert_subset (mem_inter.mpr ⟨hg1 E₁, h12⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hg2 E₁, h22⟩))
      have hle := (card_le_card hsub).trans
        (linear E₁.1 (erase_subset _ _ (mem_filter.mp E₁.2).1)
                E₂.1 (erase_subset _ _ (mem_filter.mp E₂.2).1) (fun e => hne (Subtype.ext e)))
      rw [card_pair hpq] at hle; omega
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_prod, Fintype.card_coe] at hle; rw [hPcard, hQcard] at hle; exact hle
  have hBr_disj_T : ∀ E ∈ Br, Disjoint E T := by
    intro E hE
    obtain ⟨hEK', ⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_filter.mp hE
    have hpE : p ∈ E := (mem_inter.mp hp).1
    have hpP : p ∈ P := (mem_inter.mp hp).2
    have hqE : q ∈ E := (mem_inter.mp hq).1
    have hqQ : q ∈ Q := (mem_inter.mp hq).2
    refine disjoint_left.mpr fun z hzE hzT => ?_
    rw [hT3] at hzT; simp only [mem_insert, mem_singleton] at hzT
    rcases hzT with hz | hz | hz
    · rw [hz] at hzE
      obtain ⟨α1, hE1, hw1⟩ := h_vi_w_uniq ⟨E, hEK'⟩ p (mem_union_left _ hpP) hzE hpE
      obtain ⟨α2, hE2, hw2⟩ := h_vi_w_uniq ⟨E, hEK'⟩ q (mem_union_right _ hqQ) hzE hqE
      have hαeq : α1 = α2 := Subtype.ext ((hBc α1).symm.trans (by rw [← hE1, hE2]; exact hBc α2))
      exact disjoint_left.mp hPQ_disj (hw1 ▸ hpP) (hαeq ▸ hw2 ▸ hqQ)
    · rw [hz] at hzE
      have hEne : E ≠ Bj.1 := fun h => disjoint_left.mp hBj_disj_Bk (h ▸ hqE) (mem_erase.mp hqQ).2
      have hsub : ({vj, p} : Finset (Fin n)) ⊆ E ∩ Bj.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvjBj⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpE, (mem_erase.mp hpP).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bj.1 (erase_subset _ _ Bj.2) hEne)
      rw [card_pair (mem_erase.mp hpP).1.symm] at hle; omega
    · rw [hz] at hzE
      have hEne : E ≠ Bk.1 := fun h => disjoint_left.mp hBj_disj_Bk (mem_erase.mp hpP).2 (h ▸ hpE)
      have hsub : ({vk, q} : Finset (Fin n)) ⊆ E ∩ Bk.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvkBk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqE, (mem_erase.mp hqQ).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bk.1 (erase_subset _ _ Bk.2) hEne)
      rw [card_pair (mem_erase.mp hqQ).1.symm] at hle; omega
  by_contra hno_boost
  push Not at hno_boost
  have hSij_in_Br : ∀ α ∈ Si_j, (M K' c α ∩ Br).Nonempty := by
    intro α hα
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hαSi : α ∈ Si := (mem_filter.mp hα).1
    have hHα : H K' T c α = {vi} := (mem_filter.mp hαSi).2
    have hα_not_Uvk : α ∉ U K' c vk := fun h => by
      have hk : vk ∈ H K' T c α := mem_filter.mpr ⟨hvkT, h⟩
      rw [hHα, mem_singleton] at hk; exact hvik hk.symm
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ Q).Nonempty ∧ (vi ∈ E.1 ∨ vj ∈ E.1) := by
      rintro ⟨E, hcE, hEQ, hvi | hvj⟩
      · have hαSik : α ∈ Si_k := mem_filter.mpr ⟨hαSi, E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hvi, hEQ⟩
        exact disjoint_left.mp hSij_disj_Sik hα hαSik
      · have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, mem_filter.mpr ⟨mem_univ _, E, hvj, hcE⟩⟩
        rw [hHα, mem_singleton] at hj; exact hvij hj.symm
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ Q).Nonempty ∧ (E.1 ∩ P).Nonempty := by
      rintro ⟨E, hcE, hEQ, hEP⟩
      have hmem : E.1 ∈ M K' c α ∩ Br := mem_inter.mpr ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩
      rw [hemp] at hmem; exact notMem_empty _ hmem
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hdeg9_vi hdeg9_vj hvik hvij hvjk.symm
      (hT3.trans triple_swap23) hBj_ne_Bk.symm hcBk hcBj hvkBk hvjBj
      (hMγ.trans pair_swap) hα_not_Uvk hno1 hno2).2 hαSi
    have hlt := hno_boost α hαSi (mem_filter.mp hα).2
    omega
  -- Degree-drop on Bj = {vj} ∪ P yields: 2 * |Coppj| > |Tj| + 4!
  let Tj := (K'.erase Bj.1).filter fun E => (E ∩ P).Nonempty
  let Coppj := univ.filter fun β : Fin 19 => β ∉ U K' c vj
  have hTj_vs_Coppj : Tj.card + 4 < 2 * Coppj.card := by
    have hCopp_eq : Coppj.card = 19 - (K'.filter fun B => vj ∈ B).card := by
      have hs : Coppj = univ \ U K' c vj := by ext β; simp [Coppj]
      rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, U_card_eq hc vj]
    have hTj_sum : Tj.card ≤ ∑ p ∈ P, ((K.filter fun E => p ∈ E).card - 1) := by
      have hsub : Tj ⊆ P.biUnion (fun p => (K'.erase Bj.1).filter fun E => p ∈ E) := by
        intro E hE
        obtain ⟨hE1, p, hp⟩ := mem_filter.mp hE
        exact mem_biUnion.mpr ⟨p, (mem_inter.mp hp).2, mem_filter.mpr ⟨hE1, (mem_inter.mp hp).1⟩⟩
      refine ((card_le_card hsub).trans card_biUnion_le).trans (sum_le_sum fun p hp => ?_)
      have hpK : ((K'.erase Bj.1).filter fun E => p ∈ E) ⊆ (K.filter fun E => p ∈ E).erase Bj.1 := by
        intro E hE
        obtain ⟨hE1, hpE⟩ := mem_filter.mp hE
        exact mem_erase.mpr ⟨(mem_erase.mp hE1).1, mem_filter.mpr ⟨erase_subset _ _ (mem_erase.mp hE1).2, hpE⟩⟩
      have hle := card_le_card hpK
      rw [card_erase_of_mem (mem_filter.mpr ⟨erase_subset _ _ Bj.2, (mem_erase.mp hp).2⟩)] at hle
      exact hle
    obtain ⟨w, hwP, hwdeg9⟩ := hPdrop
    have hTj_le17 : Tj.card ≤ 17 := by
      have hlt : ∑ p ∈ P, ((K.filter fun E => p ∈ E).card - 1) ≤ 17 := by
        rw [← add_sum_erase P (fun p => (K.filter fun E => p ∈ E).card - 1) hwP]
        have hrest : ∑ p ∈ P.erase w, ((K.filter fun E => p ∈ E).card - 1) ≤ ∑ _p ∈ P.erase w, 9 :=
          sum_le_sum fun p _ => by have := hdeg10 p; omega
        rw [sum_const, smul_eq_mul, card_erase_of_mem hwP, hPcard] at hrest
        omega
      omega
    have hdvj' : (K'.filter fun B => vj ∈ B).card ≤ 8 := by
      have heq : K'.filter (fun B => vj ∈ B) = (K.filter fun B => vj ∈ B).erase T := by
        ext B; simp only [K', mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvjT⟩)]; omega
    omega
  have hSi_sub_Coppj : Si ⊆ Coppj := by
    intro α hα; refine mem_filter.mpr ⟨mem_univ _, fun hmem => ?_⟩
    have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, hmem⟩
    rw [(mem_filter.mp hα).2, mem_singleton] at hj; exact hvij hj.symm
  let Rest := Coppj \ Si
  let Tcol : Fin 19 → Finset (Finset (Fin n)) := fun β => (M K' c β) ∩ Tj
  have hTcol_pw : (Coppj : Set (Fin 19)).PairwiseDisjoint Tcol := by
    intro β₁ _ β₂ _ hne
    refine disjoint_left.mpr fun E h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := mem_filter.mp (mem_inter.mp h1).1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp (mem_inter.mp h2).1
    exact hne (hc1.symm.trans hc2)
  have hTcol_sub : Coppj.biUnion Tcol ⊆ Tj := by
    intro E hE; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hE; exact (mem_inter.mp h2).2
  have hsum_leTj : ∑ β ∈ Coppj, (Tcol β).card ≤ Tj.card := by
    have hle := card_le_card hTcol_sub
    rw [card_biUnion hTcol_pw] at hle; exact hle
  have hBr_sub_Tj : Br ⊆ Tj := by
    intro E hE
    obtain ⟨hEK', hEP, hEQ⟩ := mem_filter.mp hE
    have hEne : E ≠ Bj.1 := by
      intro h; obtain ⟨q, hq⟩ := hEQ
      exact disjoint_left.mp hBj_disj_Bk (h ▸ (mem_inter.mp hq).1) (mem_erase.mp (mem_inter.mp hq).2).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hEne, hEK'⟩, hEP⟩
  have hM_Tj_eq : ∀ β ∈ Coppj, Tcol β = (M K' c β).filter fun E => (E ∩ P).Nonempty := by
    intro β hβ
    have hβne : β ≠ γ := fun h => (mem_filter.mp hβ).2 (h ▸ mem_filter.mpr ⟨mem_univ _, Bj, hvjBj, hcBj⟩)
    ext E; simp only [Tcol, Tj, mem_inter, mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, ⟨_, _⟩, hEP⟩; exact ⟨h1, hEP⟩
    · rintro ⟨h1, hEP⟩
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp h1
      have hEne : E ≠ Bj.1 := fun h => hβne (hcE.symm.trans (by subst h; exact hcBj))
      exact ⟨h1, ⟨hEne, hEK'⟩, hEP⟩
  have hSij_lb : ∀ α ∈ Si_j, 1 + (M K' c α ∩ Br).card ≤ (Tcol α).card := by
    intro α hα
    obtain ⟨B, hBM, hviB, hBP⟩ := (mem_filter.mp hα).2
    have hB_not_Br : B ∉ M K' c α ∩ Br := fun h =>
      disjoint_left.mp (hBr_disj_T B (mem_inter.mp h).2) hviB hviT
    have hsub : insert B (M K' c α ∩ Br) ⊆ Tcol α := by
      intro E hE; rw [mem_insert] at hE
      rcases hE with rfl | hmem
      · rw [hM_Tj_eq α (hSi_sub_Coppj (mem_filter.mp hα).1)]; exact mem_filter.mpr ⟨hBM, hBP⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hmem).1, hBr_sub_Tj (mem_inter.mp hmem).2⟩
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hB_not_Br] at hle; omega
  let Sik_br := Si_k.filter fun α => (M K' c α ∩ Br).Nonempty
  let Sik_no := Si_k \ Sik_br
  have hSik_br_lb : ∀ α ∈ Sik_br, (M K' c α ∩ Br).card ≤ (Tcol α).card := fun α _ =>
    card_le_card (fun E hE => mem_inter.mpr ⟨(mem_inter.mp hE).1, hBr_sub_Tj (mem_inter.mp hE).2⟩)
  have hSik_no_lb : ∀ α ∈ Sik_no, 2 ≤ (Tcol α).card := by
    intro α hα
    have hαSik : α ∈ Si_k := (mem_sdiff.mp hα).1
    have hαSi : α ∈ Si := (mem_filter.mp hαSik).1
    have hHα : H K' T c α = {vi} := (mem_filter.mp hαSi).2
    have hα_not_Uvj : α ∉ U K' c vj := (mem_filter.mp (hSi_sub_Coppj hαSi)).2
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ P).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1) := by
      rintro ⟨E, hcE, hEP, hvi | hvk⟩
      · have hαSij : α ∈ Si_j := mem_filter.mpr ⟨hαSi, E.1, mem_filter.mpr ⟨E.2, E.2, hcE⟩, hvi, hEP⟩
        exact disjoint_left.mp hSij_disj_Sik hαSij hαSik
      · have hk : vk ∈ H K' T c α := mem_filter.mpr ⟨hvkT, mem_filter.mpr ⟨mem_univ _, E, hvk, hcE⟩⟩
        rw [hHα, mem_singleton] at hk; exact hvik hk.symm
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = α ∧ (E.1 ∩ P).Nonempty ∧ (E.1 ∩ Q).Nonempty := by
      rintro ⟨E, hcE, hEP, hEQ⟩
      exact (mem_sdiff.mp hα).2 (mem_filter.mpr ⟨hαSik, E.1, mem_inter.mpr
        ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩⟩)
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hdeg9_vi hdeg9_vk hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hα_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq α (hSi_sub_Coppj hαSi), htr]
  let A1 := Rest.filter fun β => ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ vk ∈ E.1
  let A2 := (Rest \ A1).filter fun β => (M K' c β ∩ Br).Nonempty
  let A3 := (Rest \ A1) \ A2
  have hA1_le2 : A1.card ≤ 2 := by
    have hex : ∀ β : {x // x ∈ A1}, ∃ p : {x // x ∈ P}, ∃ E : {A // A ∈ K'}, c E = β.1 ∧ p.1 ∈ E.1 ∧ vk ∈ E.1 := by
      intro β; obtain ⟨E, hcE, ⟨p, hp⟩, hvkE⟩ := (mem_filter.mp β.2).2
      exact ⟨⟨p, (mem_inter.mp hp).2⟩, E, hcE, (mem_inter.mp hp).1, hvkE⟩
    choose f Ef hEc hEp hEvk using hex
    have hinj : Function.Injective f := by
      intro β₁ β₂ heq; by_contra hne
      have hEne : (Ef β₁).1 ≠ (Ef β₂).1 := fun e =>
        hne (Subtype.ext ((hEc β₁).symm.trans (by rw [Subtype.ext e]; exact hEc β₂)))
      have hpvk : (f β₁).1 ≠ vk := fun h => hP_notT _ (f β₁).2 (h ▸ hvkT)
      have hp2 : (f β₁).1 ∈ (Ef β₂).1 := by rw [heq]; exact hEp β₂
      have hsub : ({(f β₁).1, vk} : Finset (Fin n)) ⊆ (Ef β₁).1 ∩ (Ef β₂).1 :=
        insert_subset (mem_inter.mpr ⟨hEp β₁, hp2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEvk β₁, hEvk β₂⟩))
      have hle := (card_le_card hsub).trans
        (linear (Ef β₁).1 (erase_subset _ _ (Ef β₁).2) (Ef β₂).1 (erase_subset _ _ (Ef β₂).2) hEne)
      rw [card_pair hpvk] at hle; omega
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_coe] at hle; rw [hPcard] at hle; exact hle
  have hA1_lb : ∀ β ∈ A1, 1 ≤ (Tcol β).card := by
    intro β hβ
    obtain ⟨E, hcE, hEP, _⟩ := (mem_filter.mp hβ).2
    rw [hM_Tj_eq β (mem_sdiff.mp (mem_filter.mp hβ).1).1]
    exact card_pos.mpr ⟨E.1, mem_filter.mpr ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, hEP⟩⟩
  have hA2_lb : ∀ β ∈ A2, 1 ≤ (Tcol β).card := by
    intro β hβ
    obtain ⟨E, hE⟩ := (mem_filter.mp hβ).2
    exact card_pos.mpr ⟨E, mem_inter.mpr ⟨(mem_inter.mp hE).1, hBr_sub_Tj (mem_inter.mp hE).2⟩⟩
  have hA3_lb : ∀ β ∈ A3, 2 ≤ (Tcol β).card := by
    intro β hβ
    have hβR : β ∈ Rest := (mem_sdiff.mp (mem_sdiff.mp hβ).1).1
    have hβCopp : β ∈ Coppj := (mem_sdiff.mp hβR).1
    have hβ_not_Si : β ∉ Si := (mem_sdiff.mp hβR).2
    have hβ_not_Uvj : β ∉ U K' c vj := (mem_filter.mp hβCopp).2
    have hno1 : ¬ ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1) := by
      rintro ⟨E, hcE, ⟨p, hp⟩, hvi | hvk⟩
      · obtain ⟨α, hEeq, _⟩ := h_vi_w_uniq E p (mem_union_left _ (mem_inter.mp hp).2) hvi (mem_inter.mp hp).1
        exact hβ_not_Si ((hcE.symm.trans (hEeq ▸ hBc α)) ▸ α.2)
      · exact (mem_sdiff.mp (mem_sdiff.mp hβ).1).2 (mem_filter.mpr ⟨hβR, E, hcE, ⟨p, hp⟩, hvk⟩)
    have hno2 : ¬ ∃ E : {A // A ∈ K'}, c E = β ∧ (E.1 ∩ P).Nonempty ∧ (E.1 ∩ Q).Nonempty := by
      rintro ⟨E, hcE, hEP, hEQ⟩
      exact (mem_sdiff.mp hβ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hβ).1, E.1, mem_inter.mpr
        ⟨mem_filter.mpr ⟨E.2, E.2, hcE⟩, mem_filter.mpr ⟨E.2, hEP, hEQ⟩⟩⟩)
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hdeg9_vi hdeg9_vk hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hβ_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq β hβCopp, htr]
  let br_col : Fin 19 → Finset (Finset (Fin n)) := fun β => M K' c β ∩ Br
  have hbr_pw : ((Si ∪ A2 : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint br_col := by
    intro β₁ _ β₂ _ hne
    refine disjoint_left.mpr fun E h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := mem_filter.mp (mem_inter.mp h1).1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp (mem_inter.mp h2).1
    exact hne (hc1.symm.trans hc2)
  have hbr_sub : (Si ∪ A2).biUnion br_col ⊆ Br := by
    intro E hE; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hE; exact (mem_inter.mp h2).2
  have hSi_disj_A2 : Disjoint Si A2 := by
    refine disjoint_left.mpr fun β h1 h2 =>
      (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).2 h1
  have hSi_eq : Si = Si_j ∪ Si_k := by
    ext α; constructor
    · intro hα
      rcases mem_union.mp (hwPQ ⟨α, hα⟩) with hp | hq
      · exact mem_union_left _ ((hSij_iff ⟨α, hα⟩).mpr hp)
      · exact mem_union_right _ ((hSik_iff ⟨α, hα⟩).mpr hq)
    · intro hα; rcases mem_union.mp hα with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
  have hbr_sum_le4 : (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) + A2.card ≤ 4 := by
    have h1 := (card_le_card hbr_sub).trans hBr_le4
    rw [card_biUnion hbr_pw, sum_union hSi_disj_A2] at h1
    have hA2_br : A2.card ≤ ∑ β ∈ A2, (br_col β).card := by
      calc A2.card = ∑ _β ∈ A2, 1 := by simp
        _ ≤ ∑ β ∈ A2, (br_col β).card := sum_le_sum fun β hβ => card_pos.mpr (mem_filter.mp hβ).2
    have hSik_le : ∑ α ∈ Sik_br, (br_col α).card ≤ ∑ α ∈ Si_k, (br_col α).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    rw [hSi_eq, sum_union hSij_disj_Sik] at h1
    dsimp only [br_col] at h1 hA2_br hSik_le
    omega
  have hbi_ge : 2 + Sik_br.card ≤ (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) := by
    have h1 : 2 ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := by
      calc 2 = ∑ _α ∈ Si_j, 1 := by simp [hSij_card]
        _ ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (hSij_in_Br α hα)
    have h2 : Sik_br.card ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := by
      calc Sik_br.card = ∑ _α ∈ Sik_br, 1 := by simp
        _ ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (mem_filter.mp hα).2
    omega
  have hCoppj_eq : Coppj = Si ∪ Rest := (union_sdiff_of_subset hSi_sub_Coppj).symm
  have hRest_eq : Rest = A1 ∪ (Rest \ A1) := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hRA1_eq : Rest \ A1 = A2 ∪ A3 := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hSik_eq : Si_k = Sik_br ∪ Sik_no := (union_sdiff_of_subset (filter_subset _ _)).symm
  have hsum_Coppj : ∑ β ∈ Coppj, (Tcol β).card =
      (∑ α ∈ Si_j, (Tcol α).card) + (∑ α ∈ Sik_br, (Tcol α).card) + (∑ α ∈ Sik_no, (Tcol α).card) +
      (∑ β ∈ A1, (Tcol β).card) + (∑ β ∈ A2, (Tcol β).card) + (∑ β ∈ A3, (Tcol β).card) := by
    rw [hCoppj_eq, sum_union disjoint_sdiff_self_right, hSi_eq, sum_union hSij_disj_Sik,
        hSik_eq, sum_union disjoint_sdiff_self_right, hRest_eq, sum_union disjoint_sdiff_self_right,
        hRA1_eq, sum_union disjoint_sdiff_self_right]
    ring
  have hs1 : 2 + ∑ α ∈ Si_j, (M K' c α ∩ Br).card ≤ ∑ α ∈ Si_j, (Tcol α).card := by
    have := sum_le_sum hSij_lb
    rw [sum_add_distrib, sum_const, smul_eq_mul, hSij_card] at this; omega
  have hs2 : ∑ α ∈ Sik_br, (M K' c α ∩ Br).card ≤ ∑ α ∈ Sik_br, (Tcol α).card := sum_le_sum hSik_br_lb
  have hs3 : 2 * Sik_no.card ≤ ∑ α ∈ Sik_no, (Tcol α).card := by
    calc 2 * Sik_no.card = ∑ _α ∈ Sik_no, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ α ∈ Sik_no, (Tcol α).card := sum_le_sum hSik_no_lb
  have hs4 : A1.card ≤ ∑ β ∈ A1, (Tcol β).card := by
    calc A1.card = ∑ _β ∈ A1, 1 := by simp
      _ ≤ ∑ β ∈ A1, (Tcol β).card := sum_le_sum hA1_lb
  have hs5 : A2.card ≤ ∑ β ∈ A2, (Tcol β).card := by
    calc A2.card = ∑ _β ∈ A2, 1 := by simp
      _ ≤ ∑ β ∈ A2, (Tcol β).card := sum_le_sum hA2_lb
  have hs6 : 2 * A3.card ≤ ∑ β ∈ A3, (Tcol β).card := by
    calc 2 * A3.card = ∑ _β ∈ A3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ β ∈ A3, (Tcol β).card := sum_le_sum hA3_lb
  have hSik_sum : Sik_br.card + Sik_no.card = 2 := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hSik_eq, hSik_card]
  have hRest_sum : A1.card + A2.card + A3.card = Coppj.card - 4 := by
    have h1 : (Rest \ A1).card = A2.card + A3.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRA1_eq]
    have h2 : Rest.card = A1.card + (Rest \ A1).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRest_eq]
    have h3 : Rest.card = Coppj.card - 4 := by
      dsimp only [Rest]; rw [card_sdiff_of_subset hSi_sub_Coppj, hAi4]
    omega
  omega
/-- Decidable verifier for `Fin 19` colors, `dmax = 9`, `mmax = 10`, `|K| <= 49` (0 obstructions). -/
private def checkN19_le49 : Bool :=
  (List.range 10).all fun a0 =>
    (List.range 10).all fun a1 =>
      if a1 < a0 then true else
      (List.range 10).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 19 < c1 then true else
        (List.range 10).all fun c3 =>
          if 19 < c1 + c3 then true else
          if 9 < a2 + c3 then true else
          let c2 := 19 - c1 - c3
          let D := 38 - c1 + c3
          if (List.range 10).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 3 * 49 < m * (D + 4) then true else false) then true else
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if 9 < a0 + x01 + x02 + c3 then true else
              if 9 < a1 + x01 + x12 + c3 then true else
              if 9 < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
                a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
                a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              49 < lb

set_option maxHeartbeats 4000000 in
private theorem checkN19_le49_ok : checkN19_le49 = true := by decide +kernel

private lemma checkN19_le49_sound (hok : checkN19_le49 = true)
    {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 19)
    (h4 : a0 + x01 + x02 + c3 ≤ 9)
    (h5 : a1 + x01 + x12 + c3 ≤ 9)
    (h6 : a2 + x02 + x12 + c3 ≤ 9)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 10)
    (hD3 : 38 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hst : m * (38 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * 49)
    (hlb : a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 49) : False := by
  dsimp only [checkN19_le49] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  have hm_neg : ¬ ∀ x < 10,
      (if 3 * (x + 1) < 38 - (a0 + a1 + a2) + c3 + 3 then true
        else if (x + 1) * (x + 1) + 3 * 49 < (x + 1) * (38 - (a0 + a1 + a2) + c3 + 4) then true
        else false) = true := by
    intro htr
    have hm' := htr (m - 1) (by omega)
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq, if_neg (by omega), if_neg (by omega)] at hm'
    exact Bool.noConfusion hm'
  rw [if_neg hm_neg] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : 19 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  have hgt : 49 < a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 := of_decide_eq_true hs4
  omega

/-- Decidable verifier for `Fin 19` colors, `dmax = 8` (no `m`-inequality needed!), `|K| <= 57`. -/
private def checkN19_d8_57 : Bool :=
  (List.range 9).all fun a0 =>
    (List.range 9).all fun a1 =>
      if a1 < a0 then true else
      (List.range 9).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 19 < c1 then true else
        (List.range 9).all fun c3 =>
          if 19 < c1 + c3 then true else
          if 8 < a2 + c3 then true else
          let c2 := 19 - c1 - c3
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if 8 < a0 + x01 + x02 + c3 then true else
              if 8 < a1 + x01 + x12 + c3 then true else
              if 8 < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 3 ((a2 + 3) / 3) +
                a1 * max 3 ((a2 + 3) / 3) +
                a2 * max 3 ((a1 + 3) / 3) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              if 57 < lb then true
              else
                (a0 == 4 && 5 <= a1 && 5 <= a2 && x12 == 1) ||
                (a0 == 4 && a1 == 4 && 6 <= a2 && x02 + x12 <= 2) ||
                (a0 == 3 && a1 == 4 && a2 == 7 && x02 == 1 && x12 == 0)

set_option maxHeartbeats 4000000 in
private theorem checkN19_d8_57_ok : checkN19_d8_57 = true := by decide +kernel

private lemma checkN19_d8_57_sound (hok : checkN19_d8_57 = true)
    {a0 a1 a2 x01 x02 x12 c3 : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 19)
    (h4 : a0 + x01 + x02 + c3 ≤ 8)
    (h5 : a1 + x01 + x12 + c3 ≤ 8)
    (h6 : a2 + x02 + x12 + c3 ≤ 8)
    (hlb : a0 * max 3 ((a2 + 3) / 3) +
      a1 * max 3 ((a2 + 3) / 3) +
      a2 * max 3 ((a1 + 3) / 3) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 57) :
    (a0 = 4 ∧ 5 ≤ a1 ∧ 5 ≤ a2 ∧ x12 = 1) ∨
    (a0 = 4 ∧ a1 = 4 ∧ 6 ≤ a2 ∧ x02 + x12 ≤ 2) ∨
    (a0 = 3 ∧ a1 = 4 ∧ a2 = 7 ∧ x02 = 1 ∧ x12 = 0) := by
  dsimp only [checkN19_d8_57] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : 19 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs4
  rcases hs4 with (⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ | ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩) | ⟨⟨⟨⟨hA, hB⟩, hC⟩, hD⟩, hE⟩
  · exact Or.inl ⟨hA, hB, hC, hD⟩
  · exact Or.inr (Or.inl ⟨hA, hB, hC, hD⟩)
  · exact Or.inr (Or.inr ⟨hA, hB, hC, hD, hE⟩)

/-- Helper: given a `2`-element set `P` and `|D10| <= 1`, some vertex in `P` has `deg_K <= 9`. -/
private lemma exists_deg9_in_pair {n : ℕ} {K : Finset (Finset (Fin n))} {P : Finset (Fin n)}
    (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    (hD10 : ((univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10).card ≤ 1)
    (hP2 : P.card = 2) :
    ∃ w ∈ P, (K.filter fun A => w ∈ A).card ≤ 9 := by
  by_contra hno
  push Not at hno
  have hsub : P ⊆ (univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10 := by
    intro w hw
    have hgt := hno w hw
    have hle := hdeg10 w
    exact mem_filter.mpr ⟨mem_univ w, by omega⟩
  have hle := card_le_card hsub
  omega

/-- Helper: distinctness of two boosted colors in `Aset vi` when `|Aset vi| = 4`. -/
private lemma boost_pair_ne {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (_hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 19} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    (hAi4 : (Aset (K.erase T) T c vi).card = 4)
    {α1 α2 : Fin 19}
    (hα1 : α1 ∈ Aset (K.erase T) T c vi)
    (hα1hit : ∃ E ∈ M (K.erase T) c α1, vi ∈ E ∧ (E ∩ Bj.1.erase vj).Nonempty)
    (hα2hit : ∃ E ∈ M (K.erase T) c α2, vi ∈ E ∧ (E ∩ Bk.1.erase vk).Nonempty) :
    α1 ≠ α2 := by
  let K' := K.erase T
  let Si := Aset K' T c vi
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  intro heq; subst heq
  obtain ⟨E1, hE1M, hviE1, p, hp⟩ := hα1hit
  obtain ⟨E2, hE2M, hviE2, q, hq⟩ := hα2hit
  obtain ⟨hE1K', _, hcE1⟩ := mem_filter.mp hE1M
  obtain ⟨hE2K', _, hcE2⟩ := mem_filter.mp hE2M
  have hEeq : E1 = E2 := by
    by_contra hne
    exact hc ⟨E1, hE1K'⟩ ⟨E2, hE2K'⟩ (fun e => hne (congrArg Subtype.val e))
      ⟨vi, mem_inter.mpr ⟨hviE1, hviE2⟩⟩ (hcE1.trans hcE2.symm)
  subst hEeq
  let P := Bj.1.erase vj
  let Q := Bk.1.erase vk
  have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := disjoint_left.mpr fun w hw1 hw2 =>
    hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
  have hPQ_disj : Disjoint P Q := hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)
  have hPQ_card : (P ∪ Q).card = 4 := by
    rw [card_union_of_disjoint hPQ_disj, card_erase_of_mem hvjBj, card_erase_of_mem hvkBk,
        unif Bj.1 (erase_subset _ _ Bj.2), unif Bk.1 (erase_subset _ _ Bk.2)]
  have hpPQ : p ∈ P ∪ Q := mem_union_left _ (mem_inter.mp hp).2
  have hqPQ : q ∈ P ∪ Q := mem_union_right _ (mem_inter.mp hq).2
  have hpq_ne : p ≠ q := fun h => disjoint_left.mp hPQ_disj (mem_inter.mp hp).2 (h ▸ (mem_inter.mp hq).2)
  let Rem := ((P ∪ Q).erase p).erase q
  have hRem_card : Rem.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqPQ⟩), card_erase_of_mem hpPQ, hPQ_card]
  have hγ_not_Uvi : γ ∉ U K' c vi := fun hmem => by
    obtain ⟨E, hviE, hcE⟩ := (mem_filter.mp hmem).2
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    rcases hEM with hEq | hEq
    · have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
      rw [card_pair hvij.symm] at hle; omega
    · have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
      rw [card_pair hvik.symm] at hle; omega
  have hex_rem : ∀ α : {x // x ∈ Si.erase α1}, ∃ B : {A // A ∈ K'},
      c B = α.1 ∧ vi ∈ B.1 ∧ ∃ w ∈ Rem, w ∈ B.1 := by
    intro α
    have hαSi : α.1 ∈ Si := (mem_erase.mp α.2).2
    have hαne : α.1 ≠ α1 := (mem_erase.mp α.2).1
    have hHα : H K' T c α.1 = {vi} := (mem_filter.mp hαSi).2
    have hviH : vi ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self vi
    obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp (mem_filter.mp hviH).2).2
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H K' T c α.1 := mem_filter.mpr
        ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
      rw [hHα, mem_singleton] at huH
      by_contra hne
      exact hc E B hne ⟨vi, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hviB⟩⟩ (hcE.trans hcB.symm)
    have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
      no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨vi, mem_inter.mpr ⟨hviT, hviB⟩⟩, hBuniq, γ, hfree⟩
    push Not at hnf
    obtain ⟨E, hcE, hnd⟩ := hnf
    obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    have hw_notT : w ∉ T := fun hwT => by
      have hwvi : w ≠ vi := fun h => hγ_not_Uvi (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
      have hsub : ({vi, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hviB, hviT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
      rw [card_pair hwvi.symm] at hle; omega
    have hwPQ' : w ∈ P ∪ Q := by
      rcases hEM with hEq | hEq
      · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvjT), hEq ▸ hwE⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hvkT), hEq ▸ hwE⟩)
    have hBneE1 : B.1 ≠ E1 := fun h => by
      have hBeq : B = ⟨E1, hE1K'⟩ := Subtype.ext h
      exact hαne (hcB.symm.trans (hBeq ▸ hcE1))
    have hwp : w ≠ p := fun h => by
      have hpvi : p ≠ vi := fun e => by
        have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ (mem_erase.mp (mem_inter.mp hp).2).2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
        rw [card_pair hvij.symm] at hle; omega
      have hsub : ({vi, p} : Finset (Fin n)) ⊆ B.1 ∩ E1 :=
        insert_subset (mem_inter.mpr ⟨hviB, hviE1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hwB, (mem_inter.mp hp).1⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) E1 (erase_subset _ _ hE1K') hBneE1)
      rw [card_pair hpvi.symm] at hle; omega
    have hwq : w ≠ q := fun h => by
      have hqvi : q ≠ vi := fun e => by
        have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ (mem_erase.mp (mem_inter.mp hq).2).2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
        rw [card_pair hvik.symm] at hle; omega
      have hsub : ({vi, q} : Finset (Fin n)) ⊆ B.1 ∩ E1 :=
        insert_subset (mem_inter.mpr ⟨hviB, hviE1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hwB, (mem_inter.mp hq).1⟩))
      have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) E1 (erase_subset _ _ hE1K') hBneE1)
      rw [card_pair hqvi.symm] at hle; omega
    exact ⟨B, hcB, hviB, w, mem_erase.mpr ⟨hwq, mem_erase.mpr ⟨hwp, hwPQ'⟩⟩, hwB⟩
  choose B_r hBrc hBrvi w_r hwRem hwBr using hex_rem
  have hrinj : Function.Injective (fun α : {x // x ∈ Si.erase α1} => (⟨w_r α, hwRem α⟩ : {x // x ∈ Rem})) := by
    intro αa αb heq; by_contra hne
    have hweq : w_r αa = w_r αb := congrArg Subtype.val heq
    have hBne : (B_r αa).1 ≠ (B_r αb).1 := fun e => by
      have hBeq : B_r αa = B_r αb := Subtype.ext e
      exact hne (Subtype.ext ((hBrc αa).symm.trans (hBeq ▸ hBrc αb)))
    have hwvi : w_r αa ≠ vi := fun h => by
      have hwPQ' : w_r αa ∈ P ∪ Q := erase_subset _ _ (erase_subset _ _ (hwRem αa))
      rcases mem_union.mp hwPQ' with hp' | hq'
      · have hsub : ({vj, vi} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hp').2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
        rw [card_pair hvij.symm] at hle; omega
      · have hsub : ({vk, vi} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hq').2, hviT⟩))
        have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
        rw [card_pair hvik.symm] at hle; omega
    have hsub : ({vi, w_r αa} : Finset (Fin n)) ⊆ (B_r αa).1 ∩ (B_r αb).1 :=
      insert_subset (mem_inter.mpr ⟨hBrvi αa, hBrvi αb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwBr αa, hweq ▸ hwBr αb⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_r αa).1 (erase_subset _ _ (B_r αa).2) (B_r αb).1 (erase_subset _ _ (B_r αb).2) hBne)
    rw [card_pair hwvi.symm] at hle; omega
  have hle := Fintype.card_le_of_injective _ hrinj
  simp only [Fintype.card_coe] at hle
  rw [card_erase_of_mem hα1, hAi4, hRem_card] at hle; omega

set_option maxHeartbeats 2400000 in
private lemma k19_partition_bounds {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c)
    {c : {A // A ∈ K.erase T} → Fin 19} (hc : Proper19 (K.erase T) c)
    {v0 v1 v2 : Fin n} (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv12 : v1 ≠ v2) (hT3 : T = {v0, v1, v2}) :
    let K' := K.erase T
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}
    let S02 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}
    let S12 := univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}
    let C3 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}
    S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 19 ∧
    (U K' c v0).card = S0.card + S01.card + S02.card + C3.card ∧
    (U K' c v1).card = S1.card + S01.card + S12.card + C3.card ∧
    (U K' c v2).card = S2.card + S02.card + S12.card + C3.card ∧
    (∀ δ : Fin 19, δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3) ∧
    (∑ δ : Fin 19, (M K' c δ).card = K'.card) ∧
    (∀ δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M K' c δ).card) ∧
    (∀ δ ∈ C3, 3 ≤ (M K' c δ).card) ∧
    (S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) +
     S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) +
     S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) +
     S01.card * max 2 ((S2.card + 4) / 3) +
     S02.card * max 2 ((S1.card + 4) / 3) +
     S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card ≤ K'.card) := by
  intro K' S0 S1 S2 S01 S02 S12 C3
  have hv0T : v0 ∈ T := hT3 ▸ by simp
  have hv1T : v1 ∈ T := hT3 ▸ by simp
  have hv2T : v2 ∈ T := hT3 ▸ by simp
  have hclass : ∀ γ : Fin 19, γ ∈ S0 ∨ γ ∈ S1 ∨ γ ∈ S2 ∨ γ ∈ S01 ∨ γ ∈ S02 ∨ γ ∈ S12 ∨ γ ∈ C3 := by
    intro γ
    have hne := H_nonempty hfull hc γ
    have hsub : H K' T c γ ⊆ {v0, v1, v2} := fun w hw => by rw [← hT3]; exact (mem_filter.mp hw).1
    by_cases h0 : v0 ∈ H K' T c γ <;> by_cases h1 : v1 ∈ H K' T c γ <;> by_cases h2 : v2 ∈ H K' T c γ
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm hsub (insert_subset h0 (insert_subset h1 (singleton_subset_iff.mpr h2)))⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (insert_subset h0 (singleton_subset_iff.mpr h1))⟩))))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; simp; simp; exact (h2 hw).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (insert_subset h0 (singleton_subset_iff.mpr h2))⟩)))))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; simp; exact (h1 hw).elim; simp
    · refine Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr h0)⟩)
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; simp; exact (h1 hw).elim; exact (h2 hw).elim
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (insert_subset h1 (singleton_subset_iff.mpr h2))⟩))))))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact (h0 hw).elim; simp; simp
    · refine Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr h1)⟩))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact (h0 hw).elim; simp; exact (h2 hw).elim
    · refine Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,
        Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr h2)⟩)))
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact (h0 hw).elim; exact (h1 hw).elim; simp
    · exfalso; obtain ⟨w, hw⟩ := hne
      have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl | rfl; exact h0 hw; exact h1 hw; exact h2 hw
  have hdisj_H : ∀ {A B : Finset (Fin n)}, A ≠ B →
      Disjoint (univ.filter fun γ : Fin 19 => H K' T c γ = A)
               (univ.filter fun γ : Fin 19 => H K' T c γ = B) := fun hne =>
    disjoint_left.mpr fun γ h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hne_s01 : ({v0} : Finset (Fin n)) ≠ {v1} := fun h => hv01 (singleton_injective h)
  have hne_s02 : ({v0} : Finset (Fin n)) ≠ {v2} := fun h => hv02 (singleton_injective h)
  have hne_s12 : ({v1} : Finset (Fin n)) ≠ {v2} := fun h => hv12 (singleton_injective h)
  have hne_12 : ∀ a b c : Fin n, b ≠ c → ({a} : Finset (Fin n)) ≠ {b, c} := fun a b c hbc h => by
    have := congrArg card h; rw [card_singleton, card_pair hbc] at this; omega
  have hne_13 : ∀ a : Fin n, ({a} : Finset (Fin n)) ≠ {v0, v1, v2} := fun a h => by
    have := congrArg card h; rw [card_singleton, ← hT3, unif T hTK] at this; omega
  have hne_23 : ∀ a b : Fin n, a ≠ b → ({a, b} : Finset (Fin n)) ≠ {v0, v1, v2} := fun a b hab h => by
    have := congrArg card h; rw [card_pair hab, ← hT3, unif T hTK] at this; omega
  have hne_p01_02 : ({v0, v1} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
    have hm : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'.symm; exact hv12 h'
  have hne_p01_12 : ({v0, v1} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
  have hne_p02_12 : ({v0, v2} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
    have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
  have huniv_eq : (univ : Finset (Fin 19)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
    ext γ; simp only [mem_univ, mem_union, true_iff]
    rcases hclass γ with h | h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd_S0_S1 : Disjoint S0 S1 := hdisj_H hne_s01
  have hd_01_S2 : Disjoint (S0 ∪ S1) S2 := disjoint_union_left.mpr ⟨hdisj_H hne_s02, hdisj_H hne_s12⟩
  have hd_012_S01 : Disjoint (S0 ∪ S1 ∪ S2) S01 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v1 hv01), hdisj_H (hne_12 v1 v0 v1 hv01)⟩,
     hdisj_H (hne_12 v2 v0 v1 hv01)⟩
  have hd_01201_S02 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01) S02 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v2 hv02), hdisj_H (hne_12 v1 v0 v2 hv02)⟩,
      hdisj_H (hne_12 v2 v0 v2 hv02)⟩, hdisj_H hne_p01_02⟩
  have hd_prev_S12 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02) S12 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_12 v0 v1 v2 hv12), hdisj_H (hne_12 v1 v1 v2 hv12)⟩,
      hdisj_H (hne_12 v2 v1 v2 hv12)⟩, hdisj_H hne_p01_12⟩, hdisj_H hne_p02_12⟩
  have hd_prev_C3 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12) C3 := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v0), hdisj_H (hne_13 v1)⟩, hdisj_H (hne_13 v2)⟩,
      hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v0 v2 hv02)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
  have h19_eq : S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 19 := by
    have h := congrArg card huniv_eq
    rw [card_univ, Fintype.card_fin,
        card_union_of_disjoint hd_prev_C3, card_union_of_disjoint hd_prev_S12,
        card_union_of_disjoint hd_01201_S02, card_union_of_disjoint hd_012_S01,
        card_union_of_disjoint hd_01_S2, card_union_of_disjoint hd_S0_S1] at h
    exact h.symm
  have hU0_eq : (U K' c v0).card = S0.card + S01.card + S02.card + C3.card := by
    have heq : U K' c v0 = S0 ∪ S01 ∪ S02 ∪ C3 := by
      ext γ; constructor
      · intro hγ
        have h0 : v0 ∈ H K' T c γ := mem_filter.mpr ⟨hv0T, hγ⟩
        rcases hclass γ with h | h | h | h | h | h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
        · rw [(mem_filter.mp h).2, mem_singleton] at h0; exact (hv01 h0).elim
        · rw [(mem_filter.mp h).2, mem_singleton] at h0; exact (hv02 h0).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · exact mem_union_left _ (mem_union_right _ h)
        · rw [(mem_filter.mp h).2, mem_insert, mem_singleton] at h0
          rcases h0 with h' | h'; exact (hv01 h').elim; exact (hv02 h').elim
        · exact mem_union_right _ h
      · intro hγ
        have h0 : v0 ∈ H K' T c γ := by
          simp only [mem_union] at hγ
          rcases hγ with ((h | h) | h) | h <;> rw [(mem_filter.mp h).2] <;> simp
        exact (mem_filter.mp h0).2
    have hdu1 : Disjoint S0 S01 := hdisj_H (hne_12 v0 v0 v1 hv01)
    have hdu2 : Disjoint (S0 ∪ S01) S02 := disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v2 hv02), hdisj_H hne_p01_02⟩
    have hdu3 : Disjoint (S0 ∪ S01 ∪ S02) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v0), hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v0 v2 hv02)⟩
    rw [heq, card_union_of_disjoint hdu3, card_union_of_disjoint hdu2, card_union_of_disjoint hdu1]
  have hU1_eq : (U K' c v1).card = S1.card + S01.card + S12.card + C3.card := by
    have heq : U K' c v1 = S1 ∪ S01 ∪ S12 ∪ C3 := by
      ext γ; constructor
      · intro hγ
        have h1 : v1 ∈ H K' T c γ := mem_filter.mpr ⟨hv1T, hγ⟩
        rcases hclass γ with h | h | h | h | h | h | h
        · rw [(mem_filter.mp h).2, mem_singleton] at h1; exact (hv01 h1.symm).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
        · rw [(mem_filter.mp h).2, mem_singleton] at h1; exact (hv12 h1).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · rw [(mem_filter.mp h).2, mem_insert, mem_singleton] at h1
          rcases h1 with h' | h'; exact (hv01 h'.symm).elim; exact (hv12 h').elim
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h
      · intro hγ
        have h1 : v1 ∈ H K' T c γ := by
          simp only [mem_union] at hγ
          rcases hγ with ((h | h) | h) | h <;> rw [(mem_filter.mp h).2] <;> simp
        exact (mem_filter.mp h1).2
    have hdu1 : Disjoint S1 S01 := hdisj_H (hne_12 v1 v0 v1 hv01)
    have hdu2 : Disjoint (S1 ∪ S01) S12 := disjoint_union_left.mpr ⟨hdisj_H (hne_12 v1 v1 v2 hv12), hdisj_H hne_p01_12⟩
    have hdu3 : Disjoint (S1 ∪ S01 ∪ S12) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v1), hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
    rw [heq, card_union_of_disjoint hdu3, card_union_of_disjoint hdu2, card_union_of_disjoint hdu1]
  have hU2_eq : (U K' c v2).card = S2.card + S02.card + S12.card + C3.card := by
    have heq : U K' c v2 = S2 ∪ S02 ∪ S12 ∪ C3 := by
      ext γ; constructor
      · intro hγ
        have h2 : v2 ∈ H K' T c γ := mem_filter.mpr ⟨hv2T, hγ⟩
        rcases hclass γ with h | h | h | h | h | h | h
        · rw [(mem_filter.mp h).2, mem_singleton] at h2; exact (hv02 h2.symm).elim
        · rw [(mem_filter.mp h).2, mem_singleton] at h2; exact (hv12 h2.symm).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
        · rw [(mem_filter.mp h).2, mem_insert, mem_singleton] at h2
          rcases h2 with h' | h'; exact (hv02 h'.symm).elim; exact (hv12 h'.symm).elim
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h
      · intro hγ
        have h2 : v2 ∈ H K' T c γ := by
          simp only [mem_union] at hγ
          rcases hγ with ((h | h) | h) | h <;> rw [(mem_filter.mp h).2] <;> simp
        exact (mem_filter.mp h2).2
    have hdu1 : Disjoint S2 S02 := hdisj_H (hne_12 v2 v0 v2 hv02)
    have hdu2 : Disjoint (S2 ∪ S02) S12 := disjoint_union_left.mpr ⟨hdisj_H (hne_12 v2 v1 v2 hv12), hdisj_H hne_p02_12⟩
    have hdu3 : Disjoint (S2 ∪ S02 ∪ S12) C3 := disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨hdisj_H (hne_13 v2), hdisj_H (hne_23 v0 v2 hv02)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
    rw [heq, card_union_of_disjoint hdu3, card_union_of_disjoint hdu2, card_union_of_disjoint hdu1]
  have hsum_M : ∑ δ : Fin 19, (M K' c δ).card = K'.card := by
    have hbi : (univ : Finset (Fin 19)).biUnion (M K' c) = K' := by
      ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      exact ⟨fun ⟨_, hB, _⟩ => hB, fun hB => ⟨c ⟨B, hB⟩, hB, hB, rfl⟩⟩
    have hpwM : ((univ : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint (M K' c) := fun γ₁ _ γ₂ _ hne =>
      disjoint_left.mpr fun B h1 h2 => by
        obtain ⟨_, hc1⟩ := (mem_filter.mp h1).2; obtain ⟨_, hc2⟩ := (mem_filter.mp h2).2
        exact hne (hc1.symm.trans hc2)
    rw [← card_biUnion hpwM, hbi]
  have hcompl0 : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v0).card = S1.card + S2.card + S12.card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v0) = univ \ U K' c v0 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl1 : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v1).card = S0.card + S2.card + S02.card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v1) = univ \ U K' c v1 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl2 : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v2).card = S0.card + S1.card + S01.card := by
    have hs : (univ.filter fun γ : Fin 19 => γ ∉ U K' c v2) = univ \ U K' c v2 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hlb_S0 : ∀ δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ (M K' c δ).card := by
    intro δ hδ
    have h1 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_singleton] at h1
    have hδ2 : δ ∉ U K' c v2 := fun h => by
      have hm : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, h⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at hm; exact hv02 hm.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hδ2
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    have hkb := kempe_bridge_bound hTK unif linear hfull hc hv01 hv02 hv12 hT3 hδ
    rw [hcompl0] at hkb
    change 1 ≤ (M K' c δ).card at h1
    change _ ≤ 4 + 6 * ((M K' c δ).card - 1) at hkb
    change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m
    omega
  have hlb_S1 : ∀ δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ (M K' c δ).card := by
    intro δ hδ
    have h1 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_singleton] at h1
    have hδ2 : δ ∉ U K' c v2 := fun h => by
      have hm : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, h⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at hm; exact hv12 hm.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hδ2
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    have hkb := kempe_bridge_bound hTK unif linear hfull hc hv01.symm hv12 hv02 (hT3.trans triple_swap12) hδ
    rw [hcompl1] at hkb
    change 1 ≤ (M K' c δ).card at h1
    change _ ≤ 4 + 6 * ((M K' c δ).card - 1) at hkb
    change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m
    omega
  have hlb_S2 : ∀ δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ (M K' c δ).card := by
    intro δ hδ
    have h1 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_singleton] at h1
    have hδ1 : δ ∉ U K' c v1 := fun h => by
      have hm : v1 ∈ H K' T c δ := mem_filter.mpr ⟨hv1T, h⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at hm; exact hv12 hm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv1T hδ1
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    have hkb := kempe_bridge_bound hTK unif linear hfull hc hv02.symm hv12.symm hv01 (hT3.trans triple_rot2) hδ
    rw [hcompl2] at hkb
    change 1 ≤ (M K' c δ).card at h1
    change _ ≤ 4 + 6 * ((M K' c δ).card - 1) at hkb
    change S1.card + 1 ≤ 3 * (M K' c δ).card at h1m
    omega
  have hlb_S01 : ∀ δ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M K' c δ).card := by
    intro δ hδ
    have h2 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_pair hv01] at h2
    have hδ2 : δ ∉ U K' c v2 := fun h => by
      have hm : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, h⟩
      rw [(mem_filter.mp hδ).2, mem_insert, mem_singleton] at hm
      rcases hm with h' | h'; exact hv02 h'.symm; exact hv12 h'.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hδ2
    rw [(mem_filter.mp hδ).2, card_pair hv01] at h1m
    change 2 ≤ (M K' c δ).card at h2
    change S2.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_S02 : ∀ δ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M K' c δ).card := by
    intro δ hδ
    have h2 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_pair hv02] at h2
    have hδ1 : δ ∉ U K' c v1 := fun h => by
      have hm : v1 ∈ H K' T c δ := mem_filter.mpr ⟨hv1T, h⟩
      rw [(mem_filter.mp hδ).2, mem_insert, mem_singleton] at hm
      rcases hm with h' | h'; exact hv01 h'.symm; exact hv12 h'
    have h1m := one_move_bound hTK unif linear hfull hc δ hv1T hδ1
    rw [(mem_filter.mp hδ).2, card_pair hv02] at h1m
    change 2 ≤ (M K' c δ).card at h2
    change S1.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_S12 : ∀ δ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M K' c δ).card := by
    intro δ hδ
    have h2 := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, card_pair hv12] at h2
    have hδ0 : δ ∉ U K' c v0 := fun h => by
      have hm : v0 ∈ H K' T c δ := mem_filter.mpr ⟨hv0T, h⟩
      rw [(mem_filter.mp hδ).2, mem_insert, mem_singleton] at hm
      rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
    have h1m := one_move_bound hTK unif linear hfull hc δ hv0T hδ0
    rw [(mem_filter.mp hδ).2, card_pair hv12] at h1m
    change 2 ≤ (M K' c δ).card at h2
    change S0.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_C3 : ∀ δ ∈ C3, 3 ≤ (M K' c δ).card := by
    intro δ hδ
    have h3 := H_card_le_M_card hTK linear (c := c) δ
    rw [(mem_filter.mp hδ).2, ← hT3, unif T hTK] at h3; exact h3
  have hlb_sum :
      S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) +
      S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) +
      S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) +
      S01.card * max 2 ((S2.card + 4) / 3) +
      S02.card * max 2 ((S1.card + 4) / 3) +
      S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card ≤ K'.card := by
    have hsplit : ∑ δ : Fin 19, (M K' c δ).card =
        (∑ δ ∈ S0, (M K' c δ).card) + (∑ δ ∈ S1, (M K' c δ).card) + (∑ δ ∈ S2, (M K' c δ).card) +
        (∑ δ ∈ S01, (M K' c δ).card) + (∑ δ ∈ S02, (M K' c δ).card) +
        (∑ δ ∈ S12, (M K' c δ).card) + (∑ δ ∈ C3, (M K' c δ).card) := by
      rw [huniv_eq, sum_union hd_prev_C3, sum_union hd_prev_S12, sum_union hd_01201_S02,
          sum_union hd_012_S01, sum_union hd_01_S2, sum_union hd_S0_S1]
    have s0 : S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ ∑ δ ∈ S0, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S0
    have s1 : S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ ∑ δ ∈ S1, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S1
    have s2 : S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ ∑ δ ∈ S2, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S2
    have s01 : S01.card * max 2 ((S2.card + 4) / 3) ≤ ∑ δ ∈ S01, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S01, max 2 ((S2.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S01
    have s02 : S02.card * max 2 ((S1.card + 4) / 3) ≤ ∑ δ ∈ S02, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S02, max 2 ((S1.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S02
    have s12 : S12.card * max 2 ((S0.card + 4) / 3) ≤ ∑ δ ∈ S12, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ S12, max 2 ((S0.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hlb_S12
    have sc3 : 3 * C3.card ≤ ∑ δ ∈ C3, (M K' c δ).card := by
      calc _ = ∑ _δ ∈ C3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum hlb_C3
    omega
  exact ⟨h19_eq, hU0_eq, hU1_eq, hU2_eq, hclass, hsum_M, hlb_S0, hlb_S1, hlb_S2, hlb_S01, hlb_S02, hlb_S12, hlb_C3, hlb_sum⟩

/-- Closure of `|K| <= 49`, max degree `<= 10` on `Fin 19` via Kempe-Bridge (`0` obstructions). -/
private theorem close_k19_le49 {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 49 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10) →
      ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle49 hKle unif linear hdeg10
    by_cases hlt : K.card ≤ M_cap
    · exact ih K (by omega) hlt unif linear hdeg10
    have hKeq : K.card = M_cap + 1 := by omega
    have hKne : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨T, hTK, hTmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter fun A => v ∈ A).card) hKne
    have hK'_card : (K.erase T).card ≤ M_cap := by rw [card_erase_of_mem hTK]; omega
    obtain ⟨c, hc⟩ := ih (K.erase T) (by omega) hK'_card
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      (fun v => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg10 v))
    by_contra hfull
    let K' := K.erase T
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hTu⟩ := card_eq_three.mp (unif T hTK)
    let f : Fin n → ℕ := fun v => (Aset K' T c v).card
    have hex_ord : ∃ v0 v1 v2 : Fin n, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧ f v0 ≤ f v1 ∧ f v1 ≤ f v2 := by
      by_cases h01 : f u0 ≤ f u1
      · by_cases h12 : f u1 ≤ f u2
        · exact ⟨u0, u1, u2, hu01, hu02, hu12, hTu, h01, h12⟩
        · by_cases h02 : f u0 ≤ f u2
          · exact ⟨u0, u2, u1, hu02, hu01, hu12.symm, hTu.trans triple_swap23, h02, by omega⟩
          · exact ⟨u2, u0, u1, hu02.symm, hu12.symm, hu01, hTu.trans triple_rot2, by omega, h01⟩
      · by_cases h02 : f u0 ≤ f u2
        · exact ⟨u1, u0, u2, hu01.symm, hu12, hu02, hTu.trans triple_swap12, by omega, h02⟩
        · by_cases h12 : f u1 ≤ f u2
          · exact ⟨u1, u2, u0, hu12, hu01.symm, hu02.symm, (hTu.trans triple_swap12).trans triple_swap23, h12, by omega⟩
          · exact ⟨u2, u1, u0, hu12.symm, hu02.symm, hu01.symm, hTu.trans triple_rev, by omega, by omega⟩
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT3, ha01, ha12⟩ := hex_ord
    have hpb := k19_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h19_eq, hU0_eq, hU1_eq, hU2_eq, _, _, _, _, _, _, _, _, _, hlb_sum⟩
    have hv0T : v0 ∈ T := hT3 ▸ by simp
    have hv1T : v1 ∈ T := hT3 ▸ by simp
    have hv2T : v2 ∈ T := hT3 ▸ by simp
    have hd0 : (Aset K' T c v0).card + (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv0T; rw [← U_card_eq hc v0, hU0_eq] at this; exact this
    have hd1 : (Aset K' T c v1).card + (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv1T; rw [← U_card_eq hc v1, hU1_eq] at this; exact this
    have hd2 : (Aset K' T c v2).card + (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card ≤ 9 := by
      have := deg_avoid_T_le_9 hTK hdeg10 hv2T; rw [← U_card_eq hc v2, hU2_eq] at this; exact this
    have hUne : (univ : Finset (Fin n)).Nonempty := ⟨v0, mem_univ v0⟩
    obtain ⟨vstar, _, hvmax⟩ := exists_max_image (univ : Finset (Fin n)) (fun v => (K.filter fun B => v ∈ B).card) hUne
    let Sstar := K.filter fun B => vstar ∈ B
    let m := Sstar.card
    have hm1 : 1 ≤ m := by
      have hpos : 0 < (K.filter fun B => v0 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0T⟩⟩
      have hle := hvmax v0 (mem_univ v0); dsimp only [m, Sstar]; omega
    have hm2 : m ≤ 10 := hdeg10 vstar
    have hT_deg_sum : ∑ v ∈ T, (K.filter fun B => v ∈ B).card =
        (U K' c v0).card + (U K' c v1).card + (U K' c v2).card + 3 := by
      have hdeg_plus : ∀ v ∈ T, (K.filter fun B => v ∈ B).card = (U K' c v).card + 1 := fun v hv => by
        rw [U_card_eq hc v]
        have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
          ext B; simp only [K', mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv⟩)]
        have hpos : 0 < (K.filter fun B => v ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv⟩⟩
        omega
      have hv0_not : v0 ∉ ({v1, v2} : Finset (Fin n)) := fun h => by
        rw [mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hv01 rfl; exact hv02 rfl
      rw [hT3, sum_insert hv0_not, sum_pair hv12,
          hdeg_plus v0 hv0T, hdeg_plus v1 hv1T, hdeg_plus v2 hv2T]; ring
    let D := (U K' c v0).card + (U K' c v1).card + (U K' c v2).card
    have hD_val : D = 38 - ((Aset K' T c v0).card + (Aset K' T c v1).card + (Aset K' T c v2).card) +
        (univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}).card := by
      dsimp only [D, K']; omega
    have hD_3m : D + 3 ≤ 3 * m := by
      have hle : ∑ v ∈ T, (K.filter fun B => v ∈ B).card ≤ ∑ _v ∈ T, m :=
        sum_le_sum fun v _ => hvmax v (mem_univ v)
      rw [sum_const, smul_eq_mul, unif T hTK, hT_deg_sum] at hle; dsimp only [D]; omega
    have hstar_bd : m * (D + 4) ≤ m * m + 3 * (M_cap + 1) := by
      have hmin_sum : m * (D + 3) ≤ ∑ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card := by
        calc m * (D + 3) = ∑ _B ∈ Sstar, (∑ v ∈ T, (K.filter fun E => v ∈ E).card) := by
              rw [sum_const, smul_eq_mul, hT_deg_sum]
          _ ≤ ∑ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card :=
              sum_le_sum fun B hB => hTmin B (mem_filter.mp hB).1
      have hpair_disj : (Sstar : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase vstar) := by
        intro B₁ h1 B₂ h2 hne
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hsub : ({vstar, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
        have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
      have hother_sum : ∑ B ∈ Sstar, ∑ v ∈ B.erase vstar, (K.filter fun E => v ∈ E).card ≤
          3 * K.card - m := by
        rw [← sum_biUnion hpair_disj]
        have hsub : Sstar.biUnion (fun B => B.erase vstar) ⊆ (univ : Finset (Fin n)).erase vstar := by
          intro w hw; obtain ⟨_, _, hw'⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨(mem_erase.mp hw').1, mem_univ w⟩
        have hle1 := sum_le_sum_of_subset (f := fun v => (K.filter fun E => v ∈ E).card) hsub
        have htot : ∑ v : Fin n, (K.filter fun E => v ∈ E).card = 3 * K.card := by
          calc ∑ v : Fin n, (K.filter fun E => v ∈ E).card
              = ∑ v : Fin n, ∑ E ∈ K, if v ∈ E then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
            _ = ∑ E ∈ K, ∑ v : Fin n, if v ∈ E then 1 else 0 := sum_comm
            _ = ∑ E ∈ K, E.card := sum_congr rfl fun E _ => by rw [← card_filter]; simp
            _ = ∑ _E ∈ K, 3 := sum_congr rfl unif
            _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have her := add_sum_erase (univ : Finset (Fin n)) (fun v => (K.filter fun E => v ∈ E).card) (mem_univ vstar)
        dsimp only [m, Sstar] at hle1 ⊢; omega
      have hsplit_star : ∑ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card =
          m * m + ∑ B ∈ Sstar, ∑ v ∈ B.erase vstar, (K.filter fun E => v ∈ E).card := by
        have h1 : ∀ B ∈ Sstar, ∑ v ∈ B, (K.filter fun E => v ∈ E).card =
            m + ∑ v ∈ B.erase vstar, (K.filter fun E => v ∈ E).card := fun B hB =>
          (add_sum_erase B (fun v => (K.filter fun E => v ∈ E).card) (mem_filter.mp hB).2).symm
        rw [sum_congr rfl h1, sum_add_distrib, sum_const, smul_eq_mul]
      have hm_leK : m ≤ K.card := card_le_card (filter_subset _ _)
      have h1 : m * (D + 3) + m ≤ m * m + 3 * K.card := by omega
      have h2 : m * (D + 4) = m * (D + 3) + m := by ring
      omega
    have hK'_eq : (K.erase T).card = M_cap := by rw [card_erase_of_mem hTK]; omega
    change (Aset (K.erase T) T c v0).card ≤ (Aset (K.erase T) T c v1).card at ha01
    change (Aset (K.erase T) T c v1).card ≤ (Aset (K.erase T) T c v2).card at ha12
    exact checkN19_le49_sound checkN19_le49_ok ha01 ha12 h19_eq hd0 hd1 hd2 hm1 hm2
      (by rw [← hD_val]; exact hD_3m) (by rw [← hD_val]; exact hstar_bd.trans (by omega))
      (by omega)

set_option maxHeartbeats 3200000 in
/-- **Master `Fin 19` Closure (`|K| <= 57`, `<= 1` vertex of degree `10`)**:
Any `3`-uniform linear hypergraph with `|K| <= 57`, max degree `<= 10`, and at most `1` vertex
of degree `10` is `19`-edge-colorable. -/
theorem close_k19_le57_deg10_le2 {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 57 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10) →
      ((univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10).card ≤ 2 →
      ∃ c : {A // A ∈ K} → Fin 19, Proper19 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle57 hKle unif linear hdeg10 hD10
    by_cases hlt : K.card ≤ M_cap
    · exact ih K (by omega) hlt unif linear hdeg10 hD10
    by_cases hle49 : M_cap + 1 ≤ 49
    · exact close_k19_le49 (M_cap + 1) K hle49 hKle unif linear hdeg10
    have hKeq : K.card = M_cap + 1 := by omega
    let D10 := (univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 10
    have hexT : ∃ T ∈ K, (∀ v ∈ T, (K.filter fun B => v ∈ B).card ≤ 9) ∧
        (∀ B ∈ K, ∀ v ∈ T, v ∈ B → ∃ w ∈ B.erase v, (K.filter fun A => w ∈ A).card ≤ 9) := by
      have hhit_bad : ∀ (Bad : Finset (Fin n)), Bad.card ≤ 3 →
          ∃ T ∈ K, ¬ (T ∩ Bad).Nonempty := by
        intro Bad hBad3
        have hle30 : (K.filter fun B => (B ∩ Bad).Nonempty).card ≤ 30 := by
          have hsub : K.filter (fun B => (B ∩ Bad).Nonempty) ⊆ Bad.biUnion (fun v => K.filter fun B => v ∈ B) := by
            intro B hB
            obtain ⟨hBK, v, hv⟩ := mem_filter.mp hB
            exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).2, mem_filter.mpr ⟨hBK, (mem_inter.mp hv).1⟩⟩
          calc (K.filter fun B => (B ∩ Bad).Nonempty).card
              ≤ (Bad.biUnion (fun v => K.filter fun B => v ∈ B)).card := card_le_card hsub
            _ ≤ ∑ v ∈ Bad, (K.filter fun B => v ∈ B).card := card_biUnion_le
            _ ≤ ∑ _v ∈ Bad, 10 := sum_le_sum fun v _ => hdeg10 v
            _ = Bad.card * 10 := by rw [sum_const, smul_eq_mul]
            _ ≤ 30 := by omega
        have hsp := card_filter_add_card_filter_not (s := K) (p := fun B => (B ∩ Bad).Nonempty)
        have hpos : 0 < (K.filter fun B => ¬ (B ∩ Bad).Nonempty).card := by omega
        obtain ⟨T, hT⟩ := card_pos.mp hpos
        exact ⟨T, (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩
      by_cases hexB : ∃ Bstar ∈ K, D10 ⊆ Bstar
      · obtain ⟨Bstar, hBsK, hDsub⟩ := hexB
        obtain ⟨T, hTK, hTdisj⟩ := hhit_bad Bstar (by rw [unif Bstar hBsK])
        refine ⟨T, hTK, fun v hvT => ?_, fun B hBK v hvT hvB => ?_⟩
        · have hv_not : v ∉ D10 := fun hvD => hTdisj ⟨v, mem_inter.mpr ⟨hvT, hDsub hvD⟩⟩
          have hle := hdeg10 v
          have hne10 : (K.filter fun B => v ∈ B).card ≠ 10 := fun h => hv_not (mem_filter.mpr ⟨mem_univ v, h⟩)
          omega
        · by_contra hno; push Not at hno
          have hsubD : B.erase v ⊆ D10 := fun w hw => by
            have h10 := hno w hw; have hle := hdeg10 w
            exact mem_filter.mpr ⟨mem_univ w, by omega⟩
          have hBne : B ≠ Bstar := fun heq => hTdisj ⟨v, mem_inter.mpr ⟨hvT, heq ▸ hvB⟩⟩
          have hsubI : B.erase v ⊆ B ∩ Bstar := fun w hw =>
            mem_inter.mpr ⟨erase_subset _ _ hw, hDsub (hsubD hw)⟩
          have hle := (card_le_card hsubI).trans (linear B hBK Bstar hBsK hBne)
          rw [card_erase_of_mem hvB, unif B hBK] at hle; omega
      · obtain ⟨T, hTK, hTdisj⟩ := hhit_bad D10 (by have : D10.card ≤ 2 := hD10; omega)
        refine ⟨T, hTK, fun v hvT => ?_, fun B hBK v hvT hvB => ?_⟩
        · have hv_not : v ∉ D10 := fun hvD => hTdisj ⟨v, mem_inter.mpr ⟨hvT, hvD⟩⟩
          have hle := hdeg10 v
          have hne10 : (K.filter fun B => v ∈ B).card ≠ 10 := fun h => hv_not (mem_filter.mpr ⟨mem_univ v, h⟩)
          omega
        · by_contra hno; push Not at hno
          have hsubD : B.erase v ⊆ D10 := fun w hw => by
            have h10 := hno w hw; have hle := hdeg10 w
            exact mem_filter.mpr ⟨mem_univ w, by omega⟩
          have heqD : B.erase v = D10 := eq_of_subset_of_card_le hsubD
            (by rw [card_erase_of_mem hvB, unif B hBK]; exact hD10)
          exact hexB ⟨B, hBK, heqD ▸ erase_subset v B⟩
    obtain ⟨T, hTK, hTdeg9, hBdeg9⟩ := hexT
    let K' := K.erase T
    have hK'_card : K'.card ≤ M_cap := by dsimp only [K']; rw [card_erase_of_mem hTK]; omega
    have hD10' : ((univ : Finset (Fin n)).filter fun v => (K'.filter fun B => v ∈ B).card = 10).card ≤ 2 := by
      refine (card_le_card fun v hv => ?_).trans hD10
      have h10 := (mem_filter.mp hv).2
      have hle1 : (K'.filter fun B => v ∈ B).card ≤ (K.filter fun B => v ∈ B).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have hle2 := hdeg10 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    obtain ⟨c, hc⟩ := ih K' (by omega) hK'_card
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      (fun v => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg10 v))
      hD10'
    by_contra hfull
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hTu⟩ := card_eq_three.mp (unif T hTK)
    let f : Fin n → ℕ := fun v => (Aset K' T c v).card
    have hex_ord : ∃ v0 v1 v2 : Fin n, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧ f v0 ≤ f v1 ∧ f v1 ≤ f v2 := by
      by_cases h01 : f u0 ≤ f u1
      · by_cases h12 : f u1 ≤ f u2
        · exact ⟨u0, u1, u2, hu01, hu02, hu12, hTu, h01, h12⟩
        · by_cases h02 : f u0 ≤ f u2
          · exact ⟨u0, u2, u1, hu02, hu01, hu12.symm, hTu.trans triple_swap23, h02, by omega⟩
          · exact ⟨u2, u0, u1, hu02.symm, hu12.symm, hu01, hTu.trans triple_rot2, by omega, h01⟩
      · by_cases h02 : f u0 ≤ f u2
        · exact ⟨u1, u0, u2, hu01.symm, hu12, hu02, hTu.trans triple_swap12, by omega, h02⟩
        · by_cases h12 : f u1 ≤ f u2
          · exact ⟨u1, u2, u0, hu12, hu01.symm, hu02.symm, (hTu.trans triple_swap12).trans triple_swap23, h12, by omega⟩
          · exact ⟨u2, u1, u0, hu12.symm, hu02.symm, hu01.symm, hTu.trans triple_rev, by omega, by omega⟩
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT3, ha01, ha12⟩ := hex_ord
    have hv0T : v0 ∈ T := hT3 ▸ by simp
    have hv1T : v1 ∈ T := hT3 ▸ by simp
    have hv2T : v2 ∈ T := hT3 ▸ by simp
    have hdeg9_0 : (K.filter fun B => v0 ∈ B).card ≤ 9 := hTdeg9 v0 hv0T
    have hdeg9_1 : (K.filter fun B => v1 ∈ B).card ≤ 9 := hTdeg9 v1 hv1T
    have hdeg9_2 : (K.filter fun B => v2 ∈ B).card ≤ 9 := hTdeg9 v2 hv2T
    have hpb := k19_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h19_eq, hU0_eq, hU1_eq, hU2_eq, hclass, hsum_M, hlb_S0, hlb_S1, hlb_S2, hlb_S01, hlb_S02, hlb_S12, hlb_C3, _⟩
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1}
    let S02 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v2}
    let S12 := univ.filter fun γ : Fin 19 => H K' T c γ = {v1, v2}
    let C3 := univ.filter fun γ : Fin 19 => H K' T c γ = {v0, v1, v2}
    change ∀ δ : Fin 19, δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3 at hclass
    change ∑ δ : Fin 19, (M K' c δ).card = K'.card at hsum_M
    change ∀ δ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ (M K' c δ).card at hlb_S0
    change ∀ δ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ (M K' c δ).card at hlb_S1
    change ∀ δ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ (M K' c δ).card at hlb_S2
    change ∀ δ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M K' c δ).card at hlb_S01
    change ∀ δ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M K' c δ).card at hlb_S02
    change ∀ δ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M K' c δ).card at hlb_S12
    change ∀ δ ∈ C3, 3 ≤ (M K' c δ).card at hlb_C3
    have hU_le8 : ∀ v ∈ T, (U K' c v).card ≤ 8 := fun v hv => by
      rw [U_card_eq hc v]
      have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
        ext B; simp only [K', mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv⟩)]
      have := hTdeg9 v hv; omega
    have hd0 : S0.card + S01.card + S02.card + C3.card ≤ 8 := by rw [← hU0_eq]; exact hU_le8 v0 hv0T
    have hd1 : S1.card + S01.card + S12.card + C3.card ≤ 8 := by rw [← hU1_eq]; exact hU_le8 v1 hv1T
    have hd2 : S2.card + S02.card + S12.card + C3.card ≤ 8 := by rw [← hU2_eq]; exact hU_le8 v2 hv2T
    have hS0_ge3 : ∀ δ ∈ S0, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 := singleton_card_ge_3 hTK unif linear hfull hc hdeg9_0 hv01 hv02 hv12 hT3 hδ
      change 3 ≤ (M K' c δ).card at h3
      have h1 := hlb_S0 δ hδ; omega
    have hS1_ge3 : ∀ δ ∈ S1, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 := singleton_card_ge_3 hTK unif linear hfull hc hdeg9_1 hv01.symm hv12 hv02 (hT3.trans triple_swap12) hδ
      change 3 ≤ (M K' c δ).card at h3
      have h1 := hlb_S1 δ hδ; omega
    have hS2_ge3 : ∀ δ ∈ S2, max 3 ((S1.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 := singleton_card_ge_3 hTK unif linear hfull hc hdeg9_2 hv02.symm hv12.symm hv01 (hT3.trans triple_rot2) hδ
      change 3 ≤ (M K' c δ).card at h3
      have h1 := hlb_S2 δ hδ; omega
    have hlb_d8 : S0.card * max 3 ((S2.card + 3) / 3) + S1.card * max 3 ((S2.card + 3) / 3) +
        S2.card * max 3 ((S1.card + 3) / 3) + S01.card * max 2 ((S2.card + 4) / 3) +
        S02.card * max 2 ((S1.card + 4) / 3) + S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card + 1 ≤ 57 := by
      have hdisj_H : ∀ {A B : Finset (Fin n)}, A ≠ B →
          Disjoint (univ.filter fun γ : Fin 19 => H K' T c γ = A)
                   (univ.filter fun γ : Fin 19 => H K' T c γ = B) := fun hne =>
        disjoint_left.mpr fun γ h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      have hne_s01 : ({v0} : Finset (Fin n)) ≠ {v1} := fun h => hv01 (singleton_injective h)
      have hne_s02 : ({v0} : Finset (Fin n)) ≠ {v2} := fun h => hv02 (singleton_injective h)
      have hne_s12 : ({v1} : Finset (Fin n)) ≠ {v2} := fun h => hv12 (singleton_injective h)
      have hne_12 : ∀ a b c : Fin n, b ≠ c → ({a} : Finset (Fin n)) ≠ {b, c} := fun a b c hbc h => by
        have := congrArg card h; rw [card_singleton, card_pair hbc] at this; omega
      have hne_13 : ∀ a : Fin n, ({a} : Finset (Fin n)) ≠ {v0, v1, v2} := fun a h => by
        have := congrArg card h; rw [card_singleton, ← hT3, unif T hTK] at this; omega
      have hne_23 : ∀ a b : Fin n, a ≠ b → ({a, b} : Finset (Fin n)) ≠ {v0, v1, v2} := fun a b hab h => by
        have := congrArg card h; rw [card_pair hab, ← hT3, unif T hTK] at this; omega
      have hne_p01_02 : ({v0, v1} : Finset (Fin n)) ≠ {v0, v2} := fun h => by
        have hm : v1 ∈ ({v0, v2} : Finset (Fin n)) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'.symm; exact hv12 h'
      have hne_p01_12 : ({v0, v1} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
        have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
      have hne_p02_12 : ({v0, v2} : Finset (Fin n)) ≠ {v1, v2} := fun h => by
        have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := h ▸ by simp
        simp only [mem_insert, mem_singleton] at hm; rcases hm with h' | h'; exact hv01 h'; exact hv02 h'
      have huniv_eq : (univ : Finset (Fin 19)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
        ext γ; simp only [mem_univ, mem_union, true_iff]
        rcases hclass γ with h | h | h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hsplit : ∑ δ : Fin 19, (M K' c δ).card =
          (∑ δ ∈ S0, (M K' c δ).card) + (∑ δ ∈ S1, (M K' c δ).card) + (∑ δ ∈ S2, (M K' c δ).card) +
          (∑ δ ∈ S01, (M K' c δ).card) + (∑ δ ∈ S02, (M K' c δ).card) +
          (∑ δ ∈ S12, (M K' c δ).card) + (∑ δ ∈ C3, (M K' c δ).card) := by
        have hd_S0_S1 : Disjoint S0 S1 := hdisj_H hne_s01
        have hd_01_S2 : Disjoint (S0 ∪ S1) S2 := disjoint_union_left.mpr ⟨hdisj_H hne_s02, hdisj_H hne_s12⟩
        have hd_012_S01 : Disjoint (S0 ∪ S1 ∪ S2) S01 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_12 v0 v0 v1 hv01), hdisj_H (hne_12 v1 v0 v1 hv01)⟩,
            hdisj_H (hne_12 v2 v0 v1 hv01)⟩
        have hd_01201_S02 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01) S02 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨hdisj_H (hne_12 v0 v0 v2 hv02), hdisj_H (hne_12 v1 v0 v2 hv02)⟩, hdisj_H (hne_12 v2 v0 v2 hv02)⟩,
            hdisj_H hne_p01_02⟩
        have hd_prev_S12 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02) S12 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨hdisj_H (hne_12 v0 v1 v2 hv12), hdisj_H (hne_12 v1 v1 v2 hv12)⟩, hdisj_H (hne_12 v2 v1 v2 hv12)⟩,
            hdisj_H hne_p01_12⟩, hdisj_H hne_p02_12⟩
        have hd_prev_C3 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12) C3 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr
            ⟨disjoint_union_left.mpr ⟨hdisj_H (hne_13 v0), hdisj_H (hne_13 v1)⟩, hdisj_H (hne_13 v2)⟩,
            hdisj_H (hne_23 v0 v1 hv01)⟩, hdisj_H (hne_23 v0 v2 hv02)⟩, hdisj_H (hne_23 v1 v2 hv12)⟩
        rw [huniv_eq, sum_union hd_prev_C3, sum_union hd_prev_S12, sum_union hd_01201_S02,
            sum_union hd_012_S01, sum_union hd_01_S2, sum_union hd_S0_S1]
      have s0 : S0.card * max 3 ((S2.card + 3) / 3) ≤ ∑ δ ∈ S0, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S0, max 3 ((S2.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hS0_ge3
      have s1 : S1.card * max 3 ((S2.card + 3) / 3) ≤ ∑ δ ∈ S1, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S1, max 3 ((S2.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hS1_ge3
      have s2 : S2.card * max 3 ((S1.card + 3) / 3) ≤ ∑ δ ∈ S2, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S2, max 3 ((S1.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hS2_ge3
      have s01 : S01.card * max 2 ((S2.card + 4) / 3) ≤ ∑ δ ∈ S01, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S01, max 2 ((S2.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hlb_S01
      have s02 : S02.card * max 2 ((S1.card + 4) / 3) ≤ ∑ δ ∈ S02, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S02, max 2 ((S1.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hlb_S02
      have s12 : S12.card * max 2 ((S0.card + 4) / 3) ≤ ∑ δ ∈ S12, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ S12, max 2 ((S0.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hlb_S12
      have sc3 : 3 * C3.card ≤ ∑ δ ∈ C3, (M K' c δ).card := by
        calc _ = ∑ _δ ∈ C3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum hlb_C3
      omega
    change S0.card ≤ S1.card at ha01
    change S1.card ≤ S2.card at ha12
    change S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 19 at h19_eq
    have hcases := checkN19_d8_57_sound checkN19_d8_57_ok ha01 ha12 h19_eq hd0 hd1 hd2 hlb_d8
    let Two := univ.filter fun δ : Fin 19 => (M K' c δ).card = 2
    have hge3_notTwo : ∀ δ : Fin 19, δ ∉ Two → 3 ≤ (M K' c δ).card := by
      intro δ hnot
      have hne2 : (M K' c δ).card ≠ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ δ, h⟩)
      rcases hclass δ with h | h | h | h | h | h | h
      · have := hS0_ge3 δ h; omega
      · have := hS1_ge3 δ h; omega
      · have := hS2_ge3 δ h; omega
      · have := hlb_S01 δ h; omega
      · have := hlb_S02 δ h; omega
      · have := hlb_S12 δ h; omega
      · exact hlb_C3 δ h
    have hTwo_ne : Two.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have h57 : 57 ≤ ∑ δ : Fin 19, (M K' c δ).card := by
        calc 57 = ∑ _δ : Fin 19, 3 := by simp
          _ ≤ ∑ δ : Fin 19, (M K' c δ).card := sum_le_sum fun δ _ => hge3_notTwo δ (by rw [hemp]; simp)
      omega
    have hex_2b : ∀ {vj vk : Fin n} (hvjk : vj ≠ vk) {γ : Fin 19},
        H K' T c γ = {vj, vk} → (M K' c γ).card = 2 →
        ∃ Bj Bk : {A // A ∈ K'}, Bj ≠ Bk ∧ c Bj = γ ∧ c Bk = γ ∧ vj ∈ Bj.1 ∧ vk ∈ Bk.1 ∧
          M K' c γ = {Bj.1, Bk.1} := by
      intro vj vk hvjk γ hHγ hM2
      have hvjH : vj ∈ H K' T c γ := by rw [hHγ]; simp
      have hvkH : vk ∈ H K' T c γ := by rw [hHγ]; simp
      have hvjT' : vj ∈ T := (mem_filter.mp hvjH).1
      have hvkT' : vk ∈ T := (mem_filter.mp hvkH).1
      obtain ⟨Bj, hvjBj, hcBj⟩ := (mem_filter.mp (mem_filter.mp hvjH).2).2
      obtain ⟨Bk, hvkBk, hcBk⟩ := (mem_filter.mp (mem_filter.mp hvkH).2).2
      have hne : Bj ≠ Bk := fun heq => by
        have hsub : ({vj, vk} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hvjBj, hvjT'⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hvkBk, hvkT'⟩))
        have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
        rw [card_pair hvjk] at hle; omega
      have hMeq : M K' c γ = {Bj.1, Bk.1} := by
        have hsub : ({Bj.1, Bk.1} : Finset (Finset (Fin n))) ⊆ M K' c γ :=
          insert_subset (mem_filter.mpr ⟨Bj.2, Bj.2, hcBj⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bk.2, Bk.2, hcBk⟩))
        have h2 : ({Bj.1, Bk.1} : Finset (Finset (Fin n))).card = 2 := card_pair (fun h => hne (Subtype.ext h))
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      exact ⟨Bj, Bk, hne, hcBj, hcBk, hvjBj, hvkBk, hMeq⟩
    have hkill_one : ∀ (α : Fin 19), 4 ≤ (M K' c α).card → Two.card ≤ 1 → False := by
      intro α hα4 hTwo1
      have hα_notTwo : α ∉ Two := fun h => by have := (mem_filter.mp h).2; omega
      let Other := (univ : Finset (Fin 19)) \ insert α Two
      have hPart : (univ : Finset (Fin 19)) = insert α Two ∪ Other := (union_sdiff_of_subset (subset_univ _)).symm
      have hO_card : Other.card = 18 - Two.card := by
        dsimp only [Other]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_insert_of_notMem hα_notTwo]; omega
      have hsum57 : 58 - Two.card ≤ ∑ δ : Fin 19, (M K' c δ).card := by
        rw [hPart, sum_union disjoint_sdiff_self_right, sum_insert hα_notTwo]
        have hsT : 2 * Two.card ≤ ∑ δ ∈ Two, (M K' c δ).card := by
          calc 2 * Two.card = ∑ _δ ∈ Two, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => by rw [(mem_filter.mp hδ).2]
        have hsO : 3 * Other.card ≤ ∑ δ ∈ Other, (M K' c δ).card := by
          calc 3 * Other.card = ∑ _δ ∈ Other, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => hge3_notTwo δ (fun h => (mem_sdiff.mp hδ).2 (mem_insert_of_mem h))
        omega
      omega
    have hkill_two : ∀ (α1 α2 : Fin 19), α1 ≠ α2 → 4 ≤ (M K' c α1).card → 4 ≤ (M K' c α2).card → Two.card ≤ 2 → False := by
      intro α1 α2 hne h1 h2 hTwo2
      have h1nt : α1 ∉ Two := fun h => by have := (mem_filter.mp h).2; omega
      have h2nt : α2 ∉ Two := fun h => by have := (mem_filter.mp h).2; omega
      let Big : Finset (Fin 19) := {α1, α2}
      have hDisj : Disjoint Two Big := disjoint_right.mpr fun δ hδ => by
        simp only [Big, mem_insert, mem_singleton] at hδ; rcases hδ with rfl | rfl; exact h1nt; exact h2nt
      let Other := (univ : Finset (Fin 19)) \ (Two ∪ Big)
      have hPart : (univ : Finset (Fin 19)) = (Two ∪ Big) ∪ Other := (union_sdiff_of_subset (subset_univ _)).symm
      have hO_card : Other.card = 17 - Two.card := by
        dsimp only [Other]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_union_of_disjoint hDisj, card_pair hne]; omega
      have hsum57 : 59 - Two.card ≤ ∑ δ : Fin 19, (M K' c δ).card := by
        rw [hPart, sum_union disjoint_sdiff_self_right, sum_union hDisj]
        have hsT : 2 * Two.card ≤ ∑ δ ∈ Two, (M K' c δ).card := by
          calc 2 * Two.card = ∑ _δ ∈ Two, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => by rw [(mem_filter.mp hδ).2]
        have hsB : 8 ≤ ∑ δ ∈ Big, (M K' c δ).card := by dsimp only [Big]; rw [sum_pair hne]; omega
        have hsO : 3 * Other.card ≤ ∑ δ ∈ Other, (M K' c δ).card := by
          calc 3 * Other.card = ∑ _δ ∈ Other, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => hge3_notTwo δ (fun h => (mem_sdiff.mp hδ).2 (mem_union_left _ h))
        omega
      omega
    rcases hcases with ⟨ha0_4, ha1_5, ha2_5, hx12_1⟩ | ⟨ha0_4, ha1_4, ha2_6, hx0212⟩ | ⟨ha0_3, ha1_4, ha2_7, hx02_1, hx12_0⟩
    · have hTwo_sub : Two ⊆ S12 := by
        intro δ hδ
        have h2 : (M K' c δ).card = 2 := (mem_filter.mp hδ).2
        rcases hclass δ with h | h | h | h | h | h | h
        · have := hS0_ge3 δ h; omega
        · have := hS1_ge3 δ h; omega
        · have := hS2_ge3 δ h; omega
        · have := hlb_S01 δ h; omega
        · have := hlb_S02 δ h; omega
        · exact h
        · have := hlb_C3 δ h; omega
      have hTwo_le1 : Two.card ≤ 1 := (card_le_card hTwo_sub).trans (by omega)
      obtain ⟨γ, hγTwo⟩ := hTwo_ne
      obtain ⟨Bj, Bk, hne, hcBj, hcBk, hv1Bj, hv2Bk, hMγ⟩ :=
        hex_2b hv12 (mem_filter.mp (hTwo_sub hγTwo)).2 (mem_filter.mp hγTwo).2
      have hQdrop : ∃ w ∈ Bk.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
        hBdeg9 Bk.1 (erase_subset _ _ Bk.2) v2 hv2T hv2Bk
      obtain ⟨α, _, _, hboost⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_0 hdeg9_2 hdeg9_1
        hv02 hv01 hv12.symm (hT3.trans triple_swap23) hne.symm hcBk hcBj hv2Bk hv1Bj (hMγ.trans pair_swap) hQdrop ha0_4
      change S2.card + 6 ≤ 3 * (M K' c α).card at hboost
      exact hkill_one α (by omega) hTwo_le1
    · have hTwo_sub : Two ⊆ S02 ∪ S12 := by
        intro δ hδ
        have h2 : (M K' c δ).card = 2 := (mem_filter.mp hδ).2
        rcases hclass δ with h | h | h | h | h | h | h
        · have := hS0_ge3 δ h; omega
        · have := hS1_ge3 δ h; omega
        · have := hS2_ge3 δ h; omega
        · have := hlb_S01 δ h; omega
        · exact mem_union_left _ h
        · exact mem_union_right _ h
        · have := hlb_C3 δ h; omega
      have hTwo_le2 : Two.card ≤ 2 := (card_le_card hTwo_sub).trans ((card_union_le _ _).trans hx0212)
      obtain ⟨γ, hγTwo⟩ := hTwo_ne
      rcases mem_union.mp (hTwo_sub hγTwo) with hγ02 | hγ12
      · obtain ⟨B0, B2, hne, hcB0, hcB2, hv0B0, hv2B2, hMγ⟩ :=
          hex_2b hv02 (mem_filter.mp hγ02).2 (mem_filter.mp hγTwo).2
        have hP0 : ∃ w ∈ B0.1.erase v0, (K.filter fun A => w ∈ A).card ≤ 9 :=
          hBdeg9 B0.1 (erase_subset _ _ B0.2) v0 hv0T hv0B0
        have hP2 : ∃ w ∈ B2.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
          hBdeg9 B2.1 (erase_subset _ _ B2.2) v2 hv2T hv2B2
        obtain ⟨α1, hα1S1, hα1hit, hb1⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_1 hdeg9_0 hdeg9_2
          hv01.symm hv12 hv02 (hT3.trans triple_swap12) hne hcB0 hcB2 hv0B0 hv2B2 hMγ hP0 ha1_4
        obtain ⟨α2, _, hα2hit, hb2⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_1 hdeg9_2 hdeg9_0
          hv12 hv01.symm hv02.symm ((hT3.trans triple_swap12).trans triple_swap23) hne.symm hcB2 hcB0 hv2B2 hv0B0
          (hMγ.trans pair_swap) hP2 ha1_4
        have hne_α : α1 ≠ α2 := boost_pair_ne hTK unif linear hfull hc hv01.symm hv12 hv02
          (hT3.trans triple_swap12) hne hcB0 hcB2 hv0B0 hv2B2 hMγ ha1_4 hα1S1 hα1hit hα2hit
        change S0.card + 6 ≤ 3 * (M K' c α1).card at hb1
        change S2.card + 6 ≤ 3 * (M K' c α2).card at hb2
        exact hkill_two α1 α2 hne_α (by omega) (by omega) hTwo_le2
      · obtain ⟨B1, B2, hne, hcB1, hcB2, hv1B1, hv2B2, hMγ⟩ :=
          hex_2b hv12 (mem_filter.mp hγ12).2 (mem_filter.mp hγTwo).2
        have hP1 : ∃ w ∈ B1.1.erase v1, (K.filter fun A => w ∈ A).card ≤ 9 :=
          hBdeg9 B1.1 (erase_subset _ _ B1.2) v1 hv1T hv1B1
        have hP2 : ∃ w ∈ B2.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
          hBdeg9 B2.1 (erase_subset _ _ B2.2) v2 hv2T hv2B2
        obtain ⟨α1, hα1S0, hα1hit, hb1⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_0 hdeg9_1 hdeg9_2
          hv01 hv02 hv12 hT3 hne hcB1 hcB2 hv1B1 hv2B2 hMγ hP1 ha0_4
        obtain ⟨α2, _, hα2hit, hb2⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_0 hdeg9_2 hdeg9_1
          hv02 hv01 hv12.symm (hT3.trans triple_swap23) hne.symm hcB2 hcB1 hv2B2 hv1B1
          (hMγ.trans pair_swap) hP2 ha0_4
        have hne_α : α1 ≠ α2 := boost_pair_ne hTK unif linear hfull hc hv01 hv02 hv12
          hT3 hne hcB1 hcB2 hv1B1 hv2B2 hMγ ha0_4 hα1S0 hα1hit hα2hit
        change S1.card + 6 ≤ 3 * (M K' c α1).card at hb1
        change S2.card + 6 ≤ 3 * (M K' c α2).card at hb2
        exact hkill_two α1 α2 hne_α (by omega) (by omega) hTwo_le2
    · have hTwo_sub : Two ⊆ S02 := by
        intro δ hδ
        have h2 : (M K' c δ).card = 2 := (mem_filter.mp hδ).2
        rcases hclass δ with h | h | h | h | h | h | h
        · have := hS0_ge3 δ h; omega
        · have := hS1_ge3 δ h; omega
        · have := hS2_ge3 δ h; omega
        · have := hlb_S01 δ h; omega
        · exact h
        · have := card_pos.mpr ⟨δ, h⟩; omega
        · have := hlb_C3 δ h; omega
      have hTwo_le1 : Two.card ≤ 1 := (card_le_card hTwo_sub).trans (by omega)
      obtain ⟨γ, hγTwo⟩ := hTwo_ne
      obtain ⟨B0, B2, hne, hcB0, hcB2, hv0B0, hv2B2, hMγ⟩ :=
        hex_2b hv02 (mem_filter.mp (hTwo_sub hγTwo)).2 (mem_filter.mp hγTwo).2
      have hP2 : ∃ w ∈ B2.1.erase v2, (K.filter fun A => w ∈ A).card ≤ 9 :=
        hBdeg9 B2.1 (erase_subset _ _ B2.2) v2 hv2T hv2B2
      obtain ⟨α, _, _, hboost⟩ := two_blocker_boost_k19 hTK unif linear hdeg10 hfull hc hdeg9_1 hdeg9_2 hdeg9_0
        hv12 hv01.symm hv02.symm ((hT3.trans triple_swap12).trans triple_swap23) hne.symm hcB2 hcB0 hv2B2 hv0B0
        (hMγ.trans pair_swap) hP2 ha1_4
      change S2.card + 6 ≤ 3 * (M K' c α).card at hboost
      exact hkill_one α (by omega) hTwo_le1

-- =========================================================================
private lemma vertex_deg_le_10_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin 21) : (K.filter fun B => v ∈ B).card ≤ 10 := by
  have h1 := MaximalPeelUPlus.deg_le_div_in_subset (by omega : 2 ≤ 3) unif (fun _ _ => subset_univ _) linear v
  rw [card_univ, Fintype.card_fin] at h1; omega


private lemma exists_maximal_m5_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h65 : 65 ≤ K.card) :
    ∃ M : Finset (Finset (Fin 21)),
      ((M ⊆ K ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
       ∀ A ∈ K \ M, ∃ E ∈ M, (A ∩ E).Nonempty) ∧ 5 ≤ M.card := by
  obtain ⟨A₁, hA₁K, m₁, hm₁1, hm₁2, _, hD₁m, _, hstar₁⟩ :=
    E19Wave7Finite.exists_min_hitCount_star (by omega : 2 ≤ 3) (U := univ) (card_pos.mp (by omega))
      (fun _ _ => subset_univ _) unif linear
  have hm₁10 : m₁ ≤ 10 := by rw [card_univ, Fintype.card_fin] at hm₁2; omega
  have hdisj₁ := E19Wave7Finite.card_disjoint_add_hitCount hA₁K (card_pos.mp (by rw [unif A₁ hA₁K]; omega))
  let K₁ := K.filter (fun B => Disjoint A₁ B)
  have hK₁_ge39 : 39 ≤ K₁.card := by
    have hhit_le : ((K.erase A₁).filter (fun B => (A₁ ∩ B).Nonempty)).card + 40 ≤ K.card := by
      interval_cases m₁ <;> omega
    dsimp only [K₁]; omega
  let U₁ := (univ : Finset (Fin 21)) \ A₁
  have hU₁_card : U₁.card = 18 := by
    rw [card_sdiff_of_subset (subset_univ A₁), card_univ, Fintype.card_fin, unif A₁ hA₁K]
  have hK₁_subU₁ : ∀ B ∈ K₁, B ⊆ U₁ := fun B hB x hx =>
    mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
  obtain ⟨A₂, hA₂K₁, m₂, hm₂1, hm₂2, _, hD₂m, _, hstar₂⟩ :=
    E19Wave7Finite.exists_min_hitCount_star (by omega : 2 ≤ 3) (U := U₁) (card_pos.mp (by omega))
      hK₁_subU₁ (fun B hB => unif B (mem_filter.mp hB).1)
      (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1)
  have hm₂8 : m₂ ≤ 8 := by rw [hU₁_card] at hm₂2; omega
  have hdisj₂ := E19Wave7Finite.card_disjoint_add_hitCount hA₂K₁ (card_pos.mp (by rw [unif A₂ (mem_filter.mp hA₂K₁).1]; omega))
  let K₂ := K₁.filter (fun B => Disjoint A₂ B)
  have hK₂_gt19 : 19 < K₂.card := by
    have hhit_le : ((K₁.erase A₂).filter (fun B => (A₂ ∩ B).Nonempty)).card + 21 ≤ K₁.card := by
      interval_cases m₂ <;> omega
    dsimp only [K₂]; omega
  let U₂ := U₁ \ A₂
  have hU₂_card : U₂.card = 15 := by
    rw [card_sdiff_of_subset (hK₁_subU₁ A₂ hA₂K₁), hU₁_card, unif A₂ (mem_filter.mp hA₂K₁).1]
  have hex3 : ∃ B ∈ K₂, ∃ C ∈ K₂, ∃ D ∈ K₂, Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
    by_contra hno3
    have hle19 := E19Wave7Finite.nu_le_2_r3_card_le_19 (U := U₂) (by omega)
      (fun B hB x hx => mem_sdiff.mpr ⟨hK₁_subU₁ B (mem_filter.mp hB).1 hx,
        fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
      (fun B hB => unif B (mem_filter.mp (mem_filter.mp hB).1).1)
      (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1)
      hno3
    change K₂.card ≤ 19 at hle19; omega
  obtain ⟨B, hBK₂, C, hCK₂, D, hDK₂, hBC, hBD, hCD⟩ := hex3
  have hA₂K := (mem_filter.mp hA₂K₁).1; have hA₁A₂ := (mem_filter.mp hA₂K₁).2
  have hBK₁ := (mem_filter.mp hBK₂).1; have hA₂B := (mem_filter.mp hBK₂).2
  have hBK := (mem_filter.mp hBK₁).1; have hA₁B := (mem_filter.mp hBK₁).2
  have hCK₁ := (mem_filter.mp hCK₂).1; have hA₂C := (mem_filter.mp hCK₂).2
  have hCK := (mem_filter.mp hCK₁).1; have hA₁C := (mem_filter.mp hCK₁).2
  have hDK₁ := (mem_filter.mp hDK₂).1; have hA₂D := (mem_filter.mp hDK₂).2
  have hDK := (mem_filter.mp hDK₁).1; have hA₁D := (mem_filter.mp hDK₁).2
  have hne_of_disj : ∀ X Y : Finset (Fin 21), X ∈ K → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
    have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
  let M₀ : Finset (Finset (Fin 21)) := {A₁, A₂, B, C, D}
  have hM₀_card : M₀.card = 5 := by
    dsimp only [M₀]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_of_disj C D hCK hCD]
    · simp [hne_of_disj B C hBK hBC, hne_of_disj B D hBK hBD]
    · simp [hne_of_disj A₂ B hA₂K hA₂B, hne_of_disj A₂ C hA₂K hA₂C, hne_of_disj A₂ D hA₂K hA₂D]
    · simp [hne_of_disj A₁ A₂ hA₁K hA₁A₂, hne_of_disj A₁ B hA₁K hA₁B, hne_of_disj A₁ C hA₁K hA₁C, hne_of_disj A₁ D hA₁K hA₁D]
  have hM₀ : M₀ ⊆ K ∧ ∀ X ∈ M₀, ∀ Y ∈ M₀, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hA₁K (insert_subset hA₂K (insert_subset hBK (insert_subset hCK (singleton_subset_iff.mpr hDK)))), ?_⟩
    intro X hX Y hY hne
    simp only [M₀, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hA₁A₂
    · exact hA₁B
    · exact hA₁C
    · exact hA₁D
    · exact hA₁A₂.symm
    · exact (hne rfl).elim
    · exact hA₂B
    · exact hA₂C
    · exact hA₂D
    · exact hA₁B.symm
    · exact hA₂B.symm
    · exact (hne rfl).elim
    · exact hBC
    · exact hBD
    · exact hA₁C.symm
    · exact hA₂C.symm
    · exact hBC.symm
    · exact (hne rfl).elim
    · exact hCD
    · exact hA₁D.symm
    · exact hA₂D.symm
    · exact hBD.symm
    · exact hCD.symm
    · exact (hne rfl).elim
  obtain ⟨M, hMmax, hsub⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K (K.card - 5) M₀
    (by rw [hM₀_card]) hM₀
  exact ⟨M, hMmax, hM₀_card ▸ card_le_card hsub⟩

private lemma colorable_of_peel_to_60_n21 {K M : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hM : (M ⊆ K ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ ∀ A ∈ K \ M, ∃ E ∈ M, (A ∩ E).Nonempty)
    (hrem60 : (K \ M).card ≤ 60) :
    ∃ c : {A // A ∈ K} → Fin 21, ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have hdeg10 : ∀ v : Fin 21, ((K \ M).filter fun B => v ∈ B).card ≤ 10 := fun v =>
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (vertex_deg_le_10_n21 unif linear v)
  have hdrop : ∀ B ∈ K \ M, ∃ v ∈ B, ((K \ M).filter fun A => v ∈ A).card ≤ 9 := by
    intro B hB
    obtain ⟨E, hEM, v, hv⟩ := hM.2 B hB
    refine ⟨v, (mem_inter.mp hv).1, ?_⟩
    have hsub : (K \ M).filter (fun A => v ∈ A) ⊆ (K.filter fun A => v ∈ A).erase E := by
      intro A hA
      obtain ⟨hAs, hvA⟩ := mem_filter.mp hA
      exact mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hAs).2 (heq ▸ hEM),
        mem_filter.mpr ⟨(mem_sdiff.mp hAs).1, hvA⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hM.1.1 hEM, (mem_inter.mp hv).2⟩)] at hle
    have h10 := vertex_deg_le_10_n21 unif linear v
    omega
  have hcol20 := E19N21K6465.close_k20_le60_of_drop 60 (K \ M) le_rfl hrem60
    (fun A hA => unif A (sdiff_subset hA))
    (fun A hA B hB => linear A (sdiff_subset hA) B (sdiff_subset hB))
    hdeg10 hdrop
  exact MaximalPeelUPlus.isColorable_of_peel_matching hM.1 hcol20

/-- Helper 1 for `nu_le_2_r3_card_le_19`: cross-family `TBC` between disjoint 3-sets `B, C`. -/
private lemma r3_cross_bounds {n : ℕ} {B C : Finset (Fin n)} {TBC : Finset (Finset (Fin n))}
    (hBc : B.card = 3) (hCc : C.card = 3) (hBC : Disjoint B C)
    (hlin : ∀ Z₁ ∈ TBC, ∀ Z₂ ∈ TBC, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1)
    (hZBC : ∀ Z ∈ TBC, (Z ∩ B).Nonempty ∧ (Z ∩ C).Nonempty) :
    TBC.card ≤ 9 ∧
    (∀ w : Fin n, w ∉ B → (TBC.filter (fun Z => w ∈ Z)).card ≤ 3) ∧
    (∀ vB ∈ B, ∀ vC ∈ C, TBC.card ≤ (TBC.filter (fun Z => vB ∈ Z)).card + (TBC.filter (fun Z => vC ∈ Z)).card + 4) ∧
    (∀ vC ∈ C, TBC.card ≤ (TBC.filter (fun Z => vC ∈ Z)).card + 6) := by
  have hex : ∀ Z : {Z // Z ∈ TBC}, ∃ p : Fin n × Fin n, p.1 ∈ Z.1 ∩ B ∧ p.2 ∈ Z.1 ∩ C := fun Z => by
    obtain ⟨b, hb⟩ := (hZBC Z.1 Z.2).1
    obtain ⟨c, hc⟩ := (hZBC Z.1 Z.2).2
    exact ⟨(b, c), hb, hc⟩
  choose f hfb hfc using hex
  have hfinj : ∀ Z₁ Z₂ : {Z // Z ∈ TBC}, f Z₁ = f Z₂ → Z₁ = Z₂ := by
    intro Z₁ Z₂ heq
    by_contra hne
    have hne' : Z₁.1 ≠ Z₂.1 := fun e => hne (Subtype.ext e)
    have hbc_ne : (f Z₁).1 ≠ (f Z₁).2 := fun e =>
      disjoint_left.mp hBC (mem_inter.mp (hfb Z₁)).2 (e ▸ (mem_inter.mp (hfc Z₁)).2)
    have hsub : ({(f Z₁).1, (f Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp (hfb Z₁)).1, heq ▸ (mem_inter.mp (hfb Z₂)).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (hfc Z₁)).1, heq ▸ (mem_inter.mp (hfc Z₂)).1⟩))
    have hle := (card_le_card hsub).trans (hlin Z₁.1 Z₁.2 Z₂.1 Z₂.2 hne')
    rw [card_pair hbc_ne] at hle; omega
  have hcard9 : TBC.card ≤ 9 := by
    have h1 : (univ.image f).card = TBC.card := by
      rw [card_image_of_injective _ (fun _ _ h => hfinj _ _ h), card_univ, Fintype.card_coe]
    have hsub : univ.image f ⊆ B ×ˢ C := by
      intro p hp; obtain ⟨Z, _, rfl⟩ := mem_image.mp hp
      exact mem_product.mpr ⟨(mem_inter.mp (hfb Z)).2, (mem_inter.mp (hfc Z)).2⟩
    have h2 := card_le_card hsub
    rw [h1, card_product, hBc, hCc] at h2; exact h2
  have hdegW : ∀ w : Fin n, w ∉ B → (TBC.filter (fun Z => w ∈ Z)).card ≤ 3 := by
    intro w hwB
    let S : Finset {Z // Z ∈ TBC} := univ.filter (fun Z => w ∈ Z.1)
    have hSc : S.card = (TBC.filter (fun Z => w ∈ Z)).card := by
      refine card_bij (fun Z _ => Z.1) (fun Z hZ => mem_filter.mpr ⟨Z.2, (mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun Z hZ => ⟨⟨Z, (mem_filter.mp hZ).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩, rfl⟩)
    rw [← hSc]
    have hinj : Set.InjOn (fun Z : {Z // Z ∈ TBC} => (f Z).1) (S : Set {Z // Z ∈ TBC}) := by
      intro Z₁ h1 Z₂ h2 heq
      dsimp only at heq
      by_contra hne
      have hwb_ne : w ≠ (f Z₁).1 := fun e => hwB (e ▸ (mem_inter.mp (hfb Z₁)).2)
      have hsub : ({w, (f Z₁).1} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (hfb Z₁)).1, heq ▸ (mem_inter.mp (hfb Z₂)).1⟩))
      have hle := (card_le_card hsub).trans (hlin Z₁.1 Z₁.2 Z₂.1 Z₂.2 (fun e => hne (Subtype.ext e)))
      rw [card_pair hwb_ne] at hle; omega
    have hsub : S.image (fun Z => (f Z).1) ⊆ B := by
      intro b hb; obtain ⟨Z, _, rfl⟩ := mem_image.mp hb; exact (mem_inter.mp (hfb Z)).2
    calc S.card = (S.image (fun Z => (f Z).1)).card := (card_image_of_injOn hinj).symm
      _ ≤ B.card := card_le_card hsub
      _ = 3 := hBc
  have hcov4 : ∀ vB ∈ B, ∀ vC ∈ C,
      TBC.card ≤ (TBC.filter (fun Z => vB ∈ Z)).card + (TBC.filter (fun Z => vC ∈ Z)).card + 4 := by
    intro vB hvB vC hvC
    let Srem : Finset {Z // Z ∈ TBC} := univ.filter (fun Z => vB ∉ Z.1 ∧ vC ∉ Z.1)
    have hrem_le4 : Srem.card ≤ 4 := by
      have hsub : Srem.image f ⊆ (B.erase vB) ×ˢ (C.erase vC) := by
        intro p hp; obtain ⟨Z, hZS, rfl⟩ := mem_image.mp hp
        have h1 := (mem_filter.mp hZS).2
        exact mem_product.mpr ⟨mem_erase.mpr ⟨fun e => h1.1 (e ▸ (mem_inter.mp (hfb Z)).1), (mem_inter.mp (hfb Z)).2⟩,
          mem_erase.mpr ⟨fun e => h1.2 (e ▸ (mem_inter.mp (hfc Z)).1), (mem_inter.mp (hfc Z)).2⟩⟩
      calc Srem.card = (Srem.image f).card := (card_image_of_injOn (fun _ _ _ _ h => hfinj _ _ h)).symm
        _ ≤ ((B.erase vB) ×ˢ (C.erase vC)).card := card_le_card hsub
        _ = 4 := by rw [card_product, card_erase_of_mem hvB, card_erase_of_mem hvC, hBc, hCc]
    have hrem_eq : Srem.card = (TBC.filter (fun Z => vB ∉ Z ∧ vC ∉ Z)).card := by
      refine card_bij (fun Z _ => Z.1) (fun Z hZ => mem_filter.mpr ⟨Z.2, (mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun Z hZ => ⟨⟨Z, (mem_filter.mp hZ).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩, rfl⟩)
    have hcov : TBC ⊆ (TBC.filter (fun Z => vB ∈ Z)) ∪ (TBC.filter (fun Z => vC ∈ Z)) ∪
        (TBC.filter (fun Z => vB ∉ Z ∧ vC ∉ Z)) := by
      intro Z hZ
      by_cases h1 : vB ∈ Z
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hZ, h1⟩))
      · by_cases h2 : vC ∈ Z
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hZ, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hZ, h1, h2⟩)
    have hle := (card_le_card hcov).trans (card_union_le _ _)
    have hle2 := card_union_le (TBC.filter (fun Z => vB ∈ Z)) (TBC.filter (fun Z => vC ∈ Z))
    omega
  have hcov6 : ∀ vC ∈ C, TBC.card ≤ (TBC.filter (fun Z => vC ∈ Z)).card + 6 := by
    intro vC hvC
    let Srem : Finset {Z // Z ∈ TBC} := univ.filter (fun Z => vC ∉ Z.1)
    have hrem_le6 : Srem.card ≤ 6 := by
      have hsub : Srem.image f ⊆ B ×ˢ (C.erase vC) := by
        intro p hp; obtain ⟨Z, hZS, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨(mem_inter.mp (hfb Z)).2,
          mem_erase.mpr ⟨fun e => (mem_filter.mp hZS).2 (e ▸ (mem_inter.mp (hfc Z)).1), (mem_inter.mp (hfc Z)).2⟩⟩
      calc Srem.card = (Srem.image f).card := (card_image_of_injOn (fun _ _ _ _ h => hfinj _ _ h)).symm
        _ ≤ (B ×ˢ (C.erase vC)).card := card_le_card hsub
        _ = 6 := by rw [card_product, card_erase_of_mem hvC, hBc, hCc]
    have hrem_eq : Srem.card = (TBC.filter (fun Z => vC ∉ Z)).card := by
      refine card_bij (fun Z _ => Z.1) (fun Z hZ => mem_filter.mpr ⟨Z.2, (mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun Z hZ => ⟨⟨Z, (mem_filter.mp hZ).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2⟩, rfl⟩)
    have hsp := card_filter_add_card_filter_not (s := TBC) (p := fun Z => vC ∈ Z)
    omega
  exact ⟨hcard9, hdegW, hcov4, hcov6⟩

/-- Helper 2 for `nu_le_2_r3_card_le_19`: star packing at a single vertex `vB ∈ B` inside `W` (and `W \ F`). -/
private lemma r3_star_pack {n : ℕ} {B C W : Finset (Fin n)} {vB : Fin n}
    {TB TBC : Finset (Finset (Fin n))}
    (hvB : vB ∈ B) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hTB_star : ∀ X ∈ TB, vB ∈ X ∧ X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hlin : ∀ E₁ ∈ TB ∪ TBC, ∀ E₂ ∈ TB ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1) :
    2 * TB.card + (TBC.filter (fun Z => vB ∈ Z)).card ≤ W.card ∧
    (∀ F : Finset (Fin n), F ⊆ W →
      (∀ X ∈ TB, (X ∩ (W \ F)).Nonempty) →
      (∀ Z ∈ TBC, Disjoint Z F) →
      TB.card + (TBC.filter (fun Z => vB ∈ Z)).card ≤ (W \ F).card) := by
  have hdisj_TB_TBC : Disjoint TB TBC := by
    refine disjoint_left.mpr fun X hX hZ => ?_
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(hTBC_prop X hZ).2.2.1]; omega)
    have hxC := (mem_inter.mp hx).2
    rcases mem_union.mp ((hTB_star X hX).2.2.2 (mem_inter.mp hx).1) with hxB | hxW
    · exact disjoint_left.mp hBC hxB hxC
    · exact disjoint_left.mp hCW hxC hxW
  let S := TB ∪ (TBC.filter (fun Z => vB ∈ Z))
  have hS_disj : Disjoint TB (TBC.filter (fun Z => vB ∈ Z)) :=
    disjoint_of_subset_right (filter_subset _ _) hdisj_TB_TBC
  have hS_vB : ∀ E ∈ S, vB ∈ E := fun E hE => by
    rcases mem_union.mp hE with h1 | h2
    · exact (hTB_star E h1).1
    · exact (mem_filter.mp h2).2
  have hS_sub : S ⊆ TB ∪ TBC := union_subset_union_right (filter_subset _ _)
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun E => E ∩ W) := by
    intro E₁ h1 E₂ h2 hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hvne : vB ≠ w := fun e => disjoint_left.mp hBW hvB (e ▸ (mem_inter.mp hw1).2)
    have hsub : ({vB, w} : Finset (Fin n)) ⊆ E₁ ∩ E₂ :=
      insert_subset (mem_inter.mpr ⟨hS_vB E₁ h1, hS_vB E₂ h2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
    have hle := (card_le_card hsub).trans (hlin E₁ (hS_sub h1) E₂ (hS_sub h2) hne)
    rw [card_pair hvne] at hle; omega
  have hXW2 : ∀ X ∈ TB, (X ∩ W).card = 2 := by
    intro X hX
    obtain ⟨_, hXc, hXBc, hXsub⟩ := hTB_star X hX
    have heq : X ∩ W = X \ (X ∩ B) := by
      ext w; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hwX, hwW⟩; exact ⟨hwX, fun h => disjoint_left.mp hBW h.2 hwW⟩
      · rintro ⟨hwX, hnot⟩
        rcases mem_union.mp (hXsub hwX) with hwB | hwW
        · exact (hnot ⟨hwX, hwB⟩).elim
        · exact ⟨hwX, hwW⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, hXc, hXBc]
  have hZW1 : ∀ Z ∈ TBC, (Z ∩ W).card = 1 := by
    intro Z hZ
    obtain ⟨hZc, hZBc, hZCc, hZsub⟩ := hTBC_prop Z hZ
    have hdBC : Disjoint (Z ∩ B) (Z ∩ C) :=
      disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hBC (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have heq : Z ∩ W = Z \ ((Z ∩ B) ∪ (Z ∩ C)) := by
      ext w; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hwZ, hwW⟩
        refine ⟨hwZ, ?_⟩
        rintro (⟨_, hwB⟩ | ⟨_, hwC⟩)
        · exact disjoint_left.mp hBW hwB hwW
        · exact disjoint_left.mp hCW hwC hwW
      · rintro ⟨hwZ, hnot⟩
        rcases mem_union.mp (hZsub hwZ) with hBC' | hwW
        · rcases mem_union.mp hBC' with hwB | hwC
          · exact (hnot (Or.inl ⟨hwZ, hwB⟩)).elim
          · exact (hnot (Or.inr ⟨hwZ, hwC⟩)).elim
        · exact ⟨hwZ, hwW⟩
    rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
      card_union_of_disjoint hdBC, hZc, hZBc, hZCc]
  refine ⟨?_, ?_⟩
  · have hsum : ∑ E ∈ S, (E ∩ W).card = 2 * TB.card + (TBC.filter (fun Z => vB ∈ Z)).card := by
      rw [sum_union hS_disj]
      have h1 : ∑ X ∈ TB, (X ∩ W).card = 2 * TB.card := by
        rw [sum_congr rfl hXW2, sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ Z ∈ TBC.filter (fun Z => vB ∈ Z), (Z ∩ W).card = (TBC.filter (fun Z => vB ∈ Z)).card := by
        rw [sum_congr rfl fun Z hZ => hZW1 Z (mem_filter.mp hZ).1, sum_const, smul_eq_mul, mul_one]
      omega
    have hsub : S.biUnion (fun E => E ∩ W) ⊆ W := by
      intro w hw; obtain ⟨_, _, hw'⟩ := mem_biUnion.mp hw; exact (mem_inter.mp hw').2
    rw [← hsum, ← card_biUnion hpw]
    exact card_le_card hsub
  · intro F _ hXWF hZdisjF
    have hpwF : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun E => E ∩ (W \ F)) := fun E₁ h1 E₂ h2 hne =>
      (hpw h1 h2 hne).mono (inter_subset_inter_left sdiff_subset) (inter_subset_inter_left sdiff_subset)
    have hge1 : ∀ E ∈ S, 1 ≤ (E ∩ (W \ F)).card := by
      intro E hE
      rcases mem_union.mp hE with hX | hZ
      · exact card_pos.mpr (hXWF E hX)
      · have hZ' := (mem_filter.mp hZ).1
        have heq : E ∩ (W \ F) = E ∩ W := by
          ext w; simp only [mem_inter, mem_sdiff]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun hF => disjoint_left.mp (hZdisjF E hZ') h1 hF⟩⟩
        rw [heq, hZW1 E hZ']
    have hsub : S.biUnion (fun E => E ∩ (W \ F)) ⊆ W \ F := by
      intro w hw; obtain ⟨_, _, hw'⟩ := mem_biUnion.mp hw; exact (mem_inter.mp hw').2
    calc TB.card + (TBC.filter (fun Z => vB ∈ Z)).card
        = S.card := (card_union_of_disjoint hS_disj).symm
      _ = ∑ _E ∈ S, 1 := by simp
      _ ≤ ∑ E ∈ S, (E ∩ (W \ F)).card := sum_le_sum hge1
      _ = (S.biUnion (fun E => E ∩ (W \ F))).card := (card_biUnion hpwF).symm
      _ ≤ (W \ F).card := card_le_card hsub

/-- Helper 3 for `nu_le_2_r3_card_le_19`: structure of a non-star intersecting 3-uniform family `TB`
hitting 3-set `B` in 1 vertex and `W` in 2 vertices. -/
private lemma r3_nonstar_props {n : ℕ} {B C W : Finset (Fin n)}
    {TB TC TBC : Finset (Finset (Fin n))}
    (hBc : B.card = 3) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hTB_prop : ∀ X ∈ TB, X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W)
    (hTC_prop : ∀ Y ∈ TC, Y.card = 3 ∧ (Y ∩ C).card = 1 ∧ Y ⊆ C ∪ W)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hTB_int : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, (X₁ ∩ X₂).Nonempty)
    (hTB_nonstar : ¬ ∃ u ∈ B, ∀ X ∈ TB, u ∈ X)
    (hlin : ∀ E₁ ∈ TB ∪ TC ∪ TBC, ∀ E₂ ∈ TB ∪ TC ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)
    (hno3 : ¬ ∃ X ∈ TB, ∃ Y ∈ TC, ∃ Z ∈ TBC, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) :
    (∀ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ 2) ∧ TB.card ≤ 6 ∧
    (5 ≤ TB.card → ∃ F : Finset (Fin n), F ⊆ W ∧ F.card = 4 ∧
      (∀ X ∈ TB, X ∩ W ⊆ F) ∧
      2 * TB.card + (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card ≤ 12 ∧
      TB.card + (TC.filter (fun Y => Y ∩ W ⊆ F)).card ≤ 6 ∧
      (∀ Z ∈ TBC, Disjoint Z F → ∀ Y ∈ TC, ¬ (Y ∩ W ⊆ F) → (Y ∩ Z).Nonempty)) := by
  have hXW2 : ∀ X ∈ TB, (X ∩ W).card = 2 := by
    intro X hX; obtain ⟨hXc, hXBc, hXsub⟩ := hTB_prop X hX
    have heq : X ∩ W = X \ (X ∩ B) := by
      ext w; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hwX, hwW⟩; exact ⟨hwX, fun h => disjoint_left.mp hBW h.2 hwW⟩
      · rintro ⟨hwX, hnot⟩
        rcases mem_union.mp (hXsub hwX) with hwB | hwW
        · exact (hnot ⟨hwX, hwB⟩).elim
        · exact ⟨hwX, hwW⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, hXc, hXBc]
  have hYW2 : ∀ Y ∈ TC, (Y ∩ W).card = 2 := by
    intro Y hY; obtain ⟨hYc, hYCc, hYsub⟩ := hTC_prop Y hY
    have heq : Y ∩ W = Y \ (Y ∩ C) := by
      ext w; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hwY, hwW⟩; exact ⟨hwY, fun h => disjoint_left.mp hCW h.2 hwW⟩
      · rintro ⟨hwY, hnot⟩
        rcases mem_union.mp (hYsub hwY) with hwC | hwW
        · exact (hnot ⟨hwY, hwC⟩).elim
        · exact ⟨hwY, hwW⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, hYc, hYCc]
  have hZW1 : ∀ Z ∈ TBC, (Z ∩ W).card = 1 := by
    intro Z hZ; obtain ⟨hZc, hZBc, hZCc, hZsub⟩ := hTBC_prop Z hZ
    have hdBC : Disjoint (Z ∩ B) (Z ∩ C) :=
      disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hBC (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have heq : Z ∩ W = Z \ ((Z ∩ B) ∪ (Z ∩ C)) := by
      ext w; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hwZ, hwW⟩
        refine ⟨hwZ, ?_⟩
        rintro (⟨_, hwB⟩ | ⟨_, hwC⟩)
        · exact disjoint_left.mp hBW hwB hwW
        · exact disjoint_left.mp hCW hwC hwW
      · rintro ⟨hwZ, hnot⟩
        rcases mem_union.mp (hZsub hwZ) with hBC' | hwW
        · rcases mem_union.mp hBC' with hwB | hwC
          · exact (hnot (Or.inl ⟨hwZ, hwB⟩)).elim
          · exact (hnot (Or.inr ⟨hwZ, hwC⟩)).elim
        · exact ⟨hwZ, hwW⟩
    rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
      card_union_of_disjoint hdBC, hZc, hZBc, hZCc]
  have hTB_lin : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, X₁ ≠ X₂ → (X₁ ∩ X₂).card ≤ 1 := fun X₁ h1 X₂ h2 =>
    hlin X₁ (mem_union_left _ (mem_union_left _ h1)) X₂ (mem_union_left _ (mem_union_left _ h2))
  -- 1. Every `u ∈ B` has `deg_TB(u) ≤ 2`!
  have hdeg_le2 : ∀ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ 2 := by
    intro u huB
    have hex_avoid : ∃ X' ∈ TB, u ∉ X' := by
      by_contra hall; push Not at hall; exact hTB_nonstar ⟨u, huB, hall⟩
    obtain ⟨X', hX'TB, huX'⟩ := hex_avoid
    let Su := TB.filter (fun X => u ∈ X)
    have hex_w : ∀ X : {X // X ∈ Su}, ∃ w ∈ X' ∩ W, w ∈ X.1 := fun X => by
      have hXTB := (mem_filter.mp X.2).1
      have huX := (mem_filter.mp X.2).2
      obtain ⟨w, hw⟩ := hTB_int X.1 hXTB X' hX'TB
      have hwX := (mem_inter.mp hw).1
      have hwX' := (mem_inter.mp hw).2
      rcases mem_union.mp ((hTB_prop X.1 hXTB).2.2 hwX) with hwB | hwW
      · have heq : w = u := card_le_one.mp (le_of_eq (hTB_prop X.1 hXTB).2.1) w (mem_inter.mpr ⟨hwX, hwB⟩)
          u (mem_inter.mpr ⟨huX, huB⟩)
        exact (huX' (heq ▸ hwX')).elim
      · exact ⟨w, mem_inter.mpr ⟨hwX', hwW⟩, hwX⟩
    choose fw hfwX'W hfwX using hex_w
    have hinj : Function.Injective fw := by
      intro X₁ X₂ heq
      by_contra hne
      have hne' : X₁.1 ≠ X₂.1 := fun e => hne (Subtype.ext e)
      have huw : u ≠ fw X₁ := fun e => disjoint_left.mp hBW huB (e ▸ (mem_inter.mp (hfwX'W X₁)).2)
      have hsub : ({u, fw X₁} : Finset (Fin n)) ⊆ X₁.1 ∩ X₂.1 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp X₁.2).2, (mem_filter.mp X₂.2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfwX X₁, heq ▸ hfwX X₂⟩))
      have hle := (card_le_card hsub).trans (hTB_lin X₁.1 (mem_filter.mp X₁.2).1 X₂.1 (mem_filter.mp X₂.2).1 hne')
      rw [card_pair huw] at hle; omega
    have hsub : univ.image fw ⊆ X' ∩ W := by
      intro w hw; obtain ⟨X, _, rfl⟩ := mem_image.mp hw; exact hfwX'W X
    calc Su.card = (univ.image fw).card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
      _ ≤ (X' ∩ W).card := card_le_card hsub
      _ = 2 := hXW2 X' hX'TB
  -- 2. `TB.card = ∑ u ∈ B, deg_TB(u) ≤ 6`!
  have hTB_sum : TB.card = ∑ u ∈ B, (TB.filter (fun X => u ∈ X)).card := by
    have hpw : (B : Set (Fin n)).PairwiseDisjoint (fun u => TB.filter (fun X => u ∈ X)) := by
      intro u hu v hv huv
      refine disjoint_left.mpr fun X hXu hXv => huv ?_
      exact card_le_one.mp (le_of_eq (hTB_prop X (mem_filter.mp hXu).1).2.1)
        u (mem_inter.mpr ⟨(mem_filter.mp hXu).2, hu⟩) v (mem_inter.mpr ⟨(mem_filter.mp hXv).2, hv⟩)
    have hbiU : B.biUnion (fun u => TB.filter (fun X => u ∈ X)) = TB := by
      ext X; simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨_, _, hX, _⟩; exact hX
      · intro hX
        obtain ⟨u, hu⟩ := card_pos.mp (by rw [(hTB_prop X hX).2.1]; omega)
        exact ⟨u, (mem_inter.mp hu).2, hX, (mem_inter.mp hu).1⟩
    conv_lhs => rw [← hbiU]
    rw [card_biUnion hpw]
  have hTB_le6 : TB.card ≤ 6 := by
    rw [hTB_sum]
    calc ∑ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ ∑ _u ∈ B, 2 := sum_le_sum hdeg_le2
      _ = 6 := by rw [sum_const, smul_eq_mul, hBc]
  refine ⟨hdeg_le2, hTB_le6, ?_⟩
  -- 3. `5 ≤ TB.card` structure (`F` of size 4)!
  intro hge5
  have hex_u0 : ∃ u₀ ∈ B, (TB.filter (fun X => u₀ ∈ X)).card = 2 := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ 1 := fun u hu => by
      have := hdeg_le2 u hu; have := hall u hu; omega
    have hle3 : TB.card ≤ 3 := by
      rw [hTB_sum]
      calc ∑ u ∈ B, (TB.filter (fun X => u ∈ X)).card ≤ ∑ _u ∈ B, 1 := sum_le_sum hle1
        _ = 3 := by rw [sum_const, smul_eq_mul, hBc]
    omega
  obtain ⟨u₀, hu₀B, hu₀_card2⟩ := hex_u0
  obtain ⟨X₁, X₂, hX12_ne, hSu0_eq⟩ := card_eq_two.mp hu₀_card2
  have hX1_mem : X₁ ∈ TB.filter (fun X => u₀ ∈ X) := by rw [hSu0_eq]; exact mem_insert_self _ _
  have hX2_mem : X₂ ∈ TB.filter (fun X => u₀ ∈ X) := by rw [hSu0_eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hX1TB := (mem_filter.mp hX1_mem).1
  have hu0X1 := (mem_filter.mp hX1_mem).2
  have hX2TB := (mem_filter.mp hX2_mem).1
  have hu0X2 := (mem_filter.mp hX2_mem).2
  let F := (X₁ ∩ W) ∪ (X₂ ∩ W)
  have hFW : F ⊆ W := union_subset inter_subset_right inter_subset_right
  have hX12W_disj : Disjoint (X₁ ∩ W) (X₂ ∩ W) := by
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have huw : u₀ ≠ w := fun e => disjoint_left.mp hBW hu₀B (e ▸ (mem_inter.mp hw1).2)
    have hsub : ({u₀, w} : Finset (Fin n)) ⊆ X₁ ∩ X₂ :=
      insert_subset (mem_inter.mpr ⟨hu0X1, hu0X2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
    have hle := (card_le_card hsub).trans (hTB_lin X₁ hX1TB X₂ hX2TB hX12_ne)
    rw [card_pair huw] at hle; omega
  have hFc : F.card = 4 := by
    rw [card_union_of_disjoint hX12W_disj, hXW2 X₁ hX1TB, hXW2 X₂ hX2TB]
  have hTB_in_F : ∀ X ∈ TB, X ∩ W ⊆ F := by
    intro X hX
    by_cases hu0X : u₀ ∈ X
    · have hXin : X ∈ ({X₁, X₂} : Finset (Finset (Fin n))) := by rw [← hSu0_eq]; exact mem_filter.mpr ⟨hX, hu0X⟩
      rcases mem_insert.mp hXin with rfl | hX2'
      · exact subset_union_left
      · rw [mem_singleton.mp hX2']; exact subset_union_right
    · obtain ⟨w₁, hw1⟩ := hTB_int X hX X₁ hX1TB
      obtain ⟨w₂, hw2⟩ := hTB_int X hX X₂ hX2TB
      have hw1W : w₁ ∈ X₁ ∩ W := by
        rcases mem_union.mp ((hTB_prop X₁ hX1TB).2.2 (mem_inter.mp hw1).2) with hwB | hwW
        · have heq : w₁ = u₀ := card_le_one.mp (le_of_eq (hTB_prop X₁ hX1TB).2.1)
            w₁ (mem_inter.mpr ⟨(mem_inter.mp hw1).2, hwB⟩) u₀ (mem_inter.mpr ⟨hu0X1, hu₀B⟩)
          exact (hu0X (heq ▸ (mem_inter.mp hw1).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hw1).2, hwW⟩
      have hw2W : w₂ ∈ X₂ ∩ W := by
        rcases mem_union.mp ((hTB_prop X₂ hX2TB).2.2 (mem_inter.mp hw2).2) with hwB | hwW
        · have heq : w₂ = u₀ := card_le_one.mp (le_of_eq (hTB_prop X₂ hX2TB).2.1)
            w₂ (mem_inter.mpr ⟨(mem_inter.mp hw2).2, hwB⟩) u₀ (mem_inter.mpr ⟨hu0X2, hu₀B⟩)
          exact (hu0X (heq ▸ (mem_inter.mp hw2).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hw2).2, hwW⟩
      have hw12_ne : w₁ ≠ w₂ := fun e => disjoint_left.mp hX12W_disj hw1W (e ▸ hw2W)
      have hsub2 : ({w₁, w₂} : Finset (Fin n)) ⊆ X ∩ W :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw1W).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw2).1, (mem_inter.mp hw2W).2⟩))
      have heq2 : ({w₁, w₂} : Finset (Fin n)) = X ∩ W :=
        eq_of_subset_of_card_le hsub2 (by rw [card_pair hw12_ne, hXW2 X hX])
      rw [← heq2]
      exact insert_subset (mem_union_left _ hw1W) (singleton_subset_iff.mpr (mem_union_right _ hw2W))
  -- 4. Pair count in `B ×ˢ F`: `2 * TB.card + |TBC hitting F| ≤ 12`!
  have hBF_count : 2 * TB.card + (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card ≤ 12 := by
    have hdisj_TB_TBC : Disjoint TB TBC := by
      refine disjoint_left.mpr fun X hX hZ => ?_
      obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop X hZ).2.2.1]; omega)
      rcases mem_union.mp ((hTB_prop X hX).2.2 (mem_inter.mp hc).1) with hcB | hcW
      · exact disjoint_left.mp hBC hcB (mem_inter.mp hc).2
      · exact disjoint_left.mp hCW (mem_inter.mp hc).2 hcW
    let SF := TB ∪ TBC.filter (fun Z => (Z ∩ F).Nonempty)
    have hSF_disj : Disjoint TB (TBC.filter (fun Z => (Z ∩ F).Nonempty)) :=
      disjoint_of_subset_right (filter_subset _ _) hdisj_TB_TBC
    have hSF_sub : SF ⊆ TB ∪ TC ∪ TBC := union_subset
      (subset_union_left.trans subset_union_left)
      ((filter_subset _ _).trans subset_union_right)
    have hpw : (SF : Set (Finset (Fin n))).PairwiseDisjoint (fun E => (E ∩ B) ×ˢ (E ∩ F)) := by
      intro E₁ h1 E₂ h2 hne
      refine disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨hb1, hf1⟩ := mem_product.mp hp1
      obtain ⟨hb2, hf2⟩ := mem_product.mp hp2
      have hbf_ne : p.1 ≠ p.2 := fun e => disjoint_left.mp hBW (mem_inter.mp hb1).2 (e ▸ hFW (mem_inter.mp hf1).2)
      have hsub : ({p.1, p.2} : Finset (Fin n)) ⊆ E₁ ∩ E₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hb1).1, (mem_inter.mp hb2).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hf1).1, (mem_inter.mp hf2).1⟩))
      have hle := (card_le_card hsub).trans (hlin E₁ (hSF_sub h1) E₂ (hSF_sub h2) hne)
      rw [card_pair hbf_ne] at hle; omega
    have hsum : ∑ E ∈ SF, ((E ∩ B) ×ˢ (E ∩ F)).card =
        2 * TB.card + (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card := by
      rw [sum_union hSF_disj]
      have h1 : ∑ X ∈ TB, ((X ∩ B) ×ˢ (X ∩ F)).card = 2 * TB.card := by
        calc ∑ X ∈ TB, ((X ∩ B) ×ˢ (X ∩ F)).card
            = ∑ _X ∈ TB, 2 := sum_congr rfl fun X hX => by
              have hXF : X ∩ F = X ∩ W := subset_antisymm (inter_subset_inter_left hFW)
                (subset_inter inter_subset_left (hTB_in_F X hX))
              rw [card_product, (hTB_prop X hX).2.1, hXF, hXW2 X hX]
          _ = 2 * TB.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ Z ∈ TBC.filter (fun Z => (Z ∩ F).Nonempty), ((Z ∩ B) ×ˢ (Z ∩ F)).card =
          (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card := by
        calc ∑ Z ∈ TBC.filter (fun Z => (Z ∩ F).Nonempty), ((Z ∩ B) ×ˢ (Z ∩ F)).card
            = ∑ _Z ∈ TBC.filter (fun Z => (Z ∩ F).Nonempty), 1 := sum_congr rfl fun Z hZ => by
              have hZ1 := (mem_filter.mp hZ).1
              have hZFc : (Z ∩ F).card = 1 := le_antisymm
                ((card_le_card (inter_subset_inter_left hFW)).trans (le_of_eq (hZW1 Z hZ1)))
                (card_pos.mpr (mem_filter.mp hZ).2)
              rw [card_product, (hTBC_prop Z hZ1).2.1, hZFc]
          _ = (TBC.filter (fun Z => (Z ∩ F).Nonempty)).card := by simp
      omega
    have hsub : SF.biUnion (fun E => (E ∩ B) ×ˢ (E ∩ F)) ⊆ B ×ˢ F := by
      intro p hp; obtain ⟨_, _, hp'⟩ := mem_biUnion.mp hp
      exact mem_product.mpr ⟨(mem_inter.mp (mem_product.mp hp').1).2, (mem_inter.mp (mem_product.mp hp').2).2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hpw, hsum, card_product, hBc, hFc] at hle; exact hle
  -- 5. Unordered pair count in `F`: `TB.card + |TC with Y ∩ W ⊆ F| ≤ 6`!
  have hF2_count : TB.card + (TC.filter (fun Y => Y ∩ W ⊆ F)).card ≤ 6 := by
    have hdisj_TB_TC : Disjoint TB TC := by
      refine disjoint_left.mpr fun X hX hY => ?_
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop X hX).2.1]; omega)
      rcases mem_union.mp ((hTC_prop X hY).2.2 (mem_inter.mp hb).1) with hbC | hbW
      · exact disjoint_left.mp hBC (mem_inter.mp hb).2 hbC
      · exact disjoint_left.mp hBW (mem_inter.mp hb).2 hbW
    let S2 := TB ∪ TC.filter (fun Y => Y ∩ W ⊆ F)
    have hS2_disj : Disjoint TB (TC.filter (fun Y => Y ∩ W ⊆ F)) :=
      disjoint_of_subset_right (filter_subset _ _) hdisj_TB_TC
    have hS2_sub : S2 ⊆ TB ∪ TC ∪ TBC := union_subset
      (subset_union_left.trans subset_union_left)
      (((filter_subset _ _).trans subset_union_right).trans subset_union_left)
    have hinj : Set.InjOn (fun E => E ∩ W) (S2 : Set (Finset (Fin n))) := by
      intro E₁ h1 E₂ h2 heq
      dsimp only at heq
      by_contra hne
      have hsub : E₁ ∩ W ⊆ E₁ ∩ E₂ := subset_inter inter_subset_left (heq ▸ inter_subset_left)
      have hc2 : (E₁ ∩ W).card = 2 := by
        rcases mem_union.mp h1 with hX | hY
        · exact hXW2 E₁ hX
        · exact hYW2 E₁ (mem_filter.mp hY).1
      have hle := (card_le_card hsub).trans (hlin E₁ (hS2_sub h1) E₂ (hS2_sub h2) hne)
      omega
    have hsub : S2.image (fun E => E ∩ W) ⊆ F.powersetCard 2 := by
      intro P hP; obtain ⟨E, hES2, rfl⟩ := mem_image.mp hP
      rw [mem_powersetCard]
      rcases mem_union.mp hES2 with hX | hY
      · exact ⟨hTB_in_F E hX, hXW2 E hX⟩
      · exact ⟨(mem_filter.mp hY).2, hYW2 E (mem_filter.mp hY).1⟩
    calc TB.card + (TC.filter (fun Y => Y ∩ W ⊆ F)).card
        = S2.card := (card_union_of_disjoint hS2_disj).symm
      _ = (S2.image (fun E => E ∩ W)).card := (card_image_of_injOn hinj).symm
      _ ≤ (F.powersetCard 2).card := card_le_card hsub
      _ = 6 := by rw [card_powersetCard, hFc]; decide
  -- 6. Mandatory intersection: every `Z ∈ TBC` avoiding `F` hits every `Y ∈ TC` with `¬ (Y ∩ W ⊆ F)`!
  have hmust_hit : ∀ Z ∈ TBC, Disjoint Z F → ∀ Y ∈ TC, ¬ (Y ∩ W ⊆ F) → (Y ∩ Z).Nonempty := by
    intro Z hZ hZF Y hY hYF
    by_contra hnot
    have hYZ : Disjoint Y Z := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)
    obtain ⟨bZ, hbZ_eq⟩ := card_eq_one.mp (hTBC_prop Z hZ).2.1
    have hbZB : bZ ∈ B := (mem_inter.mp (by rw [hbZ_eq]; exact mem_singleton_self bZ)).2
    let TB' := TB.filter (fun X => bZ ∉ X)
    have hTB'_ge3 : 3 ≤ TB'.card := by
      have hsp := card_filter_add_card_filter_not (s := TB) (p := fun X => bZ ∈ X)
      have hle2 := hdeg_le2 bZ hbZB
      dsimp only [TB']; omega
    have hTB'_disj_Z : ∀ X ∈ TB', Disjoint X Z := by
      intro X hX
      refine disjoint_left.mpr fun x hxX hxZ => ?_
      have hXTB := (mem_filter.mp hX).1
      rcases mem_union.mp ((hTB_prop X hXTB).2.2 hxX) with hxB | hxW
      · have hxbZ : x = bZ := mem_singleton.mp (hbZ_eq ▸ mem_inter.mpr ⟨hxZ, hxB⟩)
        exact (mem_filter.mp hX).2 (hxbZ ▸ hxX)
      · exact disjoint_left.mp hZF hxZ (hTB_in_F X hXTB (mem_inter.mpr ⟨hxX, hxW⟩))
    have hYF_le1 : (Y ∩ F).card ≤ 1 := by
      by_contra hgt1
      have hsub1 : Y ∩ F ⊆ Y ∩ W := inter_subset_inter_left hFW
      have heq1 : Y ∩ F = Y ∩ W := eq_of_subset_of_card_le hsub1 (by rw [hYW2 Y hY]; omega)
      exact hYF (heq1 ▸ inter_subset_right)
    let TBhit := TB'.filter (fun X => (X ∩ Y).Nonempty)
    have hhit_le2 : TBhit.card ≤ 2 := by
      by_cases hYF0 : (Y ∩ F).card = 0
      · have h0 : TBhit = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro X hX
          obtain ⟨x, hx⟩ := (mem_filter.mp hX).2
          have hXTB := (mem_filter.mp (mem_filter.mp hX).1).1
          have hxY := (mem_inter.mp hx).2
          rcases mem_union.mp ((hTB_prop X hXTB).2.2 (mem_inter.mp hx).1) with hxB | hxW
          · rcases mem_union.mp ((hTC_prop Y hY).2.2 hxY) with hxC | hxW'
            · exact disjoint_left.mp hBC hxB hxC
            · exact disjoint_left.mp hBW hxB hxW'
          · have hxF : x ∈ Y ∩ F := mem_inter.mpr ⟨hxY, hTB_in_F X hXTB (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxW⟩)⟩
            have := card_pos.mpr ⟨x, hxF⟩; omega
        rw [h0]; simp
      · have hYF1 : (Y ∩ F).card = 1 := by omega
        obtain ⟨f₀, hf₀_eq⟩ := card_eq_one.mp hYF1
        have hf₀F : f₀ ∈ F := (mem_inter.mp (by rw [hf₀_eq]; exact mem_singleton_self f₀)).2
        have hX_has_f0 : ∀ X ∈ TBhit, f₀ ∈ X := by
          intro X hX
          obtain ⟨x, hx⟩ := (mem_filter.mp hX).2
          have hXTB := (mem_filter.mp (mem_filter.mp hX).1).1
          have hxY := (mem_inter.mp hx).2
          rcases mem_union.mp ((hTB_prop X hXTB).2.2 (mem_inter.mp hx).1) with hxB | hxW
          · rcases mem_union.mp ((hTC_prop Y hY).2.2 hxY) with hxC | hxW'
            · exact (disjoint_left.mp hBC hxB hxC).elim
            · exact (disjoint_left.mp hBW hxB hxW').elim
          · have hxf0 : x = f₀ := mem_singleton.mp (hf₀_eq ▸ mem_inter.mpr ⟨hxY, hTB_in_F X hXTB (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxW⟩)⟩)
            exact hxf0 ▸ (mem_inter.mp hx).1
        have hex_b : ∀ X : {X // X ∈ TBhit}, ∃ b ∈ B.erase bZ, b ∈ X.1 := fun X => by
          have hXTB' := (mem_filter.mp X.2).1
          have hXTB := (mem_filter.mp hXTB').1
          obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop X.1 hXTB).2.1]; omega)
          exact ⟨b, mem_erase.mpr ⟨fun e => (mem_filter.mp hXTB').2 (e ▸ (mem_inter.mp hb).1), (mem_inter.mp hb).2⟩, (mem_inter.mp hb).1⟩
        choose fb hfbEr hfbX using hex_b
        have hinj : Function.Injective fb := by
          intro X₁ X₂ heq
          by_contra hne
          have hbf_ne : fb X₁ ≠ f₀ := fun e => disjoint_left.mp hBW (erase_subset _ _ (hfbEr X₁)) (e ▸ hFW hf₀F)
          have hsub : ({fb X₁, f₀} : Finset (Fin n)) ⊆ X₁.1 ∩ X₂.1 :=
            insert_subset (mem_inter.mpr ⟨hfbX X₁, heq ▸ hfbX X₂⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hX_has_f0 X₁.1 X₁.2, hX_has_f0 X₂.1 X₂.2⟩))
          have hle := (card_le_card hsub).trans (hTB_lin X₁.1 (mem_filter.mp (mem_filter.mp X₁.2).1).1
            X₂.1 (mem_filter.mp (mem_filter.mp X₂.2).1).1 (fun e => hne (Subtype.ext e)))
          rw [card_pair hbf_ne] at hle; omega
        have hsub : univ.image fb ⊆ B.erase bZ := by
          intro b hb; obtain ⟨X, _, rfl⟩ := mem_image.mp hb; exact hfbEr X
        calc TBhit.card = (univ.image fb).card := by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
          _ ≤ (B.erase bZ).card := card_le_card hsub
          _ = 2 := by rw [card_erase_of_mem hbZB, hBc]
    obtain ⟨X, hXTB', hXnot⟩ := exists_mem_notMem_of_card_lt_card (by omega : TBhit.card < TB'.card)
    have hXY : Disjoint X Y := by
      rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
      intro hne; exact hXnot (mem_filter.mpr ⟨hXTB', hne⟩)
    exact hno3 ⟨X, (mem_filter.mp hXTB').1, Y, hY, Z, hZ, hXY, hTB'_disj_Z X hXTB', hYZ⟩
  exact ⟨F, hFW, hFc, hTB_in_F, hBF_count, hF2_count, hmust_hit⟩

/-- Helper 4 for `nu_le_2_r3_card_le_19`: at most 5 blocks of `TBC` can intersect BOTH of two
distinct intersecting blocks `Y₁, Y₂ ∈ TC`. -/
private lemma r3_tbc_hit_two_le_5 {n : ℕ} {B C W : Finset (Fin n)}
    {TBC : Finset (Finset (Fin n))} {Y₁ Y₂ : Finset (Fin n)}
    (hBc : B.card = 3) (hCc : C.card = 3) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hY1 : Y₁.card = 3 ∧ (Y₁ ∩ C).card = 1 ∧ Y₁ ⊆ C ∪ W)
    (hY2 : Y₂.card = 3 ∧ (Y₂ ∩ C).card = 1 ∧ Y₂ ⊆ C ∪ W)
    (_hYne : Y₁ ≠ Y₂) (hYint : (Y₁ ∩ Y₂).Nonempty) (hYlin : (Y₁ ∩ Y₂).card ≤ 1)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hlin : ∀ Z₁ ∈ TBC, ∀ Z₂ ∈ TBC, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1) :
    (TBC.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty)).card ≤ 5 := by
  have hdegW : ∀ w : Fin n, w ∉ B → (TBC.filter (fun Z => w ∈ Z)).card ≤ 3 :=
    (r3_cross_bounds hBc hCc hBC hlin (fun Z hZ =>
      ⟨card_pos.mp (by rw [(hTBC_prop Z hZ).2.1]; omega),
       card_pos.mp (by rw [(hTBC_prop Z hZ).2.2.1]; omega)⟩)).2.1
  have hZW1 : ∀ Z ∈ TBC, (Z ∩ W).card = 1 := by
    intro Z hZ; obtain ⟨hZc, hZBc, hZCc, hZsub⟩ := hTBC_prop Z hZ
    have hdBC : Disjoint (Z ∩ B) (Z ∩ C) :=
      disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hBC (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have heq : Z ∩ W = Z \ ((Z ∩ B) ∪ (Z ∩ C)) := by
      ext w; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hwZ, hwW⟩
        refine ⟨hwZ, ?_⟩
        rintro (⟨_, hwB⟩ | ⟨_, hwC⟩)
        · exact disjoint_left.mp hBW hwB hwW
        · exact disjoint_left.mp hCW hwC hwW
      · rintro ⟨hwZ, hnot⟩
        rcases mem_union.mp (hZsub hwZ) with hBC' | hwW
        · rcases mem_union.mp hBC' with hwB | hwC
          · exact (hnot (Or.inl ⟨hwZ, hwB⟩)).elim
          · exact (hnot (Or.inr ⟨hwZ, hwC⟩)).elim
        · exact ⟨hwZ, hwW⟩
    rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
      card_union_of_disjoint hdBC, hZc, hZBc, hZCc]
  have hpair_le1 : ∀ a b : Fin n, a ≠ b → (TBC.filter (fun Z => a ∈ Z ∧ b ∈ Z)).card ≤ 1 := by
    intro a b hab
    refine card_le_one.mpr fun Z₁ h1 Z₂ h2 => ?_
    by_contra hne
    have hsub : ({a, b} : Finset (Fin n)) ⊆ Z₁ ∩ Z₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩))
    have hle := (card_le_card hsub).trans (hlin Z₁ (mem_filter.mp h1).1 Z₂ (mem_filter.mp h2).1 hne)
    rw [card_pair hab] at hle; omega
  let H := TBC.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty)
  obtain ⟨p, hp_eq⟩ := card_eq_one.mp (le_antisymm hYlin (card_pos.mpr hYint))
  have hpY1 : p ∈ Y₁ := (mem_inter.mp (by rw [hp_eq]; exact mem_singleton_self p)).1
  have hpY2 : p ∈ Y₂ := (mem_inter.mp (by rw [hp_eq]; exact mem_singleton_self p)).2
  have hp_notB : p ∉ B := fun hpB => by
    rcases mem_union.mp (hY1.2.2 hpY1) with hpC | hpW
    · exact disjoint_left.mp hBC hpB hpC
    · exact disjoint_left.mp hBW hpB hpW
  by_cases hpC : p ∈ C
  · -- Case 1: `p ∈ C`, so every `Z ∈ H` must contain `p` (else `Z ∩ W` hits both `Y₁ \ C` and `Y₂ \ C`, impossible!)
    have hH_sub : H ⊆ TBC.filter (fun Z => p ∈ Z) := by
      intro Z hZ
      have hZTBC := (mem_filter.mp hZ).1
      refine mem_filter.mpr ⟨hZTBC, ?_⟩
      by_contra hpZ
      obtain ⟨x₁, hx1⟩ := (mem_filter.mp hZ).2.1
      obtain ⟨x₂, hx2⟩ := (mem_filter.mp hZ).2.2
      have hx1W : x₁ ∈ Z ∩ W := by
        rcases mem_union.mp (hY1.2.2 (mem_inter.mp hx1).2) with hxC | hxW
        · have heq : x₁ = p := card_le_one.mp (le_of_eq hY1.2.1)
            x₁ (mem_inter.mpr ⟨(mem_inter.mp hx1).2, hxC⟩) p (mem_inter.mpr ⟨hpY1, hpC⟩)
          exact (hpZ (heq ▸ (mem_inter.mp hx1).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hx1).1, hxW⟩
      have hx2W : x₂ ∈ Z ∩ W := by
        rcases mem_union.mp (hY2.2.2 (mem_inter.mp hx2).2) with hxC | hxW
        · have heq : x₂ = p := card_le_one.mp (le_of_eq hY2.2.1)
            x₂ (mem_inter.mpr ⟨(mem_inter.mp hx2).2, hxC⟩) p (mem_inter.mpr ⟨hpY2, hpC⟩)
          exact (hpZ (heq ▸ (mem_inter.mp hx2).1)).elim
        · exact mem_inter.mpr ⟨(mem_inter.mp hx2).1, hxW⟩
      have hx12 : x₁ = x₂ := card_le_one.mp (le_of_eq (hZW1 Z hZTBC)) x₁ hx1W x₂ hx2W
      have hx1p : x₁ = p := mem_singleton.mp (hp_eq ▸ mem_inter.mpr ⟨(mem_inter.mp hx1).2, hx12 ▸ (mem_inter.mp hx2).2⟩)
      exact hpZ (hx1p ▸ (mem_inter.mp hx1).1)
    exact ((card_le_card hH_sub).trans (hdegW p hp_notB)).trans (by omega)
  · -- Case 2: `p ∈ W`, so `Y₁ = {c₁, p, y₁}` and `Y₂ = {c₂, p, y₂}` with `c₁ ≠ c₂`, `y₁ ≠ y₂`!
    obtain ⟨c₁, hc1_eq⟩ := card_eq_one.mp hY1.2.1
    obtain ⟨c₂, hc2_eq⟩ := card_eq_one.mp hY2.2.1
    have hc1Y1 : c₁ ∈ Y₁ := (mem_inter.mp (by rw [hc1_eq]; exact mem_singleton_self c₁)).1
    have hc1C : c₁ ∈ C := (mem_inter.mp (by rw [hc1_eq]; exact mem_singleton_self c₁)).2
    have hc2Y2 : c₂ ∈ Y₂ := (mem_inter.mp (by rw [hc2_eq]; exact mem_singleton_self c₂)).1
    have hc2C : c₂ ∈ C := (mem_inter.mp (by rw [hc2_eq]; exact mem_singleton_self c₂)).2
    have hc12_ne : c₁ ≠ c₂ := fun e => hpC (by
      have : c₁ = p := mem_singleton.mp (hp_eq ▸ mem_inter.mpr ⟨hc1Y1, e ▸ hc2Y2⟩)
      exact this ▸ hc1C)
    have hp_ne_c1 : p ≠ c₁ := fun e => hpC (e ▸ hc1C)
    have hp_ne_c2 : p ≠ c₂ := fun e => hpC (e ▸ hc2C)
    obtain ⟨y₁, hy1_eq⟩ := card_eq_one.mp (show ((Y₁.erase c₁).erase p).card = 1 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp_ne_c1, hpY1⟩), card_erase_of_mem hc1Y1, hY1.1])
    obtain ⟨y₂, hy2_eq⟩ := card_eq_one.mp (show ((Y₂.erase c₂).erase p).card = 1 by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hp_ne_c2, hpY2⟩), card_erase_of_mem hc2Y2, hY2.1])
    have hy1_mem : y₁ ∈ (Y₁.erase c₁).erase p := by rw [hy1_eq]; exact mem_singleton_self y₁
    have hy2_mem : y₂ ∈ (Y₂.erase c₂).erase p := by rw [hy2_eq]; exact mem_singleton_self y₂
    have hy1Y1 : y₁ ∈ Y₁ := erase_subset _ _ (erase_subset _ _ hy1_mem)
    have hy2Y2 : y₂ ∈ Y₂ := erase_subset _ _ (erase_subset _ _ hy2_mem)
    have hy1_notC : y₁ ∉ C := fun hC => (mem_erase.mp (erase_subset _ _ hy1_mem)).1
      (mem_singleton.mp (hc1_eq ▸ mem_inter.mpr ⟨hy1Y1, hC⟩))
    have hy2_notC : y₂ ∉ C := fun hC => (mem_erase.mp (erase_subset _ _ hy2_mem)).1
      (mem_singleton.mp (hc2_eq ▸ mem_inter.mpr ⟨hy2Y2, hC⟩))
    have hy1W : y₁ ∈ W := by rcases mem_union.mp (hY1.2.2 hy1Y1) with hC | hW; exact (hy1_notC hC).elim; exact hW
    have hy2W : y₂ ∈ W := by rcases mem_union.mp (hY2.2.2 hy2Y2) with hC | hW; exact (hy2_notC hC).elim; exact hW
    have hy12_ne : y₁ ≠ y₂ := fun e => (mem_erase.mp hy1_mem).1
      (mem_singleton.mp (hp_eq ▸ mem_inter.mpr ⟨hy1Y1, e ▸ hy2Y2⟩))
    have hY1_mem_or : ∀ x ∈ Y₁, x = c₁ ∨ x = p ∨ x = y₁ := fun x hx => by
      by_cases h1 : x = c₁
      · exact Or.inl h1
      · by_cases h2 : x = p
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (mem_singleton.mp (hy1_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    have hY2_mem_or : ∀ x ∈ Y₂, x = c₂ ∨ x = p ∨ x = y₂ := fun x hx => by
      by_cases h1 : x = c₂
      · exact Or.inl h1
      · by_cases h2 : x = p
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (mem_singleton.mp (hy2_eq ▸ mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hx⟩⟩)))
    have hH_sub : H ⊆ (TBC.filter (fun Z => p ∈ Z)) ∪
        (TBC.filter (fun Z => c₁ ∈ Z ∧ y₂ ∈ Z)) ∪ (TBC.filter (fun Z => c₂ ∈ Z ∧ y₁ ∈ Z)) := by
      intro Z hZ
      have hZTBC := (mem_filter.mp hZ).1
      by_cases hpZ : p ∈ Z
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hZTBC, hpZ⟩))
      · obtain ⟨x₁, hx1⟩ := (mem_filter.mp hZ).2.1
        obtain ⟨x₂, hx2⟩ := (mem_filter.mp hZ).2.2
        have hx1_or := hY1_mem_or x₁ (mem_inter.mp hx1).2
        have hx2_or := hY2_mem_or x₂ (mem_inter.mp hx2).2
        have hx1Z := (mem_inter.mp hx1).1
        have hx2Z := (mem_inter.mp hx2).1
        rcases hx1_or with hx1e | hx1e | hx1e
        · -- `c₁ ∈ Z`: then `c₂ ∉ Z` (since `(Z ∩ C).card = 1`), so `x₂ = y₂`!
          rw [hx1e] at hx1Z
          have hx2_y2 : x₂ = y₂ := by
            rcases hx2_or with hx2e | hx2e | hx2e
            · rw [hx2e] at hx2Z
              exact (hc12_ne (card_le_one.mp (le_of_eq (hTBC_prop Z hZTBC).2.2.1)
                c₁ (mem_inter.mpr ⟨hx1Z, hc1C⟩) c₂ (mem_inter.mpr ⟨hx2Z, hc2C⟩))).elim
            · rw [hx2e] at hx2Z; exact (hpZ hx2Z).elim
            · exact hx2e
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hZTBC, hx1Z, hx2_y2 ▸ hx2Z⟩))
        · rw [hx1e] at hx1Z; exact (hpZ hx1Z).elim
        · -- `y₁ ∈ Z`: if `x₂ = c₂` we're in 3rd piece; `x₂ = p` impossible; `x₂ = y₂` impossible (`(Z ∩ W).card = 1`)!
          rw [hx1e] at hx1Z
          rcases hx2_or with hx2e | hx2e | hx2e
          · rw [hx2e] at hx2Z; exact mem_union_right _ (mem_filter.mpr ⟨hZTBC, hx2Z, hx1Z⟩)
          · rw [hx2e] at hx2Z; exact (hpZ hx2Z).elim
          · rw [hx2e] at hx2Z
            exact (hy12_ne (card_le_one.mp (le_of_eq (hZW1 Z hZTBC))
              y₁ (mem_inter.mpr ⟨hx1Z, hy1W⟩) y₂ (mem_inter.mpr ⟨hx2Z, hy2W⟩))).elim
    have hle1 := (card_le_card hH_sub).trans (card_union_le _ _)
    have hle2 := card_union_le (TBC.filter (fun Z => p ∈ Z)) (TBC.filter (fun Z => c₁ ∈ Z ∧ y₂ ∈ Z))
    have hc0 := hdegW p hp_notB
    have hc1 := hpair_le1 c₁ y₂ (fun e => hy2_notC (e ▸ hc1C))
    have hc2 := hpair_le1 c₂ y₁ (fun e => hy1_notC (e ▸ hc2C))
    dsimp only [H] at hle1; omega


-- =========================================================================
-- Part 2: `nu_le_2_r3_card_le_18_u15` (`|K1| <= 18` on `<= 15` vertices)
-- =========================================================================

/-- **3x3 Rainbow Transversal Bound (`r3_tbc_le_8_of_no3`)**:
If `TBC` is a linear cross-family between disjoint 3-sets `B, C` with `TBC` having no 3-matching,
then `TBC.card <= 8`. -/
private lemma r3_tbc_le_8_of_no3 {n : ℕ} {B C W : Finset (Fin n)} {TBC : Finset (Finset (Fin n))}
    (hBc : B.card = 3) (hCc : C.card = 3) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hlin : ∀ Z₁ ∈ TBC, ∀ Z₂ ∈ TBC, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1)
    (hno3 : ¬ ∃ Z₁ ∈ TBC, ∃ Z₂ ∈ TBC, ∃ Z₃ ∈ TBC, Disjoint Z₁ Z₂ ∧ Disjoint Z₁ Z₃ ∧ Disjoint Z₂ Z₃) :
    TBC.card ≤ 8 := by
  by_contra hgt8
  have hcr := r3_cross_bounds hBc hCc hBC hlin
    (fun Z hZ => ⟨card_pos.mp (by rw [(hTBC_prop Z hZ).2.1]; omega),
                  card_pos.mp (by rw [(hTBC_prop Z hZ).2.2.1]; omega)⟩)
  have hcard9 : TBC.card = 9 := by have := hcr.1; omega
  -- Map each `Z ∈ TBC` to its unique pair `(b, c) ∈ B × C`, which is injective and hence surjective.
  have hex_bc : ∀ Z : {X // X ∈ TBC}, ∃ p : {x // x ∈ B} × {y // y ∈ C}, p.1.1 ∈ Z.1 ∧ p.2.1 ∈ Z.1 := fun Z => by
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 Z.2).2.1]; omega)
    obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 Z.2).2.2.1]; omega)
    exact ⟨(⟨b, (mem_inter.mp hb).2⟩, ⟨c, (mem_inter.mp hc).2⟩), (mem_inter.mp hb).1, (mem_inter.mp hc).1⟩
  choose f hfB hfC using hex_bc
  have hfinj : Function.Injective f := by
    intro Z₁ Z₂ heq; by_contra hne
    have hZne : Z₁.1 ≠ Z₂.1 := fun e => hne (Subtype.ext e)
    have hbc_ne : (f Z₁).1.1 ≠ (f Z₁).2.1 := fun e =>
      disjoint_left.mp hBC (f Z₁).1.2 (e ▸ (f Z₁).2.2)
    have hsub : ({(f Z₁).1.1, (f Z₁).2.1} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
      insert_subset (mem_inter.mpr ⟨hfB Z₁, by rw [heq]; exact hfB Z₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfC Z₁, by rw [heq]; exact hfC Z₂⟩))
    have hle := (card_le_card hsub).trans (hlin Z₁.1 Z₁.2 Z₂.1 Z₂.2 hZne)
    rw [card_pair hbc_ne] at hle; omega
  have hcard_eq : Fintype.card {X // X ∈ TBC} = Fintype.card ({x // x ∈ B} × {y // y ∈ C}) := by
    simp only [Fintype.card_prod, Fintype.card_coe, hcard9, hBc, hCc]
  have hfsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩ |>.2
  -- Extract the 3x3 grid `w : Fin 3 → Fin 3 → Fin n` and blocks `blk : Fin 3 → Fin 3 → Finset (Fin n)`.
  obtain ⟨b0, b1, b2, hb01, hb02, hb12, hB3⟩ := card_eq_three.mp hBc
  obtain ⟨c0, c1, c2, hc01, hc02, hc12, hC3⟩ := card_eq_three.mp hCc
  let bAt : Fin 3 → Fin n := fun i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
  let cAt : Fin 3 → Fin n := fun j => match j with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2
  have hb_mem : ∀ i : Fin 3, bAt i ∈ B := fun i => by fin_cases i <;> rw [hB3] <;> simp [bAt]
  have hc_mem : ∀ j : Fin 3, cAt j ∈ C := fun j => by fin_cases j <;> rw [hC3] <;> simp [cAt]
  have hb_inj : Function.Injective bAt := fun i₁ i₂ h => by
    fin_cases i₁ <;> fin_cases i₂ <;> simp [bAt] at h ⊢ <;> first | exact (hb01 h).elim | exact (hb01 h.symm).elim | exact (hb02 h).elim | exact (hb02 h.symm).elim | exact (hb12 h).elim | exact (hb12 h.symm).elim
  have hc_inj : Function.Injective cAt := fun j₁ j₂ h => by
    fin_cases j₁ <;> fin_cases j₂ <;> simp [cAt] at h ⊢ <;> first | exact (hc01 h).elim | exact (hc01 h.symm).elim | exact (hc02 h).elim | exact (hc02 h.symm).elim | exact (hc12 h).elim | exact (hc12 h.symm).elim
  have hex_cell : ∀ i j : Fin 3, ∃ Z ∈ TBC, ∃ w ∈ W, Z = {bAt i, cAt j, w} := by
    intro i j
    obtain ⟨Z, hZf⟩ := hfsurj (⟨bAt i, hb_mem i⟩, ⟨cAt j, hc_mem j⟩)
    have hbZ : bAt i ∈ Z.1 := by have := hfB Z; rw [hZf] at this; exact this
    have hcZ : cAt j ∈ Z.1 := by have := hfC Z; rw [hZf] at this; exact this
    have hbc_ne : bAt i ≠ cAt j := fun e => disjoint_left.mp hBC (hb_mem i) (e ▸ hc_mem j)
    have h1 : ((Z.1.erase (bAt i)).erase (cAt j)).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc_ne.symm, hcZ⟩), card_erase_of_mem hbZ, (hTBC_prop Z.1 Z.2).1]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
    have hw_er : w ∈ (Z.1.erase (bAt i)).erase (cAt j) := hw_eq ▸ mem_singleton_self w
    have hwc : w ≠ cAt j := (mem_erase.mp hw_er).1
    have hwb : w ≠ bAt i := (mem_erase.mp (mem_erase.mp hw_er).2).1
    have hwZ : w ∈ Z.1 := (mem_erase.mp (mem_erase.mp hw_er).2).2
    have hZeq : Z.1 = {bAt i, cAt j, w} := by
      have hsub : ({bAt i, cAt j, w} : Finset (Fin n)) ⊆ Z.1 :=
        insert_subset hbZ (insert_subset hcZ (singleton_subset_iff.mpr hwZ))
      have h3 : ({bAt i, cAt j, w} : Finset (Fin n)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hbc_ne, hwb.symm]), card_pair hwc.symm]
      exact (eq_of_subset_of_card_le hsub (by rw [(hTBC_prop Z.1 Z.2).1, h3])).symm
    have hwW : w ∈ W := by
      rcases mem_union.mp ((hTBC_prop Z.1 Z.2).2.2.2 hwZ) with hwBC | hwW
      · rcases mem_union.mp hwBC with hwB | hwC
        · have hsubB : ({bAt i, w} : Finset (Fin n)) ⊆ Z.1 ∩ B :=
            insert_subset (mem_inter.mpr ⟨hbZ, hb_mem i⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ, hwB⟩))
          have hle := card_le_card hsubB
          rw [card_pair hwb.symm, (hTBC_prop Z.1 Z.2).2.1] at hle; omega
        · have hsubC : ({cAt j, w} : Finset (Fin n)) ⊆ Z.1 ∩ C :=
            insert_subset (mem_inter.mpr ⟨hcZ, hc_mem j⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ, hwC⟩))
          have hle := card_le_card hsubC
          rw [card_pair hwc.symm, (hTBC_prop Z.1 Z.2).2.2.1] at hle; omega
      · exact hwW
    exact ⟨Z.1, Z.2, w, hwW, hZeq⟩
  choose blk hblkT w hwW hblkeq using hex_cell
  have hrow_ne : ∀ i j₁ j₂ : Fin 3, j₁ ≠ j₂ → w i j₁ ≠ w i j₂ := by
    intro i j₁ j₂ hne heq
    have hZne : blk i j₁ ≠ blk i j₂ := fun e => by
      have hc1 : cAt j₁ ∈ blk i j₂ := by rw [← e, hblkeq i j₁]; simp
      rw [hblkeq i j₂, mem_insert, mem_insert, mem_singleton] at hc1
      rcases hc1 with h | h | h
      · exact disjoint_left.mp hBC (hb_mem i) (h ▸ hc_mem j₁)
      · exact hne (hc_inj h)
      · exact disjoint_left.mp hCW (hc_mem j₁) (h ▸ hwW i j₂)
    have hbw : bAt i ≠ w i j₁ := fun e => disjoint_left.mp hBW (hb_mem i) (e ▸ hwW i j₁)
    have hsub : ({bAt i, w i j₁} : Finset (Fin n)) ⊆ blk i j₁ ∩ blk i j₂ :=
      insert_subset (mem_inter.mpr ⟨by rw [hblkeq]; simp, by rw [hblkeq]; simp⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hblkeq]; simp, by rw [heq, hblkeq]; simp⟩))
    have hle := (card_le_card hsub).trans (hlin _ (hblkT i j₁) _ (hblkT i j₂) hZne)
    rw [card_pair hbw] at hle; omega
  have hcol_ne : ∀ i₁ i₂ j : Fin 3, i₁ ≠ i₂ → w i₁ j ≠ w i₂ j := by
    intro i₁ i₂ j hne heq
    have hZne : blk i₁ j ≠ blk i₂ j := fun e => by
      have hb1 : bAt i₁ ∈ blk i₂ j := by rw [← e, hblkeq i₁ j]; simp
      rw [hblkeq i₂ j, mem_insert, mem_insert, mem_singleton] at hb1
      rcases hb1 with h | h | h
      · exact hne (hb_inj h)
      · exact disjoint_left.mp hBC (hb_mem i₁) (h ▸ hc_mem j)
      · exact disjoint_left.mp hBW (hb_mem i₁) (h ▸ hwW i₂ j)
    have hcw : cAt j ≠ w i₁ j := fun e => disjoint_left.mp hCW (hc_mem j) (e ▸ hwW i₁ j)
    have hsub : ({cAt j, w i₁ j} : Finset (Fin n)) ⊆ blk i₁ j ∩ blk i₂ j :=
      insert_subset (mem_inter.mpr ⟨by rw [hblkeq]; simp, by rw [hblkeq]; simp⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hblkeq]; simp, by rw [heq, hblkeq]; simp⟩))
    have hle := (card_le_card hsub).trans (hlin _ (hblkT i₁ j) _ (hblkT i₂ j) hZne)
    rw [card_pair hcw] at hle; omega
  have htrans : ∀ j0 j1 j2 : Fin 3, j0 ≠ j1 → j0 ≠ j2 → j1 ≠ j2 →
      w 0 j0 = w 1 j1 ∨ w 0 j0 = w 2 j2 ∨ w 1 j1 = w 2 j2 := by
    intro j0 j1 j2 h01 h02 h12
    by_contra hno; push Not at hno
    have hdisj : ∀ (i₁ i₂ j₁ j₂ : Fin 3), i₁ ≠ i₂ → j₁ ≠ j₂ → w i₁ j₁ ≠ w i₂ j₂ →
        Disjoint (blk i₁ j₁) (blk i₂ j₂) := by
      intro i₁ i₂ j₁ j₂ hi hj hw
      refine disjoint_left.mpr fun z hz1 hz2 => ?_
      rw [hblkeq i₁ j₁, mem_insert, mem_insert, mem_singleton] at hz1
      rw [hblkeq i₂ j₂, mem_insert, mem_insert, mem_singleton] at hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      · exact hi (hb_inj h)
      · exact disjoint_left.mp hBC (hb_mem i₁) (h ▸ hc_mem j₂)
      · exact disjoint_left.mp hBW (hb_mem i₁) (h ▸ hwW i₂ j₂)
      · exact disjoint_left.mp hBC (hb_mem i₂) (h.symm ▸ hc_mem j₁)
      · exact hj (hc_inj h)
      · exact disjoint_left.mp hCW (hc_mem j₁) (h ▸ hwW i₂ j₂)
      · exact disjoint_left.mp hBW (hb_mem i₂) (h.symm ▸ hwW i₁ j₁)
      · exact disjoint_left.mp hCW (hc_mem j₂) (h.symm ▸ hwW i₁ j₁)
      · exact hw h
    exact hno3 ⟨blk 0 j0, hblkT 0 j0, blk 1 j1, hblkT 1 j1, blk 2 j2, hblkT 2 j2,
      hdisj 0 1 j0 j1 (by decide) h01 hno.1,
      hdisj 0 2 j0 j2 (by decide) h02 hno.2.1,
      hdisj 1 2 j1 j2 (by decide) h12 hno.2.2⟩
  -- Check the 6 permutations of `Fin 3` directly!
  have hr001 := hrow_ne 0 0 1 (by decide)
  have hr002 := hrow_ne 0 0 2 (by decide)
  have hr012 := hrow_ne 0 1 2 (by decide)
  have hr101 := hrow_ne 1 0 1 (by decide)
  have hr102 := hrow_ne 1 0 2 (by decide)
  have hr112 := hrow_ne 1 1 2 (by decide)
  have hr201 := hrow_ne 2 0 1 (by decide)
  have hr202 := hrow_ne 2 0 2 (by decide)
  have hr212 := hrow_ne 2 1 2 (by decide)
  have hc010 := hcol_ne 0 1 0 (by decide)
  have hc020 := hcol_ne 0 2 0 (by decide)
  have hc120 := hcol_ne 1 2 0 (by decide)
  have hc011 := hcol_ne 0 1 1 (by decide)
  have hc021 := hcol_ne 0 2 1 (by decide)
  have hc121 := hcol_ne 1 2 1 (by decide)
  have hc012 := hcol_ne 0 1 2 (by decide)
  have hc022 := hcol_ne 0 2 2 (by decide)
  have hc122 := hcol_ne 1 2 2 (by decide)
  have ht012 := htrans 0 1 2 (by decide) (by decide) (by decide)
  have ht021 := htrans 0 2 1 (by decide) (by decide) (by decide)
  have ht102 := htrans 1 0 2 (by decide) (by decide) (by decide)
  have ht120 := htrans 1 2 0 (by decide) (by decide) (by decide)
  have ht201 := htrans 2 0 1 (by decide) (by decide) (by decide)
  have ht210 := htrans 2 1 0 (by decide) (by decide) (by decide)
  rcases ht012 with h1 | h1 | h1
  · -- `w 0 0 = w 1 1`
    have hq : w 1 2 = w 2 1 := by
      rcases ht021 with h2 | h2 | h2
      · exact (hr112 (h1.symm.trans h2)).elim
      · exact (hc121 (h1.symm.trans h2)).elim
      · exact h2
    have hp : w 0 2 = w 2 0 := by
      rcases ht210 with h6 | h6 | h6
      · exact (hr002 (h1.trans h6.symm)).elim
      · exact h6
      · exact (hc020 (h1.trans h6)).elim
    rcases ht201 with h5 | h5 | h5
    · exact hc120 (h5.symm.trans hp)
    · exact hc012 (h5.trans hq.symm)
    · exact hr102 (h5.trans hq.symm)
  · -- `w 0 0 = w 2 2`
    have hq : w 1 2 = w 2 1 := by
      rcases ht021 with h2 | h2 | h2
      · exact (hc122 (h2.symm.trans h1)).elim
      · exact (hr212 (h2.symm.trans h1)).elim
      · exact h2
    have hx : w 0 1 = w 1 0 := by
      rcases ht102 with h3 | h3 | h3
      · exact h3
      · exact (hr001 (h1.trans h3.symm)).elim
      · exact (hc010 (h1.trans h3.symm)).elim
    rcases ht120 with h4 | h4 | h4
    · exact hc021 (h4.trans hq)
    · exact hc120 (hx.symm.trans h4)
    · exact hr201 (h4.symm.trans hq)
  · -- `w 1 1 = w 2 2`
    rcases ht021 with h2 | h2 | h2
    · -- `w 0 0 = w 1 2`
      have hp : w 0 1 = w 2 0 := by
        rcases ht120 with h4 | h4 | h4
        · exact (hr001 (h2.trans h4.symm)).elim
        · exact h4
        · exact (hc020 (h2.trans h4)).elim
      rcases ht102 with h3 | h3 | h3
      · exact hc120 (h3.symm.trans hp)
      · exact hc011 (h3.trans h1.symm)
      · exact hr101 (h3.trans h1.symm)
    · -- `w 0 0 = w 2 1`
      have hx : w 0 2 = w 1 0 := by
        rcases ht201 with h5 | h5 | h5
        · exact h5
        · exact (hr002 (h2.trans h5.symm)).elim
        · exact (hc010 (h2.trans h5.symm)).elim
      rcases ht210 with h6 | h6 | h6
      · exact hc022 (h6.trans h1)
      · exact hc120 (hx.symm.trans h6)
      · exact hr202 (h6.symm.trans h1)
    · -- `w 1 1 = w 2 2` AND `w 1 2 = w 2 1`
      have hp : w 0 1 = w 2 0 := by
        rcases ht120 with h4 | h4 | h4
        · exact (hc021 (h4.trans h2)).elim
        · exact h4
        · exact (hr201 (h4.symm.trans h2)).elim
      rcases ht210 with h6 | h6 | h6
      · exact hc022 (h6.trans h1)
      · exact hr012 (hp.trans h6.symm)
      · exact hr202 (h6.symm.trans h1)

/-- **Improved `f_2(m) <= 18` Matching Bound (`nu_le_2_r3_card_le_18_u15`)**:
Any 3-uniform linear hypergraph `K1` inside a ground set `U` of size `U.card <= 15`
with NO `3`-matching has `K1.card <= 18`. -/
private theorem nu_le_2_r3_card_le_18_u15 {n : ℕ} {U : Finset (Fin n)} {K₁ : Finset (Finset (Fin n))}
    (hU : U.card ≤ 15)
    (hsub : ∀ A ∈ K₁, A ⊆ U)
    (hunif : ∀ A ∈ K₁, A.card = 3)
    (hlin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1)
    (hno3 : ¬ ∃ A ∈ K₁, ∃ B ∈ K₁, ∃ C ∈ K₁, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) :
    K₁.card ≤ 18 := by
  by_cases hpair : ∃ B ∈ K₁, ∃ C ∈ K₁, Disjoint B C
  swap
  · -- `nu(K1) <= 1`: pairwise intersecting inside `U` (`|U| <= 15`) -> `K1.card <= 7 <= 18`!
    have hint : ∀ A ∈ K₁, ∀ B ∈ K₁, (A ∩ B).Nonempty := fun A hA B hB => by
      rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hpair ⟨A, hA, B, hB, hd⟩
    have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (by omega : 2 ≤ 3) (W := U)
      hunif hsub hlin hint
    omega
  obtain ⟨B, hBK, C, hCK, hBC⟩ := hpair
  have hBc : B.card = 3 := hunif B hBK
  have hCc : C.card = 3 := hunif C hCK
  have hBC_ne : B ≠ C := fun e => by
    have : B = ∅ := disjoint_self.mp (e ▸ hBC)
    rw [this] at hBc; simp at hBc
  let W := U \ (B ∪ C)
  have hW_card : W.card ≤ 9 := by
    rw [card_sdiff_of_subset (union_subset (hsub B hBK) (hsub C hCK)), card_union_of_disjoint hBC, hBc, hCc]; omega
  have hBW : Disjoint B W := disjoint_left.mpr fun x hxB hxW => (mem_sdiff.mp hxW).2 (mem_union_left _ hxB)
  have hCW : Disjoint C W := disjoint_left.mpr fun x hxC hxW => (mem_sdiff.mp hxW).2 (mem_union_right _ hxC)
  let Rest := (K₁.erase B).erase C
  have hRest_card : K₁.card = 2 + Rest.card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hBC_ne.symm, hCK⟩), card_erase_of_mem hBK]
    have h2 : 2 ≤ K₁.card := by
      have : ({B, C} : Finset (Finset (Fin n))) ⊆ K₁ := insert_subset hBK (singleton_subset_iff.mpr hCK)
      have := card_le_card this; rw [card_pair hBC_ne] at this; exact this
    omega
  let TB := Rest.filter (fun X => (X ∩ B).Nonempty ∧ Disjoint X C)
  let TC := Rest.filter (fun X => Disjoint X B ∧ (X ∩ C).Nonempty)
  let TBC := Rest.filter (fun X => (X ∩ B).Nonempty ∧ (X ∩ C).Nonempty)
  have hTB_sub : TB ⊆ K₁ := (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hTC_sub : TC ⊆ K₁ := (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hTBC_sub : TBC ⊆ K₁ := (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hTB_TC : Disjoint TB TC := disjoint_left.mpr fun X h1 h2 =>
    (not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp h1).2.1) (mem_filter.mp h2).2.1
  have hTB_TBC : Disjoint TB TBC := disjoint_left.mpr fun X h1 h2 =>
    (not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp h2).2.2) (mem_filter.mp h1).2.2
  have hTC_TBC : Disjoint TC TBC := disjoint_left.mpr fun X h1 h2 =>
    (not_disjoint_iff_nonempty_inter.mpr (mem_filter.mp h2).2.1) (mem_filter.mp h1).2.1
  have hRest_eq : Rest = TB ∪ TC ∪ TBC := by
    ext X; simp only [mem_union, TB, TC, TBC, mem_filter]
    constructor
    · intro hX
      by_cases hXB : (X ∩ B).Nonempty
      · by_cases hXC : (X ∩ C).Nonempty
        · exact Or.inr ⟨hX, hXB, hXC⟩
        · exact Or.inl (Or.inl ⟨hX, hXB, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXC)⟩)
      · by_cases hXC : (X ∩ C).Nonempty
        · exact Or.inl (Or.inr ⟨hX, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXB), hXC⟩)
        · exact (hno3 ⟨B, hBK, C, hCK, X, (erase_subset _ _ (erase_subset _ _ hX)), hBC,
            (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXB)).symm,
            (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hXC)).symm⟩).elim
    · rintro ((⟨hX, _⟩ | ⟨hX, _⟩) | ⟨hX, _⟩) <;> exact hX
  have hK1_sum : K₁.card = 2 + TB.card + TC.card + TBC.card := by
    have h1 : Rest.card = TB.card + TC.card + TBC.card := by
      rw [hRest_eq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hTB_TBC, hTC_TBC⟩),
        card_union_of_disjoint hTB_TC]
    omega
  have hTB_prop : ∀ X ∈ TB, X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W := by
    intro X hX
    have hXR := (mem_filter.mp hX).1
    have hXK := hTB_sub hX
    have hXneB : X ≠ B := (mem_erase.mp (erase_subset _ _ hXR)).1
    refine ⟨hunif X hXK, le_antisymm (hlin X hXK B hBK hXneB) (card_pos.mpr (mem_filter.mp hX).2.1), fun x hx => ?_⟩
    by_cases hxB : x ∈ B
    · exact mem_union_left _ hxB
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub X hXK hx, fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact hxB h1
        · exact disjoint_left.mp (mem_filter.mp hX).2.2 hx h2⟩)
  have hTC_prop : ∀ Y ∈ TC, Y.card = 3 ∧ (Y ∩ C).card = 1 ∧ Y ⊆ C ∪ W := by
    intro Y hY
    have hYR := (mem_filter.mp hY).1
    have hYK := hTC_sub hY
    have hYneC : Y ≠ C := (mem_erase.mp hYR).1
    refine ⟨hunif Y hYK, le_antisymm (hlin Y hYK C hCK hYneC) (card_pos.mpr (mem_filter.mp hY).2.2), fun x hx => ?_⟩
    by_cases hxC : x ∈ C
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub Y hYK hx, fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact disjoint_left.mp (mem_filter.mp hY).2.1 hx h1
        · exact hxC h2⟩)
  have hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W := by
    intro Z hZ
    have hZR := (mem_filter.mp hZ).1
    have hZK := hTBC_sub hZ
    have hZneC : Z ≠ C := (mem_erase.mp hZR).1
    have hZneB : Z ≠ B := (mem_erase.mp (erase_subset _ _ hZR)).1
    refine ⟨hunif Z hZK, le_antisymm (hlin Z hZK B hBK hZneB) (card_pos.mpr (mem_filter.mp hZ).2.1),
      le_antisymm (hlin Z hZK C hCK hZneC) (card_pos.mpr (mem_filter.mp hZ).2.2), fun x hx => ?_⟩
    by_cases hxBC : x ∈ B ∪ C
    · exact mem_union_left _ hxBC
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub Z hZK hx, hxBC⟩)
  have hTB_int : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, (X₁ ∩ X₂).Nonempty := fun X₁ h1 X₂ h2 => by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd; exact hno3 ⟨X₁, hTB_sub h1, X₂, hTB_sub h2, C, hCK, hd, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
  have hTC_int : ∀ Y₁ ∈ TC, ∀ Y₂ ∈ TC, (Y₁ ∩ Y₂).Nonempty := fun Y₁ h1 Y₂ h2 => by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd; exact hno3 ⟨Y₁, hTC_sub h1, Y₂, hTC_sub h2, B, hBK, hd, (mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
  have hTBC_lin : ∀ Z₁ ∈ TBC, ∀ Z₂ ∈ TBC, Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1 :=
    fun Z₁ h1 Z₂ h2 => hlin Z₁ (hTBC_sub h1) Z₂ (hTBC_sub h2)
  have hTBC_no3 : ¬ ∃ Z₁ ∈ TBC, ∃ Z₂ ∈ TBC, ∃ Z₃ ∈ TBC, Disjoint Z₁ Z₂ ∧ Disjoint Z₁ Z₃ ∧ Disjoint Z₂ Z₃ := by
    rintro ⟨Z₁, h1, Z₂, h2, Z₃, h3, d1, d2, d3⟩
    exact hno3 ⟨Z₁, hTBC_sub h1, Z₂, hTBC_sub h2, Z₃, hTBC_sub h3, d1, d2, d3⟩
  have hTBC_le8 : TBC.card ≤ 8 := r3_tbc_le_8_of_no3 hBc hCc hBC hBW hCW hTBC_prop hTBC_lin hTBC_no3
  have hcross := r3_cross_bounds hBc hCc hBC hTBC_lin (fun Z hZ => (mem_filter.mp hZ).2)
  have hall_lin : ∀ E₁ ∈ TB ∪ TC ∪ TBC, ∀ E₂ ∈ TB ∪ TC ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1 := fun E₁ h1 E₂ h2 =>
    hlin E₁ (by rw [← hRest_eq] at h1; exact erase_subset _ _ (erase_subset _ _ h1))
      E₂ (by rw [← hRest_eq] at h2; exact erase_subset _ _ (erase_subset _ _ h2))
  have hall_lin_sym : ∀ E₁ ∈ TC ∪ TB ∪ TBC, ∀ E₂ ∈ TC ∪ TB ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1 := fun E₁ h1 E₂ h2 => by
    have h1' : E₁ ∈ TB ∪ TC ∪ TBC := by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
    have h2' : E₂ ∈ TB ∪ TC ∪ TBC := by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
    exact hall_lin E₁ h1' E₂ h2'
  have hno3_B : ¬ ∃ X ∈ TB, ∃ Y ∈ TC, ∃ Z ∈ TBC, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
    rintro ⟨X, hX, Y, hY, Z, hZ, h1, h2, h3⟩; exact hno3 ⟨X, hTB_sub hX, Y, hTC_sub hY, Z, hTBC_sub hZ, h1, h2, h3⟩
  have hno3_C : ¬ ∃ Y ∈ TC, ∃ X ∈ TB, ∃ Z ∈ TBC, Disjoint Y X ∧ Disjoint Y Z ∧ Disjoint X Z := by
    rintro ⟨Y, hY, X, hX, Z, hZ, h1, h2, h3⟩; exact hno3 ⟨X, hTB_sub hX, Y, hTC_sub hY, Z, hTBC_sub hZ, h1.symm, h3, h2⟩
  -- Case 3 helper: `TB'` non-star, `TC'` star -> `TB' + TC' + TBC' <= 16` (using `TBC' <= 8`!).
  have hcase_nonstar_star : ∀ {B' C' : Finset (Fin n)} {TB' TC' TBC' : Finset (Finset (Fin n))} {vC' : Fin n},
      B'.card = 3 → C'.card = 3 → Disjoint B' C' → Disjoint B' W → Disjoint C' W → vC' ∈ C' →
      TBC'.card ≤ 8 →
      (∀ X ∈ TB', X.card = 3 ∧ (X ∩ B').card = 1 ∧ X ⊆ B' ∪ W) →
      (∀ Y ∈ TC', vC' ∈ Y ∧ Y.card = 3 ∧ (Y ∩ C').card = 1 ∧ Y ⊆ C' ∪ W) →
      (∀ Z ∈ TBC', Z.card = 3 ∧ (Z ∩ B').card = 1 ∧ (Z ∩ C').card = 1 ∧ Z ⊆ B' ∪ C' ∪ W) →
      (∀ X₁ ∈ TB', ∀ X₂ ∈ TB', (X₁ ∩ X₂).Nonempty) →
      (¬ ∃ u ∈ B', ∀ X ∈ TB', u ∈ X) →
      (∀ E₁ ∈ TB' ∪ TC' ∪ TBC', ∀ E₂ ∈ TB' ∪ TC' ∪ TBC', E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1) →
      (¬ ∃ X ∈ TB', ∃ Y ∈ TC', ∃ Z ∈ TBC', Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
      TB'.card + TC'.card + TBC'.card ≤ 16 := by
    intro B' C' TB' TC' TBC' vC' hB'c hC'c hB'C' hB'W hC'W hvC' h8 hTB'p hTC'p hTBC'p hTB'i hTB'ns hlin' hno3'
    have hns := r3_nonstar_props hB'c hB'C' hB'W hC'W hTB'p (fun Y hY => (hTC'p Y hY).2) hTBC'p hTB'i hTB'ns hlin' hno3'
    have hsp := r3_star_pack hvC' hB'C'.symm hC'W hB'W hTC'p
      (fun Z hZ => ⟨(hTBC'p Z hZ).1, (hTBC'p Z hZ).2.2.1, (hTBC'p Z hZ).2.1, by rw [union_comm C' B']; exact (hTBC'p Z hZ).2.2.2⟩)
      (fun E₁ h1 E₂ h2 => hlin' E₁ (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)
        E₂ (by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h))
    have hcr := r3_cross_bounds hB'c hC'c hB'C'
      (fun Z₁ h1 Z₂ h2 => hlin' Z₁ (mem_union_right _ h1) Z₂ (mem_union_right _ h2))
      (fun Z hZ => ⟨card_pos.mp (by rw [(hTBC'p Z hZ).2.1]; omega), card_pos.mp (by rw [(hTBC'p Z hZ).2.2.1]; omega)⟩)
    have hcov6 := hcr.2.2.2 vC' hvC'
    by_cases hTB6 : TB'.card = 6
    · obtain ⟨F, hFW, hFc, _, hBF, hF2, hmust⟩ := hns.2.2 (by omega)
      have hZdisjF : ∀ Z ∈ TBC', Disjoint Z F := fun Z hZ => by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
        intro hne
        have : 0 < (TBC'.filter (fun Z => (Z ∩ F).Nonempty)).card := card_pos.mpr ⟨Z, mem_filter.mpr ⟨hZ, hne⟩⟩
        omega
      have hYWF : ∀ Y ∈ TC', (Y ∩ (W \ F)).Nonempty := fun Y hY => by
        have hnotF : ¬ (Y ∩ W ⊆ F) := fun hsubF => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y, mem_filter.mpr ⟨hY, hsubF⟩⟩
          omega
        obtain ⟨w, hwYW, hwF⟩ := not_subset.mp hnotF
        exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hwYW).1, mem_sdiff.mpr ⟨(mem_inter.mp hwYW).2, hwF⟩⟩⟩
      have hpackF := hsp.2 F hFW hYWF hZdisjF
      rw [card_sdiff_of_subset hFW, hFc] at hpackF
      by_cases hTCle1 : TC'.card ≤ 1
      · omega
      · obtain ⟨Y₁, hY1, Y₂, hY2, hYne⟩ := one_lt_card.mp (by omega : 1 < TC'.card)
        have hY1nF : ¬ (Y₁ ∩ W ⊆ F) := fun h => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y₁, mem_filter.mpr ⟨hY1, h⟩⟩; omega
        have hY2nF : ¬ (Y₂ ∩ W ⊆ F) := fun h => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y₂, mem_filter.mpr ⟨hY2, h⟩⟩; omega
        have hsub_vC : TBC' ⊆ TBC'.filter (fun Z => vC' ∈ Z) := by
          intro Z hZT
          refine mem_filter.mpr ⟨hZT, ?_⟩
          by_contra hvCn
          obtain ⟨w1, hw1⟩ := hmust Z hZT (hZdisjF Z hZT) Y₁ hY1 hY1nF
          obtain ⟨w2, hw2⟩ := hmust Z hZT (hZdisjF Z hZT) Y₂ hY2 hY2nF
          have hw1W : w1 ∈ W := by
            rcases mem_union.mp ((hTC'p Y₁ hY1).2.2.2 (mem_inter.mp hw1).1) with hwC | hwW'
            · have hYC : Y₁ ∩ C' = {vC'} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hTC'p Y₁ hY1).1, hvC'⟩))
                (by rw [(hTC'p Y₁ hY1).2.2.1, card_singleton])).symm
              exact (hvCn ((mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨(mem_inter.mp hw1).1, hwC⟩)) ▸ (mem_inter.mp hw1).2)).elim
            · exact hwW'
          have hw2W : w2 ∈ W := by
            rcases mem_union.mp ((hTC'p Y₂ hY2).2.2.2 (mem_inter.mp hw2).1) with hwC | hwW'
            · have hYC : Y₂ ∩ C' = {vC'} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hTC'p Y₂ hY2).1, hvC'⟩))
                (by rw [(hTC'p Y₂ hY2).2.2.1, card_singleton])).symm
              exact (hvCn ((mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨(mem_inter.mp hw2).1, hwC⟩)) ▸ (mem_inter.mp hw2).2)).elim
            · exact hwW'
          have hdBC : Disjoint (Z ∩ B') (Z ∩ C') := hB'C'.mono inter_subset_right inter_subset_right
          have hZW1 : (Z ∩ W).card = 1 := by
            have heq : Z ∩ W = Z \ ((Z ∩ B') ∪ (Z ∩ C')) := by
              ext x; simp only [mem_inter, mem_sdiff, mem_union]
              exact ⟨fun ⟨hxZ, hxW⟩ => ⟨hxZ, by rintro (⟨_, hB⟩ | ⟨_, hC⟩); exact disjoint_left.mp hB'W hB hxW; exact disjoint_left.mp hC'W hC hxW⟩,
                fun ⟨hxZ, hn⟩ => by rcases mem_union.mp ((hTBC'p Z hZT).2.2.2 hxZ) with hBC | hxW; rcases mem_union.mp hBC with hB | hC; exact (hn (Or.inl ⟨hxZ, hB⟩)).elim; exact (hn (Or.inr ⟨hxZ, hC⟩)).elim; exact ⟨hxZ, hxW⟩⟩
            rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left), card_union_of_disjoint hdBC,
              (hTBC'p Z hZT).1, (hTBC'p Z hZT).2.1, (hTBC'p Z hZT).2.2.1]
          obtain ⟨w, hweq⟩ := card_eq_one.mp hZW1
          have hw12 : w1 = w2 := (mem_singleton.mp (hweq ▸ mem_inter.mpr ⟨(mem_inter.mp hw1).2, hw1W⟩)).trans
            (mem_singleton.mp (hweq ▸ mem_inter.mpr ⟨(mem_inter.mp hw2).2, hw2W⟩)).symm
          have hcw : vC' ≠ w1 := fun e => disjoint_left.mp hC'W hvC' (e ▸ hw1W)
          have hsub2 : ({vC', w1} : Finset (Fin n)) ⊆ Y₁ ∩ Y₂ :=
            insert_subset (mem_inter.mpr ⟨(hTC'p Y₁ hY1).1, (hTC'p Y₂ hY2).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, hw12 ▸ (mem_inter.mp hw2).1⟩))
          have hle := (card_le_card hsub2).trans (hlin' Y₁ (mem_union_left _ (mem_union_right _ hY1)) Y₂ (mem_union_left _ (mem_union_right _ hY2)) hYne)
          rw [card_pair hcw] at hle; omega
        have hTBC_le_dC := card_le_card hsub_vC
        omega
    · have hTB5 : TB'.card ≤ 5 := by have := hns.2.1; omega
      have hpackW := hsp.1
      omega
  -- Case 4 helper: BOTH non-star, `5 <= TB'`, `TC' <= TB'` -> `TB' + TC' + TBC' <= 16`.
  have hcase_nonstar_both_ge5 : ∀ {B' C' : Finset (Fin n)} {TB' TC' TBC' : Finset (Finset (Fin n))},
      B'.card = 3 → C'.card = 3 → Disjoint B' C' → Disjoint B' W → Disjoint C' W →
      TBC'.card ≤ 8 →
      (∀ X ∈ TB', X.card = 3 ∧ (X ∩ B').card = 1 ∧ X ⊆ B' ∪ W) →
      (∀ Y ∈ TC', Y.card = 3 ∧ (Y ∩ C').card = 1 ∧ Y ⊆ C' ∪ W) →
      (∀ Z ∈ TBC', Z.card = 3 ∧ (Z ∩ B').card = 1 ∧ (Z ∩ C').card = 1 ∧ Z ⊆ B' ∪ C' ∪ W) →
      (∀ X₁ ∈ TB', ∀ X₂ ∈ TB', (X₁ ∩ X₂).Nonempty) →
      (∀ Y₁ ∈ TC', ∀ Y₂ ∈ TC', (Y₁ ∩ Y₂).Nonempty) →
      (¬ ∃ u ∈ B', ∀ X ∈ TB', u ∈ X) → (¬ ∃ u ∈ C', ∀ Y ∈ TC', u ∈ Y) →
      (∀ E₁ ∈ TB' ∪ TC' ∪ TBC', ∀ E₂ ∈ TB' ∪ TC' ∪ TBC', E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1) →
      (¬ ∃ X ∈ TB', ∃ Y ∈ TC', ∃ Z ∈ TBC', Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) →
      5 ≤ TB'.card → TC'.card ≤ TB'.card →
      TB'.card + TC'.card + TBC'.card ≤ 16 := by
    intro B' C' TB' TC' TBC' hB'c hC'c hB'C' hB'W hC'W h8 hTB'p hTC'p hTBC'p hTB'i hTC'i hTB'ns hTC'ns hlin' hno3' hge5 hle_sym
    have hnsB := r3_nonstar_props hB'c hB'C' hB'W hC'W hTB'p hTC'p hTBC'p hTB'i hTB'ns hlin' hno3'
    have hTBC_lin' : ∀ Z₁ ∈ TBC', ∀ Z₂ ∈ TBC', Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1 :=
      fun Z₁ h1 Z₂ h2 => hlin' Z₁ (mem_union_right _ h1) Z₂ (mem_union_right _ h2)
    obtain ⟨FB, _, _, _, hBFB, hFB2, hmustB⟩ := hnsB.2.2 hge5
    by_cases hTC5 : 5 ≤ TC'.card
    · -- Both `TB' >= 5` and `TC' >= 5`: every `Z ∈ TBC'` must hit `FB` or `FC`, so `TBC' <= (12 - 2*TB') + (12 - 2*TC')`!
      have hlin_sym' : ∀ E₁ ∈ TC' ∪ TB' ∪ TBC', ∀ E₂ ∈ TC' ∪ TB' ∪ TBC', E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1 := fun E₁ h1 E₂ h2 => by
        have h1' : E₁ ∈ TB' ∪ TC' ∪ TBC' := by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
        have h2' : E₂ ∈ TB' ∪ TC' ∪ TBC' := by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
        exact hlin' E₁ h1' E₂ h2'
      have hno3_sym' : ¬ ∃ Y ∈ TC', ∃ X ∈ TB', ∃ Z ∈ TBC', Disjoint Y X ∧ Disjoint Y Z ∧ Disjoint X Z := by
        rintro ⟨Y, hY, X, hX, Z, hZ, d1, d2, d3⟩; exact hno3' ⟨X, hX, Y, hY, Z, hZ, d1.symm, d3, d2⟩
      have hnsC := r3_nonstar_props hC'c hB'C'.symm hC'W hB'W hTC'p hTB'p
        (fun Z hZ => ⟨(hTBC'p Z hZ).1, (hTBC'p Z hZ).2.2.1, (hTBC'p Z hZ).2.1, by rw [union_comm C' B']; exact (hTBC'p Z hZ).2.2.2⟩)
        hTC'i hTC'ns hlin_sym' hno3_sym'
      obtain ⟨FC, _, _, hTC_subFC, hCFC, _, _⟩ := hnsC.2.2 hTC5
      have hcov : TBC' ⊆ TBC'.filter (fun Z => (Z ∩ FB).Nonempty) ∪ TBC'.filter (fun Z => (Z ∩ FC).Nonempty) := by
        intro Z hZ
        by_cases h1 : (Z ∩ FB).Nonempty
        · exact mem_union_left _ (mem_filter.mpr ⟨hZ, h1⟩)
        · by_cases h2 : (Z ∩ FC).Nonempty
          · exact mem_union_right _ (mem_filter.mpr ⟨hZ, h2⟩)
          · exfalso
            have hdFB : Disjoint Z FB := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h1)
            have hdFC : Disjoint Z FC := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h2)
            obtain ⟨cZ, hcZ⟩ := card_pos.mp (by rw [(hTBC'p Z hZ).2.2.1]; omega)
            have hcZ_Z : cZ ∈ Z := (mem_inter.mp hcZ).1
            have hcZ_C : cZ ∈ C' := (mem_inter.mp hcZ).2
            have hZC_eq : Z ∩ C' = {cZ} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcZ)
              (by rw [(hTBC'p Z hZ).2.2.1, card_singleton])).symm
            have hsub_cZ : TC'.filter (fun Y => ¬ (Y ∩ W ⊆ FB)) ⊆ TC'.filter (fun Y => cZ ∈ Y) := by
              intro Y hY
              have hYTC := (mem_filter.mp hY).1
              obtain ⟨x, hx⟩ := hmustB Z hZ hdFB Y hYTC (mem_filter.mp hY).2
              have hxY := (mem_inter.mp hx).1; have hxZ := (mem_inter.mp hx).2
              rcases mem_union.mp ((hTC'p Y hYTC).2.2 hxY) with hxC | hxW
              · have hxe : x = cZ := mem_singleton.mp (hZC_eq ▸ mem_inter.mpr ⟨hxZ, hxC⟩)
                exact mem_filter.mpr ⟨hYTC, hxe ▸ hxY⟩
              · exact (disjoint_left.mp hdFC hxZ (hTC_subFC Y hYTC (mem_inter.mpr ⟨hxY, hxW⟩))).elim
            have hspY := card_filter_add_card_filter_not (s := TC') (p := fun Y => Y ∩ W ⊆ FB)
            have hle2 := (card_le_card hsub_cZ).trans (hnsC.1 cZ hcZ_C)
            omega
      have hTBC_le : TBC'.card ≤ (TBC'.filter (fun Z => (Z ∩ FB).Nonempty)).card +
          (TBC'.filter (fun Z => (Z ∩ FC).Nonempty)).card := (card_le_card hcov).trans (card_union_le _ _)
      omega
    · -- `TC' <= 4`: if `TC' <= 2`, `6 + 2 + 8 = 16`; if `TC' in {3, 4}`, `TBC' <= 2 + 5 = 7` (or `5` if `TB' = 6`).
      by_cases hTC2 : TC'.card ≤ 2
      · have := hnsB.2.1; omega
      · by_cases hTB6 : TB'.card = 6
        · obtain ⟨Y₁, hY1, Y₂, hY2, hYne⟩ := one_lt_card.mp (by omega : 1 < TC'.card)
          have hY1nF : ¬ (Y₁ ∩ W ⊆ FB) := fun h => by
            have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ FB)).card := card_pos.mpr ⟨Y₁, mem_filter.mpr ⟨hY1, h⟩⟩
            omega
          have hY2nF : ¬ (Y₂ ∩ W ⊆ FB) := fun h => by
            have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ FB)).card := card_pos.mpr ⟨Y₂, mem_filter.mpr ⟨hY2, h⟩⟩
            omega
          have hsub : TBC' ⊆ TBC'.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty) := fun Z hZ => by
            have hZF : Disjoint Z FB := by
              rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hne
              have : 0 < (TBC'.filter (fun Z => (Z ∩ FB).Nonempty)).card := card_pos.mpr ⟨Z, mem_filter.mpr ⟨hZ, hne⟩⟩
              omega
            exact mem_filter.mpr ⟨hZ, by rw [inter_comm]; exact hmustB Z hZ hZF Y₁ hY1 hY1nF,
              by rw [inter_comm]; exact hmustB Z hZ hZF Y₂ hY2 hY2nF⟩
          have hle5 := (card_le_card hsub).trans (r3_tbc_hit_two_le_5 hB'c hC'c hB'C' hB'W hC'W
            (hTC'p Y₁ hY1) (hTC'p Y₂ hY2) hYne (hTC'i Y₁ hY1 Y₂ hY2)
            (hlin' Y₁ (mem_union_left _ (mem_union_right _ hY1)) Y₂ (mem_union_left _ (mem_union_right _ hY2)) hYne)
            hTBC'p hTBC_lin')
          omega
        · have hTB5 : TB'.card = 5 := by have := hnsB.2.1; omega
          let TCgood := TC'.filter (fun Y => ¬ (Y ∩ W ⊆ FB))
          have hgood_ge2 : 2 ≤ TCgood.card := by
            have hsp := card_filter_add_card_filter_not (s := TC') (p := fun Y => Y ∩ W ⊆ FB)
            dsimp only [TCgood]; omega
          obtain ⟨Y₁, hY1g, Y₂, hY2g, hYne⟩ := one_lt_card.mp (by omega : 1 < TCgood.card)
          have hY1 := (mem_filter.mp hY1g).1; have hY1nF := (mem_filter.mp hY1g).2
          have hY2 := (mem_filter.mp hY2g).1; have hY2nF := (mem_filter.mp hY2g).2
          have hsub : TBC'.filter (fun Z => ¬ (Z ∩ FB).Nonempty) ⊆
              TBC'.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty) := fun Z hZ => by
            have hZTBC := (mem_filter.mp hZ).1
            have hZF : Disjoint Z FB := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hZ).2)
            exact mem_filter.mpr ⟨hZTBC, by rw [inter_comm]; exact hmustB Z hZTBC hZF Y₁ hY1 hY1nF,
              by rw [inter_comm]; exact hmustB Z hZTBC hZF Y₂ hY2 hY2nF⟩
          have hle5 := (card_le_card hsub).trans (r3_tbc_hit_two_le_5 hB'c hC'c hB'C' hB'W hC'W
            (hTC'p Y₁ hY1) (hTC'p Y₂ hY2) hYne (hTC'i Y₁ hY1 Y₂ hY2)
            (hlin' Y₁ (mem_union_left _ (mem_union_right _ hY1)) Y₂ (mem_union_left _ (mem_union_right _ hY2)) hYne)
            hTBC'p hTBC_lin')
          have hspZ := card_filter_add_card_filter_not (s := TBC') (p := fun Z => (Z ∩ FB).Nonempty)
          omega
  -- Dispatch the 4 cases: `(star/nonstar)` for `TB` x `(star/nonstar)` for `TC`.
  by_cases hTB_st : ∃ vB ∈ B, ∀ X ∈ TB, vB ∈ X
  · obtain ⟨vB, hvB, hTB_vB⟩ := hTB_st
    by_cases hTC_st : ∃ vC ∈ C, ∀ Y ∈ TC, vC ∈ Y
    · obtain ⟨vC, hvC, hTC_vC⟩ := hTC_st
      have hspB := (r3_star_pack hvB hBC hBW hCW
        (fun X hX => ⟨hTB_vB X hX, hTB_prop X hX⟩) hTBC_prop
        (fun E₁ h1 E₂ h2 => hall_lin E₁ (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_left _ h); exact mem_union_right _ h)
          E₂ (by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (mem_union_left _ h); exact mem_union_right _ h))).1
      have hspC := (r3_star_pack hvC hBC.symm hCW hBW
        (fun Y hY => ⟨hTC_vC Y hY, hTC_prop Y hY⟩)
        (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
        (fun E₁ h1 E₂ h2 => hall_lin E₁ (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)
          E₂ (by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h))).1
      have hcov4 := hcross.2.2.1 vB hvB vC hvC
      omega
    · have hle16 := hcase_nonstar_star hCc hBc hBC.symm hCW hBW hvB hTBC_le8 hTC_prop
        (fun X hX => ⟨hTB_vB X hX, hTB_prop X hX⟩)
        (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
        hTC_int hTC_st hall_lin_sym hno3_C
      omega
  · by_cases hTC_st : ∃ vC ∈ C, ∀ Y ∈ TC, vC ∈ Y
    · obtain ⟨vC, hvC, hTC_vC⟩ := hTC_st
      have hle16 := hcase_nonstar_star hBc hCc hBC hBW hCW hvC hTBC_le8 hTB_prop
        (fun Y hY => ⟨hTC_vC Y hY, hTC_prop Y hY⟩) hTBC_prop hTB_int hTB_st hall_lin hno3_B
      omega
    · by_cases hboth4 : TB.card ≤ 4 ∧ TC.card ≤ 4
      · omega
      · by_cases hBgeC : TC.card ≤ TB.card
        · have hle16 := hcase_nonstar_both_ge5 hBc hCc hBC hBW hCW hTBC_le8 hTB_prop hTC_prop hTBC_prop
            hTB_int hTC_int hTB_st hTC_st hall_lin hno3_B (by omega) hBgeC
          omega
        · have hle16 := hcase_nonstar_both_ge5 hCc hBc hBC.symm hCW hBW hTBC_le8 hTC_prop hTB_prop
            (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
            hTC_int hTB_int hTC_st hTB_st hall_lin_sym hno3_C (by omega) (by omega)
          omega

-- =========================================================================
-- Part 3: Active-Vertex HitCount Bound & `exists_m5_n21_ge61`
-- =========================================================================

/-- Active-vertex linearized convexity bound: if every triple in `H` on `U` (`|U| <= nmax`)
has vertex-degree sum `>= L`, then there exists `s <= nmax` (`dmax = (s-1)/2`, `dmin = L - 2*dmax`)
with `s * dmin <= 3 * |H| <= s * dmax` and `|H| * L + s * dmin * dmax <= (dmin + dmax) * (3 * |H|)`. -/
private lemma exists_triple_sum_deg_lt {n : ℕ} {U : Finset (Fin n)} {H : Finset (Finset (Fin n))}
    {L : ℕ} (hHne : H.Nonempty)
    (hL_gt : 2 * ((U.card - 1) / 2) < L)
    (hsub : ∀ A ∈ H, A ⊆ U)
    (hunif : ∀ A ∈ H, A.card = 3)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hno_s : ∀ s : ℕ, s ≤ U.card →
      let dmax := (s - 1) / 2
      let dmin := L - 2 * dmax
      dmin ≤ dmax → s * dmin ≤ 3 * H.card → 3 * H.card ≤ s * dmax →
      (dmin + dmax) * (3 * H.card) < H.card * L + s * dmin * dmax) :
    ∃ A ∈ H, ∑ v ∈ A, (H.filter fun B => v ∈ B).card < L := by
  by_contra hno; push Not at hno
  let S := U.filter fun v => 1 ≤ (H.filter fun B => v ∈ B).card
  let s := S.card
  let dmax := (s - 1) / 2
  have hs_le : s ≤ U.card := card_le_card (filter_subset _ _)
  have hHsubS : ∀ A ∈ H, A ⊆ S := fun A hA v hv =>
    mem_filter.mpr ⟨hsub A hA hv, card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hv⟩⟩⟩
  have hdeg_le : ∀ v ∈ S, (H.filter fun B => v ∈ B).card ≤ dmax := fun v _ =>
    MaximalPeelUPlus.deg_le_div_in_subset (by omega : 2 ≤ 3) hunif hHsubS hlin v
  have hdeg_ge : ∀ v ∈ S, L ≤ (H.filter fun B => v ∈ B).card + 2 * dmax := by
    intro v hvS
    obtain ⟨A, hAv⟩ := card_pos.mp (mem_filter.mp hvS).2
    have hAH := (mem_filter.mp hAv).1; have hvA := (mem_filter.mp hAv).2
    have hLA := hno A hAH
    rw [← add_sum_erase A _ hvA] at hLA
    have hrest : ∑ w ∈ A.erase v, (H.filter fun B => w ∈ B).card ≤ 2 * dmax := by
      calc _ ≤ ∑ _w ∈ A.erase v, dmax := sum_le_sum fun w hw => hdeg_le w (hHsubS A hAH (erase_subset _ _ hw))
        _ = 2 * dmax := by rw [sum_const, smul_eq_mul, card_erase_of_mem hvA, hunif A hAH]
    omega
  have hSne : S.Nonempty := by
    obtain ⟨A, hAH⟩ := hHne
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [hunif A hAH]; omega)
    exact ⟨v, hHsubS A hAH hv⟩
  obtain ⟨v0, hv0S⟩ := hSne
  have hd0_le := hdeg_le v0 hv0S
  have hd0_ge := hdeg_ge v0 hv0S
  have hsum1 : ∑ v ∈ S, (H.filter fun B => v ∈ B).card = 3 * H.card := by
    have hswap : ∑ v ∈ S, (H.filter fun B => v ∈ B).card = ∑ A ∈ H, (S.filter fun v => v ∈ A).card := by
      simp_rw [card_filter]
      exact sum_comm
    rw [hswap]
    calc ∑ A ∈ H, (S.filter fun v => v ∈ A).card = ∑ A ∈ H, A.card :=
          sum_congr rfl fun A hA => by
            congr 1; ext v; simp only [mem_filter]
            exact ⟨fun h => h.2, fun hv => ⟨hHsubS A hA hv, hv⟩⟩
      _ = ∑ _A ∈ H, 3 := sum_congr rfl hunif
      _ = 3 * H.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsum2 : H.card * L ≤ ∑ v ∈ S, (H.filter fun B => v ∈ B).card * (H.filter fun B => v ∈ B).card := by
    have hswap : ∑ A ∈ H, ∑ v ∈ A, (H.filter fun B => v ∈ B).card =
        ∑ v ∈ S, (H.filter fun B => v ∈ B).card * (H.filter fun B => v ∈ B).card := by
      have h1 : ∑ A ∈ H, ∑ v ∈ A, (H.filter fun B => v ∈ B).card =
          ∑ A ∈ H, ∑ v ∈ S, if v ∈ A then (H.filter fun B => v ∈ B).card else 0 :=
        sum_congr rfl fun A hA => by rw [← sum_filter]; congr 1; ext v; simp only [mem_filter]; exact ⟨fun hv => ⟨hHsubS A hA hv, hv⟩, fun h => h.2⟩
      rw [h1, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
    rw [← hswap]
    calc H.card * L = ∑ _A ∈ H, L := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ H, ∑ v ∈ A, (H.filter fun B => v ∈ B).card := sum_le_sum hno
  have h2d : 2 * dmax < L := by dsimp only [dmax]; omega
  let dmin := L - 2 * dmax
  have hdmin_le : ∀ v ∈ S, dmin ≤ (H.filter fun B => v ∈ B).card := fun v hv => by
    have := hdeg_ge v hv; dsimp only [dmin]; omega
  have hdmin_le_dmax : dmin ≤ dmax := (hdmin_le v0 hv0S).trans hd0_le
  have hlo : s * dmin ≤ 3 * H.card := by
    rw [← hsum1]
    calc s * dmin = ∑ _v ∈ S, dmin := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hdmin_le
  have hhi : 3 * H.card ≤ s * dmax := by
    rw [← hsum1]
    calc _ ≤ ∑ _v ∈ S, dmax := sum_le_sum hdeg_le
      _ = s * dmax := by rw [sum_const, smul_eq_mul]
  have hquad : ∀ v ∈ S, (H.filter fun B => v ∈ B).card * (H.filter fun B => v ∈ B).card + dmin * dmax ≤
      (dmin + dmax) * (H.filter fun B => v ∈ B).card := by
    intro v hv
    have h1 := hdmin_le v hv; have h2 := hdeg_le v hv
    nlinarith
  have hsum_quad := sum_le_sum hquad
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hsum1] at hsum_quad
  have hstrict := hno_s s hs_le hdmin_le_dmax hlo hhi
  change (dmin + dmax) * (3 * H.card) < H.card * L + s * dmin * dmax at hstrict
  change (∑ v ∈ S, (H.filter fun B => v ∈ B).card * (H.filter fun B => v ∈ B).card) + s * (dmin * dmax) ≤
      (dmin + dmax) * (3 * H.card) at hsum_quad
  have hassoc : s * (dmin * dmax) = s * dmin * dmax := (Nat.mul_assoc s dmin dmax).symm
  omega

/-- Any `3`-uniform linear `K` on `Fin 21` with `61 <= |K|` has a `5`-matching. -/
private lemma exists_m5_n21_ge61 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h61 : 61 ≤ K.card) :
    ∃ M : Finset (Finset (Fin 21)), M ⊆ K ∧ M.card = 5 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
  obtain ⟨K0, hK0sub, hK0card⟩ := exists_subset_card_eq h61
  have hK0_unif : ∀ A ∈ K0, A.card = 3 := fun A hA => unif A (hK0sub hA)
  have hK0_lin : ∀ A ∈ K0, ∀ B ∈ K0, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    linear A (hK0sub hA) B (hK0sub hB)
  have hexA1 := exists_triple_sum_deg_lt (U := (univ : Finset (Fin 21))) (H := K0) (L := 27)
    (card_pos.mp (by omega)) (by rw [card_univ, Fintype.card_fin]; omega) (fun _ _ => subset_univ _) hK0_unif hK0_lin (by
      intro s hs
      rw [card_univ, Fintype.card_fin] at hs
      rw [hK0card]
      dsimp only; intro _ _ _
      interval_cases s <;> omega)
  obtain ⟨A₁, hA₁K0, hsum1⟩ := hexA1
  have hdisj1 := E19Wave7Finite.card_disjoint_add_hitCount hA₁K0 (card_pos.mp (by rw [hK0_unif A₁ hA₁K0]; omega))
  have hhit1 := E19Wave7Finite.hitCount_add_r_eq_sum_deg hK0_unif hK0_lin hA₁K0
  let K₁ := K0.filter fun B => Disjoint A₁ B
  have hK₁_ge37 : 37 ≤ K₁.card := by dsimp only [K₁]; omega
  let U₁ := (univ : Finset (Fin 21)) \ A₁
  have hU₁_card : U₁.card = 18 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hK0_unif A₁ hA₁K0]
  have hK₁_subU₁ : ∀ B ∈ K₁, B ⊆ U₁ := fun B hB x hx =>
    mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
  obtain ⟨H1, hH1sub, hH1card⟩ := exists_subset_card_eq hK₁_ge37
  have hH1_unif : ∀ A ∈ H1, A.card = 3 := fun A hA => hK0_unif A (mem_filter.mp (hH1sub hA)).1
  have hH1_lin : ∀ A ∈ H1, ∀ B ∈ H1, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    hK0_lin A (mem_filter.mp (hH1sub hA)).1 B (mem_filter.mp (hH1sub hB)).1
  have hexA2 := exists_triple_sum_deg_lt (U := U₁) (H := H1) (L := 21)
    (card_pos.mp (by omega)) (by rw [hU₁_card]; omega) (fun A hA => hK₁_subU₁ A (hH1sub hA)) hH1_unif hH1_lin (by
      intro s hs
      rw [hU₁_card] at hs
      rw [hH1card]
      dsimp only; intro _ _ _
      interval_cases s <;> omega)
  obtain ⟨A₂, hA₂H1, hsum2⟩ := hexA2
  have hdisj2 := E19Wave7Finite.card_disjoint_add_hitCount hA₂H1 (card_pos.mp (by rw [hH1_unif A₂ hA₂H1]; omega))
  have hhit2 := E19Wave7Finite.hitCount_add_r_eq_sum_deg hH1_unif hH1_lin hA₂H1
  let K₂ := H1.filter fun B => Disjoint A₂ B
  have hK₂_ge19 : 19 ≤ K₂.card := by dsimp only [K₂]; omega
  let U₂ := U₁ \ A₂
  have hU₂_card : U₂.card = 15 := by rw [card_sdiff_of_subset (hK₁_subU₁ A₂ (hH1sub hA₂H1)), hU₁_card, hH1_unif A₂ hA₂H1]
  have hex3 : ∃ B ∈ K₂, ∃ C ∈ K₂, ∃ D ∈ K₂, Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
    by_contra hno3
    have hle18 := nu_le_2_r3_card_le_18_u15 (U := U₂) (by omega)
      (fun B hB x hx => mem_sdiff.mpr ⟨hK₁_subU₁ B (hH1sub (mem_filter.mp hB).1) hx,
        fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
      (fun B hB => hH1_unif B (mem_filter.mp hB).1)
      (fun B₁ h1 B₂ h2 => hH1_lin B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1)
      hno3
    omega
  obtain ⟨B, hBK₂, C, hCK₂, D, hDK₂, hBC, hBD, hCD⟩ := hex3
  have hA₁K : A₁ ∈ K := hK0sub hA₁K0
  have hA₂K₁ := hH1sub hA₂H1
  have hA₂K : A₂ ∈ K := hK0sub (mem_filter.mp hA₂K₁).1
  have hA₁A₂ : Disjoint A₁ A₂ := (mem_filter.mp hA₂K₁).2
  have hBK₁ := hH1sub (mem_filter.mp hBK₂).1; have hA₂B := (mem_filter.mp hBK₂).2
  have hBK : B ∈ K := hK0sub (mem_filter.mp hBK₁).1; have hA₁B := (mem_filter.mp hBK₁).2
  have hCK₁ := hH1sub (mem_filter.mp hCK₂).1; have hA₂C := (mem_filter.mp hCK₂).2
  have hCK : C ∈ K := hK0sub (mem_filter.mp hCK₁).1; have hA₁C := (mem_filter.mp hCK₁).2
  have hDK₁ := hH1sub (mem_filter.mp hDK₂).1; have hA₂D := (mem_filter.mp hDK₂).2
  have hDK : D ∈ K := hK0sub (mem_filter.mp hDK₁).1; have hA₁D := (mem_filter.mp hDK₁).2
  have hne_d : ∀ X Y : Finset (Fin 21), X ∈ K → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
    have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
  let M : Finset (Finset (Fin 21)) := {A₁, A₂, B, C, D}
  refine ⟨M, insert_subset hA₁K (insert_subset hA₂K (insert_subset hBK (insert_subset hCK (singleton_subset_iff.mpr hDK)))), ?_, ?_⟩
  · dsimp only [M]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_d C D hCK hCD]
    · simp [hne_d B C hBK hBC, hne_d B D hBK hBD]
    · simp [hne_d A₂ B hA₂K hA₂B, hne_d A₂ C hA₂K hA₂C, hne_d A₂ D hA₂K hA₂D]
    · simp [hne_d A₁ A₂ hA₁K hA₁A₂, hne_d A₁ B hA₁K hA₁B, hne_d A₁ C hA₁K hA₁C, hne_d A₁ D hA₁K hA₁D]
  · intro X hX Y hY hne
    simp only [M, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hA₁A₂
    · exact hA₁B
    · exact hA₁C
    · exact hA₁D
    · exact hA₁A₂.symm
    · exact (hne rfl).elim
    · exact hA₂B
    · exact hA₂C
    · exact hA₂D
    · exact hA₁B.symm
    · exact hA₂B.symm
    · exact (hne rfl).elim
    · exact hBC
    · exact hBD
    · exact hA₁C.symm
    · exact hA₂C.symm
    · exact hBC.symm
    · exact (hne rfl).elim
    · exact hCD
    · exact hA₁D.symm
    · exact hA₂D.symm
    · exact hBD.symm
    · exact hCD.symm
    · exact (hne rfl).elim

-- =========================================================================
-- Part 4: 1-Swap `D10`-Covering `5`-Matching (`|D10 \ V(M)| <= 2`) & Main Proof
-- =========================================================================

private lemma card_biUnion_inter_eq_sum_n21 {M : Finset (Finset (Fin 21))} {S : Finset (Fin 21)}
    (hdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) :
    ((M.biUnion id) ∩ S).card = ∑ E ∈ M, (E ∩ S).card := by
  have heq : (M.biUnion id) ∩ S = M.biUnion (fun E => E ∩ S) := by
    ext x; simp only [mem_inter, mem_biUnion, id_eq]
    exact ⟨fun ⟨⟨E, hEM, hxE⟩, hxS⟩ => ⟨E, hEM, hxE, hxS⟩, fun ⟨E, hEM, hxE, hxS⟩ => ⟨⟨E, hEM, hxE⟩, hxS⟩⟩
  have hpw : (M : Set (Finset (Fin 21))).PairwiseDisjoint (fun E => E ∩ S) := fun E₁ h1 E₂ h2 hne =>
    (hdisj E₁ h1 E₂ h2 hne).mono inter_subset_left inter_subset_left
  rw [heq, card_biUnion hpw]

/-- **1-Swap `D10`-Covering `5`-Matching Lemma on `Fin 21`**:
If `61 <= |K|` and `|D10(K)| <= 6`, a `5`-matching `M ⊆ K` maximizing `|V(M) ∩ D10(K)|` leaves
at most `2` vertices of `D10(K)` uncovered. -/
private lemma exists_m5_d10_cov_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h61 : 61 ≤ K.card)
    (hD6 : ((univ : Finset (Fin 21)).filter fun v => (K.filter fun B => v ∈ B).card = 10).card ≤ 6) :
    let D := (univ : Finset (Fin 21)).filter fun v => (K.filter fun B => v ∈ B).card = 10
    ∃ M : Finset (Finset (Fin 21)),
      M ⊆ K ∧ M.card = 5 ∧ (∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F) ∧
      (D \ M.biUnion id).card ≤ 2 := by
  intro D
  change D.card ≤ 6 at hD6
  let AllM5 := (K.powersetCard 5).filter fun M => ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F
  have hAll_ne : AllM5.Nonempty := by
    obtain ⟨M₀, hsub, hcard, hdisj⟩ := exists_m5_n21_ge61 unif linear h61
    exact ⟨M₀, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩, hdisj⟩⟩
  obtain ⟨M, hMAll, hMmax⟩ := exists_max_image AllM5 (fun M => ((M.biUnion id) ∩ D).card) hAll_ne
  have hMsub : M ⊆ K := (mem_powersetCard.mp (mem_filter.mp hMAll).1).1
  have hMcard : M.card = 5 := (mem_powersetCard.mp (mem_filter.mp hMAll).1).2
  have hMdisj : ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F := (mem_filter.mp hMAll).2
  refine ⟨M, hMsub, hMcard, hMdisj, ?_⟩
  let R := D \ M.biUnion id
  by_contra hRgt2
  have hRge3 : 3 ≤ R.card := by dsimp only [R]; omega
  -- 1-swap maximality: replacing `E ∈ M` by `F ∈ K \ M` disjoint from `M.erase E` cannot increase `|V(M) ∩ D|`.
  have hswap : ∀ E ∈ M, ∀ F ∈ K, F ∉ M → (∀ G ∈ M.erase E, Disjoint F G) → (F ∩ D).card ≤ (E ∩ D).card := by
    intro E hEM F hFK hFM hFdisj
    let M' := insert F (M.erase E)
    have hF_not_er : F ∉ M.erase E := fun h => hFM (erase_subset _ _ h)
    have hM'All : M' ∈ AllM5 := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · exact insert_subset hFK ((erase_subset _ _).trans hMsub)
      · rw [card_insert_of_notMem hF_not_er, card_erase_of_mem hEM, hMcard]
      · intro X hX Y hY hne
        rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
        · exact (hne rfl).elim
        · exact hFdisj Y hY'
        · exact (hFdisj X hX').symm
        · exact hMdisj X (erase_subset _ _ hX') Y (erase_subset _ _ hY') hne
    have hM'disj : ∀ X ∈ M', ∀ Y ∈ M', X ≠ Y → Disjoint X Y := (mem_filter.mp hM'All).2
    have hle := hMmax M' hM'All
    rw [card_biUnion_inter_eq_sum_n21 hM'disj, card_biUnion_inter_eq_sum_n21 hMdisj] at hle
    dsimp only [M'] at hle
    rw [sum_insert hF_not_er] at hle
    have hsumM := add_sum_erase M (fun X => (X ∩ D).card) hEM
    omega
  -- Pick `v0 ∈ R`. First prove `M0 = {E ∈ M | (E ∩ D).card = 0}` has `M0.card <= 3` (cannot be 4 or 5).
  obtain ⟨v0, hv0R⟩ := card_pos.mp (by omega : 0 < R.card)
  have hv0D : v0 ∈ D := (mem_sdiff.mp hv0R).1
  have hv0_notM : v0 ∉ M.biUnion id := (mem_sdiff.mp hv0R).2
  have hv010 : (K.filter fun F => v0 ∈ F).card = 10 := (mem_filter.mp hv0D).2
  let M0 := M.filter fun E => (E ∩ D).card = 0
  have hM0_le3 : M0.card ≤ 3 := by
    by_contra hgt3
    have hM0_ge4 : 4 ≤ M0.card := by omega
    have hM0_le5 : M0.card ≤ 5 := (card_le_card (filter_subset _ _)).trans (by omega)
    obtain ⟨E₀, hE₀⟩ := card_pos.mp (by omega : 0 < M0.card)
    have hE₀M := (mem_filter.mp hE₀).1
    have hE₀0 : (E₀ ∩ D).card = 0 := (mem_filter.mp hE₀).2
    let Sv := K.filter fun F => v0 ∈ F
    have hF_hit_M : ∀ F ∈ Sv, ((M \ M0).biUnion id ∩ F).Nonempty ∨
        ∃ E₁ ∈ M0, ∃ E₂ ∈ M0, E₁ ≠ E₂ ∧ (F ∩ E₁).Nonempty ∧ (F ∩ E₂).Nonempty := by
      intro F hF
      have hFK := (mem_filter.mp hF).1; have hvF := (mem_filter.mp hF).2
      have hFM : F ∉ M := fun h => hv0_notM (mem_biUnion.mpr ⟨F, h, hvF⟩)
      have hFD_pos : 1 ≤ (F ∩ D).card := card_pos.mpr ⟨v0, mem_inter.mpr ⟨hvF, hv0D⟩⟩
      by_cases hpos : ((M \ M0).biUnion id ∩ F).Nonempty
      · exact Or.inl hpos
      · right
        have hdisj_pos : ∀ G ∈ M \ M0, Disjoint F G := fun G hG =>
          disjoint_left.mpr fun x hxF hxG => hpos ⟨x, mem_inter.mpr ⟨mem_biUnion.mpr ⟨G, hG, hxG⟩, hxF⟩⟩
        let H0 := M0.filter fun E => (F ∩ E).Nonempty
        have hH0_ge2 : 2 ≤ H0.card := by
          by_contra hlt2
          by_cases h0 : H0.card = 0
          · have hFdisj : ∀ G ∈ M.erase E₀, Disjoint F G := fun G hG => by
              by_cases hGM0 : G ∈ M0
              · rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hne
                have : 0 < H0.card := card_pos.mpr ⟨G, mem_filter.mpr ⟨hGM0, hne⟩⟩; omega
              · exact hdisj_pos G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩)
            have hle := hswap E₀ hE₀M F hFK hFM hFdisj; omega
          · obtain ⟨E₁, hE₁_eq⟩ := card_eq_one.mp (by omega : H0.card = 1)
            have hE₁H0 : E₁ ∈ H0 := hE₁_eq ▸ mem_singleton_self E₁
            have hE₁M0 := (mem_filter.mp hE₁H0).1
            have hE₁M := (mem_filter.mp hE₁M0).1
            have hE₁0 : (E₁ ∩ D).card = 0 := (mem_filter.mp hE₁M0).2
            have hFdisj : ∀ G ∈ M.erase E₁, Disjoint F G := fun G hG => by
              by_cases hGM0 : G ∈ M0
              · rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hne
                have hmem : G ∈ H0 := mem_filter.mpr ⟨hGM0, hne⟩
                rw [hE₁_eq, mem_singleton] at hmem
                exact (mem_erase.mp hG).1 hmem
              · exact hdisj_pos G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩)
            have hle := hswap E₁ hE₁M F hFK hFM hFdisj; omega
        obtain ⟨E₁, h1, E₂, h2, hne⟩ := one_lt_card.mp (by omega : 1 < H0.card)
        exact ⟨E₁, (mem_filter.mp h1).1, E₂, (mem_filter.mp h2).1, hne, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    let S_hit := Sv.filter fun F => ((M \ M0).biUnion id ∩ F).Nonempty
    let S_pair := Sv.filter fun F => ¬ ((M \ M0).biUnion id ∩ F).Nonempty
    have hsp := card_filter_add_card_filter_not (s := Sv) (p := fun F => ((M \ M0).biUnion id ∩ F).Nonempty)
    have hShit_le : S_hit.card ≤ 3 * (M \ M0).card := by
      have hexw : ∀ F : {A // A ∈ S_hit}, ∃ w ∈ (M \ M0).biUnion id, w ∈ F.1 ∧ w ≠ v0 := fun F => by
        obtain ⟨w, hw⟩ := (mem_filter.mp F.2).2
        have hwU := (mem_inter.mp hw).1
        refine ⟨w, hwU, (mem_inter.mp hw).2, fun h => hv0_notM ?_⟩
        obtain ⟨G, hG, hwG⟩ := mem_biUnion.mp hwU
        exact mem_biUnion.mpr ⟨G, (mem_sdiff.mp hG).1, h ▸ hwG⟩
      choose w_of hwU hwF hwne using hexw
      have hinj : Function.Injective (fun F : {A // A ∈ S_hit} => (⟨w_of F, hwU F⟩ : {x // x ∈ (M \ M0).biUnion id})) := by
        intro F₁ F₂ heq; by_contra hne
        have hweq : w_of F₁ = w_of F₂ := congrArg Subtype.val heq
        have hF1Sv := (mem_filter.mp F₁.2).1; have hF2Sv := (mem_filter.mp F₂.2).1
        have hsub : ({v0, w_of F₁} : Finset (Fin 21)) ⊆ F₁.1 ∩ F₂.1 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp hF1Sv).2, (mem_filter.mp hF2Sv).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwF F₁, hweq ▸ hwF F₂⟩))
        have hle := (card_le_card hsub).trans (linear F₁.1 (mem_filter.mp hF1Sv).1 F₂.1 (mem_filter.mp hF2Sv).1
          (fun e => hne (Subtype.ext e)))
        rw [card_pair (hwne F₁).symm] at hle; omega
      have hcard_le := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at hcard_le
      have hUcard : ((M \ M0).biUnion id).card = 3 * (M \ M0).card := by
        have hpw : ((M \ M0 : Finset (Finset (Fin 21))) : Set (Finset (Fin 21))).PairwiseDisjoint id :=
          fun X hX Y hY hne => hMdisj X (mem_sdiff.mp hX).1 Y (mem_sdiff.mp hY).1 hne
        rw [card_biUnion hpw]
        calc ∑ X ∈ M \ M0, X.card = ∑ _X ∈ M \ M0, 3 := sum_congr rfl fun X hX => unif X (hMsub (mem_sdiff.mp hX).1)
          _ = 3 * (M \ M0).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hSpair_le : 2 * S_pair.card ≤ 3 * M0.card := by
      have hpw_sp : (S_pair : Set (Finset (Fin 21))).PairwiseDisjoint (fun F => F.erase v0) := by
        intro F₁ h1 F₂ h2 hne
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have h1Sv := (mem_filter.mp h1).1; have h2Sv := (mem_filter.mp h2).1
        have hsub : ({v0, w} : Finset (Fin 21)) ⊆ F₁ ∩ F₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1Sv).2, (mem_filter.mp h2Sv).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
        have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1Sv).1 F₂ (mem_filter.mp h2Sv).1 hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
      let BadV := M0.biUnion id
      have hsub_BadV : S_pair.biUnion (fun F => F.erase v0) ⊆ BadV := by
        intro w hw
        obtain ⟨F, hFsp, hwF⟩ := mem_biUnion.mp hw
        have hFSv := (mem_filter.mp hFsp).1
        rcases hF_hit_M F hFSv with hpos | ⟨E₁, hE1, E₂, hE2, hEne, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
        · exact ((mem_filter.mp hFsp).2 hpos).elim
        · have hu1v : u1 ≠ v0 := fun h => hv0_notM (mem_biUnion.mpr ⟨E₁, (mem_filter.mp hE1).1, h ▸ (mem_inter.mp hu1).2⟩)
          have hu2v : u2 ≠ v0 := fun h => hv0_notM (mem_biUnion.mpr ⟨E₂, (mem_filter.mp hE2).1, h ▸ (mem_inter.mp hu2).2⟩)
          have hu12 : u1 ≠ u2 := fun h => disjoint_left.mp
            (hMdisj E₁ (mem_filter.mp hE1).1 E₂ (mem_filter.mp hE2).1 hEne) (mem_inter.mp hu1).2 (h ▸ (mem_inter.mp hu2).2)
          have hsub2 : ({u1, u2} : Finset (Fin 21)) ⊆ F.erase v0 :=
            insert_subset (mem_erase.mpr ⟨hu1v, (mem_inter.mp hu1).1⟩)
              (singleton_subset_iff.mpr (mem_erase.mpr ⟨hu2v, (mem_inter.mp hu2).1⟩))
          have heq2 : F.erase v0 = {u1, u2} := (eq_of_subset_of_card_le hsub2
            (by rw [card_erase_of_mem (mem_filter.mp hFSv).2, unif F (mem_filter.mp hFSv).1, card_pair hu12])).symm
          rw [heq2, mem_insert, mem_singleton] at hwF
          rcases hwF with rfl | rfl
          · exact mem_biUnion.mpr ⟨E₁, hE1, (mem_inter.mp hu1).2⟩
          · exact mem_biUnion.mpr ⟨E₂, hE2, (mem_inter.mp hu2).2⟩
      have hsum : ∑ F ∈ S_pair, (F.erase v0).card = 2 * S_pair.card := by
        calc _ = ∑ _F ∈ S_pair, 2 := sum_congr rfl fun F hF => by
              rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp hF).1).2, unif F (mem_filter.mp (mem_filter.mp hF).1).1]
          _ = 2 * S_pair.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hBadV_card : BadV.card = 3 * M0.card := by
        have hpwB : (M0 : Set (Finset (Fin 21))).PairwiseDisjoint id :=
          fun X hX Y hY hne => hMdisj X (mem_filter.mp hX).1 Y (mem_filter.mp hY).1 hne
        dsimp only [BadV]; rw [card_biUnion hpwB]
        calc ∑ X ∈ M0, X.card = ∑ _X ∈ M0, 3 := sum_congr rfl fun X hX => unif X (hMsub (mem_filter.mp hX).1)
          _ = 3 * M0.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hle := card_le_card hsub_BadV
      rw [card_biUnion hpw_sp, hsum, hBadV_card] at hle; exact hle
    have hdiff_card : (M \ M0).card = 5 - M0.card := by rw [card_sdiff_of_subset (filter_subset _ _), hMcard]
    change Sv.card = 10 at hv010
    change S_hit.card + S_pair.card = Sv.card at hsp
    omega
  -- Since `M0.card <= 3`, at least 2 blocks of `M` hit `D`. Since `|V(M) ∩ D| <= 3`, every `E ∈ M` has `|E ∩ D| <= 2`
  -- and at most ONE block `E ∈ M` has `|E ∩ D| = 2`!
  have hh_le3 : ((M.biUnion id) ∩ D).card ≤ 3 := by
    have hsd := card_sdiff_add_card_inter D (M.biUnion id)
    rw [inter_comm] at hsd
    dsimp only [R] at hRge3; omega
  have hsum_le3 : ∑ E ∈ M, (E ∩ D).card ≤ 3 := by rwa [← card_biUnion_inter_eq_sum_n21 hMdisj]
  have hpos_ge2 : 2 ≤ (M \ M0).card := by
    rw [card_sdiff_of_subset (filter_subset _ _), hMcard]; change 2 ≤ 5 - M0.card; omega
  have hall_le2 : ∀ E ∈ M, (E ∩ D).card ≤ 2 := by
    intro E hEM; by_contra hgt2
    obtain ⟨E', hE'⟩ := card_pos.mp (by
      have h1 : ((M \ M0).erase E).card ≥ 1 := by
        by_cases hEm : E ∈ M \ M0
        · rw [card_erase_of_mem hEm]; omega
        · rw [erase_eq_of_notMem hEm]; omega
      omega : 0 < ((M \ M0).erase E).card)
    have hE'ne : E' ≠ E := (mem_erase.mp hE').1
    have hE'pos : 1 ≤ (E' ∩ D).card := by
      have h1 := (mem_sdiff.mp (erase_subset _ _ hE')).1
      have h2 := (mem_sdiff.mp (erase_subset _ _ hE')).2
      by_contra h0; exact h2 (mem_filter.mpr ⟨h1, by omega⟩)
    have hsum4 : 4 ≤ ∑ X ∈ M, (X ∩ D).card := by
      rw [← add_sum_erase M _ hEM]
      have hge1 : 1 ≤ ∑ X ∈ M.erase E, (X ∩ D).card := by
        have hmem : E' ∈ M.erase E := mem_erase.mpr ⟨hE'ne, (mem_sdiff.mp (erase_subset _ _ hE')).1⟩
        exact hE'pos.trans (single_le_sum (f := fun X => (X ∩ D).card) (fun _ _ => Nat.zero_le _) hmem)
      omega
    omega
  have huniq_eq2 : ∀ E₁ ∈ M, ∀ E₂ ∈ M, (E₁ ∩ D).card = 2 → (E₂ ∩ D).card = 2 → E₁ = E₂ := by
    intro E₁ h1 E₂ h2 he1 he2; by_contra hne
    have hsum4 : 4 ≤ ∑ X ∈ M, (X ∩ D).card := by
      rw [← add_sum_erase M _ h1]
      have hge2 : 2 ≤ ∑ X ∈ M.erase E₁, (X ∩ D).card := by
        have hmem : E₂ ∈ M.erase E₁ := mem_erase.mpr ⟨fun h => hne h.symm, h2⟩
        exact he2.ge.trans (single_le_sum (f := fun X => (X ∩ D).card) (fun _ _ => Nat.zero_le _) hmem)
      omega
    omega
  -- Pick TWO distinct `v1, v2 ∈ R.erase v0`. Since `deg(v0) = 10`, `v0` is paired with every vertex of `univ.erase v0`!
  have hRer_ge2 : 2 ≤ (R.erase v0).card := by rw [card_erase_of_mem hv0R]; omega
  obtain ⟨v1, hv1er, v2, hv2er, hv12⟩ := one_lt_card.mp (by omega : 1 < (R.erase v0).card)
  let Sv0 := K.filter fun F => v0 ∈ F
  have hpw0 : (Sv0 : Set (Finset (Fin 21))).PairwiseDisjoint (fun F => F.erase v0) := by
    intro F₁ h1 F₂ h2 hne
    refine disjoint_left.mpr fun u hu1 hu2 => ?_
    have hsub : ({v0, u} : Finset (Fin 21)) ⊆ F₁ ∩ F₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu1).2, (mem_erase.mp hu2).2⟩))
    have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
    rw [card_pair (mem_erase.mp hu1).1.symm] at hle; omega
  let Nv0 := Sv0.biUnion (fun F => F.erase v0)
  have hNv0_eq : Nv0 = (univ : Finset (Fin 21)).erase v0 := by
    have hsub : Nv0 ⊆ (univ : Finset (Fin 21)).erase v0 := fun u hu => by
      obtain ⟨F, _, huF⟩ := mem_biUnion.mp hu
      exact mem_erase.mpr ⟨(mem_erase.mp huF).1, mem_univ u⟩
    have hcard : Nv0.card = 20 := by
      dsimp only [Nv0]; rw [card_biUnion hpw0]
      calc ∑ F ∈ Sv0, (F.erase v0).card = ∑ _F ∈ Sv0, 2 := sum_congr rfl fun F hF => by
            rw [card_erase_of_mem (mem_filter.mp hF).2, unif F (mem_filter.mp hF).1]
        _ = 20 := by rw [sum_const, smul_eq_mul, hv010]
    exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin, hcard])
  -- Helper: for any `u ∈ R.erase v0`, the unique triple `F = {v0, u, w}` must have `w ∈ E \ D` for `E ∈ M` with `|E ∩ D| = 2`.
  have hpartner : ∀ u ∈ R.erase v0, ∃ F ∈ K, ∃ w : Fin 21, ∃ E ∈ M,
      F = {v0, u, w} ∧ w ∈ E ∧ w ∉ D ∧ (E ∩ D).card = 2 := by
    intro u hu
    have huv0 : u ≠ v0 := (mem_erase.mp hu).1
    have huR : u ∈ R := (mem_erase.mp hu).2
    have huNv : u ∈ Nv0 := by rw [hNv0_eq]; exact mem_erase.mpr ⟨huv0, mem_univ u⟩
    obtain ⟨F, hFSv, huF⟩ := mem_biUnion.mp huNv
    have hFK := (mem_filter.mp hFSv).1; have hv0F := (mem_filter.mp hFSv).2
    have h1w : ((F.erase v0).erase u).card = 1 := by rw [card_erase_of_mem huF, card_erase_of_mem hv0F, unif F hFK]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1w
    have hw_er : w ∈ (F.erase v0).erase u := hw_eq ▸ mem_singleton_self w
    have hwu : w ≠ u := (mem_erase.mp hw_er).1
    have hwv0 : w ≠ v0 := (mem_erase.mp (mem_erase.mp hw_er).2).1
    have hwF : w ∈ F := (mem_erase.mp (mem_erase.mp hw_er).2).2
    have hFeq : F = {v0, u, w} := by
      have hsub : ({v0, u, w} : Finset (Fin 21)) ⊆ F :=
        insert_subset hv0F (insert_subset (mem_erase.mp huF).2 (singleton_subset_iff.mpr hwF))
      have h3 : ({v0, u, w} : Finset (Fin 21)).card = 3 := by
        rw [card_insert_of_notMem (by simp [huv0.symm, hwv0.symm]), card_pair hwu.symm]
      exact (eq_of_subset_of_card_le hsub (by rw [unif F hFK, h3])).symm
    have hFD_ge2 : 2 ≤ (F ∩ D).card := by
      have hsub : ({v0, u} : Finset (Fin 21)) ⊆ F ∩ D :=
        insert_subset (mem_inter.mpr ⟨hv0F, hv0D⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp huF).2, (mem_sdiff.mp huR).1⟩))
      exact (card_pair huv0.symm) ▸ card_le_card hsub
    have hFM : F ∉ M := fun h => hv0_notM (mem_biUnion.mpr ⟨F, h, hv0F⟩)
    have hF_disj_except : ∀ E ∈ M, w ∉ E → Disjoint F E := fun E hEM hwE =>
      disjoint_left.mpr fun z hzF hzE => by
        rw [hFeq, mem_insert, mem_insert, mem_singleton] at hzF
        rcases hzF with rfl | rfl | rfl
        · exact hv0_notM (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
        · exact (mem_sdiff.mp huR).2 (mem_biUnion.mpr ⟨E, hEM, hzE⟩)
        · exact hwE hzE
    by_cases hwM : w ∈ M.biUnion id
    · obtain ⟨E, hEM, hwE⟩ := mem_biUnion.mp hwM
      have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG =>
        hF_disj_except G (erase_subset _ _ hG) (fun hwG =>
          disjoint_left.mp (hMdisj E hEM G (erase_subset _ _ hG) (mem_erase.mp hG).1.symm) hwE hwG)
      have hle := hswap E hEM F hFK hFM hFdisj
      have hEle2 := hall_le2 E hEM
      have hEeq2 : (E ∩ D).card = 2 := by omega
      have hw_notD : w ∉ D := fun hwD => by
        have hsub3 : ({v0, u, w} : Finset (Fin 21)) ⊆ F ∩ D :=
          insert_subset (mem_inter.mpr ⟨hv0F, hv0D⟩)
            (insert_subset (mem_inter.mpr ⟨(mem_erase.mp huF).2, (mem_sdiff.mp huR).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwF, hwD⟩)))
        have h3 : ({v0, u, w} : Finset (Fin 21)).card = 3 := by
          rw [card_insert_of_notMem (by simp [huv0.symm, hwv0.symm]), card_pair hwu.symm]
        have := card_le_card hsub3; omega
      exact ⟨F, hFK, w, E, hEM, hFeq, hwE, hw_notD, hEeq2⟩
    · -- `w ∉ V(M)`: swap with any `E ∈ M` having `(E ∩ D).card <= 1` (exists since `∑ <= 3 < 5`)!
      have hex_le1 : ∃ E ∈ M, (E ∩ D).card ≤ 1 := by
        by_contra hno; push Not at hno
        have h10 : 10 ≤ ∑ E ∈ M, (E ∩ D).card := by
          calc 10 = ∑ _E ∈ M, 2 := by rw [sum_const, smul_eq_mul, hMcard]
            _ ≤ _ := sum_le_sum hno
        omega
      obtain ⟨E, hEM, hEle1⟩ := hex_le1
      have hFdisj : ∀ G ∈ M.erase E, Disjoint F G := fun G hG =>
        hF_disj_except G (erase_subset _ _ hG) (fun hwG => hwM (mem_biUnion.mpr ⟨G, erase_subset _ _ hG, hwG⟩))
      have hle := hswap E hEM F hFK hFM hFdisj
      omega
  obtain ⟨F1, hF1K, w1, E1, hE1M, hF1eq, hw1E1, hw1D, hE12⟩ := hpartner v1 hv1er
  obtain ⟨F2, hF2K, w2, E2, hE2M, hF2eq, hw2E2, hw2D, hE22⟩ := hpartner v2 hv2er
  have hEeq : E1 = E2 := huniq_eq2 E1 hE1M E2 hE2M hE12 hE22
  subst hEeq
  -- Both `w1, w2` lie in `E1 \ D`, which has card `3 - 2 = 1`, so `w1 = w2`!
  have hcard1 : (E1 \ D).card = 1 := by
    have hsd := card_sdiff_add_card_inter E1 D
    rw [unif E1 (hMsub hE1M), hE12] at hsd; omega
  obtain ⟨w0, hw0_eq⟩ := card_eq_one.mp hcard1
  have hw1_eq : w1 = w0 := mem_singleton.mp (hw0_eq ▸ mem_sdiff.mpr ⟨hw1E1, hw1D⟩)
  have hw2_eq : w2 = w0 := mem_singleton.mp (hw0_eq ▸ mem_sdiff.mpr ⟨hw2E2, hw2D⟩)
  have hw12 : w1 = w2 := hw1_eq.trans hw2_eq.symm
  -- Since `{v0, w1} ⊆ F1 ∩ F2`, linearity forces `F1 = F2`, contradicting `v1 ≠ v2`!
  have hw1v0 : w1 ≠ v0 := fun h => hv0_notM (mem_biUnion.mpr ⟨E1, hE1M, h ▸ hw1E1⟩)
  have hF12 : F1 = F2 := by
    by_contra hne
    have hsub : ({v0, w1} : Finset (Fin 21)) ⊆ F1 ∩ F2 :=
      insert_subset (mem_inter.mpr ⟨by rw [hF1eq]; simp, by rw [hF2eq]; simp⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨by rw [hF1eq]; simp, by rw [hw12, hF2eq]; simp⟩))
    have hle := (card_le_card hsub).trans (linear F1 hF1K F2 hF2K hne)
    rw [card_pair hw1v0.symm] at hle; omega
  have hv1F2 : v1 ∈ F2 := by rw [← hF12, hF1eq]; simp
  rw [hF2eq, mem_insert, mem_insert, mem_singleton] at hv1F2
  rcases hv1F2 with h | h | h
  · exact (mem_erase.mp hv1er).1 h
  · exact hv12 h
  · exact (mem_sdiff.mp (mem_erase.mp hv1er).2).2 (mem_biUnion.mpr ⟨E1, hE1M, h ▸ hw2E2⟩)

/-- **Main Theorem for `n = 21`, `|K| = 67`**:
Peel a maximal `5`-matching `M1`, then (if `61 <= |K1| <= 62`) peel a `D10`-optimal `5`-matching `M2`
leaving `|K2| <= 57` and `|D10(K2)| <= 2`, and close with `close_k19_le57_deg10_le2`. -/
theorem close_n21_k67 (K : Finset (Finset (Fin 21)))
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h67 : K.card = 67) :
    ∃ c : {A // A ∈ K} → Fin 21,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨M₁, hM₁, hM₁5⟩ := exists_maximal_m5_n21 unif linear (by omega)
  by_cases hle60 : (K \ M₁).card ≤ 60
  · exact colorable_of_peel_to_60_n21 unif linear hM₁ hle60
  let K₁ := K \ M₁
  have hK₁_unif : ∀ A ∈ K₁, A.card = 3 := fun A hA => unif A (sdiff_subset hA)
  have hK₁_lin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    linear A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₁_ge61 : 61 ≤ K₁.card := by dsimp only [K₁]; omega
  have hK₁_le62 : K₁.card ≤ 62 := by dsimp only [K₁]; rw [card_sdiff_of_subset hM₁.1.1]; omega
  let D₁ := (univ : Finset (Fin 21)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10
  have hD₁_le6 : D₁.card ≤ 6 := by
    have hV1 : 15 ≤ (M₁.biUnion id).card := by
      have hpw : (M₁ : Set (Finset (Fin 21))).PairwiseDisjoint id := fun X hX Y hY hne => hM₁.1.2 X hX Y hY hne
      rw [card_biUnion hpw]
      calc 15 ≤ 3 * M₁.card := by omega
        _ = ∑ _X ∈ M₁, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ X ∈ M₁, X.card := sum_congr rfl fun X hX => (unif X (hM₁.1.1 hX)).symm
    have hsub : D₁ ⊆ (univ : Finset (Fin 21)) \ M₁.biUnion id := by
      intro v hvD
      refine mem_sdiff.mpr ⟨mem_univ v, fun hvM => ?_⟩
      obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp hvM
      have h10 := (mem_filter.mp hvD).2
      have hsub' : K₁.filter (fun B => v ∈ B) ⊆ (K.filter fun B => v ∈ B).erase E := fun B hB =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
      have hle := card_le_card hsub'
      rw [card_erase_of_mem (mem_filter.mpr ⟨hM₁.1.1 hEM, hvE⟩)] at hle
      have h10K := vertex_deg_le_10_n21 unif linear v; omega
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨M₂, hM₂sub, hM₂card, hM₂disj, hR2⟩ := exists_m5_d10_cov_n21 hK₁_unif hK₁_lin hK₁_ge61 hD₁_le6
  let K₂ := K₁ \ M₂
  have hK₂_le57 : K₂.card ≤ 57 := by dsimp only [K₂]; rw [card_sdiff_of_subset hM₂sub, hM₂card]; omega
  have hD₂_le2 : ((univ : Finset (Fin 21)).filter fun v => (K₂.filter fun B => v ∈ B).card = 10).card ≤ 2 := by
    refine (card_le_card fun v hv => ?_).trans hR2
    have h10_2 := (mem_filter.mp hv).2
    have hle1 : (K₂.filter fun B => v ∈ B).card ≤ (K₁.filter fun B => v ∈ B).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have h10_1 : (K₁.filter fun B => v ∈ B).card = 10 := by have := vertex_deg_le_10_n21 hK₁_unif hK₁_lin v; omega
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ v, h10_1⟩, fun hvM₂ => ?_⟩
    obtain ⟨E, hEM₂, hvE⟩ := mem_biUnion.mp hvM₂
    have hsub' : K₂.filter (fun B => v ∈ B) ⊆ (K₁.filter fun B => v ∈ B).erase E := fun B hB =>
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM₂),
        mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
    have hle := card_le_card hsub'
    rw [card_erase_of_mem (mem_filter.mpr ⟨hM₂sub hEM₂, hvE⟩)] at hle; omega
  obtain ⟨c19, hc19⟩ := close_k19_le57_deg10_le2 57 K₂ le_rfl hK₂_le57
    (fun A hA => hK₁_unif A (sdiff_subset hA))
    (fun A hA B hB => hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB))
    (fun v => vertex_deg_le_10_n21 (fun A hA => hK₁_unif A (sdiff_subset hA))
      (fun A hA B hB => hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB)) v)
    hD₂_le2
  have hcol20 := MaximalPeelUPlus.isColorable_of_peel_matching (n := 21) (k := 19) ⟨hM₂sub, hM₂disj⟩ ⟨c19, hc19⟩
  exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 21) (k := 20) hM₁.1 hcol20

end E19N21K67

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro K unif linear _ h67
  exact E19N21K67.close_n21_k67 K unif linear h67

