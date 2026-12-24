import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1` (`n = 21`, closes `|K| = 68`)

Closes `|K| = 68` on `Fin 21` (`97.1%` of `STS(21)` closed) and splits the remaining range into
`H1` (`|K| = 69`) and `H2` (`|K| = 70`, `STS(21)`).

Method (`5 + 4 + 5` peel + Zero-Boost `Fin 18` Tightness & Min-Degree-Sum `D9` Closure):
1. `close_k18_le54_deg9_d9_le6_n21`: every `3`-uniform linear hypergraph `K` on `Fin 21` with
   `|K| <= 54`, `deg <= 9`, and `|D9(K)| <= 6` is `18`-edge-colorable:
   - For `|K| <= 48`, choose `T` minimizing vertex-degree sum. Combining Kempe-Bridge tightness
     (`|M(alpha)| = 2` at `u_i = 8` forces `k2 <= min(a_j + x_{jk}, a_k + x_{jk})`) with the
     min-degree-sum `D9` neighbor count leaves `0` obstructions (`checkN18_d8_d9le6_48`).
   - For `49 <= |K| <= 54`, `|D9(K)| <= 6` on `Fin 21` implies at most `48` triples hit `D9(K)`,
     so some `T` avoids `D9(K)` (`u0, u1, u2 <= 7`), closing via `checkN18_d7_54`.
2. `nu_le_2_r3_card_le_17_u15`: sharp `|K'| <= 17` bound on `<= 15` vertices when `nu(K') <= 2`.
   With linearized active-vertex convexity (`59 -> 36 -> 18`), any `K2` on `Fin 21` with `|K2| = 59`,
   `deg <= 9`, `|D9(K2)| <= 15` has a `5`-matching (`exists_m5_n21_ge59_d9_le15`).
3. Straight-line peel for `|K| = 68`: peel a `5`-matching `M1` (`|K1| = 63, |D10(K1)| <= 6`), then
   a `4`-matching `M2` covering all of `D10(K1)` (`exists_m4_cover_D10_n21`, leaving `|K2| = 59`,
   `deg <= 9`, `|D9(K2)| <= 15`), then a `5`-matching `M3` (`|K3| = 54, deg <= 9, |D9(K3)| <= 6`),
   and close `K3` in `Fin 18`.
-/

namespace E19N21K68

open Finset
open scoped Classical

private def U {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 18) (v : Fin n) : Finset (Fin 18) :=
  univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ

private def H {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 18)
    (γ : Fin 18) : Finset (Fin n) :=
  T.filter fun v => γ ∈ U K' c v

private def M {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 18) (γ : Fin 18) :
    Finset (Finset (Fin n)) :=
  K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ

private def Aset {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 18)
    (v : Fin n) : Finset (Fin 18) :=
  univ.filter fun γ => H K' T c γ = {v}

private def Proper18 {n : ℕ} (K : Finset (Finset (Fin n))) (c : {A // A ∈ K} → Fin 18) : Prop :=
  ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma no_free_of_uncolorable {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    (γ : Fin 18) : ¬ ∀ B : {A // A ∈ K.erase T}, c B = γ → Disjoint T B.1 := by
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c) :
    ¬ ∃ (α : Fin 18) (B : {A // A ∈ K.erase T}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K.erase T}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin 18, ∀ E : {A // A ∈ K.erase T}, c E = γ → Disjoint B.1 E.1 := by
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
    {c : {A // A ∈ K'} → Fin 18} (hc : Proper18 K' c) (γ : Fin 18) :
    (M K' c γ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro E₁ h1 E₂ h2 hne
  obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1
  obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2
  by_contra hnd
  exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
    (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)

private lemma U_card_eq {n : ℕ} {K' : Finset (Finset (Fin n))}
    {c : {A // A ∈ K'} → Fin 18} (hc : Proper18 K' c) (v : Fin n) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c) (γ : Fin 18) :
    (H (K.erase T) T c γ).Nonempty := by
  by_contra hne
  apply no_free_of_uncolorable hfull hc γ
  intro B hcB
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩

private lemma H_card_le_M_card {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {c : {A // A ∈ K.erase T} → Fin 18} (γ : Fin 18) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    (γ : Fin 18) {v : Fin n} (hvT : v ∈ T) (hγv : γ ∉ U (K.erase T) c v) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (_hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 18} (hαA : α ∈ Aset (K.erase T) T c vi) :
    (univ.filter fun γ : Fin 18 => γ ∉ U (K.erase T) c vi).card ≤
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
  let Copp : Finset (Fin 18) := univ.filter fun γ => γ ∉ U K' c vi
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
      let c' : {A // A ∈ K'} → Fin 18 := fun E =>
        if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
      have hc' : Proper18 K' c' := by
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


private lemma k18_partition_bounds {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    {v0 v1 v2 : Fin n} (hv01 : v0 ≠ v1) (hv02 : v0 ≠ v2) (hv12 : v1 ≠ v2) (hT3 : T = {v0, v1, v2}) :
    let K' := K.erase T
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}
    let S02 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}
    let S12 := univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}
    let C3 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}
    S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 18 ∧
    (U K' c v0).card = S0.card + S01.card + S02.card + C3.card ∧
    (U K' c v1).card = S1.card + S01.card + S12.card + C3.card ∧
    (U K' c v2).card = S2.card + S02.card + S12.card + C3.card ∧
    (∀ δ : Fin 18, δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3) ∧
    (∑ δ : Fin 18, (M K' c δ).card = K'.card) ∧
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
  have hclass : ∀ γ : Fin 18, γ ∈ S0 ∨ γ ∈ S1 ∨ γ ∈ S2 ∨ γ ∈ S01 ∨ γ ∈ S02 ∨ γ ∈ S12 ∨ γ ∈ C3 := by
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
      Disjoint (univ.filter fun γ : Fin 18 => H K' T c γ = A)
               (univ.filter fun γ : Fin 18 => H K' T c γ = B) := fun hne =>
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
  have huniv_eq : (univ : Finset (Fin 18)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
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
  have h18_eq : S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 18 := by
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
  have hsum_M : ∑ δ : Fin 18, (M K' c δ).card = K'.card := by
    have hbi : (univ : Finset (Fin 18)).biUnion (M K' c) = K' := by
      ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      exact ⟨fun ⟨_, hB, _⟩ => hB, fun hB => ⟨c ⟨B, hB⟩, hB, hB, rfl⟩⟩
    have hpwM : ((univ : Finset (Fin 18)) : Set (Fin 18)).PairwiseDisjoint (M K' c) := fun γ₁ _ γ₂ _ hne =>
      disjoint_left.mpr fun B h1 h2 => by
        obtain ⟨_, hc1⟩ := (mem_filter.mp h1).2; obtain ⟨_, hc2⟩ := (mem_filter.mp h2).2
        exact hne (hc1.symm.trans hc2)
    rw [← card_biUnion hpwM, hbi]
  have hcompl0 : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v0).card = S1.card + S2.card + S12.card := by
    have hs : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v0) = univ \ U K' c v0 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl1 : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v1).card = S0.card + S2.card + S02.card := by
    have hs : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v1) = univ \ U K' c v1 := by ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hcompl2 : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v2).card = S0.card + S1.card + S01.card := by
    have hs : (univ.filter fun γ : Fin 18 => γ ∉ U K' c v2) = univ \ U K' c v2 := by ext γ; simp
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
    have hsplit : ∑ δ : Fin 18, (M K' c δ).card =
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
  exact ⟨h18_eq, hU0_eq, hU1_eq, hU2_eq, hclass, hsum_M, hlb_S0, hlb_S1, hlb_S2, hlb_S01, hlb_S02, hlb_S12, hlb_C3, hlb_sum⟩

/-- Decidable check for `Fin 18`, `deg <= 8`, `|K| <= 54` (`0` obstructions). -/
private def checkN18_d7_54 : Bool :=
  (List.range 8).all fun a0 =>
    (List.range 8).all fun a1 =>
      if a1 < a0 then true else
      (List.range 8).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 18 < c1 then true else
        (List.range 8).all fun c3 =>
          if 18 < c1 + c3 then true else
          if 7 < a2 + c3 then true else
          let c2 := 18 - c1 - c3
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if 7 < a0 + x01 + x02 + c3 then true else
              if 7 < a1 + x01 + x12 + c3 then true else
              if 7 < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
                a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
                a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              54 < lb

set_option maxHeartbeats 4000000 in
private theorem checkN18_d7_54_ok : checkN18_d7_54 = true := by decide +kernel

private lemma checkN18_d7_54_sound (hok : checkN18_d7_54 = true)
    {a0 a1 a2 x01 x02 x12 c3 : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 18)
    (h4 : a0 + x01 + x02 + c3 ≤ 7)
    (h5 : a1 + x01 + x12 + c3 ≤ 7)
    (h6 : a2 + x02 + x12 + c3 ≤ 7)
    (hlb : a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 54) : False := by
  dsimp only [checkN18_d7_54] at hok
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
  have hx12 : 18 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  simp only [decide_eq_true_eq] at hs4
  omega


-- =========================================================================
-- Part 1: Tightness + Min-Degree-Sum `D9` Closure on `Fin 18` (`|K| <= 54`, `|D9| <= 6`)
-- =========================================================================

/-- **Kempe-Bridge Tightness Lemma on `Fin 18`**:
If `u_i = |U(vi)| <= 8` and `alpha in Aset vi` has `|M(alpha)| = 2`, then `|Copp(vi)| = 10`
achieves equality `10 = 4 + 6` in `kempe_bridge`, so BOTH vertices `u in B_alpha \ {vi}` lie
in a triple at `vj` of color in `Copp(vi)` (i.e. `S_j ∪ S_{jk}`) AND in a triple at `vk` of
color in `Copp(vi)`. Hence the number of `alpha in Aset vi` with `|M(alpha)| = 2` is at most
`min (|S_j| + |S_{jk}|) (|S_k| + |S_{jk}|)`! -/
private lemma kempe_bridge_tight_count {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c)
    {c : {A // A ∈ K.erase T} → Fin 18} (hc : Proper18 (K.erase T) c)
    {vi vj vk : Fin n} (hij : vi ≠ vj) (hik : vi ≠ vk) (hjk : vj ≠ vk)
    (hT3 : T = {vi, vj, vk})
    (hu_le8 : (U (K.erase T) c vi).card ≤ 8) :
    let K' := K.erase T
    let Si := Aset K' T c vi
    let Sj := Aset K' T c vj
    let Sk := Aset K' T c vk
    let Sjk := univ.filter fun γ : Fin 18 => H K' T c γ = {vj, vk}
    (Si.filter fun α => (M K' c α).card = 2).card ≤ min (Sj.card + Sjk.card) (Sk.card + Sjk.card) := by
  intro K' Si Sj Sk Sjk
  -- Helper: show `card <= |S_target| + |S_jk|` for a chosen vertex `v_t in {vj, vk}`.
  have hside : ∀ {vt vo : Fin n}, vi ≠ vt → vi ≠ vo → vt ≠ vo → T = {vi, vt, vo} →
      (Si.filter fun α => (M K' c α).card = 2).card ≤
        (Aset K' T c vt).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {vt, vo}).card := by
    intro vt vo hit hio hto hT3'
    let TwoSi := Si.filter fun α => (M K' c α).card = 2
    let Copp : Finset (Fin 18) := univ.filter fun γ => γ ∉ U K' c vi
    have hCopp_ge10 : 10 ≤ Copp.card := by
      have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin 18))) (p := fun γ => γ ∈ U K' c vi)
      have hUeq : (univ.filter fun γ : Fin 18 => γ ∈ U K' c vi) = U K' c vi := by ext γ; simp
      rw [hUeq, card_univ, Fintype.card_fin] at hsp
      have hu' : (U K' c vi).card ≤ 8 := hu_le8
      change 10 ≤ (univ.filter fun γ : Fin 18 => γ ∉ U K' c vi).card; omega
    have hviT : vi ∈ T := hT3' ▸ by simp
    have hvtT : vt ∈ T := hT3' ▸ by simp
    have hvoT : vo ∈ T := hT3' ▸ by simp
    -- For each `α ∈ TwoSi`, extract its unique block `Bα` at `vi` and show EVERY `u ∈ Bα.erase vi`
    -- is connected to `vt` by a triple `E ∈ K'` with `c E ∈ Copp`!
    have hexB : ∀ α ∈ TwoSi, ∃ Bα : {A // A ∈ K'}, c Bα = α ∧ vi ∈ Bα.1 ∧
        ∀ u ∈ Bα.1.erase vi, ∃ E : {A // A ∈ K'}, c E ∈ Copp ∧ u ∈ E.1 ∧ vt ∈ E.1 := by
      intro α hαTwo
      have hαSi := (mem_filter.mp hαTwo).1
      have hM2 : (M K' c α).card = 2 := (mem_filter.mp hαTwo).2
      have hHα : H K' T c α = {vi} := (mem_filter.mp hαSi).2
      have hviH : vi ∈ H K' T c α := by rw [hHα]; exact mem_singleton_self vi
      have hαU : α ∈ U K' c vi := (mem_filter.mp hviH).2
      obtain ⟨Bα, hviBα, hcBα⟩ := (mem_filter.mp hαU).2
      have hBα_uniq : ∀ E : {A // A ∈ K'}, c E = α → (T ∩ E.1).Nonempty → E = Bα := by
        intro E hcE ⟨u, hu⟩
        have huH : u ∈ H K' T c α := mem_filter.mpr
          ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
        rw [hHα, mem_singleton] at huH
        by_contra hne
        exact hc E Bα hne ⟨vi, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hviBα⟩⟩ (hcE.trans hcBα.symm)
      let Bα_out := Bα.1.erase vi
      have hBα_out_card : Bα_out.card = 2 := by rw [card_erase_of_mem hviBα, unif Bα.1 (erase_subset _ _ Bα.2)]
      have hBα_out_notT : ∀ u ∈ Bα_out, u ∉ T := fun u hu huT => by
        have hsub : ({vi, u} : Finset (Fin n)) ⊆ Bα.1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hviBα, hviT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
        have hle := (card_le_card hsub).trans (linear Bα.1 (erase_subset _ _ Bα.2) T hTK (mem_erase.mp Bα.2).1)
        rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
      let Rα := (M K' c α).erase Bα.1
      have hBαM : Bα.1 ∈ M K' c α := mem_filter.mpr ⟨Bα.2, Bα.2, hcBα⟩
      have hRα_card : Rα.card = 1 := by rw [card_erase_of_mem hBαM, hM2]
      let VR := Rα.biUnion id
      have hVR_card : VR.card = 3 := by
        obtain ⟨Bf, hBf_eq⟩ := card_eq_one.mp hRα_card
        have hBfR : Bf ∈ Rα := hBf_eq ▸ mem_singleton_self Bf
        have hBfK : Bf ∈ K := erase_subset _ _ (mem_filter.mp (erase_subset _ _ hBfR)).1
        dsimp only [VR]; rw [hBf_eq, singleton_biUnion, id_eq, unif Bf hBfK]
      have hdisj_out_VR : Disjoint Bα_out VR := disjoint_left.mpr fun u hu1 hu2 => by
        obtain ⟨E, hER, huE⟩ := mem_biUnion.mp hu2
        exact disjoint_left.mp (M_pairwiseDisjoint hc α (erase_subset _ _ hER) hBαM (mem_erase.mp hER).1)
          huE (mem_erase.mp hu1).2
      -- Every `γ ∈ Copp` hits `{u, vt/vo}` (in `C1`) or `{u, VR}` (in `C2`), by the exact same Kempe reachability!
      have hdich : ∀ γ ∈ Copp,
          (∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vt else vo) ∈ E.1) ∨
          (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ w ∈ E.1) := by
        intro γ hγ
        have hγU : γ ∉ U K' c vi := (mem_filter.mp hγ).2
        have hγα : γ ≠ α := fun h => hγU (h ▸ hαU)
        let kstep : {A // A ∈ K'} → {A // A ∈ K'} → Prop := fun E₁ E₂ =>
          (c E₁ = α ∨ c E₁ = γ) ∧ (c E₂ = α ∨ c E₂ = γ) ∧ (E₁.1 ∩ E₂.1).Nonempty
        let kreach := Relation.ReflTransGen kstep
        have hkreach_col : ∀ E, kreach Bα E → c E = α ∨ c E = γ := fun E hr => by
          induction hr with | refl => exact Or.inl hcBα | tail _ hst _ => exact hst.2.1
        have hexBγ : ∃ Bγ : {A // A ∈ K'}, c Bγ = γ ∧ (T ∩ Bγ.1).Nonempty ∧ kreach Bα Bγ := by
          by_contra hno; push Not at hno
          let c' : {A // A ∈ K'} → Fin 18 := fun E =>
            if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
          have hc' : Proper18 K' c' := by
            intro E₁ E₂ hne hmeet heq; dsimp only [c'] at heq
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
          intro E hcE; dsimp only [c'] at hcE; by_contra hnd
          have hmeet := not_disjoint_iff_nonempty_inter.mp hnd
          by_cases hr : kreach Bα E
          · rw [if_pos hr] at hcE
            rcases hkreach_col E hr with h1' | h1'
            · rw [if_pos h1'] at hcE; exact hγα hcE
            · exact hno E h1' hmeet hr
          · rw [if_neg hr] at hcE; exact hr ((hBα_uniq E hcE hmeet) ▸ Relation.ReflTransGen.refl)
        obtain ⟨Bγ, hcBγ, hTBγ, hreach⟩ := hexBγ
        let P : {A // A ∈ K'} → Prop := fun E =>
          E = Bα ∨ (c E = γ ∧ ∃ u ∈ Bα_out, u ∈ E.1) ∨
          (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ X : {A // A ∈ K'}, c X = γ ∧ u ∈ X.1 ∧ w ∈ X.1)
        have hP_reach : P Bγ := by
          have hP_ind : ∀ E, kreach Bα E → P E := fun E hr => by
            induction hr with
            | refl => exact Or.inl rfl
            | @tail E₁ E₂ _ hst ih =>
              rcases ih with rfl | ⟨hcE1, u, hu, huE1⟩ | hex
              · rcases hst.2.1 with hc2 | hc2
                · by_cases heq : E₂ = E₁
                  · exact Or.inl heq
                  · exact (hc E₁ E₂ (Ne.symm heq) hst.2.2 (hcBα.trans hc2.symm)).elim
                · obtain ⟨x, hx⟩ := hst.2.2
                  have hx_ne : x ≠ vi := fun h => hγU (mem_filter.mpr ⟨mem_univ _, E₂, h ▸ (mem_inter.mp hx).2, hc2⟩)
                  exact Or.inr (Or.inl ⟨hc2, x, mem_erase.mpr ⟨hx_ne, (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩)
              · rcases hst.2.1 with hc2 | hc2
                · by_cases heq : E₂ = Bα
                  · exact Or.inl heq
                  · obtain ⟨w, hw⟩ := hst.2.2
                    have hE2R : E₂.1 ∈ Rα := mem_erase.mpr ⟨fun e => heq (Subtype.ext e), mem_filter.mpr ⟨E₂.2, E₂.2, hc2⟩⟩
                    exact Or.inr (Or.inr ⟨u, hu, w, mem_biUnion.mpr ⟨E₂.1, hE2R, (mem_inter.mp hw).2⟩, E₁, hcE1, huE1, (mem_inter.mp hw).1⟩)
                · by_cases heq : E₂ = E₁
                  · subst heq; exact Or.inr (Or.inl ⟨hcE1, u, hu, huE1⟩)
                  · exact (hc E₁ E₂ (Ne.symm heq) hst.2.2 (hcE1.trans hc2.symm)).elim
              · exact Or.inr (Or.inr hex)
          exact hP_ind Bγ hreach
        rcases hP_reach with rfl | ⟨_, u, hu, huBγ⟩ | ⟨u, hu, w, hw, X, hcX, huX, hwX⟩
        · exact (hγα (hcBγ.symm.trans hcBα)).elim
        · obtain ⟨z, hz⟩ := hTBγ
          have hzT := (mem_inter.mp hz).1; have hzBγ := (mem_inter.mp hz).2
          rw [hT3', mem_insert, mem_insert, mem_singleton] at hzT
          rcases hzT with rfl | rfl | rfl
          · exact (hγU (mem_filter.mpr ⟨mem_univ _, Bγ, hzBγ, hcBγ⟩)).elim
          · exact Or.inl ⟨u, hu, true, Bγ, hcBγ, huBγ, hzBγ⟩
          · exact Or.inl ⟨u, hu, false, Bγ, hcBγ, huBγ, hzBγ⟩
        · exact Or.inr ⟨u, hu, w, hw, X, hcX, huX, hwX⟩
      -- Since `C1 ⊆ Bα_out × Bool` (card `<= 4`), `C2 ⊆ Bα_out × VR` (card `<= 6`), and `C1 + C2 = Copp >= 10`,
      -- we MUST have `C1.card = 4`, so the injection `f : C1 -> Bα_out × Bool` is SURJECTIVE!
      let C1 := Copp.filter fun γ =>
        ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vt else vo) ∈ E.1
      let C2 := Copp \ C1
      have hex1 : ∀ γ : {x // x ∈ C1}, ∃ p : {x // x ∈ Bα_out} × Bool,
          ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ (if p.2 then vt else vo) ∈ E.1 := fun γ => by
        obtain ⟨u, hu, b, E, hcE, huE, hbE⟩ := (mem_filter.mp γ.2).2
        exact ⟨(⟨u, hu⟩, b), E, hcE, huE, hbE⟩
      choose f E1 hEc1 hEu1 hEb1 using hex1
      have hinj1 : Function.Injective f := by
        intro γ₁ γ₂ heq; by_contra hne
        have hEne : (E1 γ₁).1 ≠ (E1 γ₂).1 := fun e =>
          hne (Subtype.ext ((hEc1 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc1 γ₂)))
        let z := if (f γ₁).2 then vt else vo
        have hzT : z ∈ T := by dsimp only [z]; cases (f γ₁).2 <;> rw [hT3'] <;> simp
        have huz : (f γ₁).1.1 ≠ z := fun h => hBα_out_notT (f γ₁).1.1 (f γ₁).1.2 (h ▸ hzT)
        have hsub : ({(f γ₁).1.1, z} : Finset (Fin n)) ⊆ (E1 γ₁).1 ∩ (E1 γ₂).1 :=
          insert_subset (mem_inter.mpr ⟨hEu1 γ₁, by rw [heq]; exact hEu1 γ₂⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEb1 γ₁, by dsimp only [z]; rw [heq]; exact hEb1 γ₂⟩))
        have hle := (card_le_card hsub).trans
          (linear (E1 γ₁).1 (erase_subset _ _ (E1 γ₁).2) (E1 γ₂).1 (erase_subset _ _ (E1 γ₂).2) hEne)
        rw [card_pair huz] at hle; omega
      have hC1_le : C1.card ≤ 4 := by
        have hc1 := Fintype.card_le_of_injective f hinj1
        simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hc1
        rw [hBα_out_card] at hc1; omega
      have hC2_le : C2.card ≤ 6 := by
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
          have hsub : ({(g γ₁).1.1, (g γ₁).2.1} : Finset (Fin n)) ⊆ (E2 γ₁).1 ∩ (E2 γ₂).1 :=
            insert_subset (mem_inter.mpr ⟨hEu2 γ₁, by rw [heq]; exact hEu2 γ₂⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEw2 γ₁, by rw [heq]; exact hEw2 γ₂⟩))
          have hle := (card_le_card hsub).trans
            (linear (E2 γ₁).1 (erase_subset _ _ (E2 γ₁).2) (E2 γ₂).1 (erase_subset _ _ (E2 γ₂).2) hEne)
          rw [card_pair huw] at hle; omega
        have hc2 := Fintype.card_le_of_injective g hinj2
        simp only [Fintype.card_prod, Fintype.card_coe] at hc2
        rw [hBα_out_card, hVR_card] at hc2; omega
      have hCopp_card : Copp.card = C1.card + C2.card := by
        have hcs := card_sdiff_add_card_eq_card (filter_subset (fun γ =>
          ∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vt else vo) ∈ E.1) Copp)
        change C2.card + C1.card = Copp.card at hcs; omega
      have hC1_eq4 : C1.card = 4 := by omega
      have hcard_eq : Fintype.card {x // x ∈ C1} = Fintype.card ({x // x ∈ Bα_out} × Bool) := by
        simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hC1_eq4, hBα_out_card]
      have hfsurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj1, hcard_eq⟩ |>.2
      refine ⟨Bα, hcBα, hviBα, fun u hu => ?_⟩
      obtain ⟨γ, hγf⟩ := hfsurj (⟨u, hu⟩, true)
      have huE : u ∈ (E1 γ).1 := by have := hEu1 γ; rw [hγf] at this; exact this
      have hvtE : vt ∈ (E1 γ).1 := by have := hEb1 γ; rw [hγf] at this; exact this
      exact ⟨E1 γ, (hEc1 γ).symm ▸ (mem_filter.mp γ.2).1, huE, hvtE⟩
    -- Now count vertices in `V_two = ⋃_{α ∈ TwoSi} (Bα \ {vi})`:
    -- Pairwise disjoint (card `2 * TwoSi.card`), and contained in `V_vt = ⋃_{E ∈ E_vt} (E \ {vt})`,
    -- where `E_vt = {E ∈ K' | vt ∈ E ∧ c E ∈ Copp}` has card `<= |S_vt| + |S_vt_vo|` (so `V_vt.card <= 2 * (|S_vt| + |S_vt_vo|)`).
    choose B_of hBc hBvi hBconn using hexB
    let E_vt : Finset (Finset (Fin n)) := K'.filter fun E => vt ∈ E ∧ ∃ h : E ∈ K', c ⟨E, h⟩ ∈ Copp
    have hEvt_le : E_vt.card ≤ (Aset K' T c vt).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {vt, vo}).card := by
      have hcol_inj : ∀ E₁ ∈ E_vt, ∀ E₂ ∈ E_vt, (∃ h1 : E₁ ∈ K', ∃ h2 : E₂ ∈ K', c ⟨E₁, h1⟩ = c ⟨E₂, h2⟩) → E₁ = E₂ := by
        intro E₁ h1 E₂ h2 ⟨h1K, h2K, hceq⟩; by_contra hne
        exact hc ⟨E₁, h1K⟩ ⟨E₂, h2K⟩ (fun e => hne (congrArg Subtype.val e))
          ⟨vt, mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩⟩ hceq
      have hmap : ∀ E : {A // A ∈ E_vt}, ∃ γ ∈ Aset K' T c vt ∪ (univ.filter fun γ : Fin 18 => H K' T c γ = {vt, vo}),
          ∃ h : E.1 ∈ K', c ⟨E.1, h⟩ = γ := fun E => by
        obtain ⟨hEK', hvtE, _, hγCopp⟩ := mem_filter.mp E.2
        let γ := c ⟨E.1, hEK'⟩
        have hγ_not_vi : vi ∉ H K' T c γ := fun h => (mem_filter.mp hγCopp).2 (mem_filter.mp h).2
        have hvt_H : vt ∈ H K' T c γ := mem_filter.mpr ⟨hvtT, mem_filter.mpr ⟨mem_univ _, ⟨E.1, hEK'⟩, hvtE, rfl⟩⟩
        have hsub : H K' T c γ ⊆ {vt, vo} := fun w hw => by
          have hwT := (mem_filter.mp hw).1; rw [hT3', mem_insert, mem_insert, mem_singleton] at hwT
          rcases hwT with rfl | rfl | rfl
          · exact (hγ_not_vi hw).elim
          · simp
          · simp
        by_cases hvoH : vo ∈ H K' T c γ
        · exact ⟨γ, mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Subset.antisymm hsub (insert_subset hvt_H (singleton_subset_iff.mpr hvoH))⟩), hEK', rfl⟩
        · refine ⟨γ, mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.mpr hvt_H)⟩), hEK', rfl⟩
          have hw' := hsub hw; simp only [mem_insert, mem_singleton] at hw'
          rcases hw' with rfl | rfl; simp; exact (hvoH hw).elim
      choose g hgmem hgK hgc using hmap
      have hginj : Function.Injective (fun E : {A // A ∈ E_vt} => (⟨g E, hgmem E⟩ : {x // x ∈ Aset K' T c vt ∪ (univ.filter fun γ : Fin 18 => H K' T c γ = {vt, vo})})) := by
        intro E₁ E₂ heq
        have hgeq : g E₁ = g E₂ := congrArg Subtype.val heq
        exact Subtype.ext (hcol_inj E₁.1 E₁.2 E₂.1 E₂.2 ⟨hgK E₁, hgK E₂, (hgc E₁).trans (hgeq.trans (hgc E₂).symm)⟩)
      have hle := Fintype.card_le_of_injective _ hginj
      simp only [Fintype.card_coe] at hle
      exact hle.trans (card_union_le _ _)
    let V_two := TwoSi.attach.biUnion (fun α => (B_of α.1 α.2).1.erase vi)
    have hpw_two : (TwoSi.attach : Set {α // α ∈ TwoSi}).PairwiseDisjoint (fun α => (B_of α.1 α.2).1.erase vi) := by
      intro α₁ _ α₂ _ hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hBne : (B_of α₁.1 α₁.2).1 ≠ (B_of α₂.1 α₂.2).1 := fun e =>
        hne (Subtype.ext ((hBc α₁.1 α₁.2).symm.trans (by rw [Subtype.ext e]; exact hBc α₂.1 α₂.2)))
      have hsub : ({vi, w} : Finset (Fin n)) ⊆ (B_of α₁.1 α₁.2).1 ∩ (B_of α₂.1 α₂.2).1 :=
        insert_subset (mem_inter.mpr ⟨hBvi α₁.1 α₁.2, hBvi α₂.1 α₂.2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans
        (linear _ (erase_subset _ _ (B_of α₁.1 α₁.2).2) _ (erase_subset _ _ (B_of α₂.1 α₂.2).2) hBne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
    have hVtwo_card : V_two.card = 2 * TwoSi.card := by
      dsimp only [V_two]; rw [card_biUnion hpw_two]
      calc ∑ α ∈ TwoSi.attach, ((B_of α.1 α.2).1.erase vi).card = ∑ _α ∈ TwoSi.attach, 2 :=
            sum_congr rfl fun α _ => by rw [card_erase_of_mem (hBvi α.1 α.2), unif _ (erase_subset _ _ (B_of α.1 α.2).2)]
        _ = 2 * TwoSi.card := by rw [sum_const, card_attach, smul_eq_mul, mul_comm]
    have hVtwo_sub : V_two ⊆ E_vt.biUnion (fun E => E.erase vt) := by
      intro w hw
      obtain ⟨α, _, hwB⟩ := mem_biUnion.mp hw
      obtain ⟨E, hECopp, hwE, hvtE⟩ := hBconn α.1 α.2 w hwB
      have hw_ne_vt : w ≠ vt := fun h => by
        have hsub : ({vi, vt} : Finset (Fin n)) ⊆ (B_of α.1 α.2).1 ∩ T :=
          insert_subset (mem_inter.mpr ⟨hBvi α.1 α.2, hviT⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hwB).2, hvtT⟩))
        have hle := (card_le_card hsub).trans
          (linear _ (erase_subset _ _ (B_of α.1 α.2).2) T hTK (mem_erase.mp (B_of α.1 α.2).2).1)
        rw [card_pair hit] at hle; omega
      exact mem_biUnion.mpr ⟨E.1, mem_filter.mpr ⟨E.2, hvtE, E.2, hECopp⟩, mem_erase.mpr ⟨hw_ne_vt, hwE⟩⟩
    have hVvt_le : (E_vt.biUnion (fun E => E.erase vt)).card ≤ 2 * E_vt.card := by
      calc _ ≤ ∑ E ∈ E_vt, (E.erase vt).card := card_biUnion_le
        _ = ∑ _E ∈ E_vt, 2 := sum_congr rfl fun E hE => by
              rw [card_erase_of_mem (mem_filter.mp hE).2.1, unif E (erase_subset _ _ (mem_filter.mp hE).1)]
        _ = 2 * E_vt.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hle := (card_le_card hVtwo_sub).trans hVvt_le
    rw [hVtwo_card] at hle
    change TwoSi.card ≤ (Aset K' T c vt).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {vt, vo}).card
    omega
  have h1 := hside hij hik hjk hT3
  have h2 := hside hik hij hjk.symm (hT3.trans triple_swap23)
  have heq_p : (univ.filter fun γ : Fin 18 => H K' T c γ = {vk, vj}) = Sjk := by
    ext γ; simp only [Sjk, mem_filter, mem_univ, true_and, pair_swap]
  rw [heq_p] at h2
  exact le_min h1 h2

/-- **Min-Degree-Sum `D9` Neighbor Lower Bound**:
If `T = {v0, v1, v2}` minimizes `∑ v ∈ T, deg_K(v)` in a `3`-uniform linear hypergraph `K` with `deg_K <= 9`,
then for each `i`, letting `in_T = |{j | deg_K(vj) = 9}|` and `target = deg_K(vj) + deg_K(vk)`:
- if `18 <= target`, then `in_T + 2 * (deg_K(vi) - 1) <= |D9(K)|`;
- if `target = 17`, then `in_T + (deg_K(vi) - 1) <= |D9(K)|`. -/
private lemma min_deg_sum_d9_lb {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg9 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 9)
    (hmin : ∀ B ∈ K, ∑ v ∈ T, (K.filter fun E => v ∈ E).card ≤ ∑ v ∈ B, (K.filter fun E => v ∈ E).card)
    {vi vj vk : Fin n} (hij : vi ≠ vj) (hik : vi ≠ vk) (hjk : vj ≠ vk)
    (hT3 : T = {vi, vj, vk}) :
    let D9 := (univ : Finset (Fin n)).filter fun v => (K.filter fun E => v ∈ E).card = 9
    let ui := (K.filter fun E => vi ∈ E).card - 1
    let uj := (K.filter fun E => vj ∈ E).card - 1
    let uk := (K.filter fun E => vk ∈ E).card - 1
    let inT := (if ui = 8 then 1 else 0) + (if uj = 8 then 1 else 0) + (if uk = 8 then 1 else 0)
    (18 ≤ (uj + 1) + (uk + 1) → inT + 2 * ui ≤ D9.card) ∧
    (17 ≤ (uj + 1) + (uk + 1) → inT + ui ≤ D9.card) := by
  intro D9 ui uj uk inT
  have hdi_pos : 1 ≤ (K.filter fun E => vi ∈ E).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hT3 ▸ by simp⟩⟩
  have hdj_pos : 1 ≤ (K.filter fun E => vj ∈ E).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hT3 ▸ by simp⟩⟩
  have hdk_pos : 1 ≤ (K.filter fun E => vk ∈ E).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hT3 ▸ by simp⟩⟩
  have hsumT : ∑ v ∈ T, (K.filter fun E => v ∈ E).card = (ui + 1) + (uj + 1) + (uk + 1) := by
    rw [hT3, sum_insert (by simp [hij, hik]), sum_pair hjk]; dsimp only [ui, uj, uk]; omega
  let S := (K.erase T).filter fun B => vi ∈ B
  have hS_card : S.card = ui := by
    have heq : S = (K.filter fun B => vi ∈ B).erase T := by
      ext B; simp only [S, mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hT3 ▸ by simp⟩)]
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase vi) := by
    intro B₁ h1 B₂ h2 hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hsub : ({vi, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
    have hle := (card_le_card hsub).trans (linear B₁ (erase_subset _ _ (mem_filter.mp h1).1)
      B₂ (erase_subset _ _ (mem_filter.mp h2).1) hne)
    rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
  have hdisj_T : Disjoint (S.biUnion fun B => B.erase vi) T := by
    refine disjoint_left.mpr fun w hwS hwT => ?_
    obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hwS
    have hBK' := (mem_filter.mp hBS).1
    have hsub : ({vi, w} : Finset (Fin n)) ⊆ B ∩ T :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp hBS).2, hT3 ▸ by simp⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwB).2, hwT⟩))
    have hle := (card_le_card hsub).trans (linear B (erase_subset _ _ hBK') T hTK (mem_erase.mp hBK').1)
    rw [card_pair (mem_erase.mp hwB).1.symm] at hle; omega
  have hTD9_card : (T ∩ D9).card = inT := by
    have heq : T ∩ D9 = T.filter (fun v => (K.filter fun E => v ∈ E).card = 9) := by
      ext v; simp only [D9, mem_inter, mem_filter, mem_univ, true_and]
    rw [heq, hT3, filter_insert, filter_insert, filter_singleton]
    have h1 : ((K.filter fun E => vi ∈ E).card = 9) ↔ ui = 8 := by dsimp only [ui]; omega
    have h2 : ((K.filter fun E => vj ∈ E).card = 9) ↔ uj = 8 := by dsimp only [uj]; omega
    have h3 : ((K.filter fun E => vk ∈ E).card = 9) ↔ uk = 8 := by dsimp only [uk]; omega
    dsimp only [inT]
    by_cases c1 : ui = 8 <;> by_cases c2 : uj = 8 <;> by_cases c3 : uk = 8 <;>
      simp [h1, h2, h3, c1, c2, c3, hij, hik, hjk]
  constructor
  · intro h18
    have hsub : (S.biUnion fun B => B.erase vi) ⊆ D9 := by
      intro w hw
      obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hw
      have hBK := erase_subset _ _ (mem_filter.mp hBS).1
      have hviB := (mem_filter.mp hBS).2
      have hBge := hmin B hBK
      rw [hsumT, ← add_sum_erase B _ hviB, ← add_sum_erase (B.erase vi) _ hwB] at hBge
      have h1_other : ((B.erase vi).erase w).card = 1 := by
        rw [card_erase_of_mem hwB, card_erase_of_mem hviB, unif B hBK]
      obtain ⟨z, hz_eq⟩ := card_eq_one.mp h1_other
      rw [hz_eq, sum_singleton] at hBge
      have hz9 := hdeg9 z; have hw9 := hdeg9 w
      exact mem_filter.mpr ⟨mem_univ w, by dsimp only [ui] at hBge; omega⟩
    have hcard_bi : (S.biUnion fun B => B.erase vi).card = 2 * ui := by
      rw [card_biUnion hpw]
      calc ∑ B ∈ S, (B.erase vi).card = ∑ _B ∈ S, 2 := sum_congr rfl fun B hB => by
            rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (erase_subset _ _ (mem_filter.mp hB).1)]
        _ = 2 * ui := by rw [sum_const, smul_eq_mul, hS_card, mul_comm]
    have hle := card_le_card (union_subset hsub (inter_subset_right (s₁ := T)))
    rw [card_union_of_disjoint (hdisj_T.mono_right inter_subset_left), hcard_bi, hTD9_card] at hle; omega
  · intro h17
    have hexw : ∀ B : {A // A ∈ S}, ∃ w ∈ B.1.erase vi, w ∈ D9 := fun B => by
      have hBK := erase_subset _ _ (mem_filter.mp B.2).1
      have hviB := (mem_filter.mp B.2).2
      have h2 : (B.1.erase vi).card = 2 := by rw [card_erase_of_mem hviB, unif B.1 hBK]
      obtain ⟨w1, w2, hw12, hBeq⟩ := card_eq_two.mp h2
      have hBge := hmin B.1 hBK
      rw [hsumT, ← add_sum_erase B.1 _ hviB, hBeq, sum_pair hw12] at hBge
      have h91 := hdeg9 w1; have h92 := hdeg9 w2
      by_cases h1 : (K.filter fun E => w1 ∈ E).card = 9
      · exact ⟨w1, hBeq ▸ by simp, mem_filter.mpr ⟨mem_univ w1, h1⟩⟩
      · exact ⟨w2, hBeq ▸ by simp, mem_filter.mpr ⟨mem_univ w2, by dsimp only [ui] at hBge; omega⟩⟩
    choose w_of hwB hwD using hexw
    let OutD := S.attach.image w_of
    have hOut_card : OutD.card = ui := by
      have hinj : Function.Injective w_of := fun B₁ B₂ heq => by
        by_contra hne
        exact disjoint_left.mp (hpw B₁.2 B₂.2 (fun e => hne (Subtype.ext e))) (hwB B₁) (heq ▸ hwB B₂)
      dsimp only [OutD]; rw [card_image_of_injective _ hinj, card_attach, hS_card]
    have hOut_subD : OutD ⊆ D9 := fun w hw => by obtain ⟨B, _, rfl⟩ := mem_image.mp hw; exact hwD B
    have hOut_disjT : Disjoint OutD (T ∩ D9) :=
      (hdisj_T.mono_left (fun w hw => by obtain ⟨B, _, rfl⟩ := mem_image.mp hw; exact mem_biUnion.mpr ⟨B.1, B.2, hwB B⟩)).mono_right inter_subset_left
    have hle := card_le_card (union_subset hOut_subD (inter_subset_right (s₁ := T)))
    rw [card_union_of_disjoint hOut_disjT, hOut_card, hTD9_card] at hle; omega

/-- Decidable verifier for `Fin 18`, `deg <= 9`, `|D9(K)| <= 6`, `|K| <= 48` (`0` obstructions). -/
private def checkN18_d8_d9le6_48 : Bool :=
  (List.range 9).all fun a0 =>
    (List.range 9).all fun a1 =>
      if a1 < a0 then true else
      (List.range 9).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 18 < c1 then true else
        (List.range 9).all fun c3 =>
          if 18 < c1 + c3 then true else
          if 8 < a2 + c3 then true else
          let c2 := 18 - c1 - c3
          let D := 36 - c1 + c3
          if (List.range 9).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 3 * 48 < m * (D + 4) then true else false) then true else
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              let u0 := a0 + x01 + x02 + c3
              let u1 := a1 + x01 + x12 + c3
              let u2 := a2 + x02 + x12 + c3
              if 8 < u0 then true else
              if 8 < u1 then true else
              if 8 < u2 then true else
              let inT := (if u0 == 8 then 1 else 0) + (if u1 == 8 then 1 else 0) + (if u2 == 8 then 1 else 0)
              let lb0 := if 18 <= (u1 + 1) + (u2 + 1) then inT + 2 * u0 else if 17 <= (u1 + 1) + (u2 + 1) then inT + u0 else inT
              let lb1 := if 18 <= (u0 + 1) + (u2 + 1) then inT + 2 * u1 else if 17 <= (u0 + 1) + (u2 + 1) then inT + u1 else inT
              let lb2 := if 18 <= (u0 + 1) + (u1 + 1) then inT + 2 * u2 else if 17 <= (u0 + 1) + (u1 + 1) then inT + u2 else inT
              if 6 < lb0 then true else
              if 6 < lb1 then true else
              if 6 < lb2 then true else
              let m0 := max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6))
              let m1 := max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6))
              let m2 := max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6))
              let ex0 := if m0 == 2 then a0 - min (a1 + x12) (a2 + x12) else 0
              let ex1 := if m1 == 2 then a1 - min (a0 + x02) (a2 + x02) else 0
              let ex2 := if m2 == 2 then a2 - min (a0 + x01) (a1 + x01) else 0
              let lb :=
                a0 * m0 + ex0 + a1 * m1 + ex1 + a2 * m2 + ex2 +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              48 < lb

set_option maxHeartbeats 4000000 in
private theorem checkN18_d8_d9le6_48_ok : checkN18_d8_d9le6_48 = true := by decide +kernel

set_option maxHeartbeats 800000 in
private lemma checkN18_d8_d9le6_48_sound (hok : checkN18_d8_d9le6_48 = true)
    {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 18)
    (h4 : a0 + x01 + x02 + c3 ≤ 8)
    (h5 : a1 + x01 + x12 + c3 ≤ 8)
    (h6 : a2 + x02 + x12 + c3 ≤ 8)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 9)
    (hm3 : 36 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hm4 : m * (36 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * 48)
    (hd9_0 :
      let u0 := a0 + x01 + x02 + c3; let u1 := a1 + x01 + x12 + c3; let u2 := a2 + x02 + x12 + c3
      let inT := (if u0 = 8 then 1 else 0) + (if u1 = 8 then 1 else 0) + (if u2 = 8 then 1 else 0)
      (18 ≤ (u1 + 1) + (u2 + 1) → inT + 2 * u0 ≤ 6) ∧ (17 ≤ (u1 + 1) + (u2 + 1) → inT + u0 ≤ 6))
    (hd9_1 :
      let u0 := a0 + x01 + x02 + c3; let u1 := a1 + x01 + x12 + c3; let u2 := a2 + x02 + x12 + c3
      let inT := (if u0 = 8 then 1 else 0) + (if u1 = 8 then 1 else 0) + (if u2 = 8 then 1 else 0)
      (18 ≤ (u0 + 1) + (u2 + 1) → inT + 2 * u1 ≤ 6) ∧ (17 ≤ (u0 + 1) + (u2 + 1) → inT + u1 ≤ 6))
    (hd9_2 :
      let u0 := a0 + x01 + x02 + c3; let u1 := a1 + x01 + x12 + c3; let u2 := a2 + x02 + x12 + c3
      let inT := (if u0 = 8 then 1 else 0) + (if u1 = 8 then 1 else 0) + (if u2 = 8 then 1 else 0)
      (18 ≤ (u0 + 1) + (u1 + 1) → inT + 2 * u2 ≤ 6) ∧ (17 ≤ (u0 + 1) + (u1 + 1) → inT + u2 ≤ 6))
    (hlb :
      let m0 := max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6))
      let m1 := max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6))
      let m2 := max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6))
      let ex0 := if m0 = 2 then a0 - min (a1 + x12) (a2 + x12) else 0
      let ex1 := if m1 = 2 then a1 - min (a0 + x02) (a2 + x02) else 0
      let ex2 := if m2 = 2 then a2 - min (a0 + x01) (a1 + x01) else 0
      a0 * m0 + ex0 + a1 * m1 + ex1 + a2 * m2 + ex2 +
      x01 * max 2 ((a2 + 4) / 3) + x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ 48) : False := by
  dsimp only [checkN18_d8_d9le6_48] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  have hm_fail : ¬ (∀ x < 9,
      (if 3 * (x + 1) < 36 - (a0 + a1 + a2) + c3 + 3 then true else
       if (x + 1) * (x + 1) + 3 * 48 < (x + 1) * (36 - (a0 + a1 + a2) + c3 + 4) then true else false) = true) := by
    intro hall
    have hme := hall (m - 1) (by omega)
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq, if_neg (by omega), if_neg (by omega)] at hme
    exact Bool.false_ne_true hme
  rw [if_neg hm_fail] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : 18 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12] at hs4
  dsimp only at hs4 hd9_0 hd9_1 hd9_2 hlb
  have hinT_eq : ((if (a0 + x01 + x02 + c3 == 8) = true then 1 else 0) +
      (if (a1 + x01 + x12 + c3 == 8) = true then 1 else 0) +
      (if (a2 + x02 + x12 + c3 == 8) = true then 1 else 0)) =
      ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) +
       (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0)) := by simp [beq_iff_eq]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hinT_eq] at hs4
  have hnlb0 : ¬ (6 < if 18 ≤ a1 + x01 + x12 + c3 + 1 + (a2 + x02 + x12 + c3 + 1) then
      ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0)) + 2 * (a0 + x01 + x02 + c3)
      else if 17 ≤ a1 + x01 + x12 + c3 + 1 + (a2 + x02 + x12 + c3 + 1) then
      ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0)) + (a0 + x01 + x02 + c3)
      else ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0))) := by
    by_cases h18 : 18 ≤ a1 + x01 + x12 + c3 + 1 + (a2 + x02 + x12 + c3 + 1)
    · rw [if_pos h18]; have := hd9_0.1 h18; omega
    · rw [if_neg h18]
      by_cases h17 : 17 ≤ a1 + x01 + x12 + c3 + 1 + (a2 + x02 + x12 + c3 + 1)
      · rw [if_pos h17]; have := hd9_0.2 h17; omega
      · rw [if_neg h17]; split_ifs <;> omega
  have hnlb1 : ¬ (6 < if 18 ≤ a0 + x01 + x02 + c3 + 1 + (a2 + x02 + x12 + c3 + 1) then
      ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0)) + 2 * (a1 + x01 + x12 + c3)
      else if 17 ≤ a0 + x01 + x02 + c3 + 1 + (a2 + x02 + x12 + c3 + 1) then
      ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0)) + (a1 + x01 + x12 + c3)
      else ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0))) := by
    by_cases h18 : 18 ≤ a0 + x01 + x02 + c3 + 1 + (a2 + x02 + x12 + c3 + 1)
    · rw [if_pos h18]; have := hd9_1.1 h18; omega
    · rw [if_neg h18]
      by_cases h17 : 17 ≤ a0 + x01 + x02 + c3 + 1 + (a2 + x02 + x12 + c3 + 1)
      · rw [if_pos h17]; have := hd9_1.2 h17; omega
      · rw [if_neg h17]; split_ifs <;> omega
  have hnlb2 : ¬ (6 < if 18 ≤ a0 + x01 + x02 + c3 + 1 + (a1 + x01 + x12 + c3 + 1) then
      ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0)) + 2 * (a2 + x02 + x12 + c3)
      else if 17 ≤ a0 + x01 + x02 + c3 + 1 + (a1 + x01 + x12 + c3 + 1) then
      ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0)) + (a2 + x02 + x12 + c3)
      else ((if a0 + x01 + x02 + c3 = 8 then 1 else 0) + (if a1 + x01 + x12 + c3 = 8 then 1 else 0) +
       (if a2 + x02 + x12 + c3 = 8 then 1 else 0))) := by
    by_cases h18 : 18 ≤ a0 + x01 + x02 + c3 + 1 + (a1 + x01 + x12 + c3 + 1)
    · rw [if_pos h18]; have := hd9_2.1 h18; omega
    · rw [if_neg h18]
      by_cases h17 : 17 ≤ a0 + x01 + x02 + c3 + 1 + (a1 + x01 + x12 + c3 + 1)
      · rw [if_pos h17]; have := hd9_2.2 h17; omega
      · rw [if_neg h17]; split_ifs <;> omega
  rw [if_neg hnlb0, if_neg hnlb1, if_neg hnlb2] at hs4
  simp only [decide_eq_true_eq, beq_iff_eq] at hs4
  omega

set_option maxHeartbeats 2400000 in
/-- Base `Fin 18` closure for `|K| <= 48`, `deg <= 9`, `|D9(K)| <= 6` (`0` obstructions). -/
private theorem close_k18_le48_deg9_d9_le6 {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 48 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 9) →
      ((univ : Finset (Fin n)).filter fun v => (K.filter fun B => v ∈ B).card = 9).card ≤ 6 →
      ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle48 hKle unif linear hdeg9 hD9
    by_cases hlt : K.card ≤ M_cap
    · exact ih K (by omega) hlt unif linear hdeg9 hD9
    have hKeq : K.card = M_cap + 1 := by omega
    have hKne : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨T, hTK, hTmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter fun E => v ∈ E).card) hKne
    let K' := K.erase T
    have hK'_card : K'.card ≤ M_cap := by dsimp only [K']; rw [card_erase_of_mem hTK]; omega
    have hD9' : ((univ : Finset (Fin n)).filter fun v => (K'.filter fun B => v ∈ B).card = 9).card ≤ 6 := by
      refine (card_le_card fun v hv => ?_).trans hD9
      have h9 := (mem_filter.mp hv).2
      have hle1 : (K'.filter fun B => v ∈ B).card ≤ (K.filter fun B => v ∈ B).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have hle2 := hdeg9 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    obtain ⟨c, hc⟩ := ih K' (by omega) hK'_card
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      (fun v => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg9 v))
      hD9'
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
    have hpb := k18_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h18_eq, hU0_eq, hU1_eq, hU2_eq, hclass, hsum_M, hlb_S0, hlb_S1, hlb_S2, hlb_S01, hlb_S02, hlb_S12, hlb_C3, _⟩
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}
    let S02 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}
    let S12 := univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}
    let C3 := univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}
    have hU_eq_deg : ∀ v ∈ T, (U K' c v).card = (K.filter fun B => v ∈ B).card - 1 := fun v hv => by
      rw [U_card_eq hc v]
      have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
        ext B; simp only [K', mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv⟩)]
    have hd0 : S0.card + S01.card + S02.card + C3.card ≤ 8 := by rw [← hU0_eq, hU_eq_deg v0 hv0T]; have := hdeg9 v0; omega
    have hd1 : S1.card + S01.card + S12.card + C3.card ≤ 8 := by rw [← hU1_eq, hU_eq_deg v1 hv1T]; have := hdeg9 v1; omega
    have hd2 : S2.card + S02.card + S12.card + C3.card ≤ 8 := by rw [← hU2_eq, hU_eq_deg v2 hv2T]; have := hdeg9 v2; omega
    -- `m`-inequality (same as `close_k18_le45`, with `m <= 9`)!
    have hsumT_eq : ∑ v ∈ T, (K.filter fun B => v ∈ B).card =
        36 - (S0.card + S1.card + S2.card) + C3.card + 3 := by
      rw [hT3, sum_insert (by simp [hv01, hv02]), sum_pair hv12]
      have h0p : 1 ≤ (K.filter fun B => v0 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0T⟩⟩
      have h1p : 1 ≤ (K.filter fun B => v1 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv1T⟩⟩
      have h2p : 1 ≤ (K.filter fun B => v2 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv2T⟩⟩
      have he0 := hU_eq_deg v0 hv0T; have he1 := hU_eq_deg v1 hv1T; have he2 := hU_eq_deg v2 hv2T
      change S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 18 at h18_eq
      change (U K' c v0).card = S0.card + S01.card + S02.card + C3.card at hU0_eq
      change (U K' c v1).card = S1.card + S01.card + S12.card + C3.card at hU1_eq
      change (U K' c v2).card = S2.card + S02.card + S12.card + C3.card at hU2_eq
      omega
    obtain ⟨v_max, _, hvmax_ge⟩ := exists_max_image (univ : Finset (Fin n)) (fun v => (K.filter fun B => v ∈ B).card)
      ⟨v0, mem_univ v0⟩
    let m := (K.filter fun B => v_max ∈ B).card
    have hm1 : 1 ≤ m := by
      have h1 : 1 ≤ (K.filter fun B => v0 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0T⟩⟩
      exact h1.trans (hvmax_ge v0 (mem_univ v0))
    have hm2 : m ≤ 9 := hdeg9 v_max
    have hm3 : 36 - (S0.card + S1.card + S2.card) + C3.card + 3 ≤ 3 * m := by
      rw [← hsumT_eq, hT3, sum_insert (by simp [hv01, hv02]), sum_pair hv12]
      have h0 := hvmax_ge v0 (mem_univ v0); have h1 := hvmax_ge v1 (mem_univ v1); have h2 := hvmax_ge v2 (mem_univ v2)
      omega
    have hm4 : m * (36 - (S0.card + S1.card + S2.card) + C3.card + 4) ≤ m * m + 3 * 48 := by
      let Smax := K.filter fun B => v_max ∈ B
      have h1 : m * (36 - (S0.card + S1.card + S2.card) + C3.card + 3) ≤
          ∑ B ∈ Smax, ∑ v ∈ B, (K.filter fun E => v ∈ E).card := by
        calc _ = ∑ _B ∈ Smax, (36 - (S0.card + S1.card + S2.card) + C3.card + 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum fun B hB => hsumT_eq ▸ hTmin B (mem_filter.mp hB).1
      have h2 : ∑ B ∈ Smax, ∑ v ∈ B, (K.filter fun E => v ∈ E).card =
          m * m + ∑ B ∈ Smax, ∑ v ∈ B.erase v_max, (K.filter fun E => v ∈ E).card := by
        have hsp : ∑ B ∈ Smax, ∑ v ∈ B, (K.filter fun E => v ∈ E).card =
            ∑ B ∈ Smax, (m + ∑ v ∈ B.erase v_max, (K.filter fun E => v ∈ E).card) :=
          sum_congr rfl fun B hB => by rw [← add_sum_erase B _ (mem_filter.mp hB).2]
        rw [hsp, sum_add_distrib, sum_const, smul_eq_mul]
      have hpw_max : (Smax : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v_max) := by
        intro B₁ h1 B₂ h2 hne; refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hsub : ({v_max, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
        have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
      let Nmax := Smax.biUnion (fun B => B.erase v_max)
      have h3 : ∑ B ∈ Smax, ∑ v ∈ B.erase v_max, (K.filter fun E => v ∈ E).card =
          ∑ v ∈ Nmax, (K.filter fun E => v ∈ E).card := (sum_biUnion hpw_max).symm
      have h4 : (∑ v ∈ Nmax, (K.filter fun E => v ∈ E).card) + m ≤ 3 * K.card := by
        have hv_notN : v_max ∉ Nmax := fun h => by
          obtain ⟨B, _, hvB⟩ := mem_biUnion.mp h; exact (mem_erase.mp hvB).1 rfl
        have hsub_u : insert v_max Nmax ⊆ univ := subset_univ _
        have hsum_all : ∑ v : Fin n, (K.filter fun E => v ∈ E).card = 3 * K.card := by
          calc ∑ v : Fin n, (K.filter fun E => v ∈ E).card
              = ∑ v : Fin n, ∑ E ∈ K, if v ∈ E then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
            _ = ∑ E ∈ K, ∑ v : Fin n, if v ∈ E then 1 else 0 := sum_comm
            _ = ∑ E ∈ K, E.card := sum_congr rfl fun E _ => by rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
            _ = ∑ _E ∈ K, 3 := sum_congr rfl unif
            _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hle := sum_le_sum_of_subset (f := fun v => (K.filter fun E => v ∈ E).card) hsub_u
        rw [sum_insert hv_notN, hsum_all] at hle; omega
      have hring : m * (36 - (S0.card + S1.card + S2.card) + C3.card + 4) =
          m * (36 - (S0.card + S1.card + S2.card) + C3.card + 3) + m := by ring
      omega
    -- Min-degree-sum `D9` neighbor lower bounds on `v0, v1, v2`!
    have hd9_v0 := min_deg_sum_d9_lb hTK unif linear hdeg9 hTmin hv01 hv02 hv12 hT3
    have hd9_v1 := min_deg_sum_d9_lb hTK unif linear hdeg9 hTmin hv01.symm hv12 hv02 (hT3.trans triple_swap12)
    have hd9_v2 := min_deg_sum_d9_lb hTK unif linear hdeg9 hTmin hv02.symm hv12.symm hv01 (hT3.trans triple_rot2)
    have he0 : (K.filter fun E => v0 ∈ E).card - 1 = S0.card + S01.card + S02.card + C3.card := by
      rw [← hU_eq_deg v0 hv0T]; exact hU0_eq
    have he1 : (K.filter fun E => v1 ∈ E).card - 1 = S1.card + S01.card + S12.card + C3.card := by
      rw [← hU_eq_deg v1 hv1T]; exact hU1_eq
    have he2 : (K.filter fun E => v2 ∈ E).card - 1 = S2.card + S02.card + S12.card + C3.card := by
      rw [← hU_eq_deg v2 hv2T]; exact hU2_eq
    have hd9_0' :
        let u0 := S0.card + S01.card + S02.card + C3.card
        let u1 := S1.card + S01.card + S12.card + C3.card
        let u2 := S2.card + S02.card + S12.card + C3.card
        let inT := (if u0 = 8 then 1 else 0) + (if u1 = 8 then 1 else 0) + (if u2 = 8 then 1 else 0)
        (18 ≤ (u1 + 1) + (u2 + 1) → inT + 2 * u0 ≤ 6) ∧ (17 ≤ (u1 + 1) + (u2 + 1) → inT + u0 ≤ 6) := by
      dsimp only at hd9_v0 ⊢; rw [he0, he1, he2] at hd9_v0
      exact ⟨fun h => (hd9_v0.1 h).trans hD9, fun h => (hd9_v0.2 h).trans hD9⟩
    have hd9_1' :
        let u0 := S0.card + S01.card + S02.card + C3.card
        let u1 := S1.card + S01.card + S12.card + C3.card
        let u2 := S2.card + S02.card + S12.card + C3.card
        let inT := (if u0 = 8 then 1 else 0) + (if u1 = 8 then 1 else 0) + (if u2 = 8 then 1 else 0)
        (18 ≤ (u0 + 1) + (u2 + 1) → inT + 2 * u1 ≤ 6) ∧ (17 ≤ (u0 + 1) + (u2 + 1) → inT + u1 ≤ 6) := by
      dsimp only at hd9_v1 ⊢; rw [he0, he1, he2] at hd9_v1
      exact ⟨fun h => by have := (hd9_v1.1 h).trans hD9; omega, fun h => by have := (hd9_v1.2 h).trans hD9; omega⟩
    have hd9_2' :
        let u0 := S0.card + S01.card + S02.card + C3.card
        let u1 := S1.card + S01.card + S12.card + C3.card
        let u2 := S2.card + S02.card + S12.card + C3.card
        let inT := (if u0 = 8 then 1 else 0) + (if u1 = 8 then 1 else 0) + (if u2 = 8 then 1 else 0)
        (18 ≤ (u0 + 1) + (u1 + 1) → inT + 2 * u2 ≤ 6) ∧ (17 ≤ (u0 + 1) + (u1 + 1) → inT + u2 ≤ 6) := by
      dsimp only at hd9_v2 ⊢; rw [he0, he1, he2] at hd9_v2
      exact ⟨fun h => by have := (hd9_v2.1 h).trans hD9; omega, fun h => by have := (hd9_v2.2 h).trans hD9; omega⟩
    -- Tightness extra boost on `S0, S1, S2`!
    have ht0 := kempe_bridge_tight_count hTK unif linear hfull hc hv01 hv02 hv12 hT3 (by rw [hU_eq_deg v0 hv0T]; have := hdeg9 v0; omega)
    have ht1 := kempe_bridge_tight_count hTK unif linear hfull hc hv01.symm hv12 hv02 (hT3.trans triple_swap12) (by rw [hU_eq_deg v1 hv1T]; have := hdeg9 v1; omega)
    have ht2 := kempe_bridge_tight_count hTK unif linear hfull hc hv02.symm hv12.symm hv01 (hT3.trans triple_rot2) (by rw [hU_eq_deg v2 hv2T]; have := hdeg9 v2; omega)
    have hsum_S_boost : ∀ (Si : Finset (Fin 18)) (mi cap : ℕ),
        (∀ δ ∈ Si, mi ≤ (M K' c δ).card) →
        (Si.filter fun δ => (M K' c δ).card = 2).card ≤ cap →
        Si.card * mi + (if mi = 2 then Si.card - cap else 0) ≤ ∑ δ ∈ Si, (M K' c δ).card := by
      intro Si mi cap hge hcap
      by_cases hmi2 : mi = 2
      · subst hmi2; rw [if_pos rfl]
        let Two := Si.filter fun δ => (M K' c δ).card = 2
        let Ge3 := Si.filter fun δ => ¬ (M K' c δ).card = 2
        have hsp := card_filter_add_card_filter_not (s := Si) (p := fun δ => (M K' c δ).card = 2)
        have hsum_sp := (sum_filter_add_sum_filter_not Si (fun δ => (M K' c δ).card = 2) (fun δ => (M K' c δ).card)).symm
        have s2 : 2 * Two.card ≤ ∑ δ ∈ Two, (M K' c δ).card := by
          calc 2 * Two.card = ∑ _δ ∈ Two, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => by rw [(mem_filter.mp hδ).2]
        have s3 : 3 * Ge3.card ≤ ∑ δ ∈ Ge3, (M K' c δ).card := by
          calc 3 * Ge3.card = ∑ _δ ∈ Ge3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum fun δ hδ => by have := hge δ (mem_filter.mp hδ).1; have := (mem_filter.mp hδ).2; omega
        change Two.card + Ge3.card = Si.card at hsp
        change Two.card ≤ cap at hcap
        change ∑ δ ∈ Si, (M K' c δ).card = (∑ δ ∈ Two, (M K' c δ).card) + (∑ δ ∈ Ge3, (M K' c δ).card) at hsum_sp
        omega
      · rw [if_neg hmi2, add_zero]
        calc Si.card * mi = ∑ _δ ∈ Si, mi := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hge
    -- Split `∑ δ : Fin 18, (M K' c δ).card = K'.card` into the 7 buckets!
    have hdisj_H : ∀ {A B : Finset (Fin n)}, A ≠ B →
        Disjoint (univ.filter fun γ : Fin 18 => H K' T c γ = A)
                 (univ.filter fun γ : Fin 18 => H K' T c γ = B) := fun hne =>
      disjoint_left.mpr fun γ h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hne_s01 : ({v0} : Finset (Fin n)) ≠ {v1} := fun h => hv01 (singleton_injective h)
    have hne_s02 : ({v0} : Finset (Fin n)) ≠ {v2} := fun h => hv02 (singleton_injective h)
    have hne_s12 : ({v1} : Finset (Fin n)) ≠ {v2} := fun h => hv12 (singleton_injective h)
    have hne_12 : ∀ a b d : Fin n, b ≠ d → ({a} : Finset (Fin n)) ≠ {b, d} := fun a b d hbd h => by
      have := congrArg card h; rw [card_singleton, card_pair hbd] at this; omega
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
    have huniv_eq : (univ : Finset (Fin 18)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
      ext γ; simp only [mem_univ, mem_union, true_iff]
      rcases hclass γ with h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hsplit : ∑ δ : Fin 18, (M K' c δ).card =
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
    have s0 := hsum_S_boost S0 (max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)))
      (min (S1.card + S12.card) (S2.card + S12.card)) hlb_S0 ht0
    have s1 := hsum_S_boost S1 (max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)))
      (min (S0.card + S02.card) (S2.card + S02.card)) hlb_S1 ht1
    have s2 := hsum_S_boost S2 (max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)))
      (min (S0.card + S01.card) (S1.card + S01.card)) hlb_S2 (by
        have heq_p : (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}) = S01 := rfl
        have ht2' : (S2.filter fun α => (M K' c α).card = 2).card ≤ min (S0.card + S01.card) (S1.card + S01.card) := ht2
        exact ht2')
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
    change S0.card ≤ S1.card at ha01
    change S1.card ≤ S2.card at ha12
    change S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 18 at h18_eq
    change ∑ δ : Fin 18, (M K' c δ).card = K'.card at hsum_M
    exact checkN18_d8_d9le6_48_sound checkN18_d8_d9le6_48_ok ha01 ha12 h18_eq hd0 hd1 hd2
      hm1 hm2 hm3 hm4 hd9_0' hd9_1' hd9_2' (by dsimp only; omega)

/-- On `Fin 21`, any `3`-uniform linear `K` with `deg <= 9` and `|D9(K)| <= 6` has at most `48`
triples hitting `D9(K)`! -/
private lemma hitD9_le_48_of_d9_le6_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hD9 : ((univ : Finset (Fin 21)).filter fun v => (K.filter fun E => v ∈ E).card = 9).card ≤ 6) :
    (K.filter fun B => ∃ v ∈ B, (K.filter fun E => v ∈ E).card = 9).card ≤ 48 := by
  let D9 := (univ : Finset (Fin 21)).filter fun v => (K.filter fun E => v ∈ E).card = 9
  let Hit := K.filter fun B => ∃ v ∈ B, (K.filter fun E => v ∈ E).card = 9
  by_cases hle5 : D9.card ≤ 5
  · have hsub : Hit ⊆ D9.biUnion (fun v => K.filter fun E => v ∈ E) := by
      intro B hB; obtain ⟨hBK, v, hvB, hv9⟩ := mem_filter.mp hB
      exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hv9⟩, mem_filter.mpr ⟨hBK, hvB⟩⟩
    calc Hit.card ≤ (D9.biUnion (fun v => K.filter fun E => v ∈ E)).card := card_le_card hsub
      _ ≤ ∑ v ∈ D9, (K.filter fun E => v ∈ E).card := card_biUnion_le
      _ = ∑ _v ∈ D9, 9 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
      _ = 9 * D9.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 48 := by omega
  have hD9_6 : D9.card = 6 := by change D9.card ≤ 6 at hD9; omega
  -- Exact double-count: `∑ E ∈ Hit, (E ∩ D9).card = 54`, and every `v ∈ D9` has `>= 3` neighbors in `D9`,
  -- so `∑ E ∈ Hit, (E ∩ D9).card * ((E ∩ D9).card - 1) >= 18`, hence `∑ E ∈ Hit, ((E ∩ D9).card - 1) >= 6`!
  have hdc1 : ∑ E ∈ Hit, (E ∩ D9).card = 54 := by
    calc ∑ E ∈ Hit, (E ∩ D9).card
        = ∑ E ∈ Hit, ∑ v ∈ D9, if v ∈ E then 1 else 0 := sum_congr rfl fun E _ => by
            rw [sum_ite_mem, inter_comm]
            have : (D9 ∩ E).card = (E ∩ D9).card := by rw [inter_comm]
            rw [sum_const, smul_eq_mul, mul_one, this]
      _ = ∑ v ∈ D9, ∑ E ∈ Hit, if v ∈ E then 1 else 0 := sum_comm
      _ = ∑ v ∈ D9, (K.filter fun E => v ∈ E).card := sum_congr rfl fun v hv => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext E
            simp only [Hit, mem_filter]
            exact ⟨fun ⟨⟨hEK, _⟩, hvE⟩ => ⟨hEK, hvE⟩, fun ⟨hEK, hvE⟩ => ⟨⟨hEK, v, hvE, (mem_filter.mp hv).2⟩, hvE⟩⟩
      _ = ∑ _v ∈ D9, 9 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
      _ = 54 := by rw [sum_const, smul_eq_mul, hD9_6]
  have hpair_v : ∀ v ∈ D9, 3 ≤ ∑ E ∈ Hit.filter (fun E => v ∈ E), ((E ∩ D9).card - 1) := by
    intro v hvD
    let Sv := K.filter fun E => v ∈ E
    have hSv9 : Sv.card = 9 := (mem_filter.mp hvD).2
    have hpw : (Sv : Set (Finset (Fin 21))).PairwiseDisjoint (fun E => E.erase v) := by
      intro E₁ h1 E₂ h2 hne; refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hsub : ({v, w} : Finset (Fin 21)) ⊆ E₁ ∩ E₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans (linear E₁ (mem_filter.mp h1).1 E₂ (mem_filter.mp h2).1 hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
    let Nv := Sv.biUnion (fun E => E.erase v)
    have hNv18 : Nv.card = 18 := by
      dsimp only [Nv]; rw [card_biUnion hpw]
      calc ∑ E ∈ Sv, (E.erase v).card = ∑ _E ∈ Sv, 2 := sum_congr rfl fun E hE => by
            rw [card_erase_of_mem (mem_filter.mp hE).2, unif E (mem_filter.mp hE).1]
        _ = 18 := by rw [sum_const, smul_eq_mul, hSv9]
    have hv_notNv : v ∉ Nv := fun h => by obtain ⟨E, _, hvE⟩ := mem_biUnion.mp h; exact (mem_erase.mp hvE).1 rfl
    have hsp := card_sdiff_add_card_inter Nv (D9.erase v)
    have hout : (Nv \ D9.erase v).card ≤ 15 := by
      have hsub : Nv \ D9.erase v ⊆ (univ : Finset (Fin 21)) \ D9 := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, fun hxD => by
          by_cases hxv : x = v
          · exact hv_notNv (hxv ▸ (mem_sdiff.mp hx).1)
          · exact (mem_sdiff.mp hx).2 (mem_erase.mpr ⟨hxv, hxD⟩)⟩
      have hle := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hD9_6] at hle; exact hle
    have hinter_ge3 : 3 ≤ (Nv ∩ D9.erase v).card := by omega
    have hSv_eq : Hit.filter (fun E => v ∈ E) = Sv := by
      ext E; simp only [Hit, Sv, mem_filter]
      exact ⟨fun ⟨⟨hEK, _⟩, hvE⟩ => ⟨hEK, hvE⟩, fun ⟨hEK, hvE⟩ => ⟨⟨hEK, v, hvE, (mem_filter.mp hvD).2⟩, hvE⟩⟩
    rw [hSv_eq]
    have hbi_eq : Nv ∩ D9.erase v = Sv.biUnion (fun E => (E.erase v) ∩ D9) := by
      ext x; simp only [Nv, mem_inter, mem_biUnion, mem_erase]
      constructor
      · rintro ⟨⟨E, hES, hxv, hxE⟩, _, hxD⟩; exact ⟨E, hES, ⟨hxv, hxE⟩, hxD⟩
      · rintro ⟨E, hES, ⟨hxv, hxE⟩, hxD⟩; exact ⟨⟨E, hES, hxv, hxE⟩, hxv, hxD⟩
    have hpw' : (Sv : Set (Finset (Fin 21))).PairwiseDisjoint (fun E => (E.erase v) ∩ D9) :=
      fun E₁ h1 E₂ h2 hne => (hpw h1 h2 hne).mono inter_subset_left inter_subset_left
    have hcard_bi : (Nv ∩ D9.erase v).card = ∑ E ∈ Sv, ((E ∩ D9).card - 1) := by
      rw [hbi_eq, card_biUnion hpw']
      refine sum_congr rfl fun E hE => ?_
      have heq : (E.erase v) ∩ D9 = (E ∩ D9).erase v := by ext x; simp only [mem_inter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hE).2, hvD⟩)]
    omega
  have hsum_pairs : 18 ≤ ∑ E ∈ Hit, (E ∩ D9).card * ((E ∩ D9).card - 1) := by
    have h1 : 18 ≤ ∑ v ∈ D9, ∑ E ∈ Hit.filter (fun E => v ∈ E), ((E ∩ D9).card - 1) := by
      calc 18 = ∑ _v ∈ D9, 3 := by rw [sum_const, smul_eq_mul, hD9_6]
        _ ≤ _ := sum_le_sum hpair_v
    have h2 : ∑ v ∈ D9, ∑ E ∈ Hit.filter (fun E => v ∈ E), ((E ∩ D9).card - 1) =
        ∑ E ∈ Hit, (E ∩ D9).card * ((E ∩ D9).card - 1) := by
      calc ∑ v ∈ D9, ∑ E ∈ Hit.filter (fun E => v ∈ E), ((E ∩ D9).card - 1)
          = ∑ v ∈ D9, ∑ E ∈ Hit, if v ∈ E then ((E ∩ D9).card - 1) else 0 :=
            sum_congr rfl fun v _ => (Finset.sum_filter (s := Hit) (p := fun E => v ∈ E) (f := fun E => (E ∩ D9).card - 1))
        _ = ∑ E ∈ Hit, ∑ v ∈ D9, if v ∈ E then ((E ∩ D9).card - 1) else 0 := sum_comm
        _ = ∑ E ∈ Hit, (E ∩ D9).card * ((E ∩ D9).card - 1) := sum_congr rfl fun E _ => by
            rw [sum_ite_mem, sum_const, smul_eq_mul, inter_comm]
    omega
  have hsum_save : 6 ≤ ∑ E ∈ Hit, ((E ∩ D9).card - 1) := by
    have h3 : ∑ E ∈ Hit, (E ∩ D9).card * ((E ∩ D9).card - 1) ≤ 3 * ∑ E ∈ Hit, ((E ∩ D9).card - 1) := by
      rw [mul_sum]
      refine sum_le_sum fun E hE => ?_
      have hle3 : (E ∩ D9).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif E (mem_filter.mp hE).1])
      exact Nat.mul_le_mul_right _ hle3
    omega
  have hge1 : ∀ E ∈ Hit, 1 ≤ (E ∩ D9).card := fun E hE => by
    obtain ⟨_, v, hvE, hv9⟩ := mem_filter.mp hE
    exact card_pos.mpr ⟨v, mem_inter.mpr ⟨hvE, mem_filter.mpr ⟨mem_univ v, hv9⟩⟩⟩
  have htot : ∑ E ∈ Hit, (E ∩ D9).card = Hit.card + ∑ E ∈ Hit, ((E ∩ D9).card - 1) := by
    calc _ = ∑ E ∈ Hit, (1 + ((E ∩ D9).card - 1)) := sum_congr rfl fun E hE => by have := hge1 E hE; omega
      _ = (∑ _E ∈ Hit, 1) + ∑ E ∈ Hit, ((E ∩ D9).card - 1) := sum_add_distrib
      _ = Hit.card + ∑ E ∈ Hit, ((E ∩ D9).card - 1) := by simp
  change Hit.card ≤ 48; omega

set_option maxHeartbeats 800000 in
/-- **Master Zero-Boost `Fin 18` Closure on `Fin 21`**:
Any `3`-uniform linear hypergraph `K` on `Fin 21` with `|K| <= 54`, `deg <= 9`, and `|D9(K)| <= 6`
is `18`-edge-colorable! -/
theorem close_k18_le54_deg9_d9_le6_n21 :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin 21))),
      M_cap ≤ 54 → K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin 21, (K.filter fun B => v ∈ B).card ≤ 9) →
      ((univ : Finset (Fin 21)).filter fun v => (K.filter fun B => v ∈ B).card = 9).card ≤ 6 →
      ∃ c : {A // A ∈ K} → Fin 18, Proper18 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _ _
    have hemp : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hK0)
    subst hemp
    exact ⟨fun A => (notMem_empty A.1 A.2).elim, fun A => (notMem_empty A.1 A.2).elim⟩
  | succ M_cap ih =>
    intro K hMle54 hKle unif linear hdeg9 hD9
    by_cases hlt : K.card ≤ M_cap
    · exact ih K (by omega) hlt unif linear hdeg9 hD9
    by_cases hle48 : M_cap + 1 ≤ 48
    · exact close_k18_le48_deg9_d9_le6 (M_cap + 1) K hle48 hKle unif linear hdeg9 hD9
    have hKeq : K.card = M_cap + 1 := by omega
    have hhit48 := hitD9_le_48_of_d9_le6_n21 unif linear hD9
    have hsp := card_filter_add_card_filter_not (s := K) (p := fun B => ∃ v ∈ B, (K.filter fun E => v ∈ E).card = 9)
    have hpos : 0 < (K.filter fun B => ¬ ∃ v ∈ B, (K.filter fun E => v ∈ E).card = 9).card := by omega
    obtain ⟨T, hT⟩ := card_pos.mp hpos
    have hTK := (mem_filter.mp hT).1
    have hTdeg8 : ∀ v ∈ T, (K.filter fun E => v ∈ E).card ≤ 8 := fun v hv => by
      have hne9 : (K.filter fun E => v ∈ E).card ≠ 9 := fun h => (mem_filter.mp hT).2 ⟨v, hv, h⟩
      have hle9 := hdeg9 v; omega
    let K' := K.erase T
    have hK'_card : K'.card ≤ M_cap := by dsimp only [K']; rw [card_erase_of_mem hTK]; omega
    have hD9' : ((univ : Finset (Fin 21)).filter fun v => (K'.filter fun B => v ∈ B).card = 9).card ≤ 6 := by
      refine (card_le_card fun v hv => ?_).trans hD9
      have h9 := (mem_filter.mp hv).2
      have hle1 : (K'.filter fun B => v ∈ B).card ≤ (K.filter fun B => v ∈ B).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have hle2 := hdeg9 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    obtain ⟨c, hc⟩ := ih K' (by omega) hK'_card
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      (fun v => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hdeg9 v))
      hD9'
    by_contra hfull
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hTu⟩ := card_eq_three.mp (unif T hTK)
    let f : Fin 21 → ℕ := fun v => (Aset K' T c v).card
    have hex_ord : ∃ v0 v1 v2 : Fin 21, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧ f v0 ≤ f v1 ∧ f v1 ≤ f v2 := by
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
    have hpb := k18_partition_bounds hTK unif linear hfull hc hv01 hv02 hv12 hT3
    rcases hpb with ⟨h18_eq, hU0_eq, hU1_eq, hU2_eq, _, _, _, _, _, _, _, _, _, hlb_sum⟩
    have hU_le7 : ∀ v ∈ T, (U K' c v).card ≤ 7 := fun v hv => by
      rw [U_card_eq hc v]
      have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
        ext B; simp only [K', mem_filter, mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv⟩)]
      have := hTdeg8 v hv; omega
    have hd0 : (Aset K' T c v0).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 7 := by
      rw [← hU0_eq]; exact hU_le7 v0 (hT3 ▸ by simp)
    have hd1 : (Aset K' T c v1).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 7 := by
      rw [← hU1_eq]; exact hU_le7 v1 (hT3 ▸ by simp)
    have hd2 : (Aset K' T c v2).card + (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v1, v2}).card +
        (univ.filter fun γ : Fin 18 => H K' T c γ = {v0, v1, v2}).card ≤ 7 := by
      rw [← hU2_eq]; exact hU_le7 v2 (hT3 ▸ by simp)
    exact checkN18_d7_54_sound checkN18_d7_54_ok ha01 ha12 h18_eq hd0 hd1 hd2
      (by dsimp only [f, K']; rw [card_erase_of_mem hTK] at hlb_sum; omega)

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



-- =========================================================================
-- Part 2: `nu_le_2_r3_card_le_17_u15` (`|K1| <= 17` on `<= 15` vertices)
-- =========================================================================

/-- Helper A: at most `3` blocks of `TBC` can intersect all three of 3 distinct pairwise-intersecting
blocks `Y1, Y2, Y3` of `TC` when no `c ∈ C` lies in all three. -/
private lemma r3_tbc_hit_three_nonstar_le_3 {n : ℕ} {B C W : Finset (Fin n)} {TBC : Finset (Finset (Fin n))}
    {Y1 Y2 Y3 : Finset (Fin n)}
    (hCc : C.card = 3) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hY1p : Y1.card = 3 ∧ (Y1 ∩ C).card = 1 ∧ Y1 ⊆ C ∪ W)
    (hY2p : Y2.card = 3 ∧ (Y2 ∩ C).card = 1 ∧ Y2 ⊆ C ∪ W)
    (hY3p : Y3.card = 3 ∧ (Y3 ∩ C).card = 1 ∧ Y3 ⊆ C ∪ W)
    (h12 : Y1 ≠ Y2) (h13 : Y1 ≠ Y3) (h23 : Y2 ≠ Y3)
    (hi12 : (Y1 ∩ Y2).Nonempty) (hi13 : (Y1 ∩ Y3).Nonempty) (hi23 : (Y2 ∩ Y3).Nonempty)
    (hno_star : ¬ ∃ c ∈ C, c ∈ Y1 ∧ c ∈ Y2 ∧ c ∈ Y3)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hlin : ∀ E₁ ∈ ({Y1, Y2, Y3} : Finset (Finset (Fin n))) ∪ TBC,
            ∀ E₂ ∈ ({Y1, Y2, Y3} : Finset (Finset (Fin n))) ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1) :
    (TBC.filter fun Z => (Z ∩ Y1).Nonempty ∧ (Z ∩ Y2).Nonempty ∧ (Z ∩ Y3).Nonempty).card ≤ 3 := by
  let S := TBC.filter fun Z => (Z ∩ Y1).Nonempty ∧ (Z ∩ Y2).Nonempty ∧ (Z ∩ Y3).Nonempty
  have hZc : ∀ Z : {X // X ∈ S}, ∃ c ∈ C, c ∈ Z.1 ∧ ∃ w ∈ W, w ∈ Z.1 ∧ Z.1 ∩ C = {c} ∧ Z.1 ∩ W = {w} := fun Z => by
    have hZT := (mem_filter.mp Z.2).1
    obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.2.1]; omega)
    have hZC_eq : Z.1 ∩ C = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc)
      (by rw [(hTBC_prop Z.1 hZT).2.2.1, card_singleton])).symm
    have hdBC : Disjoint (Z.1 ∩ B) (Z.1 ∩ C) := hBC.mono inter_subset_right inter_subset_right
    have hZW_eq : Z.1 ∩ W = Z.1 \ ((Z.1 ∩ B) ∪ (Z.1 ∩ C)) := by
      ext x; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxZ, hxW⟩; refine ⟨hxZ, ?_⟩
        rintro (⟨_, hxB⟩ | ⟨_, hxC⟩)
        · exact disjoint_left.mp hBW hxB hxW
        · exact disjoint_left.mp hCW hxC hxW
      · rintro ⟨hxZ, hnot⟩
        rcases mem_union.mp ((hTBC_prop Z.1 hZT).2.2.2 hxZ) with hBC' | hxW
        · rcases mem_union.mp hBC' with hxB | hxC
          · exact (hnot (Or.inl ⟨hxZ, hxB⟩)).elim
          · exact (hnot (Or.inr ⟨hxZ, hxC⟩)).elim
        · exact ⟨hxZ, hxW⟩
    have hZW1 : (Z.1 ∩ W).card = 1 := by
      rw [hZW_eq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
        card_union_of_disjoint hdBC, (hTBC_prop Z.1 hZT).1, (hTBC_prop Z.1 hZT).2.1, (hTBC_prop Z.1 hZT).2.2.1]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp hZW1
    have hw : w ∈ Z.1 ∩ W := hw_eq ▸ mem_singleton_self w
    exact ⟨c, (mem_inter.mp hc).2, (mem_inter.mp hc).1, w, (mem_inter.mp hw).2, (mem_inter.mp hw).1, hZC_eq, hw_eq⟩
  choose cOf hcC hcZ wOf hwW hwZ hZCeq hZWeq using hZc
  -- Show `cOf : S -> C` is injective!
  have hinj : Function.Injective (fun Z : {X // X ∈ S} => (⟨cOf Z, hcC Z⟩ : {x // x ∈ C})) := by
    intro Z₁ Z₂ heq; by_contra hne
    have hceq : cOf Z₁ = cOf Z₂ := congrArg Subtype.val heq
    have hZne : Z₁.1 ≠ Z₂.1 := fun e => hne (Subtype.ext e)
    have hZ1T := (mem_filter.mp Z₁.2).1; have hZ2T := (mem_filter.mp Z₂.2).1
    have hwne : wOf Z₁ ≠ wOf Z₂ := fun hw => by
      have hcw : cOf Z₁ ≠ wOf Z₁ := fun e => disjoint_left.mp hCW (hcC Z₁) (e ▸ hwW Z₁)
      have hsub : ({cOf Z₁, wOf Z₁} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
        insert_subset (mem_inter.mpr ⟨hcZ Z₁, hceq ▸ hcZ Z₂⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ Z₁, hw ▸ hwZ Z₂⟩))
      have hle := (card_le_card hsub).trans (hlin Z₁.1 (mem_union_right _ hZ1T) Z₂.1 (mem_union_right _ hZ2T) hZne)
      rw [card_pair hcw] at hle; omega
    -- Helper: if `cOf Z₁ ∉ Y`, then `wOf Z₁ ∈ Y` and `wOf Z₂ ∈ Y`!
    have hhit_W : ∀ (Y : Finset (Fin n)), Y ⊆ C ∪ W → (Z₁.1 ∩ Y).Nonempty → (Z₂.1 ∩ Y).Nonempty →
        cOf Z₁ ∉ Y → wOf Z₁ ∈ Y ∧ wOf Z₂ ∈ Y := by
      intro Y hYsub ⟨x1, hx1⟩ ⟨x2, hx2⟩ hcnot
      have hw1 : wOf Z₁ ∈ Y := by
        have hx1Z := (mem_inter.mp hx1).1; have hx1Y := (mem_inter.mp hx1).2
        rcases mem_union.mp (hYsub hx1Y) with hxC | hxW
        · have hx_eq : x1 = cOf Z₁ := mem_singleton.mp (hZCeq Z₁ ▸ mem_inter.mpr ⟨hx1Z, hxC⟩)
          exact (hcnot (hx_eq ▸ hx1Y)).elim
        · have hx_eq : x1 = wOf Z₁ := mem_singleton.mp (hZWeq Z₁ ▸ mem_inter.mpr ⟨hx1Z, hxW⟩)
          exact hx_eq ▸ hx1Y
      have hw2 : wOf Z₂ ∈ Y := by
        have hx2Z := (mem_inter.mp hx2).1; have hx2Y := (mem_inter.mp hx2).2
        rcases mem_union.mp (hYsub hx2Y) with hxC | hxW
        · have hx_eq : x2 = cOf Z₂ := mem_singleton.mp (hZCeq Z₂ ▸ mem_inter.mpr ⟨hx2Z, hxC⟩)
          exact (hcnot ((hx_eq.trans hceq.symm) ▸ hx2Y)).elim
        · have hx_eq : x2 = wOf Z₂ := mem_singleton.mp (hZWeq Z₂ ▸ mem_inter.mpr ⟨hx2Z, hxW⟩)
          exact hx_eq ▸ hx2Y
      exact ⟨hw1, hw2⟩
    -- Helper: two blocks `Ya ≠ Yb` cannot both miss `cOf Z₁` (else `{w1, w2} ⊆ Ya ∩ Yb`)!
    have hnot_two : ∀ (Ya Yb : Finset (Fin n)), Ya ∈ ({Y1, Y2, Y3} : Finset (Finset (Fin n))) →
        Yb ∈ ({Y1, Y2, Y3} : Finset (Finset (Fin n))) → Ya ≠ Yb →
        Ya ⊆ C ∪ W → Yb ⊆ C ∪ W →
        (Z₁.1 ∩ Ya).Nonempty → (Z₂.1 ∩ Ya).Nonempty →
        (Z₁.1 ∩ Yb).Nonempty → (Z₂.1 ∩ Yb).Nonempty →
        cOf Z₁ ∉ Ya → cOf Z₁ ∉ Yb → False := by
      intro Ya Yb hYa hYb hneY hYas hYbs h1a h2a h1b h2b hna hnb
      have ha := hhit_W Ya hYas h1a h2a hna
      have hb := hhit_W Yb hYbs h1b h2b hnb
      have hsub : ({wOf Z₁, wOf Z₂} : Finset (Fin n)) ⊆ Ya ∩ Yb :=
        insert_subset (mem_inter.mpr ⟨ha.1, hb.1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha.2, hb.2⟩))
      have hle := (card_le_card hsub).trans (hlin Ya (mem_union_left _ hYa) Yb (mem_union_left _ hYb) hneY)
      rw [card_pair hwne] at hle; omega
    -- Helper: if `cOf Z₁ ∈ Ya`, `cOf Z₁ ∉ Yb`, and `(Ya ∩ Yb).Nonempty`, then `Ya` hits `{w1, w2}` -> linearity with `Z1` or `Z2`!
    have hkill_one_miss : ∀ (Ya Yb : Finset (Fin n)), Ya ∈ ({Y1, Y2, Y3} : Finset (Finset (Fin n))) →
        Ya.card = 3 → (Ya ∩ C).card = 1 → Ya ⊆ C ∪ W →
        Yb.card = 3 → (Yb ∩ C).card = 1 → Yb ⊆ C ∪ W →
        (Ya ∩ Yb).Nonempty → (Z₁.1 ∩ Yb).Nonempty → (Z₂.1 ∩ Yb).Nonempty →
        cOf Z₁ ∈ Ya → cOf Z₁ ∉ Yb → False := by
      intro Ya Yb hYa _ hYaC hYas hYbc hYbC hYbs ⟨u, hu⟩ h1b h2b hca hnb
      have hb := hhit_W Yb hYbs h1b h2b hnb
      have hYbW2 : (Yb ∩ W).card = 2 := by
        have heq : Yb ∩ W = Yb \ (Yb ∩ C) := by
          ext x; simp only [mem_inter, mem_sdiff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩,
            fun ⟨h1, h2⟩ => by rcases mem_union.mp (hYbs h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
        rw [heq, card_sdiff_of_subset inter_subset_left, hYbc, hYbC]
      have hYbW_eq : Yb ∩ W = {wOf Z₁, wOf Z₂} := (eq_of_subset_of_card_le
        (insert_subset (mem_inter.mpr ⟨hb.1, hwW Z₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb.2, hwW Z₂⟩)))
        (by rw [hYbW2, card_pair hwne])).symm
      have huYa := (mem_inter.mp hu).1; have huYb := (mem_inter.mp hu).2
      rcases mem_union.mp (hYas huYa) with huC | huW
      · have hYaC_eq : Ya ∩ C = {cOf Z₁} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hca, hcC Z₁⟩)) (by rw [hYaC, card_singleton])).symm
        have hu_eq : u = cOf Z₁ := mem_singleton.mp (hYaC_eq ▸ mem_inter.mpr ⟨huYa, huC⟩)
        exact hnb (hu_eq ▸ huYb)
      · have hu_mem : u ∈ ({wOf Z₁, wOf Z₂} : Finset (Fin n)) := hYbW_eq ▸ mem_inter.mpr ⟨huYb, huW⟩
        simp only [mem_insert, mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl
        · have hneYZ : Ya ≠ Z₁.1 := fun e => by
            obtain ⟨b, hb'⟩ := card_pos.mp (by rw [(hTBC_prop Z₁.1 hZ1T).2.1]; omega)
            rcases mem_union.mp (hYas (e ▸ (mem_inter.mp hb').1)) with hC | hW
            · exact disjoint_left.mp hBC (mem_inter.mp hb').2 hC
            · exact disjoint_left.mp hBW (mem_inter.mp hb').2 hW
          have hcw : cOf Z₁ ≠ wOf Z₁ := fun e => disjoint_left.mp hCW (hcC Z₁) (e ▸ hwW Z₁)
          have hsub : ({cOf Z₁, wOf Z₁} : Finset (Fin n)) ⊆ Ya ∩ Z₁.1 :=
            insert_subset (mem_inter.mpr ⟨hca, hcZ Z₁⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huYa, hwZ Z₁⟩))
          have hle := (card_le_card hsub).trans (hlin Ya (mem_union_left _ hYa) Z₁.1 (mem_union_right _ hZ1T) hneYZ)
          rw [card_pair hcw] at hle; omega
        · have hneYZ : Ya ≠ Z₂.1 := fun e => by
            obtain ⟨b, hb'⟩ := card_pos.mp (by rw [(hTBC_prop Z₂.1 hZ2T).2.1]; omega)
            rcases mem_union.mp (hYas (e ▸ (mem_inter.mp hb').1)) with hC | hW
            · exact disjoint_left.mp hBC (mem_inter.mp hb').2 hC
            · exact disjoint_left.mp hBW (mem_inter.mp hb').2 hW
          have hcw : cOf Z₁ ≠ wOf Z₂ := fun e => disjoint_left.mp hCW (hcC Z₁) (e ▸ hwW Z₂)
          have hsub : ({cOf Z₁, wOf Z₂} : Finset (Fin n)) ⊆ Ya ∩ Z₂.1 :=
            insert_subset (mem_inter.mpr ⟨hca, hceq ▸ hcZ Z₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huYa, hwZ Z₂⟩))
          have hle := (card_le_card hsub).trans (hlin Ya (mem_union_left _ hYa) Z₂.1 (mem_union_right _ hZ2T) hneYZ)
          rw [card_pair hcw] at hle; omega
    have h1 := (mem_filter.mp Z₁.2).2; have h2 := (mem_filter.mp Z₂.2).2
    by_cases c1 : cOf Z₁ ∈ Y1 <;> by_cases c2 : cOf Z₁ ∈ Y2 <;> by_cases c3 : cOf Z₁ ∈ Y3
    · exact hno_star ⟨cOf Z₁, hcC Z₁, c1, c2, c3⟩
    · exact hkill_one_miss Y1 Y3 (by simp) hY1p.1 hY1p.2.1 hY1p.2.2 hY3p.1 hY3p.2.1 hY3p.2.2 hi13 h1.2.2 h2.2.2 c1 c3
    · exact hkill_one_miss Y1 Y2 (by simp) hY1p.1 hY1p.2.1 hY1p.2.2 hY2p.1 hY2p.2.1 hY2p.2.2 hi12 h1.2.1 h2.2.1 c1 c2
    · exact hnot_two Y2 Y3 (by simp) (by simp) h23 hY2p.2.2 hY3p.2.2 h1.2.1 h2.2.1 h1.2.2 h2.2.2 c2 c3
    · exact hkill_one_miss Y2 Y1 (by simp) hY2p.1 hY2p.2.1 hY2p.2.2 hY1p.1 hY1p.2.1 hY1p.2.2 (by rw [inter_comm]; exact hi12) h1.1 h2.1 c2 c1
    · exact hnot_two Y1 Y3 (by simp) (by simp) h13 hY1p.2.2 hY3p.2.2 h1.1 h2.1 h1.2.2 h2.2.2 c1 c3
    · exact hnot_two Y1 Y2 (by simp) (by simp) h12 hY1p.2.2 hY2p.2.2 h1.1 h2.1 h1.2.1 h2.2.1 c1 c2
    · exact hnot_two Y1 Y2 (by simp) (by simp) h12 hY1p.2.2 hY2p.2.2 h1.1 h2.1 h1.2.1 h2.2.1 c1 c2
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe, hCc] at hle; exact hle

/-- Helper B: structure of a non-star pairwise-intersecting `TB` of size `4`:
some `b0 ∈ B` has 2 blocks `X1, X2` whose `W`-pairs partition a 4-set `FB ⊆ W`,
and the other 2 blocks `X3, X4` lie in `B ∪ FB` with each hitting `X1 ∩ W` and `X2 ∩ W` in 1 vertex! -/
private lemma r3_nonstar_4_struct {n : ℕ} {B W : Finset (Fin n)} {TB : Finset (Finset (Fin n))}
    (hBc : B.card = 3) (hBW : Disjoint B W)
    (hTB_prop : ∀ X ∈ TB, X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W)
    (hTB_int : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, (X₁ ∩ X₂).Nonempty)
    (hTB_nonstar : ¬ ∃ u ∈ B, ∀ X ∈ TB, u ∈ X)
    (hlin : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, X₁ ≠ X₂ → (X₁ ∩ X₂).card ≤ 1)
    (hTB4 : TB.card = 4) :
    ∃ b0 ∈ B, ∃ X1 ∈ TB, ∃ X2 ∈ TB, ∃ X3 ∈ TB, ∃ X4 ∈ TB,
      X1 ≠ X2 ∧ b0 ∈ X1 ∧ b0 ∈ X2 ∧ b0 ∉ X3 ∧ b0 ∉ X4 ∧ X3 ≠ X4 ∧
      Disjoint (X1 ∩ W) (X2 ∩ W) ∧
      ((X1 ∩ W) ∪ (X2 ∩ W)).card = 4 ∧
      (∀ X ∈ TB, X ∩ W ⊆ (X1 ∩ W) ∪ (X2 ∩ W)) ∧
      (X3 ∩ (X1 ∩ W)).Nonempty ∧ (X3 ∩ (X2 ∩ W)).Nonempty ∧
      (X4 ∩ (X1 ∩ W)).Nonempty ∧ (X4 ∩ (X2 ∩ W)).Nonempty ∧
      TB = {X1, X2, X3, X4} := by
  -- Pigeonhole on `B` (`|B| = 3`, `|TB| = 4`): some `b0 ∈ B` has degree `>= 2` in `TB`.
  have hex_b0 : ∃ b0 ∈ B, 2 ≤ (TB.filter fun X => b0 ∈ X).card := by
    by_contra hno; push Not at hno
    have hcov : TB ⊆ B.biUnion (fun b => TB.filter fun X => b ∈ X) := fun X hX => by
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop X hX).2.1]; omega)
      exact mem_biUnion.mpr ⟨b, (mem_inter.mp hb).2, mem_filter.mpr ⟨hX, (mem_inter.mp hb).1⟩⟩
    have hle : TB.card ≤ 3 := by
      calc TB.card ≤ (B.biUnion (fun b => TB.filter fun X => b ∈ X)).card := card_le_card hcov
        _ ≤ ∑ b ∈ B, (TB.filter fun X => b ∈ X).card := card_biUnion_le
        _ ≤ ∑ _b ∈ B, 1 := sum_le_sum fun b hb => by have := hno b hb; omega
        _ = 3 := by rw [sum_const, smul_eq_mul, hBc]
    omega
  obtain ⟨b0, hb0B, hb0_ge2⟩ := hex_b0
  obtain ⟨X1, hX1f, X2, hX2f, hX12⟩ := one_lt_card.mp (by omega : 1 < (TB.filter fun X => b0 ∈ X).card)
  have hX1 := (mem_filter.mp hX1f).1; have hb0X1 := (mem_filter.mp hX1f).2
  have hX2 := (mem_filter.mp hX2f).1; have hb0X2 := (mem_filter.mp hX2f).2
  have hXW2 : ∀ X ∈ TB, (X ∩ W).card = 2 := fun X hX => by
    have heq : X ∩ W = X \ (X ∩ B) := by
      ext w; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩,
        fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X hX).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X hX).1, (hTB_prop X hX).2.1]
  have hd12 : Disjoint (X1 ∩ W) (X2 ∩ W) := disjoint_left.mpr fun w hw1 hw2 => by
    have hbw : b0 ≠ w := fun e => disjoint_left.mp hBW hb0B (e ▸ (mem_inter.mp hw1).2)
    have hsub : ({b0, w} : Finset (Fin n)) ⊆ X1 ∩ X2 :=
      insert_subset (mem_inter.mpr ⟨hb0X1, hb0X2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp hw2).1⟩))
    have hle := (card_le_card hsub).trans (hlin X1 hX1 X2 hX2 hX12)
    rw [card_pair hbw] at hle; omega
  have hFB4 : ((X1 ∩ W) ∪ (X2 ∩ W)).card = 4 := by
    rw [card_union_of_disjoint hd12, hXW2 X1 hX1, hXW2 X2 hX2]
  -- Every block `X ∈ TB` with `b0 ∉ X` hits `X1 ∩ W` and `X2 ∩ W`, hence `X ∩ W ⊆ (X1 ∩ W) ∪ (X2 ∩ W)`!
  have hnot_b0_prop : ∀ X ∈ TB, b0 ∉ X →
      (X ∩ (X1 ∩ W)).Nonempty ∧ (X ∩ (X2 ∩ W)).Nonempty ∧ X ∩ W ⊆ (X1 ∩ W) ∪ (X2 ∩ W) := by
    intro X hX hb0not
    have hhit : ∀ Y ∈ TB, b0 ∈ Y → (X ∩ (Y ∩ W)).Nonempty := fun Y hY hb0Y => by
      obtain ⟨w, hw⟩ := hTB_int X hX Y hY
      have hwX := (mem_inter.mp hw).1; have hwY := (mem_inter.mp hw).2
      rcases mem_union.mp ((hTB_prop Y hY).2.2 hwY) with hwB | hwW
      · have hYB_eq : Y ∩ B = {b0} := (eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0Y, hb0B⟩)) (by rw [(hTB_prop Y hY).2.1, card_singleton])).symm
        have hwb : w = b0 := mem_singleton.mp (hYB_eq ▸ mem_inter.mpr ⟨hwY, hwB⟩)
        exact (hb0not (hwb ▸ hwX)).elim
      · exact ⟨w, mem_inter.mpr ⟨hwX, mem_inter.mpr ⟨hwY, hwW⟩⟩⟩
    obtain ⟨w1, hw1⟩ := hhit X1 hX1 hb0X1
    obtain ⟨w2, hw2⟩ := hhit X2 hX2 hb0X2
    have hw12 : w1 ≠ w2 := fun e => disjoint_left.mp hd12 (mem_inter.mp hw1).2 (e ▸ (mem_inter.mp hw2).2)
    have hsub2 : ({w1, w2} : Finset (Fin n)) ⊆ X ∩ W :=
      insert_subset (mem_inter.mpr ⟨(mem_inter.mp hw1).1, (mem_inter.mp (mem_inter.mp hw1).2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hw2).1, (mem_inter.mp (mem_inter.mp hw2).2).2⟩))
    have heq2 : X ∩ W = {w1, w2} := (eq_of_subset_of_card_le hsub2 (by rw [hXW2 X hX, card_pair hw12])).symm
    refine ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩, ?_⟩
    rw [heq2]; exact insert_subset (mem_union_left _ (mem_inter.mp hw1).2) (singleton_subset_iff.mpr (mem_union_right _ (mem_inter.mp hw2).2))
  -- No 3rd block in `TB` can contain `b0` (since non-star gives `X0 ∈ TB` with `b0 ∉ X0`, `X0 ∩ W ⊆ FB`, while any 3rd block at `b0` is disjoint from `FB`)!
  have hb0_eq2 : TB.filter (fun X => b0 ∈ X) = {X1, X2} := by
    have hsub : ({X1, X2} : Finset (Finset (Fin n))) ⊆ TB.filter (fun X => b0 ∈ X) :=
      insert_subset hX1f (singleton_subset_iff.mpr hX2f)
    refine (eq_of_subset_of_card_le hsub ?_).symm
    by_contra hgt2
    rw [card_pair hX12] at hgt2
    obtain ⟨X3, hX3f⟩ := card_pos.mp (by
      have hsd := card_sdiff_of_subset hsub; rw [card_pair hX12] at hsd; omega : 0 < ((TB.filter fun X => b0 ∈ X) \ {X1, X2}).card)
    have hX3 := (mem_filter.mp (mem_sdiff.mp hX3f).1).1
    have hb0X3 := (mem_filter.mp (mem_sdiff.mp hX3f).1).2
    have hX3_ne1 : X3 ≠ X1 := fun e => (mem_sdiff.mp hX3f).2 (by simp [e])
    have hX3_ne2 : X3 ≠ X2 := fun e => (mem_sdiff.mp hX3f).2 (by simp [e])
    have hex0 : ∃ X0 ∈ TB, b0 ∉ X0 := by by_contra h; push Not at h; exact hTB_nonstar ⟨b0, hb0B, h⟩
    obtain ⟨X0, hX0, hb0not⟩ := hex0
    obtain ⟨w, hw⟩ := hTB_int X0 hX0 X3 hX3
    have hwX0 := (mem_inter.mp hw).1; have hwX3 := (mem_inter.mp hw).2
    rcases mem_union.mp ((hTB_prop X3 hX3).2.2 hwX3) with hwB | hwW
    · have h3B : X3 ∩ B = {b0} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0X3, hb0B⟩)) (by rw [(hTB_prop X3 hX3).2.1, card_singleton])).symm
      exact hb0not ((mem_singleton.mp (h3B ▸ mem_inter.mpr ⟨hwX3, hwB⟩)) ▸ hwX0)
    · have hwFB := (hnot_b0_prop X0 hX0 hb0not).2.2 (mem_inter.mpr ⟨hwX0, hwW⟩)
      have hbw : b0 ≠ w := fun e => disjoint_left.mp hBW hb0B (e ▸ hwW)
      rcases mem_union.mp hwFB with hw1 | hw2
      · have hsub' : ({b0, w} : Finset (Fin n)) ⊆ X3 ∩ X1 :=
          insert_subset (mem_inter.mpr ⟨hb0X3, hb0X1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwX3, (mem_inter.mp hw1).1⟩))
        have hle := (card_le_card hsub').trans (hlin X3 hX3 X1 hX1 hX3_ne1)
        rw [card_pair hbw] at hle; omega
      · have hsub' : ({b0, w} : Finset (Fin n)) ⊆ X3 ∩ X2 :=
          insert_subset (mem_inter.mpr ⟨hb0X3, hb0X2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwX3, (mem_inter.mp hw2).1⟩))
        have hle := (card_le_card hsub').trans (hlin X3 hX3 X2 hX2 hX3_ne2)
        rw [card_pair hbw] at hle; omega
  have hrest_card : (TB.filter fun X => b0 ∉ X).card = 2 := by
    have hsp := card_filter_add_card_filter_not (s := TB) (p := fun X => b0 ∈ X)
    rw [hb0_eq2, card_pair hX12, hTB4] at hsp; omega
  obtain ⟨X3, X4, hX34, hrest_eq⟩ := card_eq_two.mp hrest_card
  have hX3f : X3 ∈ TB.filter fun X => b0 ∉ X := hrest_eq ▸ by simp
  have hX4f : X4 ∈ TB.filter fun X => b0 ∉ X := hrest_eq ▸ by simp
  have hX3 := (mem_filter.mp hX3f).1; have hb0X3 := (mem_filter.mp hX3f).2
  have hX4 := (mem_filter.mp hX4f).1; have hb0X4 := (mem_filter.mp hX4f).2
  have hp3 := hnot_b0_prop X3 hX3 hb0X3
  have hp4 := hnot_b0_prop X4 hX4 hb0X4
  have hTBeq : TB = {X1, X2, X3, X4} := by
    ext X
    by_cases hb : b0 ∈ X
    · have h1 : X ∈ TB ↔ X ∈ ({X1, X2} : Finset (Finset (Fin n))) := by
        rw [← hb0_eq2, mem_filter]; exact ⟨fun h => ⟨h, hb⟩, fun h => h.1⟩
      simp only [mem_insert, mem_singleton] at h1 ⊢
      constructor
      · intro hX; rcases h1.mp hX with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · rintro (rfl | rfl | rfl | rfl)
        · exact hX1
        · exact hX2
        · exact (hb0X3 hb).elim
        · exact (hb0X4 hb).elim
    · have h2 : X ∈ TB ↔ X ∈ ({X3, X4} : Finset (Finset (Fin n))) := by
        rw [← hrest_eq, mem_filter]; exact ⟨fun h => ⟨h, hb⟩, fun h => h.1⟩
      simp only [mem_insert, mem_singleton] at h2 ⊢
      constructor
      · intro hX; rcases h2.mp hX with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact (hb hb0X1).elim
        · exact (hb hb0X2).elim
        · exact hX3
        · exact hX4
  refine ⟨b0, hb0B, X1, hX1, X2, hX2, X3, hX3, X4, hX4, hX12, hb0X1, hb0X2, hb0X3, hb0X4, hX34,
    hd12, hFB4, ?_, hp3.1, hp3.2.1, hp4.1, hp4.2.1, hTBeq⟩
  intro X hX; rw [hTBeq, mem_insert, mem_insert, mem_insert, mem_singleton] at hX
  rcases hX with rfl | rfl | rfl | rfl
  · exact subset_union_left
  · exact subset_union_right
  · exact hp3.2.2
  · exact hp4.2.2

set_option maxHeartbeats 1600000 in
/-- Helper C: when `TB` and `TC` are BOTH non-star of size `4`, `TBC.card <= 7`! -/
private lemma r3_both_4_tbc_le_7 {n : ℕ} {B C W : Finset (Fin n)} {TB TC TBC : Finset (Finset (Fin n))}
    (hBc : B.card = 3) (hCc : C.card = 3) (hBC : Disjoint B C) (hBW : Disjoint B W) (hCW : Disjoint C W)
    (hTB_prop : ∀ X ∈ TB, X.card = 3 ∧ (X ∩ B).card = 1 ∧ X ⊆ B ∪ W)
    (hTC_prop : ∀ Y ∈ TC, Y.card = 3 ∧ (Y ∩ C).card = 1 ∧ Y ⊆ C ∪ W)
    (hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W)
    (hTB_int : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, (X₁ ∩ X₂).Nonempty)
    (hTC_int : ∀ Y₁ ∈ TC, ∀ Y₂ ∈ TC, (Y₁ ∩ Y₂).Nonempty)
    (hTB_ns : ¬ ∃ u ∈ B, ∀ X ∈ TB, u ∈ X) (hTC_ns : ¬ ∃ u ∈ C, ∀ Y ∈ TC, u ∈ Y)
    (hlin : ∀ E₁ ∈ TB ∪ TC ∪ TBC, ∀ E₂ ∈ TB ∪ TC ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1)
    (hno3 : ¬ ∃ X ∈ TB, ∃ Y ∈ TC, ∃ Z ∈ TBC, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z)
    (hTB4 : TB.card = 4) (hTC4 : TC.card = 4) :
    TBC.card ≤ 7 := by
  obtain ⟨b0, hb0B, X1, hX1, X2, hX2, X3, hX3, X4, hX4, hX12, hb0X1, hb0X2, hb0X3, hb0X4, hX34,
    hdX12, hFB4, hTB_subFB, hX3h1, hX3h2, hX4h1, hX4h2, hTBeq⟩ :=
    r3_nonstar_4_struct hBc hBW hTB_prop hTB_int hTB_ns
      (fun E₁ h1 E₂ h2 => hlin E₁ (mem_union_left _ (mem_union_left _ h1)) E₂ (mem_union_left _ (mem_union_left _ h2))) hTB4
  obtain ⟨c0, hc0C, Y1, hY1, Y2, hY2, Y3, hY3, Y4, hY4, hY12, hc0Y1, hc0Y2, hc0Y3, hc0Y4, hY34,
    hdY12, hFC4, hTC_subFC, hY3h1, hY3h2, hY4h1, hY4h2, hTCeq⟩ :=
    r3_nonstar_4_struct hCc hCW hTC_prop hTC_int hTC_ns
      (fun E₁ h1 E₂ h2 => hlin E₁ (mem_union_left _ (mem_union_right _ h1)) E₂ (mem_union_left _ (mem_union_right _ h2))) hTC4
  let FB := (X1 ∩ W) ∪ (X2 ∩ W)
  let FC := (Y1 ∩ W) ∪ (Y2 ∩ W)
  -- Helper: map `Z ∈ TBC` injectively to `(b, c) ∈ B × C`!
  let cellOf : Finset (Fin n) → Finset (Fin n × Fin n) := fun Z => (Z ∩ B) ×ˢ (Z ∩ C)
  -- Even simpler: show AT LEAST 2 pairs `(b, c) ∈ B × C` are NOT covered by any `Z ∈ TBC`!
  let Cov : Finset (Fin n × Fin n) := (B ×ˢ C).filter fun p => ∃ Z ∈ TBC, p.1 ∈ Z ∧ p.2 ∈ Z
  have hTBC_le_Cov : TBC.card ≤ Cov.card := by
    have hex : ∀ Z : {E // E ∈ TBC}, ∃ p ∈ Cov, p.1 ∈ Z.1 ∧ p.2 ∈ Z.1 := fun Z => by
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 Z.2).2.1]; omega)
      obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 Z.2).2.2.1]; omega)
      exact ⟨(b, c), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hb).2, (mem_inter.mp hc).2⟩,
        Z.1, Z.2, (mem_inter.mp hb).1, (mem_inter.mp hc).1⟩, (mem_inter.mp hb).1, (mem_inter.mp hc).1⟩
    choose f hfCov hfb hfc using hex
    have hinj : Function.Injective (fun Z : {E // E ∈ TBC} => (⟨f Z, hfCov Z⟩ : {p // p ∈ Cov})) := by
      intro Z₁ Z₂ heq; by_contra hne
      have hfeq : f Z₁ = f Z₂ := congrArg Subtype.val heq
      have hbc : (f Z₁).1 ≠ (f Z₁).2 := fun e =>
        disjoint_left.mp hBC (mem_product.mp (mem_filter.mp (hfCov Z₁)).1).1 (e ▸ (mem_product.mp (mem_filter.mp (hfCov Z₁)).1).2)
      have hsub : ({(f Z₁).1, (f Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
        insert_subset (mem_inter.mpr ⟨hfb Z₁, hfeq ▸ hfb Z₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfc Z₁, hfeq ▸ hfc Z₂⟩))
      have hle := (card_le_card hsub).trans (hlin Z₁.1 (mem_union_right _ Z₁.2) Z₂.1 (mem_union_right _ Z₂.2) (fun e => hne (Subtype.ext e)))
      rw [card_pair hbc] at hle; omega
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  -- Helper: extract the unique `W`-vertex of `Z ∈ TBC`!
  have hZW : ∀ Z ∈ TBC, ∃ w ∈ W, Z ∩ W = {w} := fun Z hZ => by
    have hdBC : Disjoint (Z ∩ B) (Z ∩ C) := hBC.mono inter_subset_right inter_subset_right
    have heq : Z ∩ W = Z \ ((Z ∩ B) ∪ (Z ∩ C)) := by
      ext x; simp only [mem_inter, mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxZ, hxW⟩; refine ⟨hxZ, ?_⟩
        rintro (⟨_, hxB⟩ | ⟨_, hxC⟩)
        · exact disjoint_left.mp hBW hxB hxW
        · exact disjoint_left.mp hCW hxC hxW
      · rintro ⟨hxZ, hnot⟩
        rcases mem_union.mp ((hTBC_prop Z hZ).2.2.2 hxZ) with hBC' | hxW
        · rcases mem_union.mp hBC' with hxB | hxC
          · exact (hnot (Or.inl ⟨hxZ, hxB⟩)).elim
          · exact (hnot (Or.inr ⟨hxZ, hxC⟩)).elim
        · exact ⟨hxZ, hxW⟩
    have h1 : (Z ∩ W).card = 1 := by
      rw [heq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
        card_union_of_disjoint hdBC, (hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.1, (hTBC_prop Z hZ).2.2.1]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp h1
    exact ⟨w, (mem_inter.mp (hw_eq ▸ mem_singleton_self w)).2, hw_eq⟩
  -- Linearity helper: `Z ∈ TBC` with `b0 ∈ Z` cannot hit `FB`, and `c0 ∈ Z` cannot hit `FC`!
  have hb0_disj_FB : ∀ Z ∈ TBC, b0 ∈ Z → Disjoint Z FB := fun Z hZ hb0Z => disjoint_left.mpr fun w hwZ hwFB => by
    have hne : ∀ X ∈ TB, Z ≠ X := fun X hX e => by
      obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z hZ).2.2.1]; omega)
      rcases mem_union.mp ((hTB_prop X hX).2.2 (e ▸ (mem_inter.mp hc).1)) with hB | hW
      · exact disjoint_left.mp hBC hB (mem_inter.mp hc).2
      · exact disjoint_left.mp hCW (mem_inter.mp hc).2 hW
    rcases mem_union.mp hwFB with hw1 | hw2
    · have hbw : b0 ≠ w := fun e => disjoint_left.mp hBW hb0B (e ▸ (mem_inter.mp hw1).2)
      have hsub : ({b0, w} : Finset (Fin n)) ⊆ Z ∩ X1 :=
        insert_subset (mem_inter.mpr ⟨hb0Z, hb0X1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ, (mem_inter.mp hw1).1⟩))
      have hle := (card_le_card hsub).trans (hlin Z (mem_union_right _ hZ) X1 (mem_union_left _ (mem_union_left _ hX1)) (hne X1 hX1))
      rw [card_pair hbw] at hle; omega
    · have hbw : b0 ≠ w := fun e => disjoint_left.mp hBW hb0B (e ▸ (mem_inter.mp hw2).2)
      have hsub : ({b0, w} : Finset (Fin n)) ⊆ Z ∩ X2 :=
        insert_subset (mem_inter.mpr ⟨hb0Z, hb0X2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ, (mem_inter.mp hw2).1⟩))
      have hle := (card_le_card hsub).trans (hlin Z (mem_union_right _ hZ) X2 (mem_union_left _ (mem_union_left _ hX2)) (hne X2 hX2))
      rw [card_pair hbw] at hle; omega
  have hc0_disj_FC : ∀ Z ∈ TBC, c0 ∈ Z → Disjoint Z FC := fun Z hZ hc0Z => disjoint_left.mpr fun w hwZ hwFC => by
    have hne : ∀ Y ∈ TC, Z ≠ Y := fun Y hY e => by
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop Z hZ).2.1]; omega)
      rcases mem_union.mp ((hTC_prop Y hY).2.2 (e ▸ (mem_inter.mp hb).1)) with hC | hW
      · exact disjoint_left.mp hBC (mem_inter.mp hb).2 hC
      · exact disjoint_left.mp hBW (mem_inter.mp hb).2 hW
    rcases mem_union.mp hwFC with hw1 | hw2
    · have hcw : c0 ≠ w := fun e => disjoint_left.mp hCW hc0C (e ▸ (mem_inter.mp hw1).2)
      have hsub : ({c0, w} : Finset (Fin n)) ⊆ Z ∩ Y1 :=
        insert_subset (mem_inter.mpr ⟨hc0Z, hc0Y1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ, (mem_inter.mp hw1).1⟩))
      have hle := (card_le_card hsub).trans (hlin Z (mem_union_right _ hZ) Y1 (mem_union_left _ (mem_union_right _ hY1)) (hne Y1 hY1))
      rw [card_pair hcw] at hle; omega
    · have hcw : c0 ≠ w := fun e => disjoint_left.mp hCW hc0C (e ▸ (mem_inter.mp hw2).2)
      have hsub : ({c0, w} : Finset (Fin n)) ⊆ Z ∩ Y2 :=
        insert_subset (mem_inter.mpr ⟨hc0Z, hc0Y2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ, (mem_inter.mp hw2).1⟩))
      have hle := (card_le_card hsub).trans (hlin Z (mem_union_right _ hZ) Y2 (mem_union_left _ (mem_union_right _ hY2)) (hne Y2 hY2))
      rw [card_pair hcw] at hle; omega
  -- Helper: `FB ≠ FC` (else `4 + 4 = 8 > 6` pairs inside `FB`)!
  have hFB_ne_FC : FB ≠ FC := fun hFBeq => by
    have hW2_in : ∀ E ∈ TB ∪ TC, E ∩ W ∈ FB.powersetCard 2 := fun E hE => by
      rcases mem_union.mp hE with hX | hY
      · have heq : E ∩ W = E \ (E ∩ B) := by
          ext w; simp only [mem_inter, mem_sdiff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩,
            fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop E hX).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
        exact mem_powersetCard.mpr ⟨hTB_subFB E hX, by rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop E hX).1, (hTB_prop E hX).2.1]⟩
      · have heq : E ∩ W = E \ (E ∩ C) := by
          ext w; simp only [mem_inter, mem_sdiff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩,
            fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop E hY).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
        exact mem_powersetCard.mpr ⟨hFBeq ▸ hTC_subFC E hY, by rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop E hY).1, (hTC_prop E hY).2.1]⟩
    have hinj : Set.InjOn (fun E => E ∩ W) ((TB ∪ TC : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := fun E₁ h1 E₂ h2 heq => by
      dsimp only at heq
      have h1' : E₁ ∈ TB ∪ TC := mem_coe.mp h1
      have h2' : E₂ ∈ TB ∪ TC := mem_coe.mp h2
      by_contra hne
      have hsub : E₁ ∩ W ⊆ E₁ ∩ E₂ := fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (heq ▸ hw)).1⟩
      have hle := (card_le_card hsub).trans (hlin E₁ (mem_union_left _ h1') E₂ (mem_union_left _ h2') hne)
      have hc2 := (mem_powersetCard.mp (hW2_in E₁ h1')).2; omega
    have hdisj_BC : Disjoint TB TC := disjoint_left.mpr fun E hX hY => by
      obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop E hX).2.1]; omega)
      rcases mem_union.mp ((hTC_prop E hY).2.2 (mem_inter.mp hb).1) with hC | hW
      · exact disjoint_left.mp hBC (mem_inter.mp hb).2 hC
      · exact disjoint_left.mp hBW (mem_inter.mp hb).2 hW
    have hle := card_le_card (image_subset_iff.mpr hW2_in)
    rw [card_image_of_injOn hinj, card_union_of_disjoint hdisj_BC, card_powersetCard, hFB4, hTB4, hTC4] at hle
    have hc42 : Nat.choose 4 2 = 6 := by decide
    omega
  -- Helper: if some `X ∈ {X1, X2}` is disjoint from `FC`, then at most `2` cells of `(B \ {b0}) × (C \ {c0})` are in `Cov` -> `Cov.card <= 7`!
  have hkill_X_disj_FC : ∀ X ∈ ({X1, X2} : Finset (Finset (Fin n))), Disjoint (X ∩ W) FC → TBC.card ≤ 7 := by
    intro X hX hdXFC
    have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX1; rw [mem_singleton.mp h]; exact hX2
    have hb0X : b0 ∈ X := by rcases mem_insert.mp hX with rfl | h; exact hb0X1; rw [mem_singleton.mp h]; exact hb0X2
    have hXhit : ∀ E ∈ ({X3, X4} : Finset (Finset (Fin n))), (E ∩ (X ∩ W)).Nonempty := by
      intro E hE
      rcases mem_insert.mp hX with rfl | hX'
      · rcases mem_insert.mp hE with rfl | hE'; exact hX3h1; rw [mem_singleton.mp hE']; exact hX4h1
      · rw [mem_singleton.mp hX']
        rcases mem_insert.mp hE with rfl | hE'; exact hX3h2; rw [mem_singleton.mp hE']; exact hX4h2
    -- Every `Z ∈ TBC` with `b0 ∉ Z ∧ c0 ∉ Z` MUST hit `X ∩ W` (since `Z` misses at least one of `Y1, Y2`, which is disjoint from `X`)!
    let Mid := TBC.filter fun Z => b0 ∉ Z ∧ c0 ∉ Z
    have hMid_hit : ∀ Z ∈ Mid, (Z ∩ (X ∩ W)).Nonempty := by
      intro Z hZ
      have hZT := (mem_filter.mp hZ).1; have hb0n := (mem_filter.mp hZ).2.1; have hc0n := (mem_filter.mp hZ).2.2
      by_contra hno
      have hdZX : Disjoint Z X := disjoint_left.mpr fun u huZ huX => by
        rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
        · have hXB : X ∩ B = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0X, hb0B⟩))
            (by rw [(hTB_prop X hXTB).2.1, card_singleton])).symm
          exact hb0n ((mem_singleton.mp (hXB ▸ mem_inter.mpr ⟨huX, huB⟩)) ▸ huZ)
        · exact hno ⟨u, mem_inter.mpr ⟨huZ, mem_inter.mpr ⟨huX, huW⟩⟩⟩
      obtain ⟨w, _, hZWeq⟩ := hZW Z hZT
      -- `w` can hit at most one of `Y1 ∩ W, Y2 ∩ W` (disjoint)!
      have hexY : ∃ Y ∈ TC, Disjoint X Y ∧ Disjoint Y Z := by
        by_cases hw1 : w ∈ Y1 ∩ W
        · refine ⟨Y2, hY2, ?_, ?_⟩
          · exact disjoint_left.mpr fun u huX huY2 => by
              rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
              · rcases mem_union.mp ((hTC_prop Y2 hY2).2.2 huY2) with huC | huW2
                · exact disjoint_left.mp hBC huB huC
                · exact disjoint_left.mp hBW huB huW2
              · exact disjoint_left.mp hdXFC (mem_inter.mpr ⟨huX, huW⟩) (mem_union_right _ (mem_inter.mpr ⟨huY2, huW⟩))
          · exact disjoint_left.mpr fun u huY2 huZ => by
              rcases mem_union.mp ((hTC_prop Y2 hY2).2.2 huY2) with huC | huW
              · have hYC : Y2 ∩ C = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0Y2, hc0C⟩))
                  (by rw [(hTC_prop Y2 hY2).2.1, card_singleton])).symm
                exact hc0n ((mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨huY2, huC⟩)) ▸ huZ)
              · have huw : u = w := mem_singleton.mp (hZWeq ▸ mem_inter.mpr ⟨huZ, huW⟩)
                exact disjoint_left.mp hdY12 hw1 (huw ▸ mem_inter.mpr ⟨huY2, huW⟩)
        · refine ⟨Y1, hY1, ?_, ?_⟩
          · exact disjoint_left.mpr fun u huX huY1 => by
              rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
              · rcases mem_union.mp ((hTC_prop Y1 hY1).2.2 huY1) with huC | huW1
                · exact disjoint_left.mp hBC huB huC
                · exact disjoint_left.mp hBW huB huW1
              · exact disjoint_left.mp hdXFC (mem_inter.mpr ⟨huX, huW⟩) (mem_union_left _ (mem_inter.mpr ⟨huY1, huW⟩))
          · exact disjoint_left.mpr fun u huY1 huZ => by
              rcases mem_union.mp ((hTC_prop Y1 hY1).2.2 huY1) with huC | huW
              · have hYC : Y1 ∩ C = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0Y1, hc0C⟩))
                  (by rw [(hTC_prop Y1 hY1).2.1, card_singleton])).symm
                exact hc0n ((mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨huY1, huC⟩)) ▸ huZ)
              · have huw : u = w := mem_singleton.mp (hZWeq ▸ mem_inter.mpr ⟨huZ, huW⟩)
                exact hw1 (huw ▸ mem_inter.mpr ⟨huY1, huW⟩)
      obtain ⟨Y, hY, hdXY, hdYZ⟩ := hexY
      exact hno3 ⟨X, hXTB, Y, hY, Z, hZT, hdXY, hdZX.symm, hdYZ⟩
    -- Count `(b, w) ∈ (B.erase b0) × (X ∩ W)` (`4` pairs total): `X3, X4` use 2 of them, and `Mid` injects into the rest!
    have hMid_le2 : Mid.card ≤ 2 := by
      let AllP := (B.erase b0) ×ˢ (X ∩ W)
      have hAllP4 : AllP.card = 4 := by
        have hXW2 : (X ∩ W).card = 2 := by
          have heq : X ∩ W = X \ (X ∩ B) := by
            ext w; simp only [mem_inter, mem_sdiff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩,
              fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X hXTB).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X hXTB).1, (hTB_prop X hXTB).2.1]
        rw [card_product, card_erase_of_mem hb0B, hBc, hXW2]
      have hex_pair : ∀ E : {A // A ∈ ({X3, X4} : Finset (Finset (Fin n))) ∪ Mid}, ∃ p ∈ AllP, p.1 ∈ E.1 ∧ p.2 ∈ E.1 := fun E => by
        rcases mem_union.mp E.2 with h34 | hM
        · have hETB : E.1 ∈ TB := by rcases mem_insert.mp h34 with h | h; rw [h]; exact hX3; rw [mem_singleton.mp h]; exact hX4
          have hb0n : b0 ∉ E.1 := by rcases mem_insert.mp h34 with h | h; rw [h]; exact hb0X3; rw [mem_singleton.mp h]; exact hb0X4
          obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop E.1 hETB).2.1]; omega)
          obtain ⟨w, hw⟩ := hXhit E.1 h34
          exact ⟨(b, w), mem_product.mpr ⟨mem_erase.mpr ⟨fun e => hb0n (e ▸ (mem_inter.mp hb).1), (mem_inter.mp hb).2⟩, (mem_inter.mp hw).2⟩,
            (mem_inter.mp hb).1, (mem_inter.mp hw).1⟩
        · have hZT := (mem_filter.mp hM).1
          obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop E.1 hZT).2.1]; omega)
          obtain ⟨w, hw⟩ := hMid_hit E.1 hM
          exact ⟨(b, w), mem_product.mpr ⟨mem_erase.mpr ⟨fun e => (mem_filter.mp hM).2.1 (e ▸ (mem_inter.mp hb).1), (mem_inter.mp hb).2⟩, (mem_inter.mp hw).2⟩,
            (mem_inter.mp hb).1, (mem_inter.mp hw).1⟩
      choose pOf hpAll hpb hpw using hex_pair
      have hinj : Function.Injective (fun E : {A // A ∈ ({X3, X4} : Finset (Finset (Fin n))) ∪ Mid} => (⟨pOf E, hpAll E⟩ : {p // p ∈ AllP})) := by
        intro E₁ E₂ heq; by_contra hne
        have hpeq : pOf E₁ = pOf E₂ := congrArg Subtype.val heq
        have hbw : (pOf E₁).1 ≠ (pOf E₁).2 := fun e =>
          disjoint_left.mp hBW (erase_subset _ _ (mem_product.mp (hpAll E₁)).1) (e ▸ (mem_inter.mp (mem_product.mp (hpAll E₁)).2).2)
        have hmem_all : ∀ E ∈ ({X3, X4} : Finset (Finset (Fin n))) ∪ Mid, E ∈ TB ∪ TC ∪ TBC := fun E hE => by
          rcases mem_union.mp hE with h34 | hM
          · rcases mem_insert.mp h34 with rfl | h
            · exact mem_union_left _ (mem_union_left _ hX3)
            · rw [mem_singleton.mp h]; exact mem_union_left _ (mem_union_left _ hX4)
          · exact mem_union_right _ (mem_filter.mp hM).1
        have hsub : ({(pOf E₁).1, (pOf E₁).2} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 :=
          insert_subset (mem_inter.mpr ⟨hpb E₁, hpeq ▸ hpb E₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpw E₁, hpeq ▸ hpw E₂⟩))
        have hle := (card_le_card hsub).trans (hlin E₁.1 (hmem_all E₁.1 E₁.2) E₂.1 (hmem_all E₂.1 E₂.2) (fun e => hne (Subtype.ext e)))
        rw [card_pair hbw] at hle; omega
      have hdisj_34 : Disjoint ({X3, X4} : Finset (Finset (Fin n))) Mid := disjoint_left.mpr fun E h34 hM => by
        have hETB : E ∈ TB := by rcases mem_insert.mp h34 with rfl | h; exact hX3; rw [mem_singleton.mp h]; exact hX4
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop E (mem_filter.mp hM).1).2.2.1]; omega)
        rcases mem_union.mp ((hTB_prop E hETB).2.2 (mem_inter.mp hc).1) with hB | hW
        · exact disjoint_left.mp hBC hB (mem_inter.mp hc).2
        · exact disjoint_left.mp hCW (mem_inter.mp hc).2 hW
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at hle
      rw [card_union_of_disjoint hdisj_34, card_pair hX34, hAllP4] at hle; omega
    -- Out of `TBC`, `TBC \ Mid` has `b0 ∈ Z ∨ c0 ∈ Z` (`<= 5` cells in `B × C`), so `TBC <= 5 + 2 = 7`!
    have hrest_le5 : (TBC \ Mid).card ≤ 5 := by
      have hsub : (TBC \ Mid) ⊆ TBC.filter (fun Z => b0 ∈ Z) ∪ TBC.filter (fun Z => c0 ∈ Z) := fun Z hZ => by
        have hZT := (mem_sdiff.mp hZ).1
        by_cases hb : b0 ∈ Z
        · exact mem_union_left _ (mem_filter.mpr ⟨hZT, hb⟩)
        · by_cases hc : c0 ∈ Z
          · exact mem_union_right _ (mem_filter.mpr ⟨hZT, hc⟩)
          · exact ((mem_sdiff.mp hZ).2 (mem_filter.mpr ⟨hZT, hb, hc⟩)).elim
      -- Even cleaner: `TBC \ Mid` injects into `((B ×ˢ C).filter fun p => p.1 = b0 ∨ p.2 = c0)` of card `5`!
      have h5 : ((B ×ˢ C).filter fun p => p.1 = b0 ∨ p.2 = c0).card = 5 := by
        have hsp := card_filter_add_card_filter_not (s := B ×ˢ C) (p := fun p => p.1 = b0 ∨ p.2 = c0)
        have hnot : ((B ×ˢ C).filter fun p => ¬ (p.1 = b0 ∨ p.2 = c0)) = (B.erase b0) ×ˢ (C.erase c0) := by
          ext ⟨b, c⟩; simp only [mem_filter, mem_product, mem_erase]; tauto
        rw [hnot, card_product, card_product, card_erase_of_mem hb0B, card_erase_of_mem hc0C, hBc, hCc] at hsp; omega
      have hex : ∀ Z : {E // E ∈ TBC \ Mid}, ∃ p ∈ (B ×ˢ C).filter (fun p => p.1 = b0 ∨ p.2 = c0), p.1 ∈ Z.1 ∧ p.2 ∈ Z.1 := fun Z => by
        have hZT := (mem_sdiff.mp Z.2).1
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.1]; omega)
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.2.1]; omega)
        have hor : b = b0 ∨ c = c0 := by
          by_contra hno; push Not at hno
          have hb0n : b0 ∉ Z.1 := fun h => by
            have hZB : Z.1 ∩ B = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by rw [(hTBC_prop Z.1 hZT).2.1, card_singleton])).symm
            exact hno.1 (mem_singleton.mp (hZB ▸ mem_inter.mpr ⟨h, hb0B⟩)).symm
          have hc0n : c0 ∉ Z.1 := fun h => by
            have hZC : Z.1 ∩ C = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) (by rw [(hTBC_prop Z.1 hZT).2.2.1, card_singleton])).symm
            exact hno.2 (mem_singleton.mp (hZC ▸ mem_inter.mpr ⟨h, hc0C⟩)).symm
          exact (mem_sdiff.mp Z.2).2 (mem_filter.mpr ⟨hZT, hb0n, hc0n⟩)
        exact ⟨(b, c), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hb).2, (mem_inter.mp hc).2⟩, hor⟩,
          (mem_inter.mp hb).1, (mem_inter.mp hc).1⟩
      choose f hf5 hfb hfc using hex
      have hinj : Function.Injective (fun Z : {E // E ∈ TBC \ Mid} => (⟨f Z, hf5 Z⟩ : {p // p ∈ (B ×ˢ C).filter fun p => p.1 = b0 ∨ p.2 = c0})) := by
        intro Z₁ Z₂ heq; by_contra hne
        have hfeq : f Z₁ = f Z₂ := congrArg Subtype.val heq
        have hbc : (f Z₁).1 ≠ (f Z₁).2 := fun e =>
          disjoint_left.mp hBC (mem_product.mp (mem_filter.mp (hf5 Z₁)).1).1 (e ▸ (mem_product.mp (mem_filter.mp (hf5 Z₁)).1).2)
        have hsub' : ({(f Z₁).1, (f Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
          insert_subset (mem_inter.mpr ⟨hfb Z₁, hfeq ▸ hfb Z₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfc Z₁, hfeq ▸ hfc Z₂⟩))
        have hle := (card_le_card hsub').trans (hlin Z₁.1 (mem_union_right _ (mem_sdiff.mp Z₁.2).1) Z₂.1 (mem_union_right _ (mem_sdiff.mp Z₂.2).1) (fun e => hne (Subtype.ext e)))
        rw [card_pair hbc] at hle; omega
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe, h5] at hle; exact hle
    have hsd := card_sdiff_add_card_eq_card (filter_subset (fun Z => b0 ∉ Z ∧ c0 ∉ Z) TBC)
    change (TBC \ Mid).card + Mid.card = TBC.card at hsd; omega
  -- Symmetric helper if some `Y ∈ {Y1, Y2}` is disjoint from `FB`!
  have hkill_Y_disj_FB : ∀ Y ∈ ({Y1, Y2} : Finset (Finset (Fin n))), Disjoint (Y ∩ W) FB → TBC.card ≤ 7 := by
    intro Y hY hdYFB
    have hlin_sym : ∀ E₁ ∈ TC ∪ TB ∪ TBC, ∀ E₂ ∈ TC ∪ TB ∪ TBC, E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1 := fun E₁ h1 E₂ h2 => by
      have h1' : E₁ ∈ TB ∪ TC ∪ TBC := by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
      have h2' : E₂ ∈ TB ∪ TC ∪ TBC := by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
      exact hlin E₁ h1' E₂ h2'
    have hno3_sym : ¬ ∃ Y ∈ TC, ∃ X ∈ TB, ∃ Z ∈ TBC, Disjoint Y X ∧ Disjoint Y Z ∧ Disjoint X Z := by
      rintro ⟨Y', hY', X', hX', Z', hZ', d1, d2, d3⟩; exact hno3 ⟨X', hX', Y', hY', Z', hZ', d1.symm, d3, d2⟩
    -- Directly mirror the 3-line Mid argument for `Y`!
    have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY1; rw [mem_singleton.mp h]; exact hY2
    have hc0Y : c0 ∈ Y := by rcases mem_insert.mp hY with rfl | h; exact hc0Y1; rw [mem_singleton.mp h]; exact hc0Y2
    have hYhit : ∀ E ∈ ({Y3, Y4} : Finset (Finset (Fin n))), (E ∩ (Y ∩ W)).Nonempty := by
      intro E hE
      rcases mem_insert.mp hY with rfl | hY'
      · rcases mem_insert.mp hE with rfl | hE'; exact hY3h1; rw [mem_singleton.mp hE']; exact hY4h1
      · rw [mem_singleton.mp hY']
        rcases mem_insert.mp hE with rfl | hE'; exact hY3h2; rw [mem_singleton.mp hE']; exact hY4h2
    let Mid := TBC.filter fun Z => b0 ∉ Z ∧ c0 ∉ Z
    have hMid_hit : ∀ Z ∈ Mid, (Z ∩ (Y ∩ W)).Nonempty := by
      intro Z hZ
      have hZT := (mem_filter.mp hZ).1; have hb0n := (mem_filter.mp hZ).2.1; have hc0n := (mem_filter.mp hZ).2.2
      by_contra hno
      have hdZY : Disjoint Z Y := disjoint_left.mpr fun u huZ huY => by
        rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW
        · have hYC : Y ∩ C = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0Y, hc0C⟩))
            (by rw [(hTC_prop Y hYTC).2.1, card_singleton])).symm
          exact hc0n ((mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨huY, huC⟩)) ▸ huZ)
        · exact hno ⟨u, mem_inter.mpr ⟨huZ, mem_inter.mpr ⟨huY, huW⟩⟩⟩
      obtain ⟨w, _, hZWeq⟩ := hZW Z hZT
      have hexX : ∃ X ∈ TB, Disjoint X Y ∧ Disjoint X Z := by
        by_cases hw1 : w ∈ X1 ∩ W
        · refine ⟨X2, hX2, ?_, ?_⟩
          · exact disjoint_left.mpr fun u huX2 huY => by
              rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW
              · rcases mem_union.mp ((hTB_prop X2 hX2).2.2 huX2) with huB | huW2
                · exact disjoint_left.mp hBC huB huC
                · exact disjoint_left.mp hCW huC huW2
              · exact disjoint_left.mp hdYFB (mem_inter.mpr ⟨huY, huW⟩) (mem_union_right _ (mem_inter.mpr ⟨huX2, huW⟩))
          · exact disjoint_left.mpr fun u huX2 huZ => by
              rcases mem_union.mp ((hTB_prop X2 hX2).2.2 huX2) with huB | huW
              · have hXB : X2 ∩ B = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0X2, hb0B⟩))
                  (by rw [(hTB_prop X2 hX2).2.1, card_singleton])).symm
                exact hb0n ((mem_singleton.mp (hXB ▸ mem_inter.mpr ⟨huX2, huB⟩)) ▸ huZ)
              · have huw : u = w := mem_singleton.mp (hZWeq ▸ mem_inter.mpr ⟨huZ, huW⟩)
                exact disjoint_left.mp hdX12 hw1 (huw ▸ mem_inter.mpr ⟨huX2, huW⟩)
        · refine ⟨X1, hX1, ?_, ?_⟩
          · exact disjoint_left.mpr fun u huX1 huY => by
              rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW
              · rcases mem_union.mp ((hTB_prop X1 hX1).2.2 huX1) with huB | huW1
                · exact disjoint_left.mp hBC huB huC
                · exact disjoint_left.mp hCW huC huW1
              · exact disjoint_left.mp hdYFB (mem_inter.mpr ⟨huY, huW⟩) (mem_union_left _ (mem_inter.mpr ⟨huX1, huW⟩))
          · exact disjoint_left.mpr fun u huX1 huZ => by
              rcases mem_union.mp ((hTB_prop X1 hX1).2.2 huX1) with huB | huW
              · have hXB : X1 ∩ B = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0X1, hb0B⟩))
                  (by rw [(hTB_prop X1 hX1).2.1, card_singleton])).symm
                exact hb0n ((mem_singleton.mp (hXB ▸ mem_inter.mpr ⟨huX1, huB⟩)) ▸ huZ)
              · have huw : u = w := mem_singleton.mp (hZWeq ▸ mem_inter.mpr ⟨huZ, huW⟩)
                exact hw1 (huw ▸ mem_inter.mpr ⟨huX1, huW⟩)
      obtain ⟨X, hX, hdXY, hdXZ⟩ := hexX
      exact hno3 ⟨X, hX, Y, hYTC, Z, hZT, hdXY, hdXZ, hdZY.symm⟩
    have hMid_le2 : Mid.card ≤ 2 := by
      let AllP := (C.erase c0) ×ˢ (Y ∩ W)
      have hAllP4 : AllP.card = 4 := by
        have hYW2 : (Y ∩ W).card = 2 := by
          have heq : Y ∩ W = Y \ (Y ∩ C) := by
            ext w; simp only [mem_inter, mem_sdiff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩,
              fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop Y hYTC).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop Y hYTC).1, (hTC_prop Y hYTC).2.1]
        rw [card_product, card_erase_of_mem hc0C, hCc, hYW2]
      have hex_pair : ∀ E : {A // A ∈ ({Y3, Y4} : Finset (Finset (Fin n))) ∪ Mid}, ∃ p ∈ AllP, p.1 ∈ E.1 ∧ p.2 ∈ E.1 := fun E => by
        rcases mem_union.mp E.2 with h34 | hM
        · have hETC : E.1 ∈ TC := by rcases mem_insert.mp h34 with h | h; rw [h]; exact hY3; rw [mem_singleton.mp h]; exact hY4
          have hc0n : c0 ∉ E.1 := by rcases mem_insert.mp h34 with h | h; rw [h]; exact hc0Y3; rw [mem_singleton.mp h]; exact hc0Y4
          obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTC_prop E.1 hETC).2.1]; omega)
          obtain ⟨w, hw⟩ := hYhit E.1 h34
          exact ⟨(c, w), mem_product.mpr ⟨mem_erase.mpr ⟨fun e => hc0n (e ▸ (mem_inter.mp hc).1), (mem_inter.mp hc).2⟩, (mem_inter.mp hw).2⟩,
            (mem_inter.mp hc).1, (mem_inter.mp hw).1⟩
        · have hZT := (mem_filter.mp hM).1
          obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop E.1 hZT).2.2.1]; omega)
          obtain ⟨w, hw⟩ := hMid_hit E.1 hM
          exact ⟨(c, w), mem_product.mpr ⟨mem_erase.mpr ⟨fun e => (mem_filter.mp hM).2.2 (e ▸ (mem_inter.mp hc).1), (mem_inter.mp hc).2⟩, (mem_inter.mp hw).2⟩,
            (mem_inter.mp hc).1, (mem_inter.mp hw).1⟩
      choose pOf hpAll hpc hpw using hex_pair
      have hinj : Function.Injective (fun E : {A // A ∈ ({Y3, Y4} : Finset (Finset (Fin n))) ∪ Mid} => (⟨pOf E, hpAll E⟩ : {p // p ∈ AllP})) := by
        intro E₁ E₂ heq; by_contra hne
        have hpeq : pOf E₁ = pOf E₂ := congrArg Subtype.val heq
        have hcw : (pOf E₁).1 ≠ (pOf E₁).2 := fun e =>
          disjoint_left.mp hCW (erase_subset _ _ (mem_product.mp (hpAll E₁)).1) (e ▸ (mem_inter.mp (mem_product.mp (hpAll E₁)).2).2)
        have hmem_all : ∀ E ∈ ({Y3, Y4} : Finset (Finset (Fin n))) ∪ Mid, E ∈ TB ∪ TC ∪ TBC := fun E hE => by
          rcases mem_union.mp hE with h34 | hM
          · rcases mem_insert.mp h34 with rfl | h
            · exact mem_union_left _ (mem_union_right _ hY3)
            · rw [mem_singleton.mp h]; exact mem_union_left _ (mem_union_right _ hY4)
          · exact mem_union_right _ (mem_filter.mp hM).1
        have hsub : ({(pOf E₁).1, (pOf E₁).2} : Finset (Fin n)) ⊆ E₁.1 ∩ E₂.1 :=
          insert_subset (mem_inter.mpr ⟨hpc E₁, hpeq ▸ hpc E₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpw E₁, hpeq ▸ hpw E₂⟩))
        have hle := (card_le_card hsub).trans (hlin E₁.1 (hmem_all E₁.1 E₁.2) E₂.1 (hmem_all E₂.1 E₂.2) (fun e => hne (Subtype.ext e)))
        rw [card_pair hcw] at hle; omega
      have hdisj_34 : Disjoint ({Y3, Y4} : Finset (Finset (Fin n))) Mid := disjoint_left.mpr fun E h34 hM => by
        have hETC : E ∈ TC := by rcases mem_insert.mp h34 with rfl | h; exact hY3; rw [mem_singleton.mp h]; exact hY4
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop E (mem_filter.mp hM).1).2.1]; omega)
        rcases mem_union.mp ((hTC_prop E hETC).2.2 (mem_inter.mp hb).1) with hC | hW
        · exact disjoint_left.mp hBC (mem_inter.mp hb).2 hC
        · exact disjoint_left.mp hBW (mem_inter.mp hb).2 hW
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at hle
      rw [card_union_of_disjoint hdisj_34, card_pair hY34, hAllP4] at hle; omega
    have hrest_le5 : (TBC \ Mid).card ≤ 5 := by
      have h5 : ((B ×ˢ C).filter fun p => p.1 = b0 ∨ p.2 = c0).card = 5 := by
        have hsp := card_filter_add_card_filter_not (s := B ×ˢ C) (p := fun p => p.1 = b0 ∨ p.2 = c0)
        have hnot : ((B ×ˢ C).filter fun p => ¬ (p.1 = b0 ∨ p.2 = c0)) = (B.erase b0) ×ˢ (C.erase c0) := by
          ext ⟨b, c⟩; simp only [mem_filter, mem_product, mem_erase]; tauto
        rw [hnot, card_product, card_product, card_erase_of_mem hb0B, card_erase_of_mem hc0C, hBc, hCc] at hsp; omega
      have hex : ∀ Z : {E // E ∈ TBC \ Mid}, ∃ p ∈ (B ×ˢ C).filter (fun p => p.1 = b0 ∨ p.2 = c0), p.1 ∈ Z.1 ∧ p.2 ∈ Z.1 := fun Z => by
        have hZT := (mem_sdiff.mp Z.2).1
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.1]; omega)
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.2.1]; omega)
        have hor : b = b0 ∨ c = c0 := by
          by_contra hno; push Not at hno
          have hb0n : b0 ∉ Z.1 := fun h => by
            have hZB : Z.1 ∩ B = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by rw [(hTBC_prop Z.1 hZT).2.1, card_singleton])).symm
            exact hno.1 (mem_singleton.mp (hZB ▸ mem_inter.mpr ⟨h, hb0B⟩)).symm
          have hc0n : c0 ∉ Z.1 := fun h => by
            have hZC : Z.1 ∩ C = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) (by rw [(hTBC_prop Z.1 hZT).2.2.1, card_singleton])).symm
            exact hno.2 (mem_singleton.mp (hZC ▸ mem_inter.mpr ⟨h, hc0C⟩)).symm
          exact (mem_sdiff.mp Z.2).2 (mem_filter.mpr ⟨hZT, hb0n, hc0n⟩)
        exact ⟨(b, c), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hb).2, (mem_inter.mp hc).2⟩, hor⟩,
          (mem_inter.mp hb).1, (mem_inter.mp hc).1⟩
      choose f hf5 hfb hfc using hex
      have hinj : Function.Injective (fun Z : {E // E ∈ TBC \ Mid} => (⟨f Z, hf5 Z⟩ : {p // p ∈ (B ×ˢ C).filter fun p => p.1 = b0 ∨ p.2 = c0})) := by
        intro Z₁ Z₂ heq; by_contra hne
        have hfeq : f Z₁ = f Z₂ := congrArg Subtype.val heq
        have hbc : (f Z₁).1 ≠ (f Z₁).2 := fun e =>
          disjoint_left.mp hBC (mem_product.mp (mem_filter.mp (hf5 Z₁)).1).1 (e ▸ (mem_product.mp (mem_filter.mp (hf5 Z₁)).1).2)
        have hsub' : ({(f Z₁).1, (f Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
          insert_subset (mem_inter.mpr ⟨hfb Z₁, hfeq ▸ hfb Z₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfc Z₁, hfeq ▸ hfc Z₂⟩))
        have hle := (card_le_card hsub').trans (hlin Z₁.1 (mem_union_right _ (mem_sdiff.mp Z₁.2).1) Z₂.1 (mem_union_right _ (mem_sdiff.mp Z₂.2).1) (fun e => hne (Subtype.ext e)))
        rw [card_pair hbc] at hle; omega
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe, h5] at hle; exact hle
    have hsd := card_sdiff_add_card_eq_card (filter_subset (fun Z => b0 ∉ Z ∧ c0 ∉ Z) TBC)
    change (TBC \ Mid).card + Mid.card = TBC.card at hsd; omega
  -- Now assume each of `X1 ∩ W, X2 ∩ W` hits `FC`, and each of `Y1 ∩ W, Y2 ∩ W` hits `FB`!
  -- That forces `|FB ∩ FC| ∈ {2, 3}` (`4` is impossible since `FB ≠ FC`).
  by_cases hd1 : Disjoint (X1 ∩ W) FC
  · exact hkill_X_disj_FC X1 (by simp) hd1
  by_cases hd2 : Disjoint (X2 ∩ W) FC
  · exact hkill_X_disj_FC X2 (by simp) hd2
  by_cases hd3 : Disjoint (Y1 ∩ W) FB
  · exact hkill_Y_disj_FB Y1 (by simp) hd3
  by_cases hd4 : Disjoint (Y2 ∩ W) FB
  · exact hkill_Y_disj_FB Y2 (by simp) hd4
  have h1ne : ((X1 ∩ W) ∩ FC).Nonempty := not_disjoint_iff_nonempty_inter.mp hd1
  have h2ne : ((X2 ∩ W) ∩ FC).Nonempty := not_disjoint_iff_nonempty_inter.mp hd2
  have h3ne : ((Y1 ∩ W) ∩ FB).Nonempty := not_disjoint_iff_nonempty_inter.mp hd3
  have h4ne : ((Y2 ∩ W) ∩ FB).Nonempty := not_disjoint_iff_nonempty_inter.mp hd4
  have hI_le3 : (FB ∩ FC).card ≤ 3 := by
    by_contra hgt3
    have hle4 : (FB ∩ FC).card ≤ 4 := (card_le_card inter_subset_left).trans (by rw [hFB4])
    have h1 : FB ∩ FC = FB := eq_of_subset_of_card_le inter_subset_left (by rw [hFB4]; omega)
    have h2 : FB ∩ FC = FC := eq_of_subset_of_card_le inter_subset_right (by rw [hFC4]; omega)
    exact hFB_ne_FC (h1.symm.trans h2)
  have hI_ge2 : 2 ≤ (FB ∩ FC).card := by
    obtain ⟨u1, hu1⟩ := h1ne; obtain ⟨u2, hu2⟩ := h2ne
    have hne : u1 ≠ u2 := fun e => disjoint_left.mp hdX12 (mem_inter.mp hu1).1 (e ▸ (mem_inter.mp hu2).1)
    have hsub : ({u1, u2} : Finset (Fin n)) ⊆ FB ∩ FC :=
      insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hu1).1, (mem_inter.mp hu1).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hu2).1, (mem_inter.mp hu2).2⟩))
    exact (card_pair hne) ▸ card_le_card hsub
  -- In BOTH `|FB ∩ FC| = 2` and `|FB ∩ FC| = 3`, show `(b0, c0) ∉ Cov` AND at least 1 other cell is `∉ Cov`!
  have hX3W_2 : (X3 ∩ W).card = 2 := by
    have heq : X3 ∩ W = X3 \ (X3 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X3 hX3).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X3 hX3).1, (hTB_prop X3 hX3).2.1]
  have hX4W_2 : (X4 ∩ W).card = 2 := by
    have heq : X4 ∩ W = X4 \ (X4 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X4 hX4).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X4 hX4).1, (hTB_prop X4 hX4).2.1]
  have hY3W_2 : (Y3 ∩ W).card = 2 := by
    have heq : Y3 ∩ W = Y3 \ (Y3 ∩ C) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop Y3 hY3).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop Y3 hY3).1, (hTC_prop Y3 hY3).2.1]
  have hY4W_2 : (Y4 ∩ W).card = 2 := by
    have heq : Y4 ∩ W = Y4 \ (Y4 ∩ C) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop Y4 hY4).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
    rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop Y4 hY4).1, (hTC_prop Y4 hY4).2.1]
  have hW_ne : ∀ E₁ ∈ TB ∪ TC, ∀ E₂ ∈ TB ∪ TC, E₁ ≠ E₂ → (E₁ ∩ W).card = 2 → E₁ ∩ W ≠ E₂ ∩ W := fun E₁ h1 E₂ h2 hne hc2 heq => by
    have hsub : E₁ ∩ W ⊆ E₁ ∩ E₂ := fun w hw => mem_inter.mpr ⟨(mem_inter.mp hw).1, (mem_inter.mp (heq ▸ hw)).1⟩
    have hle := (card_le_card hsub).trans (hlin E₁ (mem_union_left _ h1) E₂ (mem_union_left _ h2) hne)
    omega
  have hdisj_TB_TC : ∀ X ∈ TB, ∀ Y ∈ TC, X ≠ Y := fun X hX Y hY e => by
    obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTB_prop X hX).2.1]; omega)
    rcases mem_union.mp ((hTC_prop Y hY).2.2 (e ▸ (mem_inter.mp hb).1)) with hC | hW
    · exact disjoint_left.mp hBC (mem_inter.mp hb).2 hC
    · exact disjoint_left.mp hBW (mem_inter.mp hb).2 hW
  -- Helper: `(b0, c0) ∉ Cov` whenever there exist `X ∈ {X3, X4}` and `Y ∈ {Y3, Y4}` with `Disjoint (X ∩ W) (Y ∩ W)`!
  have hkill_b0c0 : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))),
      Disjoint (X ∩ W) (Y ∩ W) → (b0, c0) ∉ Cov := by
    intro X hX Y hY hdXY hmem
    obtain ⟨_, Z, hZT, hb0Z, hc0Z⟩ := mem_filter.mp hmem
    have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX3; rw [mem_singleton.mp h]; exact hX4
    have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY3; rw [mem_singleton.mp h]; exact hY4
    have hb0n : b0 ∉ X := by rcases mem_insert.mp hX with rfl | h; exact hb0X3; rw [mem_singleton.mp h]; exact hb0X4
    have hc0n : c0 ∉ Y := by rcases mem_insert.mp hY with rfl | h; exact hc0Y3; rw [mem_singleton.mp h]; exact hc0Y4
    have hZB_eq : Z ∩ B = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0Z, hb0B⟩))
      (by rw [(hTBC_prop Z hZT).2.1, card_singleton])).symm
    have hZC_eq : Z ∩ C = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0Z, hc0C⟩))
      (by rw [(hTBC_prop Z hZT).2.2.1, card_singleton])).symm
    have hdXY' : Disjoint X Y := disjoint_left.mpr fun u huX huY => by
      rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
      · rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW2
        · exact disjoint_left.mp hBC huB huC
        · exact disjoint_left.mp hBW huB huW2
      · exact disjoint_left.mp hdXY (mem_inter.mpr ⟨huX, huW⟩) (mem_inter.mpr ⟨huY, huW⟩)
    have hdXZ : Disjoint X Z := disjoint_left.mpr fun u huX huZ => by
      rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
      · exact hb0n ((mem_singleton.mp (hZB_eq ▸ mem_inter.mpr ⟨huZ, huB⟩)) ▸ huX)
      · exact disjoint_left.mp (hb0_disj_FB Z hZT hb0Z) huZ (hTB_subFB X hXTB (mem_inter.mpr ⟨huX, huW⟩))
    have hdYZ : Disjoint Y Z := disjoint_left.mpr fun u huY huZ => by
      rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW
      · exact hc0n ((mem_singleton.mp (hZC_eq ▸ mem_inter.mpr ⟨huZ, huC⟩)) ▸ huY)
      · exact disjoint_left.mp (hc0_disj_FC Z hZT hc0Z) huZ (hTC_subFC Y hYTC (mem_inter.mpr ⟨huY, huW⟩))
    exact hno3 ⟨X, hXTB, Y, hYTC, Z, hZT, hdXY', hdXZ, hdYZ⟩
  by_cases hI2 : (FB ∩ FC).card = 2
  · -- Case `|FB ∩ FC| = 2`: `X1 ∩ FC = {u}`, `X2 ∩ FC = {v}`, and WLOG `u ∈ Y1, v ∈ Y2` (after checking both orders)!
    obtain ⟨u, hu⟩ := h1ne; obtain ⟨v, hv⟩ := h2ne
    have huv : u ≠ v := fun e => disjoint_left.mp hdX12 (mem_inter.mp hu).1 (e ▸ (mem_inter.mp hv).1)
    have hI_eq : FB ∩ FC = {u, v} := (eq_of_subset_of_card_le
      (insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩)))
      (by rw [hI2, card_pair huv])).symm
    -- Show `(b0, c0) ∉ Cov`: `X3 ∩ W, X4 ∩ W` and `Y3 ∩ W, Y4 ∩ W` cannot all cross-intersect inside `{u, v}`!
    have hb0c0_not : (b0, c0) ∉ Cov := by
      by_contra hmem
      have hall : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))),
          ((X ∩ W) ∩ (Y ∩ W)).Nonempty := fun X hX Y hY => by
        rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hkill_b0c0 X hX Y hY hd hmem
      -- Every `X ∈ {X3, X4}` has `(X ∩ W) ∩ (Y ∩ W) ⊆ FB ∩ FC = {u, v}`!
      have hsub_uv : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))),
          (X ∩ W) ∩ (Y ∩ W) ⊆ {u, v} := fun X hX Y hY z hz => by
        have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX3; rw [mem_singleton.mp h]; exact hX4
        have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY3; rw [mem_singleton.mp h]; exact hY4
        rw [← hI_eq]; exact mem_inter.mpr ⟨hTB_subFB X hXTB (mem_inter.mp hz).1, hTC_subFC Y hYTC (mem_inter.mp hz).2⟩
      -- Note `X3 ∩ W, X4 ∩ W` CANNOT both contain `u` AND both hit `X2 ∩ W` unless one is `{u, v}`!
      have hnot_both_uv : ∀ (A1 A2 : Finset (Fin n)), A1.card = 2 → A2.card = 2 → A1 ≠ A2 →
          (A1 ∩ (X1 ∩ W)).Nonempty → (A1 ∩ (X2 ∩ W)).Nonempty →
          (A2 ∩ (X1 ∩ W)).Nonempty → (A2 ∩ (X2 ∩ W)).Nonempty →
          A1 ⊆ FB → A2 ⊆ FB → A1 ≠ {u, v} → A2 ≠ {u, v} →
          ¬ (u ∈ A1 ∧ u ∈ A2) ∧ ¬ (v ∈ A1 ∧ v ∈ A2) := by
        intro A1 A2 h1c h2c hne ha11 ha12 ha21 ha22 h1s h2s h1uv h2uv
        -- Since `|X2 ∩ W| = 2` and `v ∈ X2 ∩ W`, if `u ∈ A1 ∧ u ∈ A2`, then `A1 ∩ (X2 ∩ W)` and `A2 ∩ (X2 ∩ W)`
        -- are singletons in `(X2 ∩ W).erase v` (size 1!), forcing `A1 = A2`!
        have hX2W2 : (X2 ∩ W).card = 2 := by
          have heq : X2 ∩ W = X2 \ (X2 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X2 hX2).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X2 hX2).1, (hTB_prop X2 hX2).2.1]
        have hX1W2 : (X1 ∩ W).card = 2 := by
          have heq : X1 ∩ W = X1 \ (X1 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X1 hX1).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X1 hX1).1, (hTB_prop X1 hX1).2.1]
        constructor
        · rintro ⟨hu1, hu2⟩
          obtain ⟨v1, hv1⟩ := ha12; obtain ⟨v2, hv2⟩ := ha22
          have huv1 : u ≠ v1 := fun e => disjoint_left.mp hdX12 (mem_inter.mp hu).1 (e ▸ (mem_inter.mp hv1).2)
          have huv2 : u ≠ v2 := fun e => disjoint_left.mp hdX12 (mem_inter.mp hu).1 (e ▸ (mem_inter.mp hv2).2)
          have h1eq : A1 = {u, v1} := (eq_of_subset_of_card_le (insert_subset hu1 (singleton_subset_iff.mpr (mem_inter.mp hv1).1))
            (by rw [h1c, card_pair huv1])).symm
          have h2eq : A2 = {u, v2} := (eq_of_subset_of_card_le (insert_subset hu2 (singleton_subset_iff.mpr (mem_inter.mp hv2).1))
            (by rw [h2c, card_pair huv2])).symm
          have hv1ne : v1 ≠ v := fun e => h1uv (h1eq.trans (by rw [e]))
          have hv2ne : v2 ≠ v := fun e => h2uv (h2eq.trans (by rw [e]))
          have h1er : ((X2 ∩ W).erase v).card = 1 := by rw [card_erase_of_mem (mem_inter.mp hv).1, hX2W2]
          obtain ⟨v', hv'eq⟩ := card_eq_one.mp h1er
          have he1 : v1 = v' := mem_singleton.mp (hv'eq ▸ mem_erase.mpr ⟨hv1ne, (mem_inter.mp hv1).2⟩)
          have he2 : v2 = v' := mem_singleton.mp (hv'eq ▸ mem_erase.mpr ⟨hv2ne, (mem_inter.mp hv2).2⟩)
          exact hne (h1eq.trans (by rw [he1, ← he2]; exact h2eq.symm))
        · rintro ⟨hv1, hv2⟩
          obtain ⟨u1, hu1⟩ := ha11; obtain ⟨u2, hu2⟩ := ha21
          have hu1v : u1 ≠ v := fun e => disjoint_left.mp hdX12 (mem_inter.mp hu1).2 (e ▸ (mem_inter.mp hv).1)
          have hu2v : u2 ≠ v := fun e => disjoint_left.mp hdX12 (mem_inter.mp hu2).2 (e ▸ (mem_inter.mp hv).1)
          have h1eq : A1 = {u1, v} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hu1).1 (singleton_subset_iff.mpr hv1))
            (by rw [h1c, card_pair hu1v])).symm
          have h2eq : A2 = {u2, v} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hu2).1 (singleton_subset_iff.mpr hv2))
            (by rw [h2c, card_pair hu2v])).symm
          have hu1ne : u1 ≠ u := fun e => h1uv (h1eq.trans (by rw [e]))
          have hu2ne : u2 ≠ u := fun e => h2uv (h2eq.trans (by rw [e]))
          have h1er : ((X1 ∩ W).erase u).card = 1 := by rw [card_erase_of_mem (mem_inter.mp hu).1, hX1W2]
          obtain ⟨u', hu'eq⟩ := card_eq_one.mp h1er
          have he1 : u1 = u' := mem_singleton.mp (hu'eq ▸ mem_erase.mpr ⟨hu1ne, (mem_inter.mp hu1).2⟩)
          have he2 : u2 = u' := mem_singleton.mp (hu'eq ▸ mem_erase.mpr ⟨hu2ne, (mem_inter.mp hu2).2⟩)
          exact hne (h1eq.trans (by rw [he1, ← he2]; exact h2eq.symm))
      -- Same for `Y3 ∩ W, Y4 ∩ W`: if neither is `{u, v}`, they can't both contain `u` or both contain `v`!
      have huY : (u ∈ Y1 ∩ W ∧ v ∈ Y2 ∩ W) ∨ (u ∈ Y2 ∩ W ∧ v ∈ Y1 ∩ W) := by
        obtain ⟨a, ha⟩ := h3ne; obtain ⟨b, hb⟩ := h4ne
        have haI : a ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨(mem_inter.mp ha).2, mem_union_left _ (mem_inter.mp ha).1⟩
        have hbI : b ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨(mem_inter.mp hb).2, mem_union_right _ (mem_inter.mp hb).1⟩
        have hab : a ≠ b := fun e => disjoint_left.mp hdY12 (mem_inter.mp ha).1 (e ▸ (mem_inter.mp hb).1)
        simp only [mem_insert, mem_singleton] at haI hbI
        rcases haI with rfl | rfl <;> rcases hbI with rfl | rfl
        · exact (hab rfl).elim
        · exact Or.inl ⟨(mem_inter.mp ha).1, (mem_inter.mp hb).1⟩
        · exact Or.inr ⟨(mem_inter.mp hb).1, (mem_inter.mp ha).1⟩
        · exact (hab rfl).elim
      -- Since `{u, v}` can belong to at most ONE of `X3, X4, Y3, Y4`, WLOG either `X3, X4` both avoid `{u, v}` or `Y3, Y4` both avoid `{u, v}`!
      by_cases hXuv : X3 ∩ W = {u, v} ∨ X4 ∩ W = {u, v}
      · -- Then NEITHER `Y3 ∩ W` NOR `Y4 ∩ W` equals `{u, v}`!
        have hY3ne : Y3 ∩ W ≠ {u, v} := fun h => by
          rcases hXuv with h3 | h4
          · exact hW_ne X3 (mem_union_left _ hX3) Y3 (mem_union_right _ hY3) (hdisj_TB_TC X3 hX3 Y3 hY3) hX3W_2 (h3.trans h.symm)
          · exact hW_ne X4 (mem_union_left _ hX4) Y3 (mem_union_right _ hY3) (hdisj_TB_TC X4 hX4 Y3 hY3) hX4W_2 (h4.trans h.symm)
        have hY4ne : Y4 ∩ W ≠ {u, v} := fun h => by
          rcases hXuv with h3 | h4
          · exact hW_ne X3 (mem_union_left _ hX3) Y4 (mem_union_right _ hY4) (hdisj_TB_TC X3 hX3 Y4 hY4) hX3W_2 (h3.trans h.symm)
          · exact hW_ne X4 (mem_union_left _ hX4) Y4 (mem_union_right _ hY4) (hdisj_TB_TC X4 hX4 Y4 hY4) hX4W_2 (h4.trans h.symm)
        -- The OTHER `X ∈ {X3, X4}` (not `{u, v}`) hits `{u, v}` in at most ONE vertex!
        -- Wait: so BOTH `Y3 ∩ W` and `Y4 ∩ W` must contain that SAME vertex of `{u, v}`, impossible!
        have hY_no_dup : ¬ (u ∈ Y3 ∩ W ∧ u ∈ Y4 ∩ W) ∧ ¬ (v ∈ Y3 ∩ W ∧ v ∈ Y4 ∩ W) := by
          have hY1W2 : (Y1 ∩ W).card = 2 := by
            have heq : Y1 ∩ W = Y1 \ (Y1 ∩ C) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop Y1 hY1).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
            rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop Y1 hY1).1, (hTC_prop Y1 hY1).2.1]
          have hY2W2 : (Y2 ∩ W).card = 2 := by
            have heq : Y2 ∩ W = Y2 \ (Y2 ∩ C) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop Y2 hY2).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
            rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop Y2 hY2).1, (hTC_prop Y2 hY2).2.1]
          have hY34W : Y3 ∩ W ≠ Y4 ∩ W := hW_ne Y3 (mem_union_right _ hY3) Y4 (mem_union_right _ hY4) hY34 hY3W_2
          have hdup_gen : ∀ (p q : Fin n) (Ya Yb : Finset (Fin n)), p ∈ Ya → q ∈ Yb → Disjoint Ya Yb →
              Ya.card = 2 → Yb.card = 2 →
              ((Y3 ∩ W) ∩ Yb).Nonempty → ((Y4 ∩ W) ∩ Yb).Nonempty →
              Y3 ∩ W ≠ {p, q} → Y4 ∩ W ≠ {p, q} → ¬ (p ∈ Y3 ∩ W ∧ p ∈ Y4 ∩ W) := by
            intro p q Ya Yb hpYa hqYb hdab _ hYb2 h3b h4b h3pq h4pq ⟨hp3, hp4⟩
            obtain ⟨q3, hq3⟩ := h3b; obtain ⟨q4, hq4⟩ := h4b
            have hpq3 : p ≠ q3 := fun e => disjoint_left.mp hdab hpYa (e ▸ (mem_inter.mp hq3).2)
            have hpq4 : p ≠ q4 := fun e => disjoint_left.mp hdab hpYa (e ▸ (mem_inter.mp hq4).2)
            have h3eq : Y3 ∩ W = {p, q3} := (eq_of_subset_of_card_le (insert_subset hp3 (singleton_subset_iff.mpr (mem_inter.mp hq3).1))
              (by rw [hY3W_2, card_pair hpq3])).symm
            have h4eq : Y4 ∩ W = {p, q4} := (eq_of_subset_of_card_le (insert_subset hp4 (singleton_subset_iff.mpr (mem_inter.mp hq4).1))
              (by rw [hY4W_2, card_pair hpq4])).symm
            have hq3ne : q3 ≠ q := fun e => h3pq (h3eq.trans (by rw [e]))
            have hq4ne : q4 ≠ q := fun e => h4pq (h4eq.trans (by rw [e]))
            have h1er : (Yb.erase q).card = 1 := by rw [card_erase_of_mem hqYb, hYb2]
            obtain ⟨q', hq'eq⟩ := card_eq_one.mp h1er
            have he3 : q3 = q' := mem_singleton.mp (hq'eq ▸ mem_erase.mpr ⟨hq3ne, (mem_inter.mp hq3).2⟩)
            have he4 : q4 = q' := mem_singleton.mp (hq'eq ▸ mem_erase.mpr ⟨hq4ne, (mem_inter.mp hq4).2⟩)
            exact hY34W (h3eq.trans (by rw [he3, ← he4]; exact h4eq.symm))
          have h3h1 : ((Y3 ∩ W) ∩ (Y1 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hY3h1; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
          have h3h2 : ((Y3 ∩ W) ∩ (Y2 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hY3h2; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
          have h4h1 : ((Y4 ∩ W) ∩ (Y1 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hY4h1; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
          have h4h2 : ((Y4 ∩ W) ∩ (Y2 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hY4h2; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
          rcases huY with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
          · exact ⟨hdup_gen u v (Y1 ∩ W) (Y2 ∩ W) hu1 hv2 hdY12 hY1W2 hY2W2 h3h2 h4h2 hY3ne hY4ne,
              hdup_gen v u (Y2 ∩ W) (Y1 ∩ W) hv2 hu1 hdY12.symm hY2W2 hY1W2 h3h1 h4h1 (by rw [pair_swap]; exact hY3ne) (by rw [pair_swap]; exact hY4ne)⟩
          · exact ⟨hdup_gen u v (Y2 ∩ W) (Y1 ∩ W) hu2 hv1 hdY12.symm hY2W2 hY1W2 h3h1 h4h1 hY3ne hY4ne,
              hdup_gen v u (Y1 ∩ W) (Y2 ∩ W) hv1 hu2 hdY12 hY1W2 hY2W2 h3h2 h4h2 (by rw [pair_swap]; exact hY3ne) (by rw [pair_swap]; exact hY4ne)⟩
        have hXo : ∃ Xo ∈ ({X3, X4} : Finset (Finset (Fin n))), Xo ∩ W ≠ {u, v} ∧ (Xo ∩ W).card = 2 := by
          rcases hXuv with h3 | h4
          · exact ⟨X4, by simp, fun h => hW_ne X3 (mem_union_left _ hX3) X4 (mem_union_left _ hX4) hX34 hX3W_2 (h3.trans h.symm), hX4W_2⟩
          · exact ⟨X3, by simp, fun h => hW_ne X3 (mem_union_left _ hX3) X4 (mem_union_left _ hX4) hX34 hX3W_2 (h.trans h4.symm), hX3W_2⟩
        obtain ⟨Xo, hXo, hXone, hXo2⟩ := hXo
        obtain ⟨z3, hz3⟩ := hall Xo hXo Y3 (by simp)
        obtain ⟨z4, hz4⟩ := hall Xo hXo Y4 (by simp)
        have hz3uv : z3 ∈ ({u, v} : Finset (Fin n)) := hsub_uv Xo hXo Y3 (by simp) hz3
        have hz4uv : z4 ∈ ({u, v} : Finset (Fin n)) := hsub_uv Xo hXo Y4 (by simp) hz4
        simp only [mem_insert, mem_singleton] at hz3uv hz4uv
        rcases hz3uv with rfl | rfl <;> rcases hz4uv with rfl | rfl
        · exact hY_no_dup.1 ⟨(mem_inter.mp hz3).2, (mem_inter.mp hz4).2⟩
        · exact hXone ((eq_of_subset_of_card_le (insert_subset (mem_inter.mp hz3).1 (singleton_subset_iff.mpr (mem_inter.mp hz4).1)) (by rw [hXo2, card_pair huv])).symm)
        · exact hXone ((eq_of_subset_of_card_le (insert_subset (mem_inter.mp hz4).1 (singleton_subset_iff.mpr (mem_inter.mp hz3).1)) (by rw [hXo2, card_pair huv])).symm)
        · exact hY_no_dup.2 ⟨(mem_inter.mp hz3).2, (mem_inter.mp hz4).2⟩
      · push Not at hXuv
        have h3h1 : ((X3 ∩ W) ∩ (X1 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hX3h1; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
        have h3h2 : ((X3 ∩ W) ∩ (X2 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hX3h2; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
        have h4h1 : ((X4 ∩ W) ∩ (X1 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hX4h1; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
        have h4h2 : ((X4 ∩ W) ∩ (X2 ∩ W)).Nonempty := by obtain ⟨z, hz⟩ := hX4h2; exact ⟨z, mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_inter.mp (mem_inter.mp hz).2).2⟩, (mem_inter.mp hz).2⟩⟩
        have hX_no_dup := hnot_both_uv (X3 ∩ W) (X4 ∩ W) hX3W_2 hX4W_2 (hW_ne X3 (mem_union_left _ hX3) X4 (mem_union_left _ hX4) hX34 hX3W_2)
          h3h1 h3h2 h4h1 h4h2 (hTB_subFB X3 hX3) (hTB_subFB X4 hX4) hXuv.1 hXuv.2
        have hY_eq_uv : ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))), (Y ∩ W).card = 2 → Y ∩ W = {u, v} := fun Y hY hY2 => by
          obtain ⟨z3, hz3⟩ := hall X3 (by simp) Y hY
          obtain ⟨z4, hz4⟩ := hall X4 (by simp) Y hY
          have hz3uv : z3 ∈ ({u, v} : Finset (Fin n)) := hsub_uv X3 (by simp) Y hY hz3
          have hz4uv : z4 ∈ ({u, v} : Finset (Fin n)) := hsub_uv X4 (by simp) Y hY hz4
          simp only [mem_insert, mem_singleton] at hz3uv hz4uv
          rcases hz3uv with rfl | rfl <;> rcases hz4uv with rfl | rfl
          · exact (hX_no_dup.1 ⟨(mem_inter.mp hz3).1, (mem_inter.mp hz4).1⟩).elim
          · exact (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hz3).2 (singleton_subset_iff.mpr (mem_inter.mp hz4).2)) (by rw [hY2, card_pair huv])).symm
          · exact (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hz4).2 (singleton_subset_iff.mpr (mem_inter.mp hz3).2)) (by rw [hY2, card_pair huv])).symm
          · exact (hX_no_dup.2 ⟨(mem_inter.mp hz3).1, (mem_inter.mp hz4).1⟩).elim
        exact hW_ne Y3 (mem_union_right _ hY3) Y4 (mem_union_right _ hY4) hY34 hY3W_2
          ((hY_eq_uv Y3 (by simp) hY3W_2).trans (hY_eq_uv Y4 (by simp) hY4W_2).symm)
    -- Also show at most `3` cells of `(B.erase b0) × (C.erase c0)` are in `Cov` (since every such `Z` has `w ∈ {u, v}`,
    -- and at least one of `X3, X4` hits `{u, v}`, forbidding that `(b, w)` pair in `(B.erase b0) × {u, v}`!)!
    let Mid := TBC.filter fun Z => b0 ∉ Z ∧ c0 ∉ Z
    have hMid_sub_uv : ∀ Z ∈ Mid, ∃ w ∈ ({u, v} : Finset (Fin n)), w ∈ Z := by
      intro Z hZ
      have hZT := (mem_filter.mp hZ).1; have hb0n := (mem_filter.mp hZ).2.1; have hc0n := (mem_filter.mp hZ).2.2
      obtain ⟨w, hwW, hZWeq⟩ := hZW Z hZT
      refine ⟨w, ?_, (mem_inter.mp (hZWeq ▸ mem_singleton_self w)).1⟩
      -- If `w ∉ {u, v}`, then `w` hits at most one of `X1, X2` and at most one of `Y1, Y2`,
      -- and specifically we can pick `X_i ∈ {X1, X2}` and `Y_j ∈ {Y1, Y2}` disjoint from `Z` AND disjoint from each other!
      by_contra hwn
      have hwn_u : w ≠ u := fun e => hwn (by simp [e])
      have hwn_v : w ≠ v := fun e => hwn (by simp [e])
      have hdisj_XZ : ∀ X ∈ ({X1, X2} : Finset (Finset (Fin n))), w ∉ X ∩ W → Disjoint X Z := fun X hX hwx => by
        have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX1; rw [mem_singleton.mp h]; exact hX2
        have hb0X : b0 ∈ X := by rcases mem_insert.mp hX with rfl | h; exact hb0X1; rw [mem_singleton.mp h]; exact hb0X2
        exact disjoint_left.mpr fun z hzX hzZ => by
          rcases mem_union.mp ((hTB_prop X hXTB).2.2 hzX) with hzB | hzW
          · have hXB : X ∩ B = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0X, hb0B⟩))
              (by rw [(hTB_prop X hXTB).2.1, card_singleton])).symm
            exact hb0n ((mem_singleton.mp (hXB ▸ mem_inter.mpr ⟨hzX, hzB⟩)) ▸ hzZ)
          · have hzw : z = w := mem_singleton.mp (hZWeq ▸ mem_inter.mpr ⟨hzZ, hzW⟩)
            exact hwx (hzw ▸ mem_inter.mpr ⟨hzX, hzW⟩)
      have hdisj_YZ : ∀ Y ∈ ({Y1, Y2} : Finset (Finset (Fin n))), w ∉ Y ∩ W → Disjoint Y Z := fun Y hY hwy => by
        have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY1; rw [mem_singleton.mp h]; exact hY2
        have hc0Y : c0 ∈ Y := by rcases mem_insert.mp hY with rfl | h; exact hc0Y1; rw [mem_singleton.mp h]; exact hc0Y2
        exact disjoint_left.mpr fun z hzY hzZ => by
          rcases mem_union.mp ((hTC_prop Y hYTC).2.2 hzY) with hzC | hzW
          · have hYC : Y ∩ C = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0Y, hc0C⟩))
              (by rw [(hTC_prop Y hYTC).2.1, card_singleton])).symm
            exact hc0n ((mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨hzY, hzC⟩)) ▸ hzZ)
          · have hzw : z = w := mem_singleton.mp (hZWeq ▸ mem_inter.mpr ⟨hzZ, hzW⟩)
            exact hwy (hzw ▸ mem_inter.mpr ⟨hzY, hzW⟩)
      have hdisj_XY : ∀ X ∈ ({X1, X2} : Finset (Finset (Fin n))), ∀ Y ∈ ({Y1, Y2} : Finset (Finset (Fin n))),
          Disjoint (X ∩ W) (Y ∩ W) → Disjoint X Y := fun X hX Y hY hd => by
        have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX1; rw [mem_singleton.mp h]; exact hX2
        have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY1; rw [mem_singleton.mp h]; exact hY2
        exact disjoint_left.mpr fun z hzX hzY => by
          rcases mem_union.mp ((hTB_prop X hXTB).2.2 hzX) with hzB | hzW
          · rcases mem_union.mp ((hTC_prop Y hYTC).2.2 hzY) with hzC | hzW2
            · exact disjoint_left.mp hBC hzB hzC
            · exact disjoint_left.mp hBW hzB hzW2
          · exact disjoint_left.mp hd (mem_inter.mpr ⟨hzX, hzW⟩) (mem_inter.mpr ⟨hzY, hzW⟩)
      have huY : (u ∈ Y1 ∩ W ∧ v ∈ Y2 ∩ W) ∨ (u ∈ Y2 ∩ W ∧ v ∈ Y1 ∩ W) := by
        obtain ⟨a, ha⟩ := h3ne; obtain ⟨b, hb⟩ := h4ne
        have haI : a ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨(mem_inter.mp ha).2, mem_union_left _ (mem_inter.mp ha).1⟩
        have hbI : b ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨(mem_inter.mp hb).2, mem_union_right _ (mem_inter.mp hb).1⟩
        have hab : a ≠ b := fun e => disjoint_left.mp hdY12 (mem_inter.mp ha).1 (e ▸ (mem_inter.mp hb).1)
        simp only [mem_insert, mem_singleton] at haI hbI
        rcases haI with rfl | rfl <;> rcases hbI with rfl | rfl
        · exact (hab rfl).elim
        · exact Or.inl ⟨(mem_inter.mp ha).1, (mem_inter.mp hb).1⟩
        · exact Or.inr ⟨(mem_inter.mp hb).1, (mem_inter.mp ha).1⟩
        · exact (hab rfl).elim
      rcases huY with ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩
      · have hd12' : Disjoint (X1 ∩ W) (Y2 ∩ W) := disjoint_left.mpr fun z hz1 hz2 => by
          have hzI : z ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨mem_union_left _ hz1, mem_union_right _ hz2⟩
          simp only [mem_insert, mem_singleton] at hzI
          rcases hzI with rfl | rfl
          · exact disjoint_left.mp hdY12 hu1 hz2
          · exact disjoint_left.mp hdX12 hz1 (mem_inter.mp hv).1
        have hd21' : Disjoint (X2 ∩ W) (Y1 ∩ W) := disjoint_left.mpr fun z hz2 hz1 => by
          have hzI : z ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨mem_union_right _ hz2, mem_union_left _ hz1⟩
          simp only [mem_insert, mem_singleton] at hzI
          rcases hzI with rfl | rfl
          · exact disjoint_left.mp hdX12 (mem_inter.mp hu).1 hz2
          · exact disjoint_left.mp hdY12 hz1 hv2
        by_cases hwX1 : w ∈ X1 ∩ W
        · have hwX2 : w ∉ X2 ∩ W := fun h => disjoint_left.mp hdX12 hwX1 h
          have hwY1 : w ∉ Y1 ∩ W := fun h => hwn (hI_eq ▸ mem_inter.mpr ⟨mem_union_left _ hwX1, mem_union_left _ h⟩)
          exact hno3 ⟨X2, hX2, Y1, hY1, Z, hZT, hdisj_XY X2 (by simp) Y1 (by simp) hd21',
            hdisj_XZ X2 (by simp) hwX2, hdisj_YZ Y1 (by simp) hwY1⟩
        · by_cases hwY2 : w ∈ Y2 ∩ W
          · have hwY1 : w ∉ Y1 ∩ W := fun h => disjoint_left.mp hdY12 h hwY2
            have hwX2 : w ∉ X2 ∩ W := fun h => hwn (hI_eq ▸ mem_inter.mpr ⟨mem_union_right _ h, mem_union_right _ hwY2⟩)
            exact hno3 ⟨X2, hX2, Y1, hY1, Z, hZT, hdisj_XY X2 (by simp) Y1 (by simp) hd21',
              hdisj_XZ X2 (by simp) hwX2, hdisj_YZ Y1 (by simp) hwY1⟩
          · exact hno3 ⟨X1, hX1, Y2, hY2, Z, hZT, hdisj_XY X1 (by simp) Y2 (by simp) hd12',
              hdisj_XZ X1 (by simp) hwX1, hdisj_YZ Y2 (by simp) hwY2⟩
      · have hd11' : Disjoint (X1 ∩ W) (Y1 ∩ W) := disjoint_left.mpr fun z hz1 hz1' => by
          have hzI : z ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨mem_union_left _ hz1, mem_union_left _ hz1'⟩
          simp only [mem_insert, mem_singleton] at hzI
          rcases hzI with rfl | rfl
          · exact disjoint_left.mp hdY12 hz1' hu2
          · exact disjoint_left.mp hdX12 hz1 (mem_inter.mp hv).1
        have hd22' : Disjoint (X2 ∩ W) (Y2 ∩ W) := disjoint_left.mpr fun z hz2 hz2' => by
          have hzI : z ∈ ({u, v} : Finset (Fin n)) := hI_eq ▸ mem_inter.mpr ⟨mem_union_right _ hz2, mem_union_right _ hz2'⟩
          simp only [mem_insert, mem_singleton] at hzI
          rcases hzI with rfl | rfl
          · exact disjoint_left.mp hdX12 (mem_inter.mp hu).1 hz2
          · exact disjoint_left.mp hdY12 hv1 hz2'
        by_cases hwX1 : w ∈ X1 ∩ W
        · have hwX2 : w ∉ X2 ∩ W := fun h => disjoint_left.mp hdX12 hwX1 h
          have hwY2 : w ∉ Y2 ∩ W := fun h => hwn (hI_eq ▸ mem_inter.mpr ⟨mem_union_left _ hwX1, mem_union_right _ h⟩)
          exact hno3 ⟨X2, hX2, Y2, hY2, Z, hZT, hdisj_XY X2 (by simp) Y2 (by simp) hd22',
            hdisj_XZ X2 (by simp) hwX2, hdisj_YZ Y2 (by simp) hwY2⟩
        · by_cases hwY1 : w ∈ Y1 ∩ W
          · have hwY2 : w ∉ Y2 ∩ W := fun h => disjoint_left.mp hdY12 hwY1 h
            have hwX2 : w ∉ X2 ∩ W := fun h => hwn (hI_eq ▸ mem_inter.mpr ⟨mem_union_right _ h, mem_union_left _ hwY1⟩)
            exact hno3 ⟨X2, hX2, Y2, hY2, Z, hZT, hdisj_XY X2 (by simp) Y2 (by simp) hd22',
              hdisj_XZ X2 (by simp) hwX2, hdisj_YZ Y2 (by simp) hwY2⟩
          · exact hno3 ⟨X1, hX1, Y1, hY1, Z, hZT, hdisj_XY X1 (by simp) Y1 (by simp) hd11',
              hdisj_XZ X1 (by simp) hwX1, hdisj_YZ Y1 (by simp) hwY1⟩
    -- At least one of `X3, X4` hits `{u, v}` (else both equal `(X1 ∩ W).erase u ∪ (X2 ∩ W).erase v`, contradicting `X3 ∩ W ≠ X4 ∩ W`!)!
    have hex_hit_uv : ∃ X ∈ ({X3, X4} : Finset (Finset (Fin n))), ∃ w ∈ ({u, v} : Finset (Fin n)), w ∈ X := by
      by_contra hno; push Not at hno
      have hX1W2 : (X1 ∩ W).card = 2 := by
        have heq : X1 ∩ W = X1 \ (X1 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X1 hX1).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
        rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X1 hX1).1, (hTB_prop X1 hX1).2.1]
      have hX2W2 : (X2 ∩ W).card = 2 := by
        have heq : X2 ∩ W = X2 \ (X2 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X2 hX2).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
        rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X2 hX2).1, (hTB_prop X2 hX2).2.1]
      obtain ⟨u', hu'eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mp hu).1, hX1W2] : ((X1 ∩ W).erase u).card = 1)
      obtain ⟨v', hv'eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mp hv).1, hX2W2] : ((X2 ∩ W).erase v).card = 1)
      have hforce : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), (X ∩ W).card = 2 →
          (X ∩ (X1 ∩ W)).Nonempty → (X ∩ (X2 ∩ W)).Nonempty → X ∩ W = {u', v'} := fun X hX hc2 h1 h2 => by
        obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
        have han : a ≠ u := fun e => hno X hX u (by simp) (e ▸ (mem_inter.mp ha).1)
        have hbn : b ≠ v := fun e => hno X hX v (by simp) (e ▸ (mem_inter.mp hb).1)
        have ha' : a = u' := mem_singleton.mp (hu'eq ▸ mem_erase.mpr ⟨han, (mem_inter.mp ha).2⟩)
        have hb' : b = v' := mem_singleton.mp (hv'eq ▸ mem_erase.mpr ⟨hbn, (mem_inter.mp hb).2⟩)
        have hne' : u' ≠ v' := fun e => disjoint_left.mp hdX12 (ha' ▸ (mem_inter.mp ha).2) (e ▸ hb' ▸ (mem_inter.mp hb).2)
        exact (eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨ha' ▸ (mem_inter.mp ha).1, (mem_inter.mp (ha' ▸ (mem_inter.mp ha).2)).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb' ▸ (mem_inter.mp hb).1, (mem_inter.mp (hb' ▸ (mem_inter.mp hb).2)).2⟩)))
          (by rw [hc2, card_pair hne'])).symm
      exact hW_ne X3 (mem_union_left _ hX3) X4 (mem_union_left _ hX4) hX34 hX3W_2
        ((hforce X3 (by simp) hX3W_2 hX3h1 hX3h2).trans (hforce X4 (by simp) hX4W_2 hX4h1 hX4h2).symm)
    obtain ⟨Xh, hXh, wh, hwh, hwhXh⟩ := hex_hit_uv
    have hXhTB : Xh ∈ TB := by rcases mem_insert.mp hXh with rfl | h; exact hX3; rw [mem_singleton.mp h]; exact hX4
    have hb0Xh : b0 ∉ Xh := by rcases mem_insert.mp hXh with rfl | h; exact hb0X3; rw [mem_singleton.mp h]; exact hb0X4
    obtain ⟨bh, hbh⟩ := card_pos.mp (by rw [(hTB_prop Xh hXhTB).2.1]; omega)
    have hMid_le3 : Mid.card ≤ 3 := by
      let AllP := (B.erase b0) ×ˢ ({u, v} : Finset (Fin n))
      have hAllP4 : AllP.card = 4 := by rw [card_product, card_erase_of_mem hb0B, hBc, card_pair huv]
      have hbh_ne : bh ≠ b0 := fun e => hb0Xh (e ▸ (mem_inter.mp hbh).1)
      have hph_mem : (bh, wh) ∈ AllP := mem_product.mpr ⟨mem_erase.mpr ⟨hbh_ne, (mem_inter.mp hbh).2⟩, hwh⟩
      have hex_m : ∀ Z : {A // A ∈ Mid}, ∃ p ∈ AllP.erase (bh, wh), p.1 ∈ Z.1 ∧ p.2 ∈ Z.1 := fun Z => by
        have hZT := (mem_filter.mp Z.2).1
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.1]; omega)
        obtain ⟨w, hw, hwZ⟩ := hMid_sub_uv Z.1 Z.2
        have hne_p : (b, w) ≠ (bh, wh) := fun heq => by
          have hb_eq : b = bh := congrArg Prod.fst heq
          have hw_eq : w = wh := congrArg Prod.snd heq
          have hwW : w ∈ W := by rcases mem_insert.mp hw with rfl | h; exact (mem_inter.mp (mem_inter.mp hu).1).2; rw [mem_singleton.mp h]; exact (mem_inter.mp (mem_inter.mp hv).1).2
          have hbw : b ≠ w := fun e => disjoint_left.mp hBW (mem_inter.mp hb).2 (e ▸ hwW)
          have hneZ : Z.1 ≠ Xh := fun e => by
            obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.2.1]; omega)
            rcases mem_union.mp ((hTB_prop Xh hXhTB).2.2 (e ▸ (mem_inter.mp hc).1)) with hB | hW
            · exact disjoint_left.mp hBC hB (mem_inter.mp hc).2
            · exact disjoint_left.mp hCW (mem_inter.mp hc).2 hW
          have hsub : ({b, w} : Finset (Fin n)) ⊆ Z.1 ∩ Xh :=
            insert_subset (mem_inter.mpr ⟨(mem_inter.mp hb).1, hb_eq ▸ (mem_inter.mp hbh).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwZ, hw_eq ▸ hwhXh⟩))
          have hle := (card_le_card hsub).trans (hlin Z.1 (mem_union_right _ hZT) Xh (mem_union_left _ (mem_union_left _ hXhTB)) hneZ)
          rw [card_pair hbw] at hle; omega
        exact ⟨(b, w), mem_erase.mpr ⟨hne_p, mem_product.mpr ⟨mem_erase.mpr ⟨fun e => (mem_filter.mp Z.2).2.1 (e ▸ (mem_inter.mp hb).1), (mem_inter.mp hb).2⟩, hw⟩⟩,
          (mem_inter.mp hb).1, hwZ⟩
      choose pOf hpEr hpb hpw using hex_m
      have hinj : Function.Injective (fun Z : {A // A ∈ Mid} => (⟨pOf Z, hpEr Z⟩ : {p // p ∈ AllP.erase (bh, wh)})) := by
        intro Z₁ Z₂ heq; by_contra hne
        have hpeq : pOf Z₁ = pOf Z₂ := congrArg Subtype.val heq
        have hpA := erase_subset _ _ (hpEr Z₁)
        have hwW : (pOf Z₁).2 ∈ W := by
          rcases mem_insert.mp (mem_product.mp hpA).2 with h | h
          · rw [h]; exact (mem_inter.mp (mem_inter.mp hu).1).2
          · rw [mem_singleton.mp h]; exact (mem_inter.mp (mem_inter.mp hv).1).2
        have hbw : (pOf Z₁).1 ≠ (pOf Z₁).2 := fun e => disjoint_left.mp hBW (erase_subset _ _ (mem_product.mp hpA).1) (e ▸ hwW)
        have hsub : ({(pOf Z₁).1, (pOf Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
          insert_subset (mem_inter.mpr ⟨hpb Z₁, hpeq ▸ hpb Z₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpw Z₁, hpeq ▸ hpw Z₂⟩))
        have hle := (card_le_card hsub).trans (hlin Z₁.1 (mem_union_right _ (mem_filter.mp Z₁.2).1) Z₂.1 (mem_union_right _ (mem_filter.mp Z₂.2).1) (fun e => hne (Subtype.ext e)))
        rw [card_pair hbw] at hle; omega
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at hle
      rw [card_erase_of_mem hph_mem, hAllP4] at hle; exact hle
    -- `TBC \ Mid` avoids `(b0, c0)` -> `<= 4`, plus `Mid <= 3` -> `TBC <= 7`!
    have hrest_le4 : (TBC \ Mid).card ≤ 4 := by
      let S4 := ((B ×ˢ C).filter fun p => p.1 = b0 ∨ p.2 = c0).erase (b0, c0)
      have hS4_card : S4.card = 4 := by
        have h5 : ((B ×ˢ C).filter fun p => p.1 = b0 ∨ p.2 = c0).card = 5 := by
          have hsp := card_filter_add_card_filter_not (s := B ×ˢ C) (p := fun p => p.1 = b0 ∨ p.2 = c0)
          have hnot : ((B ×ˢ C).filter fun p => ¬ (p.1 = b0 ∨ p.2 = c0)) = (B.erase b0) ×ˢ (C.erase c0) := by
            ext ⟨b, c⟩; simp only [mem_filter, mem_product, mem_erase]; tauto
          rw [hnot, card_product, card_product, card_erase_of_mem hb0B, card_erase_of_mem hc0C, hBc, hCc] at hsp; omega
        dsimp only [S4]; rw [card_erase_of_mem (mem_filter.mpr ⟨mem_product.mpr ⟨hb0B, hc0C⟩, Or.inl rfl⟩), h5]
      have hex : ∀ Z : {E // E ∈ TBC \ Mid}, ∃ p ∈ S4, p.1 ∈ Z.1 ∧ p.2 ∈ Z.1 := fun Z => by
        have hZT := (mem_sdiff.mp Z.2).1
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.1]; omega)
        obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC_prop Z.1 hZT).2.2.1]; omega)
        have hne00 : (b, c) ≠ (b0, c0) := fun heq => hb0c0_not (mem_filter.mpr ⟨mem_product.mpr ⟨hb0B, hc0C⟩,
          Z.1, hZT, (congrArg Prod.fst heq) ▸ (mem_inter.mp hb).1, (congrArg Prod.snd heq) ▸ (mem_inter.mp hc).1⟩)
        have hor : b = b0 ∨ c = c0 := by
          by_contra hno; push Not at hno
          have hb0n : b0 ∉ Z.1 := fun h => by
            have hZB : Z.1 ∩ B = {b} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by rw [(hTBC_prop Z.1 hZT).2.1, card_singleton])).symm
            exact hno.1 (mem_singleton.mp (hZB ▸ mem_inter.mpr ⟨h, hb0B⟩)).symm
          have hc0n : c0 ∉ Z.1 := fun h => by
            have hZC : Z.1 ∩ C = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc) (by rw [(hTBC_prop Z.1 hZT).2.2.1, card_singleton])).symm
            exact hno.2 (mem_singleton.mp (hZC ▸ mem_inter.mpr ⟨h, hc0C⟩)).symm
          exact (mem_sdiff.mp Z.2).2 (mem_filter.mpr ⟨hZT, hb0n, hc0n⟩)
        exact ⟨(b, c), mem_erase.mpr ⟨hne00, mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hb).2, (mem_inter.mp hc).2⟩, hor⟩⟩,
          (mem_inter.mp hb).1, (mem_inter.mp hc).1⟩
      choose f hf4 hfb hfc using hex
      have hinj : Function.Injective (fun Z : {E // E ∈ TBC \ Mid} => (⟨f Z, hf4 Z⟩ : {p // p ∈ S4})) := by
        intro Z₁ Z₂ heq; by_contra hne
        have hfeq : f Z₁ = f Z₂ := congrArg Subtype.val heq
        have hfp := (mem_filter.mp (erase_subset _ _ (hf4 Z₁))).1
        have hbc : (f Z₁).1 ≠ (f Z₁).2 := fun e => disjoint_left.mp hBC (mem_product.mp hfp).1 (e ▸ (mem_product.mp hfp).2)
        have hsub' : ({(f Z₁).1, (f Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
          insert_subset (mem_inter.mpr ⟨hfb Z₁, hfeq ▸ hfb Z₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfc Z₁, hfeq ▸ hfc Z₂⟩))
        have hle := (card_le_card hsub').trans (hlin Z₁.1 (mem_union_right _ (mem_sdiff.mp Z₁.2).1) Z₂.1 (mem_union_right _ (mem_sdiff.mp Z₂.2).1) (fun e => hne (Subtype.ext e)))
        rw [card_pair hbc] at hle; omega
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe, hS4_card] at hle; exact hle
    have hsd := card_sdiff_add_card_eq_card (filter_subset (fun Z => b0 ∉ Z ∧ c0 ∉ Z) TBC)
    change (TBC \ Mid).card + Mid.card = TBC.card at hsd; omega
  · -- Case `|FB ∩ FC| = 3`: show `(b0, c0) ∉ Cov` AND at least 1 cell in `{(b0, c1), (b0, c2), (b1, c0), (b2, c0)}` is `∉ Cov`!
    have hI3 : (FB ∩ FC).card = 3 := by omega
    have hFB_sdiff1 : (FB \ FC).card = 1 := by
      have hsd := card_sdiff_add_card_inter FB FC; rw [hFB4, hI3] at hsd; omega
    have hFC_sdiff1 : (FC \ FB).card = 1 := by
      have hsd := card_sdiff_add_card_inter FC FB; rw [inter_comm, hFC4, hI3] at hsd; omega
    obtain ⟨a, ha_eq⟩ := card_eq_one.mp hFB_sdiff1
    obtain ⟨d, hd_eq⟩ := card_eq_one.mp hFC_sdiff1
    have haFB : a ∈ FB := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).1
    have ha_notFC : a ∉ FC := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).2
    have hdFC : d ∈ FC := (mem_sdiff.mp (hd_eq ▸ mem_singleton_self d)).1
    have hd_notFB : d ∉ FB := (mem_sdiff.mp (hd_eq ▸ mem_singleton_self d)).2
    -- Show `(b0, c0) ∉ Cov`: `a ∈ X1` or `a ∈ X2` (WLOG `a ∈ Xa`, other `Xb ⊆ FB ∩ FC`), `d ∈ Ya`, other `Yb ⊆ FB ∩ FC`,
    -- `Xb ∩ W ≠ Yb ∩ W` (linearity!), so `FB ∩ FC = {u, v, t}` with `Xb ∩ W = {v, t}`, `Yb ∩ W = {u, v}`, `Xa ∩ W = {a, u}`, `Ya ∩ W = {d, t}`!
    have hb0c0_not : (b0, c0) ∉ Cov := by
      by_contra hmem
      have hall : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))),
          ((X ∩ W) ∩ (Y ∩ W)).Nonempty := fun X hX Y hY => by
        rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hkill_b0c0 X hX Y hY hd hmem
      -- Pick `Xa, Xb` from `{X1, X2}` with `a ∈ Xa ∩ W`, `Xb ∩ W ⊆ FB ∩ FC`; and `Ya, Yb` from `{Y1, Y2}` with `d ∈ Ya ∩ W`, `Yb ∩ W ⊆ FB ∩ FC`!
      have hX_split : ∃ Xa Xb : Finset (Fin n), Xa ∈ TB ∧ Xb ∈ TB ∧
          a ∈ Xa ∩ W ∧ Xb ∩ W ⊆ FB ∩ FC ∧ (Xa ∩ W).card = 2 ∧ (Xb ∩ W).card = 2 ∧ Disjoint (Xa ∩ W) (Xb ∩ W) ∧
          (X3 ∩ (Xa ∩ W)).Nonempty ∧ (X3 ∩ (Xb ∩ W)).Nonempty ∧ (X4 ∩ (Xa ∩ W)).Nonempty ∧ (X4 ∩ (Xb ∩ W)).Nonempty := by
        have hX1W2 : (X1 ∩ W).card = 2 := by
          have heq : X1 ∩ W = X1 \ (X1 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X1 hX1).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X1 hX1).1, (hTB_prop X1 hX1).2.1]
        have hX2W2 : (X2 ∩ W).card = 2 := by
          have heq : X2 ∩ W = X2 \ (X2 ∩ B) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hBW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTB_prop X2 hX2).2.2 h1) with hB | hW; exact (h2 ⟨h1, hB⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTB_prop X2 hX2).1, (hTB_prop X2 hX2).2.1]
        rcases mem_union.mp haFB with ha1 | ha2
        · refine ⟨X1, X2, hX1, hX2, ha1, fun w hw => mem_inter.mpr ⟨mem_union_right _ hw, ?_⟩, hX1W2, hX2W2, hdX12, hX3h1, hX3h2, hX4h1, hX4h2⟩
          by_contra hnotFC
          have hwa : w = a := mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨mem_union_right _ hw, hnotFC⟩)
          exact disjoint_left.mp hdX12 ha1 (hwa ▸ hw)
        · refine ⟨X2, X1, hX2, hX1, ha2, fun w hw => mem_inter.mpr ⟨mem_union_left _ hw, ?_⟩, hX2W2, hX1W2, hdX12.symm, hX3h2, hX3h1, hX4h2, hX4h1⟩
          by_contra hnotFC
          have hwa : w = a := mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨mem_union_left _ hw, hnotFC⟩)
          exact disjoint_left.mp hdX12 (hwa ▸ hw) ha2
      have hY_split : ∃ Ya Yb : Finset (Fin n), Ya ∈ TC ∧ Yb ∈ TC ∧
          d ∈ Ya ∩ W ∧ Yb ∩ W ⊆ FB ∩ FC ∧ (Ya ∩ W).card = 2 ∧ (Yb ∩ W).card = 2 ∧ Disjoint (Ya ∩ W) (Yb ∩ W) ∧
          (Y3 ∩ (Ya ∩ W)).Nonempty ∧ (Y3 ∩ (Yb ∩ W)).Nonempty ∧ (Y4 ∩ (Ya ∩ W)).Nonempty ∧ (Y4 ∩ (Yb ∩ W)).Nonempty := by
        have hY1W2 : (Y1 ∩ W).card = 2 := by
          have heq : Y1 ∩ W = Y1 \ (Y1 ∩ C) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop Y1 hY1).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop Y1 hY1).1, (hTC_prop Y1 hY1).2.1]
        have hY2W2 : (Y2 ∩ W).card = 2 := by
          have heq : Y2 ∩ W = Y2 \ (Y2 ∩ C) := by ext w; simp only [mem_inter, mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hCW h.2 h2⟩, fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC_prop Y2 hY2).2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTC_prop Y2 hY2).1, (hTC_prop Y2 hY2).2.1]
        rcases mem_union.mp hdFC with hd1' | hd2'
        · refine ⟨Y1, Y2, hY1, hY2, hd1', fun w hw => mem_inter.mpr ⟨?_, mem_union_right _ hw⟩, hY1W2, hY2W2, hdY12, hY3h1, hY3h2, hY4h1, hY4h2⟩
          by_contra hnotFB
          have hwd : w = d := mem_singleton.mp (hd_eq ▸ mem_sdiff.mpr ⟨mem_union_right _ hw, hnotFB⟩)
          exact disjoint_left.mp hdY12 hd1' (hwd ▸ hw)
        · refine ⟨Y2, Y1, hY2, hY1, hd2', fun w hw => mem_inter.mpr ⟨?_, mem_union_left _ hw⟩, hY2W2, hY1W2, hdY12.symm, hY3h2, hY3h1, hY4h2, hY4h1⟩
          by_contra hnotFB
          have hwd : w = d := mem_singleton.mp (hd_eq ▸ mem_sdiff.mpr ⟨mem_union_left _ hw, hnotFB⟩)
          exact disjoint_left.mp hdY12 (hwd ▸ hw) hd2'
      obtain ⟨Xa, Xb, hXa, hXb, haXa, hXbI, hXa2, hXb2, hdXab, hX3a, hX3b, hX4a, hX4b⟩ := hX_split
      obtain ⟨Ya, Yb, hYa, hYb, hdYa, hYbI, hYa2, hYb2, hdYab, hY3a, hY3b, hY4a, hY4b⟩ := hY_split
      -- `Xa ∩ W = {a, u}` (`u ∈ FB ∩ FC`), `Ya ∩ W = {d, t}` (`t ∈ FB ∩ FC`), and `u ≠ t` (since `Xb ∩ W ≠ Yb ∩ W`!)!
      obtain ⟨u, hueq⟩ := card_eq_one.mp (by rw [card_erase_of_mem haXa, hXa2] : ((Xa ∩ W).erase a).card = 1)
      obtain ⟨t, hteq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hdYa, hYa2] : ((Ya ∩ W).erase d).card = 1)
      have huXa : u ∈ Xa ∩ W := erase_subset _ _ (hueq ▸ mem_singleton_self u)
      have hua : u ≠ a := (mem_erase.mp (hueq ▸ mem_singleton_self u)).1
      have htYa : t ∈ Ya ∩ W := erase_subset _ _ (hteq ▸ mem_singleton_self t)
      have htd : t ≠ d := (mem_erase.mp (hteq ▸ mem_singleton_self t)).1
      have huI : u ∈ FB ∩ FC := by
        have huFB : u ∈ FB := hTB_subFB Xa hXa huXa
        refine mem_inter.mpr ⟨huFB, ?_⟩
        by_contra hnot; exact hua (mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨huFB, hnot⟩))
      have htI : t ∈ FB ∩ FC := by
        have htFC : t ∈ FC := hTC_subFC Ya hYa htYa
        refine mem_inter.mpr ⟨?_, htFC⟩
        by_contra hnot; exact htd (mem_singleton.mp (hd_eq ▸ mem_sdiff.mpr ⟨htFC, hnot⟩))
      have hXb_eq : Xb ∩ W = (FB ∩ FC).erase u := by
        refine eq_of_subset_of_card_le (fun w hw => mem_erase.mpr ⟨fun e => disjoint_left.mp hdXab huXa (e ▸ hw), hXbI hw⟩) ?_
        rw [card_erase_of_mem huI, hI3, hXb2]
      have hYb_eq : Yb ∩ W = (FB ∩ FC).erase t := by
        refine eq_of_subset_of_card_le (fun w hw => mem_erase.mpr ⟨fun e => disjoint_left.mp hdYab htYa (e ▸ hw), hYbI hw⟩) ?_
        rw [card_erase_of_mem htI, hI3, hYb2]
      have hut : u ≠ t := fun e => hW_ne Xb (mem_union_left _ hXb) Yb (mem_union_right _ hYb) (hdisj_TB_TC Xb hXb Yb hYb) hXb2
        (hXb_eq.trans (by rw [e]; exact hYb_eq.symm))
      have hXa_eq : Xa ∩ W = {a, u} := (eq_of_subset_of_card_le (insert_subset haXa (singleton_subset_iff.mpr huXa)) (by rw [hXa2, card_pair hua.symm])).symm
      have hYa_eq : Ya ∩ W = {d, t} := (eq_of_subset_of_card_le (insert_subset hdYa (singleton_subset_iff.mpr htYa)) (by rw [hYa2, card_pair htd.symm])).symm
      -- Show `X3 ∩ W, X4 ∩ W` can ONLY be from `{{a, v}, {a, t}, {u, t}}` (cannot be `{u, v} = Yb ∩ W`!),
      -- and `Y3 ∩ W, Y4 ∩ W` can ONLY be from `{{d, u}, {d, v}, {u, t}}` (cannot be `{v, t} = Xb ∩ W`!)!
      have h1v : (((FB ∩ FC).erase u).erase t).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hut.symm, htI⟩), card_erase_of_mem huI, hI3]
      obtain ⟨v, hveq⟩ := card_eq_one.mp h1v
      have hv_er : v ∈ ((FB ∩ FC).erase u).erase t := hveq ▸ mem_singleton_self v
      have hvt : v ≠ t := (mem_erase.mp hv_er).1
      have hvu : v ≠ u := (mem_erase.mp (mem_erase.mp hv_er).2).1
      have hvI : v ∈ FB ∩ FC := (mem_erase.mp (mem_erase.mp hv_er).2).2
      have hXb_vt : Xb ∩ W = {v, t} := by
        rw [hXb_eq]
        exact (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨hvu, hvI⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hut.symm, htI⟩)))
          (by rw [card_erase_of_mem huI, hI3, card_pair hvt])).symm
      have hYb_uv : Yb ∩ W = {u, v} := by
        rw [hYb_eq]
        exact (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨hut, huI⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hvt, hvI⟩)))
          (by rw [card_erase_of_mem htI, hI3, card_pair hvu.symm])).symm
      -- Every `X ∈ {X3, X4}` has `X ∩ W ∈ {{a, v}, {a, t}, {u, t}}`, and every `Y ∈ {Y3, Y4}` has `Y ∩ W ∈ {{d, u}, {d, v}, {u, t}}`!
      have hX_in3 : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), X ∩ W = {a, v} ∨ X ∩ W = {a, t} ∨ X ∩ W = {u, t} := by
        intro X hX
        have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX3; rw [mem_singleton.mp h]; exact hX4
        have hXc2 : (X ∩ W).card = 2 := by rcases mem_insert.mp hX with rfl | h; exact hX3W_2; rw [mem_singleton.mp h]; exact hX4W_2
        have hha : (X ∩ (Xa ∩ W)).Nonempty := by rcases mem_insert.mp hX with rfl | h; exact hX3a; rw [mem_singleton.mp h]; exact hX4a
        have hhb : (X ∩ (Xb ∩ W)).Nonempty := by rcases mem_insert.mp hX with rfl | h; exact hX3b; rw [mem_singleton.mp h]; exact hX4b
        obtain ⟨x1, hx1⟩ := hha; obtain ⟨x2, hx2⟩ := hhb
        have hx1m : x1 ∈ ({a, u} : Finset (Fin n)) := hXa_eq ▸ (mem_inter.mp hx1).2
        have hx2m : x2 ∈ ({v, t} : Finset (Fin n)) := hXb_vt ▸ (mem_inter.mp hx2).2
        have h12 : x1 ≠ x2 := fun e => disjoint_left.mp hdXab (mem_inter.mp hx1).2 (e ▸ (mem_inter.mp hx2).2)
        have hXeq : X ∩ W = {x1, x2} := (eq_of_subset_of_card_le
          (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, (mem_inter.mp (mem_inter.mp hx1).2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx2).1, (mem_inter.mp (mem_inter.mp hx2).2).2⟩)))
          (by rw [hXc2, card_pair h12])).symm
        simp only [mem_insert, mem_singleton] at hx1m hx2m
        rcases hx1m with rfl | rfl <;> rcases hx2m with rfl | rfl
        · exact Or.inl hXeq
        · exact Or.inr (Or.inl hXeq)
        · exact (hW_ne X (mem_union_left _ hXTB) Yb (mem_union_right _ hYb) (hdisj_TB_TC X hXTB Yb hYb) hXc2 (hXeq.trans hYb_uv.symm)).elim
        · exact Or.inr (Or.inr hXeq)
      have hY_in3 : ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))), Y ∩ W = {d, u} ∨ Y ∩ W = {d, v} ∨ Y ∩ W = {u, t} := by
        intro Y hY
        have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY3; rw [mem_singleton.mp h]; exact hY4
        have hYc2 : (Y ∩ W).card = 2 := by rcases mem_insert.mp hY with rfl | h; exact hY3W_2; rw [mem_singleton.mp h]; exact hY4W_2
        have hha : (Y ∩ (Ya ∩ W)).Nonempty := by rcases mem_insert.mp hY with rfl | h; exact hY3a; rw [mem_singleton.mp h]; exact hY4a
        have hhb : (Y ∩ (Yb ∩ W)).Nonempty := by rcases mem_insert.mp hY with rfl | h; exact hY3b; rw [mem_singleton.mp h]; exact hY4b
        obtain ⟨y1, hy1⟩ := hha; obtain ⟨y2, hy2⟩ := hhb
        have hy1m : y1 ∈ ({d, t} : Finset (Fin n)) := hYa_eq ▸ (mem_inter.mp hy1).2
        have hy2m : y2 ∈ ({u, v} : Finset (Fin n)) := hYb_uv ▸ (mem_inter.mp hy2).2
        have h12 : y1 ≠ y2 := fun e => disjoint_left.mp hdYab (mem_inter.mp hy1).2 (e ▸ (mem_inter.mp hy2).2)
        have hYeq : Y ∩ W = {y1, y2} := (eq_of_subset_of_card_le
          (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hy1).1, (mem_inter.mp (mem_inter.mp hy1).2).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hy2).1, (mem_inter.mp (mem_inter.mp hy2).2).2⟩)))
          (by rw [hYc2, card_pair h12])).symm
        simp only [mem_insert, mem_singleton] at hy1m hy2m
        rcases hy1m with rfl | rfl <;> rcases hy2m with rfl | rfl
        · exact Or.inl hYeq
        · exact Or.inr (Or.inl hYeq)
        · exact Or.inr (Or.inr (hYeq.trans pair_swap))
        · exact (hW_ne Xb (mem_union_left _ hXb) Y (mem_union_right _ hYTC) (hdisj_TB_TC Xb hXb Y hYTC) hXb2 (hXb_vt.trans (hYeq.trans pair_swap).symm)).elim
      have had : a ≠ d := fun e => ha_notFC (e ▸ hdFC)
      have hau : a ≠ u := hua.symm
      have hav : a ≠ v := fun e => ha_notFC (e ▸ (mem_inter.mp hvI).2)
      have hat : a ≠ t := fun e => ha_notFC (e ▸ (mem_inter.mp htI).2)
      have hdu : d ≠ u := fun e => hd_notFB (e ▸ (mem_inter.mp huI).1)
      have hdv : d ≠ v := fun e => hd_notFB (e ▸ (mem_inter.mp hvI).1)
      have hdt : d ≠ t := htd.symm
      have hX34W : X3 ∩ W ≠ X4 ∩ W := hW_ne X3 (mem_union_left _ hX3) X4 (mem_union_left _ hX4) hX34 hX3W_2
      have hY34W : Y3 ∩ W ≠ Y4 ∩ W := hW_ne Y3 (mem_union_right _ hY3) Y4 (mem_union_right _ hY4) hY34 hY3W_2
      have hdisj_test : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))),
          ∀ p1 p2 q1 q2 : Fin n, X ∩ W = {p1, p2} → Y ∩ W = {q1, q2} →
          p1 ≠ q1 → p1 ≠ q2 → p2 ≠ q1 → p2 ≠ q2 → False := fun X hX Y hY p1 p2 q1 q2 hXp hYq h1 h2 h3 h4 => by
        obtain ⟨z, hz⟩ := hall X hX Y hY
        rw [hXp, hYq] at hz; simp only [mem_inter, mem_insert, mem_singleton] at hz
        rcases hz with ⟨rfl | rfl, rfl | rfl⟩ <;> tauto
      rcases hX_in3 X3 (by simp) with h3 | h3 | h3 <;> rcases hX_in3 X4 (by simp) with h4 | h4 | h4 <;>
        rcases hY_in3 Y3 (by simp) with hy3 | hy3 | hy3 <;> rcases hY_in3 Y4 (by simp) with hy4 | hy4 | hy4
      all_goals try exact hX34W (h3.trans h4.symm)
      all_goals try exact hY34W (hy3.trans hy4.symm)
      all_goals try exact hW_ne X3 (mem_union_left _ hX3) Y3 (mem_union_right _ hY3) (hdisj_TB_TC X3 hX3 Y3 hY3) hX3W_2 (h3.trans hy3.symm)
      all_goals try exact hW_ne X3 (mem_union_left _ hX3) Y4 (mem_union_right _ hY4) (hdisj_TB_TC X3 hX3 Y4 hY4) hX3W_2 (h3.trans hy4.symm)
      all_goals try exact hW_ne X4 (mem_union_left _ hX4) Y3 (mem_union_right _ hY3) (hdisj_TB_TC X4 hX4 Y3 hY3) hX4W_2 (h4.trans hy3.symm)
      all_goals try exact hW_ne X4 (mem_union_left _ hX4) Y4 (mem_union_right _ hY4) (hdisj_TB_TC X4 hX4 Y4 hY4) hX4W_2 (h4.trans hy4.symm)
      all_goals try exact hdisj_test X3 (by simp) Y3 (by simp) _ _ _ _ h3 hy3 had hau hdv.symm hvu.symm
      all_goals try exact hdisj_test X3 (by simp) Y4 (by simp) _ _ _ _ h3 hy4 had hau hdv.symm hvu.symm
      all_goals try exact hdisj_test X4 (by simp) Y3 (by simp) _ _ _ _ h4 hy3 had hau hdv.symm hvu.symm
      all_goals try exact hdisj_test X4 (by simp) Y4 (by simp) _ _ _ _ h4 hy4 had hau hdv.symm hvu.symm
      all_goals try exact hdisj_test X3 (by simp) Y3 (by simp) _ _ _ _ h3 hy3 had hau hdt.symm hut.symm
      all_goals try exact hdisj_test X3 (by simp) Y4 (by simp) _ _ _ _ h3 hy4 had hau hdt.symm hut.symm
      all_goals try exact hdisj_test X4 (by simp) Y3 (by simp) _ _ _ _ h4 hy3 had hau hdt.symm hut.symm
      all_goals try exact hdisj_test X4 (by simp) Y4 (by simp) _ _ _ _ h4 hy4 had hau hdt.symm hut.symm
      all_goals try exact hdisj_test X3 (by simp) Y3 (by simp) _ _ _ _ h3 hy3 had hav hdt.symm hvt.symm
      all_goals try exact hdisj_test X3 (by simp) Y4 (by simp) _ _ _ _ h3 hy4 had hav hdt.symm hvt.symm
      all_goals try exact hdisj_test X4 (by simp) Y3 (by simp) _ _ _ _ h4 hy3 had hav hdt.symm hvt.symm
      all_goals try exact hdisj_test X4 (by simp) Y4 (by simp) _ _ _ _ h4 hy4 had hav hdt.symm hvt.symm
      all_goals try exact hdisj_test X3 (by simp) Y3 (by simp) _ _ _ _ h3 hy3 hdu.symm hvu.symm hdt.symm hvt.symm
      all_goals try exact hdisj_test X3 (by simp) Y4 (by simp) _ _ _ _ h3 hy4 hdu.symm hvu.symm hdt.symm hvt.symm
      all_goals try exact hdisj_test X4 (by simp) Y3 (by simp) _ _ _ _ h4 hy3 hdu.symm hvu.symm hdt.symm hvt.symm
      all_goals try exact hdisj_test X4 (by simp) Y4 (by simp) _ _ _ _ h4 hy4 hdu.symm hvu.symm hdt.symm hvt.symm
    -- Now show at least ONE cell in `({b0} × (C \ {c0})) ∪ ((B \ {b0}) × {c0})` is ALSO `∉ Cov`!
    -- At most ONE of `{b0} × (C \ {c0})` or `(B \ {b0}) × {c0}` can have a block avoiding `FB ∪ FC` (else `2 + 2 = 4 > 3` pairs in `FB ∩ FC`!).
    -- And on the side with NO block avoiding `FB ∪ FC`, all blocks must hit the single vertex `d ∈ FC \ FB` (or `a ∈ FB \ FC`), so at most `1` of the `2` cells is in `Cov`!
    have hex_miss2 : ∃ p ∈ B ×ˢ C, p ≠ (b0, c0) ∧ p ∉ Cov := by
      by_contra hall_cov; push Not at hall_cov
      have hcov_b0 : ∀ c ∈ C.erase c0, ∃ Z ∈ TBC, b0 ∈ Z ∧ c ∈ Z := fun c hc =>
        (mem_filter.mp (hall_cov (b0, c) (mem_product.mpr ⟨hb0B, erase_subset _ _ hc⟩) (fun e => (mem_erase.mp hc).1 (congrArg Prod.snd e)))).2
      have hcov_c0 : ∀ b ∈ B.erase b0, ∃ Z ∈ TBC, b ∈ Z ∧ c0 ∈ Z := fun b hb =>
        (mem_filter.mp (hall_cov (b, c0) (mem_product.mpr ⟨erase_subset _ _ hb, hc0C⟩) (fun e => (mem_erase.mp hb).1 (congrArg Prod.fst e)))).2
      -- On `{b0} × (C.erase c0)` (2 cells), at least one `Z` must avoid `FC` (since `|FC \ FB| = 1` and `b0` avoids `FB`)!
      have hex_Zb0 : ∃ c ∈ C.erase c0, ∃ Z ∈ TBC, b0 ∈ Z ∧ c ∈ Z ∧ Disjoint Z FC := by
        obtain ⟨c1, c2, hc12, hCer⟩ := card_eq_two.mp (by rw [card_erase_of_mem hc0C, hCc] : (C.erase c0).card = 2)
        obtain ⟨Z1, hZ1, hb01, hc11⟩ := hcov_b0 c1 (hCer ▸ by simp)
        obtain ⟨Z2, hZ2, hb02, hc22⟩ := hcov_b0 c2 (hCer ▸ by simp)
        by_cases hd1' : Disjoint Z1 FC
        · exact ⟨c1, hCer ▸ by simp, Z1, hZ1, hb01, hc11, hd1'⟩
        by_cases hd2' : Disjoint Z2 FC
        · exact ⟨c2, hCer ▸ by simp, Z2, hZ2, hb02, hc22, hd2'⟩
        -- Both hit `FC` AND avoid `FB` -> both contain `d`, plus `b0`, contradicting linearity of `Z1 ≠ Z2`!
        obtain ⟨w1, hw1⟩ := not_disjoint_iff_nonempty_inter.mp hd1'
        obtain ⟨w2, hw2⟩ := not_disjoint_iff_nonempty_inter.mp hd2'
        have hw1d : w1 = d := mem_singleton.mp (hd_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hw1).2, fun h => disjoint_left.mp (hb0_disj_FB Z1 hZ1 hb01) (mem_inter.mp hw1).1 h⟩)
        have hw2d : w2 = d := mem_singleton.mp (hd_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hw2).2, fun h => disjoint_left.mp (hb0_disj_FB Z2 hZ2 hb02) (mem_inter.mp hw2).1 h⟩)
        have hZne : Z1 ≠ Z2 := fun e => by
          have hc1_2 : c1 ∈ Z2 := e ▸ hc11
          have hc1C : c1 ∈ C := erase_subset c0 C (hCer ▸ by simp)
          have hc2C : c2 ∈ C := erase_subset c0 C (hCer ▸ by simp)
          have hZ2C : Z2 ∩ C = {c2} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc22, hc2C⟩))
            (by rw [(hTBC_prop Z2 hZ2).2.2.1, card_singleton])).symm
          exact hc12 (mem_singleton.mp (hZ2C ▸ mem_inter.mpr ⟨hc1_2, hc1C⟩))
        have hbd : b0 ≠ d := fun e => by
          have hdW : d ∈ W := by rcases mem_union.mp hdFC with h | h <;> exact (mem_inter.mp h).2
          exact disjoint_left.mp hBW hb0B (e ▸ hdW)
        have hsub : ({b0, d} : Finset (Fin n)) ⊆ Z1 ∩ Z2 :=
          insert_subset (mem_inter.mpr ⟨hb01, hb02⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1d ▸ (mem_inter.mp hw1).1, hw2d ▸ (mem_inter.mp hw2).1⟩))
        have hle := (card_le_card hsub).trans (hlin Z1 (mem_union_right _ hZ1) Z2 (mem_union_right _ hZ2) hZne)
        rw [card_pair hbd] at hle; omega
      have hex_Zc0 : ∃ b ∈ B.erase b0, ∃ Z ∈ TBC, b ∈ Z ∧ c0 ∈ Z ∧ Disjoint Z FB := by
        obtain ⟨b1, b2, hb12, hBer⟩ := card_eq_two.mp (by rw [card_erase_of_mem hb0B, hBc] : (B.erase b0).card = 2)
        obtain ⟨Z1, hZ1, hb11, hc01⟩ := hcov_c0 b1 (hBer ▸ by simp)
        obtain ⟨Z2, hZ2, hb22, hc02⟩ := hcov_c0 b2 (hBer ▸ by simp)
        by_cases hd1' : Disjoint Z1 FB
        · exact ⟨b1, hBer ▸ by simp, Z1, hZ1, hb11, hc01, hd1'⟩
        by_cases hd2' : Disjoint Z2 FB
        · exact ⟨b2, hBer ▸ by simp, Z2, hZ2, hb22, hc02, hd2'⟩
        obtain ⟨w1, hw1⟩ := not_disjoint_iff_nonempty_inter.mp hd1'
        obtain ⟨w2, hw2⟩ := not_disjoint_iff_nonempty_inter.mp hd2'
        have hw1a : w1 = a := mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hw1).2, fun h => disjoint_left.mp (hc0_disj_FC Z1 hZ1 hc01) (mem_inter.mp hw1).1 h⟩)
        have hw2a : w2 = a := mem_singleton.mp (ha_eq ▸ mem_sdiff.mpr ⟨(mem_inter.mp hw2).2, fun h => disjoint_left.mp (hc0_disj_FC Z2 hZ2 hc02) (mem_inter.mp hw2).1 h⟩)
        have hZne : Z1 ≠ Z2 := fun e => by
          have hb1_2 : b1 ∈ Z2 := e ▸ hb11
          have hb1B : b1 ∈ B := erase_subset b0 B (hBer ▸ by simp)
          have hb2B : b2 ∈ B := erase_subset b0 B (hBer ▸ by simp)
          have hZ2B : Z2 ∩ B = {b2} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb22, hb2B⟩))
            (by rw [(hTBC_prop Z2 hZ2).2.1, card_singleton])).symm
          exact hb12 (mem_singleton.mp (hZ2B ▸ mem_inter.mpr ⟨hb1_2, hb1B⟩))
        have hca : c0 ≠ a := fun e => by
          have haW : a ∈ W := by rcases mem_union.mp haFB with h | h <;> exact (mem_inter.mp h).2
          exact disjoint_left.mp hCW hc0C (e ▸ haW)
        have hsub : ({c0, a} : Finset (Fin n)) ⊆ Z1 ∩ Z2 :=
          insert_subset (mem_inter.mpr ⟨hc01, hc02⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1a ▸ (mem_inter.mp hw1).1, hw2a ▸ (mem_inter.mp hw2).1⟩))
        have hle := (card_le_card hsub).trans (hlin Z1 (mem_union_right _ hZ1) Z2 (mem_union_right _ hZ2) hZne)
        rw [card_pair hca] at hle; omega
      obtain ⟨cb, hcb, Zb, hZb, hb0Zb, hcbZb, hdZbFC⟩ := hex_Zb0
      obtain ⟨bc, hbc, Zc, hZc, hbcZc, hc0Zc, hdZcFB⟩ := hex_Zc0
      -- `Zb` avoids `X3, X4` and `Y1, Y2`, so `X3 ∩ W, X4 ∩ W ⊆ FB ∩ FC`!
      have hX34_inI : ∀ X ∈ ({X3, X4} : Finset (Finset (Fin n))), X ∩ W ⊆ FB ∩ FC := fun X hX => by
        have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX3; rw [mem_singleton.mp h]; exact hX4
        have hb0n : b0 ∉ X := by rcases mem_insert.mp hX with rfl | h; exact hb0X3; rw [mem_singleton.mp h]; exact hb0X4
        have hXc2 : (X ∩ W).card = 2 := by rcases mem_insert.mp hX with rfl | h; exact hX3W_2; rw [mem_singleton.mp h]; exact hX4W_2
        have hZbB : Zb ∩ B = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0Zb, hb0B⟩)) (by rw [(hTBC_prop Zb hZb).2.1, card_singleton])).symm
        have hZbC : Zb ∩ C = {cb} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcbZb, erase_subset _ _ hcb⟩)) (by rw [(hTBC_prop Zb hZb).2.2.1, card_singleton])).symm
        have hdXZ : Disjoint X Zb := disjoint_left.mpr fun u huX huZ => by
          rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
          · exact hb0n ((mem_singleton.mp (hZbB ▸ mem_inter.mpr ⟨huZ, huB⟩)) ▸ huX)
          · exact disjoint_left.mp (hb0_disj_FB Zb hZb hb0Zb) huZ (hTB_subFB X hXTB (mem_inter.mpr ⟨huX, huW⟩))
        have hhitY : ∀ Y ∈ ({Y1, Y2} : Finset (Finset (Fin n))), ((X ∩ W) ∩ (Y ∩ W)).Nonempty := fun Y hY => by
          have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY1; rw [mem_singleton.mp h]; exact hY2
          have hc0Y : c0 ∈ Y := by rcases mem_insert.mp hY with rfl | h; exact hc0Y1; rw [mem_singleton.mp h]; exact hc0Y2
          have hdYZ : Disjoint Y Zb := disjoint_left.mpr fun u huY huZ => by
            rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW
            · have hYC : Y ∩ C = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0Y, hc0C⟩)) (by rw [(hTC_prop Y hYTC).2.1, card_singleton])).symm
              exact (mem_erase.mp hcb).1 ((mem_singleton.mp (hZbC ▸ mem_inter.mpr ⟨huZ, huC⟩)).symm.trans (mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨huY, huC⟩)))
            · exact disjoint_left.mp hdZbFC huZ (hTC_subFC Y hYTC (mem_inter.mpr ⟨huY, huW⟩))
          by_contra hno
          have hdXY : Disjoint X Y := disjoint_left.mpr fun u huX huY => by
            rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
            · rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW2
              · exact disjoint_left.mp hBC huB huC
              · exact disjoint_left.mp hBW huB huW2
            · exact hno ⟨u, mem_inter.mpr ⟨mem_inter.mpr ⟨huX, huW⟩, mem_inter.mpr ⟨huY, huW⟩⟩⟩
          exact hno3 ⟨X, hXTB, Y, hYTC, Zb, hZb, hdXY, hdXZ, hdYZ⟩
        obtain ⟨w1, hw1⟩ := hhitY Y1 (by simp); obtain ⟨w2, hw2⟩ := hhitY Y2 (by simp)
        have hw12 : w1 ≠ w2 := fun e => disjoint_left.mp hdY12 (mem_inter.mp hw1).2 (e ▸ (mem_inter.mp hw2).2)
        have hXeq : X ∩ W = {w1, w2} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hw1).1 (singleton_subset_iff.mpr (mem_inter.mp hw2).1)) (by rw [hXc2, card_pair hw12])).symm
        rw [hXeq]; exact insert_subset (mem_inter.mpr ⟨hTB_subFB X hXTB (mem_inter.mp hw1).1, mem_union_left _ (mem_inter.mp hw1).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hTB_subFB X hXTB (mem_inter.mp hw2).1, mem_union_right _ (mem_inter.mp hw2).2⟩))
      -- Symmetrically `Zc` forces `Y3 ∩ W, Y4 ∩ W ⊆ FB ∩ FC`!
      have hY34_inI : ∀ Y ∈ ({Y3, Y4} : Finset (Finset (Fin n))), Y ∩ W ⊆ FB ∩ FC := fun Y hY => by
        have hYTC : Y ∈ TC := by rcases mem_insert.mp hY with rfl | h; exact hY3; rw [mem_singleton.mp h]; exact hY4
        have hc0n : c0 ∉ Y := by rcases mem_insert.mp hY with rfl | h; exact hc0Y3; rw [mem_singleton.mp h]; exact hc0Y4
        have hYc2 : (Y ∩ W).card = 2 := by rcases mem_insert.mp hY with rfl | h; exact hY3W_2; rw [mem_singleton.mp h]; exact hY4W_2
        have hZcB : Zc ∩ B = {bc} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbcZc, erase_subset _ _ hbc⟩)) (by rw [(hTBC_prop Zc hZc).2.1, card_singleton])).symm
        have hZcC : Zc ∩ C = {c0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0Zc, hc0C⟩)) (by rw [(hTBC_prop Zc hZc).2.2.1, card_singleton])).symm
        have hdYZ : Disjoint Y Zc := disjoint_left.mpr fun u huY huZ => by
          rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW
          · exact hc0n ((mem_singleton.mp (hZcC ▸ mem_inter.mpr ⟨huZ, huC⟩)) ▸ huY)
          · exact disjoint_left.mp (hc0_disj_FC Zc hZc hc0Zc) huZ (hTC_subFC Y hYTC (mem_inter.mpr ⟨huY, huW⟩))
        have hhitX : ∀ X ∈ ({X1, X2} : Finset (Finset (Fin n))), ((X ∩ W) ∩ (Y ∩ W)).Nonempty := fun X hX => by
          have hXTB : X ∈ TB := by rcases mem_insert.mp hX with rfl | h; exact hX1; rw [mem_singleton.mp h]; exact hX2
          have hb0X : b0 ∈ X := by rcases mem_insert.mp hX with rfl | h; exact hb0X1; rw [mem_singleton.mp h]; exact hb0X2
          have hdXZ : Disjoint X Zc := disjoint_left.mpr fun u huX huZ => by
            rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
            · have hXB : X ∩ B = {b0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb0X, hb0B⟩)) (by rw [(hTB_prop X hXTB).2.1, card_singleton])).symm
              exact (mem_erase.mp hbc).1 ((mem_singleton.mp (hZcB ▸ mem_inter.mpr ⟨huZ, huB⟩)).symm.trans (mem_singleton.mp (hXB ▸ mem_inter.mpr ⟨huX, huB⟩)))
            · exact disjoint_left.mp hdZcFB huZ (hTB_subFB X hXTB (mem_inter.mpr ⟨huX, huW⟩))
          by_contra hno
          have hdXY : Disjoint X Y := disjoint_left.mpr fun u huX huY => by
            rcases mem_union.mp ((hTB_prop X hXTB).2.2 huX) with huB | huW
            · rcases mem_union.mp ((hTC_prop Y hYTC).2.2 huY) with huC | huW2
              · exact disjoint_left.mp hBC huB huC
              · exact disjoint_left.mp hBW huB huW2
            · exact hno ⟨u, mem_inter.mpr ⟨mem_inter.mpr ⟨huX, huW⟩, mem_inter.mpr ⟨huY, huW⟩⟩⟩
          exact hno3 ⟨X, hXTB, Y, hYTC, Zc, hZc, hdXY, hdXZ, hdYZ⟩
        obtain ⟨w1, hw1⟩ := hhitX X1 (by simp); obtain ⟨w2, hw2⟩ := hhitX X2 (by simp)
        have hw12 : w1 ≠ w2 := fun e => disjoint_left.mp hdX12 (mem_inter.mp hw1).1 (e ▸ (mem_inter.mp hw2).1)
        have hYeq : Y ∩ W = {w1, w2} := (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hw1).2 (singleton_subset_iff.mpr (mem_inter.mp hw2).2)) (by rw [hYc2, card_pair hw12])).symm
        rw [hYeq]; exact insert_subset (mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hw1).1, hTC_subFC Y hYTC (mem_inter.mp hw1).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hw2).1, hTC_subFC Y hYTC (mem_inter.mp hw2).2⟩))
      -- `4` distinct 2-subsets `{X3 ∩ W, X4 ∩ W, Y3 ∩ W, Y4 ∩ W}` inside the 3-set `FB ∩ FC` (`C(3, 2) = 3 < 4`)!
      let Four : Finset (Finset (Fin n)) := {X3, X4, Y3, Y4}
      have hFour_card : Four.card = 4 := by
        dsimp only [Four]
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hY34]
        · simp [hdisj_TB_TC X4 hX4 Y3 hY3, hdisj_TB_TC X4 hX4 Y4 hY4]
        · simp [hX34, hdisj_TB_TC X3 hX3 Y3 hY3, hdisj_TB_TC X3 hX3 Y4 hY4]
      have himg : Four.image (fun E => E ∩ W) ⊆ (FB ∩ FC).powersetCard 2 := by
        intro S hS; obtain ⟨E, hEF, rfl⟩ := mem_image.mp hS
        simp only [Four, mem_insert, mem_singleton] at hEF
        rcases hEF with rfl | rfl | rfl | rfl
        · exact mem_powersetCard.mpr ⟨hX34_inI _ (by simp), hX3W_2⟩
        · exact mem_powersetCard.mpr ⟨hX34_inI _ (by simp), hX4W_2⟩
        · exact mem_powersetCard.mpr ⟨hY34_inI _ (by simp), hY3W_2⟩
        · exact mem_powersetCard.mpr ⟨hY34_inI _ (by simp), hY4W_2⟩
      have hinj : Set.InjOn (fun E => E ∩ W) (Four : Set (Finset (Fin n))) := fun E₁ h1 E₂ h2 heq => by
        by_contra hne
        have h1m : E₁ ∈ TB ∪ TC := by simp only [Four, mem_coe, mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl | rfl | rfl; exact mem_union_left _ hX3; exact mem_union_left _ hX4; exact mem_union_right _ hY3; exact mem_union_right _ hY4
        have h2m : E₂ ∈ TB ∪ TC := by simp only [Four, mem_coe, mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl | rfl | rfl; exact mem_union_left _ hX3; exact mem_union_left _ hX4; exact mem_union_right _ hY3; exact mem_union_right _ hY4
        have hc2 : (E₁ ∩ W).card = 2 := by simp only [Four, mem_coe, mem_insert, mem_singleton] at h1; rcases h1 with rfl | rfl | rfl | rfl; exact hX3W_2; exact hX4W_2; exact hY3W_2; exact hY4W_2
        exact hW_ne E₁ h1m E₂ h2m hne hc2 heq
      have hle := card_le_card himg
      rw [card_image_of_injOn hinj, hFour_card, card_powersetCard, hI3] at hle
      have hc32 : Nat.choose 3 2 = 3 := by decide
      omega
    obtain ⟨p2, hp2BC, hp2ne, hp2not⟩ := hex_miss2
    have hsub : Cov ⊆ ((B ×ˢ C).erase (b0, c0)).erase p2 := fun p hp =>
      mem_erase.mpr ⟨fun e => hp2not (e ▸ hp), mem_erase.mpr ⟨fun e => hb0c0_not (e ▸ hp), (mem_filter.mp hp).1⟩⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hp2ne, hp2BC⟩), card_erase_of_mem (mem_product.mpr ⟨hb0B, hc0C⟩), card_product, hBc, hCc] at hle
    omega

/-- **Sharp `f_2(m) <= 17` Matching Bound (`nu_le_2_r3_card_le_17_u15`)**:
Any 3-uniform linear hypergraph `K1` inside a ground set `U` of size `U.card <= 15`
with NO `3`-matching has `K1.card <= 17`. -/
theorem nu_le_2_r3_card_le_17_u15 {n : ℕ} {U : Finset (Fin n)} {K₁ : Finset (Finset (Fin n))}
    (hU : U.card ≤ 15)
    (hsub : ∀ A ∈ K₁, A ⊆ U)
    (hunif : ∀ A ∈ K₁, A.card = 3)
    (hlin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1)
    (hno3 : ¬ ∃ A ∈ K₁, ∃ B ∈ K₁, ∃ C ∈ K₁, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) :
    K₁.card ≤ 17 := by
  by_cases hpair : ∃ B ∈ K₁, ∃ C ∈ K₁, Disjoint B C
  swap
  · have hint : ∀ A ∈ K₁, ∀ B ∈ K₁, (A ∩ B).Nonempty := fun A hA B hB => by
      rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hpair ⟨A, hA, B, hB, hd⟩
    have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (by omega : 2 ≤ 3) (W := U)
      hunif hsub hlin hint
    omega
  obtain ⟨B, hBK, C, hCK, hBC⟩ := hpair
  have hBc : B.card = 3 := hunif B hBK
  have hCc : C.card = 3 := hunif C hCK
  have hBC_ne : B ≠ C := fun e => by
    have : B = ∅ := disjoint_self.mp (e ▸ hBC); rw [this] at hBc; simp at hBc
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
    intro X hX; have hXR := (mem_filter.mp hX).1; have hXK := hTB_sub hX
    have hXneB : X ≠ B := (mem_erase.mp (erase_subset _ _ hXR)).1
    refine ⟨hunif X hXK, le_antisymm (hlin X hXK B hBK hXneB) (card_pos.mpr (mem_filter.mp hX).2.1), fun x hx => ?_⟩
    by_cases hxB : x ∈ B
    · exact mem_union_left _ hxB
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub X hXK hx, fun h => by
        rcases mem_union.mp h with h1 | h2; exact hxB h1; exact disjoint_left.mp (mem_filter.mp hX).2.2 hx h2⟩)
  have hTC_prop : ∀ Y ∈ TC, Y.card = 3 ∧ (Y ∩ C).card = 1 ∧ Y ⊆ C ∪ W := by
    intro Y hY; have hYR := (mem_filter.mp hY).1; have hYK := hTC_sub hY
    have hYneC : Y ≠ C := (mem_erase.mp hYR).1
    refine ⟨hunif Y hYK, le_antisymm (hlin Y hYK C hCK hYneC) (card_pos.mpr (mem_filter.mp hY).2.2), fun x hx => ?_⟩
    by_cases hxC : x ∈ C
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hsub Y hYK hx, fun h => by
        rcases mem_union.mp h with h1 | h2; exact disjoint_left.mp (mem_filter.mp hY).2.1 hx h1; exact hxC h2⟩)
  have hTBC_prop : ∀ Z ∈ TBC, Z.card = 3 ∧ (Z ∩ B).card = 1 ∧ (Z ∩ C).card = 1 ∧ Z ⊆ B ∪ C ∪ W := by
    intro Z hZ; have hZR := (mem_filter.mp hZ).1; have hZK := hTBC_sub hZ
    have hZneC : Z ≠ C := (mem_erase.mp hZR).1; have hZneB : Z ≠ B := (mem_erase.mp (erase_subset _ _ hZR)).1
    refine ⟨hunif Z hZK, le_antisymm (hlin Z hZK B hBK hZneB) (card_pos.mpr (mem_filter.mp hZ).2.1),
      le_antisymm (hlin Z hZK C hCK hZneC) (card_pos.mpr (mem_filter.mp hZ).2.2), fun x hx => ?_⟩
    by_cases hxBC : x ∈ B ∪ C; exact mem_union_left _ hxBC; exact mem_union_right _ (mem_sdiff.mpr ⟨hsub Z hZK hx, hxBC⟩)
  have hTB_int : ∀ X₁ ∈ TB, ∀ X₂ ∈ TB, (X₁ ∩ X₂).Nonempty := fun X₁ h1 X₂ h2 => by
    rw [← not_disjoint_iff_nonempty_inter]; intro hd
    exact hno3 ⟨X₁, hTB_sub h1, X₂, hTB_sub h2, C, hCK, hd, (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩
  have hTC_int : ∀ Y₁ ∈ TC, ∀ Y₂ ∈ TC, (Y₁ ∩ Y₂).Nonempty := fun Y₁ h1 Y₂ h2 => by
    rw [← not_disjoint_iff_nonempty_inter]; intro hd
    exact hno3 ⟨Y₁, hTC_sub h1, Y₂, hTC_sub h2, B, hBK, hd, (mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩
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
  -- Case 3 helper: `TB'` non-star, `TC'` star -> `TB' + TC' + TBC' <= 15`!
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
      TB'.card + TC'.card + TBC'.card ≤ 15 := by
    intro B' C' TB' TC' TBC' vC' hB'c hC'c hB'C' hB'W hC'W hvC' h8 hTB'p hTC'p hTBC'p hTB'i hTB'ns hlin' hno3'
    have hns := r3_nonstar_props hB'c hB'C' hB'W hC'W hTB'p (fun Y hY => (hTC'p Y hY).2) hTBC'p hTB'i hTB'ns hlin' hno3'
    have hsp := r3_star_pack hvC' hB'C'.symm hC'W hB'W hTC'p
      (fun Z hZ => ⟨(hTBC'p Z hZ).1, (hTBC'p Z hZ).2.2.1, (hTBC'p Z hZ).2.1, by rw [union_comm C' B']; exact (hTBC'p Z hZ).2.2.2⟩)
      (fun E₁ h1 E₂ h2 => hlin' E₁ (by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h)
        E₂ (by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (mem_union_right _ h); exact mem_union_right _ h))
    have hTBC_lin' : ∀ Z₁ ∈ TBC', ∀ Z₂ ∈ TBC', Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1 :=
      fun Z₁ h1 Z₂ h2 => hlin' Z₁ (mem_union_right _ h1) Z₂ (mem_union_right _ h2)
    have hcr := r3_cross_bounds hB'c hC'c hB'C' hTBC_lin'
      (fun Z hZ => ⟨card_pos.mp (by rw [(hTBC'p Z hZ).2.1]; omega), card_pos.mp (by rw [(hTBC'p Z hZ).2.2.1]; omega)⟩)
    have hcov6 := hcr.2.2.2 vC' hvC'
    by_cases hTB6 : TB'.card = 6
    · obtain ⟨F, hFW, hFc, _, hBF, hF2, hmust⟩ := hns.2.2 (by omega)
      have hZdisjF : ∀ Z ∈ TBC', Disjoint Z F := fun Z hZ => by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hne
        have : 0 < (TBC'.filter (fun Z => (Z ∩ F).Nonempty)).card := card_pos.mpr ⟨Z, mem_filter.mpr ⟨hZ, hne⟩⟩; omega
      have hYWF : ∀ Y ∈ TC', (Y ∩ (W \ F)).Nonempty := fun Y hY => by
        have hnotF : ¬ (Y ∩ W ⊆ F) := fun hsubF => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y, mem_filter.mpr ⟨hY, hsubF⟩⟩; omega
        obtain ⟨w, hwYW, hwF⟩ := not_subset.mp hnotF
        exact ⟨w, mem_inter.mpr ⟨(mem_inter.mp hwYW).1, mem_sdiff.mpr ⟨(mem_inter.mp hwYW).2, hwF⟩⟩⟩
      have hpackF := hsp.2 F hFW hYWF hZdisjF
      rw [card_sdiff_of_subset hFW, hFc] at hpackF
      by_cases hTC1 : TC'.card = 1
      · -- `TB' = 6, TC' = 1`: every `Z ∈ TBC'` avoiding `vC'` hits `(C'.erase vC') × (Y ∩ W)` (`<= 4`), so `TBC' <= dC + 4 <= 7`!
        obtain ⟨Y, hY_eq⟩ := card_eq_one.mp hTC1
        have hYTC : Y ∈ TC' := hY_eq ▸ mem_singleton_self Y
        have hYnotF : ¬ (Y ∩ W ⊆ F) := fun hsubF => by
          have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ F)).card := card_pos.mpr ⟨Y, mem_filter.mpr ⟨hYTC, hsubF⟩⟩; omega
        have hYW2 : (Y ∩ W).card = 2 := by
          have heq : Y ∩ W = Y \ (Y ∩ C') := by
            ext w; simp only [mem_inter, mem_sdiff]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h => disjoint_left.mp hC'W h.2 h2⟩,
              fun ⟨h1, h2⟩ => by rcases mem_union.mp ((hTC'p Y hYTC).2.2.2 h1) with hC | hW; exact (h2 ⟨h1, hC⟩).elim; exact ⟨h1, hW⟩⟩
          rw [heq, card_sdiff_of_subset inter_subset_left, (hTC'p Y hYTC).2.1, (hTC'p Y hYTC).2.2.1]
        let Av := TBC'.filter fun Z => vC' ∉ Z
        have hAv_le4 : Av.card ≤ 4 := by
          have hex : ∀ Z : {E // E ∈ Av}, ∃ p ∈ (C'.erase vC') ×ˢ (Y ∩ W), p.1 ∈ Z.1 ∧ p.2 ∈ Z.1 := fun Z => by
            have hZT := (mem_filter.mp Z.2).1; have hvCn := (mem_filter.mp Z.2).2
            obtain ⟨c, hc⟩ := card_pos.mp (by rw [(hTBC'p Z.1 hZT).2.2.1]; omega)
            obtain ⟨w, hw⟩ := hmust Z.1 hZT (hZdisjF Z.1 hZT) Y hYTC hYnotF
            have hwY := (mem_inter.mp hw).1; have hwZ := (mem_inter.mp hw).2
            have hwW : w ∈ Y ∩ W := by
              rcases mem_union.mp ((hTC'p Y hYTC).2.2.2 hwY) with hwC | hwW'
              · have hYC : Y ∩ C' = {vC'} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hTC'p Y hYTC).1, hvC'⟩))
                  (by rw [(hTC'p Y hYTC).2.2.1, card_singleton])).symm
                exact (hvCn ((mem_singleton.mp (hYC ▸ mem_inter.mpr ⟨hwY, hwC⟩)) ▸ hwZ)).elim
              · exact mem_inter.mpr ⟨hwY, hwW'⟩
            exact ⟨(c, w), mem_product.mpr ⟨mem_erase.mpr ⟨fun e => hvCn (e ▸ (mem_inter.mp hc).1), (mem_inter.mp hc).2⟩, hwW⟩,
              (mem_inter.mp hc).1, hwZ⟩
          choose f hf4 hfc hfw using hex
          have hinj : Function.Injective (fun Z : {E // E ∈ Av} => (⟨f Z, hf4 Z⟩ : {p // p ∈ (C'.erase vC') ×ˢ (Y ∩ W)})) := by
            intro Z₁ Z₂ heq; by_contra hne
            have hfeq : f Z₁ = f Z₂ := congrArg Subtype.val heq
            have hcw : (f Z₁).1 ≠ (f Z₁).2 := fun e =>
              disjoint_left.mp hC'W (erase_subset _ _ (mem_product.mp (hf4 Z₁)).1) (e ▸ (mem_inter.mp (mem_product.mp (hf4 Z₁)).2).2)
            have hsub : ({(f Z₁).1, (f Z₁).2} : Finset (Fin n)) ⊆ Z₁.1 ∩ Z₂.1 :=
              insert_subset (mem_inter.mpr ⟨hfc Z₁, hfeq ▸ hfc Z₂⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfw Z₁, hfeq ▸ hfw Z₂⟩))
            have hle := (card_le_card hsub).trans (hTBC_lin' Z₁.1 (mem_filter.mp Z₁.2).1 Z₂.1 (mem_filter.mp Z₂.2).1 (fun e => hne (Subtype.ext e)))
            rw [card_pair hcw] at hle; omega
          have hle := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_coe, card_product, card_erase_of_mem hvC', hC'c, hYW2] at hle; exact hle
        have hspZ := card_filter_add_card_filter_not (s := TBC') (p := fun Z => vC' ∈ Z)
        change (TBC'.filter fun Z => vC' ∈ Z).card + Av.card = TBC'.card at hspZ
        omega
      · by_cases hTC0 : TC'.card = 0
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
      by_cases hTB_lt5 : TB'.card ≤ 4
      · omega
      have hTB_eq5 : TB'.card = 5 := by omega
      by_cases hTC_le2 : TC'.card ≤ 2
      · omega
      -- `TB' = 5, TC' ∈ {3, 4}`: `hns.2.2` gives `F` with `<= 2` of `TBC'` hitting `F` and `<= 1` of `TC'` inside `F`,
      -- so `>= 2` blocks of `TC'` avoid `⊆ F`, and EVERY `Z ∈ TBC'` avoiding `F` hits both, hence `vC' ∈ Z` (since `Y1 \ {vC'} ⊥ Y2 \ {vC'}`!) -> `TBC' <= 2 + dC`!
      obtain ⟨F, _, _, _, hBF, hF2, hmust⟩ := hns.2.2 (by omega)
      let TCgood := TC'.filter (fun Y => ¬ (Y ∩ W ⊆ F))
      have hgood_ge2 : 2 ≤ TCgood.card := by
        have hspY := card_filter_add_card_filter_not (s := TC') (p := fun Y => Y ∩ W ⊆ F)
        dsimp only [TCgood]; omega
      obtain ⟨Y₁, hY1g, Y₂, hY2g, hYne⟩ := one_lt_card.mp (by omega : 1 < TCgood.card)
      have hY1 := (mem_filter.mp hY1g).1; have hY1nF := (mem_filter.mp hY1g).2
      have hY2 := (mem_filter.mp hY2g).1; have hY2nF := (mem_filter.mp hY2g).2
      have hsub_vC : TBC'.filter (fun Z => ¬ (Z ∩ F).Nonempty) ⊆ TBC'.filter (fun Z => vC' ∈ Z) := by
        intro Z hZ
        have hZT := (mem_filter.mp hZ).1
        have hZF : Disjoint Z F := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hZ).2)
        refine mem_filter.mpr ⟨hZT, ?_⟩
        by_contra hvCn
        obtain ⟨w1, hw1⟩ := hmust Z hZT hZF Y₁ hY1 hY1nF
        obtain ⟨w2, hw2⟩ := hmust Z hZT hZF Y₂ hY2 hY2nF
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
      have hspZ := card_filter_add_card_filter_not (s := TBC') (p := fun Z => (Z ∩ F).Nonempty)
      have hle_vC := card_le_card hsub_vC
      omega
  -- Case 4 helper: BOTH non-star, `5 <= TB'`, `TC' <= TB'` -> `TB' + TC' + TBC' <= 15`!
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
      TB'.card + TC'.card + TBC'.card ≤ 15 := by
    intro B' C' TB' TC' TBC' hB'c hC'c hB'C' hB'W hC'W h8 hTB'p hTC'p hTBC'p hTB'i hTC'i hTB'ns hTC'ns hlin' hno3' hge5 hle_sym
    have hnsB := r3_nonstar_props hB'c hB'C' hB'W hC'W hTB'p hTC'p hTBC'p hTB'i hTB'ns hlin' hno3'
    have hTBC_lin' : ∀ Z₁ ∈ TBC', ∀ Z₂ ∈ TBC', Z₁ ≠ Z₂ → (Z₁ ∩ Z₂).card ≤ 1 :=
      fun Z₁ h1 Z₂ h2 => hlin' Z₁ (mem_union_right _ h1) Z₂ (mem_union_right _ h2)
    have hlin_sym' : ∀ E₁ ∈ TC' ∪ TB' ∪ TBC', ∀ E₂ ∈ TC' ∪ TB' ∪ TBC', E₁ ≠ E₂ → (E₁ ∩ E₂).card ≤ 1 := fun E₁ h1 E₂ h2 => by
      have h1' : E₁ ∈ TB' ∪ TC' ∪ TBC' := by rcases mem_union.mp h1 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
      have h2' : E₂ ∈ TB' ∪ TC' ∪ TBC' := by rcases mem_union.mp h2 with h | h; exact mem_union_left _ (by rw [union_comm]; exact h); exact mem_union_right _ h
      exact hlin' E₁ h1' E₂ h2'
    have hno3_sym' : ¬ ∃ Y ∈ TC', ∃ X ∈ TB', ∃ Z ∈ TBC', Disjoint Y X ∧ Disjoint Y Z ∧ Disjoint X Z := by
      rintro ⟨Y, hY, X, hX, Z, hZ, d1, d2, d3⟩; exact hno3' ⟨X, hX, Y, hY, Z, hZ, d1.symm, d3, d2⟩
    have hnsC := r3_nonstar_props hC'c hB'C'.symm hC'W hB'W hTC'p hTB'p
      (fun Z hZ => ⟨(hTBC'p Z hZ).1, (hTBC'p Z hZ).2.2.1, (hTBC'p Z hZ).2.1, by rw [union_comm C' B']; exact (hTBC'p Z hZ).2.2.2⟩)
      hTC'i hTC'ns hlin_sym' hno3_sym'
    obtain ⟨FB, _, _, _, hBFB, hFB2, hmustB⟩ := hnsB.2.2 hge5
    by_cases hTC5 : 5 ≤ TC'.card
    · obtain ⟨FC, _, _, hTC_subFC, hCFC, _, _⟩ := hnsC.2.2 hTC5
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
            have hZC_eq : Z ∩ C' = {cZ} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcZ)
              (by rw [(hTBC'p Z hZ).2.2.1, card_singleton])).symm
            have hsub_cZ : TC'.filter (fun Y => ¬ (Y ∩ W ⊆ FB)) ⊆ TC'.filter (fun Y => cZ ∈ Y) := by
              intro Y hY; have hYTC := (mem_filter.mp hY).1
              obtain ⟨x, hx⟩ := hmustB Z hZ hdFB Y hYTC (mem_filter.mp hY).2
              rcases mem_union.mp ((hTC'p Y hYTC).2.2 (mem_inter.mp hx).1) with hxC | hxW
              · exact mem_filter.mpr ⟨hYTC, (mem_singleton.mp (hZC_eq ▸ mem_inter.mpr ⟨(mem_inter.mp hx).2, hxC⟩)) ▸ (mem_inter.mp hx).1⟩
              · exact (disjoint_left.mp hdFC (mem_inter.mp hx).2 (hTC_subFC Y hYTC (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxW⟩))).elim
            have hspY := card_filter_add_card_filter_not (s := TC') (p := fun Y => Y ∩ W ⊆ FB)
            have hle2 := (card_le_card hsub_cZ).trans (hnsC.1 cZ (mem_inter.mp hcZ).2)
            omega
      have hTBC_le := (card_le_card hcov).trans (card_union_le _ _)
      omega
    · by_cases hTB6 : TB'.card = 6
      · by_cases hTC1 : TC'.card ≤ 1
        · omega
        · obtain ⟨Y₁, hY1, Y₂, hY2, hYne⟩ := one_lt_card.mp (by omega : 1 < TC'.card)
          have hY1nF : ¬ (Y₁ ∩ W ⊆ FB) := fun h => by
            have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ FB)).card := card_pos.mpr ⟨Y₁, mem_filter.mpr ⟨hY1, h⟩⟩; omega
          have hY2nF : ¬ (Y₂ ∩ W ⊆ FB) := fun h => by
            have : 0 < (TC'.filter (fun Y => Y ∩ W ⊆ FB)).card := card_pos.mpr ⟨Y₂, mem_filter.mpr ⟨hY2, h⟩⟩; omega
          have hsub : TBC' ⊆ TBC'.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty) := fun Z hZ => by
            have hZF : Disjoint Z FB := by
              rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hne
              have : 0 < (TBC'.filter (fun Z => (Z ∩ FB).Nonempty)).card := card_pos.mpr ⟨Z, mem_filter.mpr ⟨hZ, hne⟩⟩; omega
            exact mem_filter.mpr ⟨hZ, by rw [inter_comm]; exact hmustB Z hZ hZF Y₁ hY1 hY1nF,
              by rw [inter_comm]; exact hmustB Z hZ hZF Y₂ hY2 hY2nF⟩
          have hle5 := (card_le_card hsub).trans (r3_tbc_hit_two_le_5 hB'c hC'c hB'C' hB'W hC'W
            (hTC'p Y₁ hY1) (hTC'p Y₂ hY2) hYne (hTC'i Y₁ hY1 Y₂ hY2)
            (hlin' Y₁ (mem_union_left _ (mem_union_right _ hY1)) Y₂ (mem_union_left _ (mem_union_right _ hY2)) hYne)
            hTBC'p hTBC_lin')
          omega
      · have hTB5 : TB'.card = 5 := by have := hnsB.2.1; omega
        by_cases hTC2 : TC'.card ≤ 2
        · omega
        · by_cases hTC3 : TC'.card = 3
          · let TCgood := TC'.filter (fun Y => ¬ (Y ∩ W ⊆ FB))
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
          · -- `TB' = 5, TC' = 4`: `>= 3` blocks of `TC'` avoid `⊆ FB`, so `r3_tbc_hit_three_nonstar_le_3` gives `TBC' <= 2 + 3 = 5`!
            have hTC4 : TC'.card = 4 := by omega
            let TCgood := TC'.filter (fun Y => ¬ (Y ∩ W ⊆ FB))
            have hgood_ge3 : 3 ≤ TCgood.card := by
              have hsp := card_filter_add_card_filter_not (s := TC') (p := fun Y => Y ∩ W ⊆ FB)
              dsimp only [TCgood]; omega
            obtain ⟨Y₁, hY1g, Y₂, hY2g, h12⟩ := one_lt_card.mp (by omega : 1 < TCgood.card)
            obtain ⟨Y₃, hY3er⟩ := card_pos.mp (by
              have h1 := card_erase_of_mem hY1g
              have h2 := card_erase_of_mem (mem_erase.mpr ⟨h12.symm, hY2g⟩)
              omega : 0 < ((TCgood.erase Y₁).erase Y₂).card)
            have h23 : Y₂ ≠ Y₃ := (mem_erase.mp hY3er).1.symm
            have h13 : Y₁ ≠ Y₃ := (mem_erase.mp (mem_erase.mp hY3er).2).1.symm
            have hY3g : Y₃ ∈ TCgood := (mem_erase.mp (mem_erase.mp hY3er).2).2
            have hY1 := (mem_filter.mp hY1g).1; have hY1nF := (mem_filter.mp hY1g).2
            have hY2 := (mem_filter.mp hY2g).1; have hY2nF := (mem_filter.mp hY2g).2
            have hY3 := (mem_filter.mp hY3g).1; have hY3nF := (mem_filter.mp hY3g).2
            have hno_st3 : ¬ ∃ c ∈ C', c ∈ Y₁ ∧ c ∈ Y₂ ∧ c ∈ Y₃ := by
              rintro ⟨c, hcC, h1, h2, h3⟩
              have hsub3 : ({Y₁, Y₂, Y₃} : Finset (Finset (Fin n))) ⊆ TC'.filter (fun Y => c ∈ Y) :=
                insert_subset (mem_filter.mpr ⟨hY1, h1⟩) (insert_subset (mem_filter.mpr ⟨hY2, h2⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hY3, h3⟩)))
              have h3c : ({Y₁, Y₂, Y₃} : Finset (Finset (Fin n))).card = 3 := by
                rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
              have hle2 := (card_le_card hsub3).trans (hnsC.1 c hcC); omega
            have hsub : TBC'.filter (fun Z => ¬ (Z ∩ FB).Nonempty) ⊆
                TBC'.filter (fun Z => (Z ∩ Y₁).Nonempty ∧ (Z ∩ Y₂).Nonempty ∧ (Z ∩ Y₃).Nonempty) := fun Z hZ => by
              have hZTBC := (mem_filter.mp hZ).1
              have hZF : Disjoint Z FB := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hZ).2)
              exact mem_filter.mpr ⟨hZTBC, by rw [inter_comm]; exact hmustB Z hZTBC hZF Y₁ hY1 hY1nF,
                by rw [inter_comm]; exact hmustB Z hZTBC hZF Y₂ hY2 hY2nF,
                by rw [inter_comm]; exact hmustB Z hZTBC hZF Y₃ hY3 hY3nF⟩
            have hle3 := (card_le_card hsub).trans (r3_tbc_hit_three_nonstar_le_3 hC'c hB'C' hB'W hC'W
              (hTC'p Y₁ hY1) (hTC'p Y₂ hY2) (hTC'p Y₃ hY3) h12 h13 h23
              (hTC'i Y₁ hY1 Y₂ hY2) (hTC'i Y₁ hY1 Y₃ hY3) (hTC'i Y₂ hY2 Y₃ hY3) hno_st3 hTBC'p
              (fun E₁ h1 E₂ h2 => by
                have hmem : ∀ E ∈ ({Y₁, Y₂, Y₃} : Finset (Finset (Fin n))) ∪ TBC', E ∈ TB' ∪ TC' ∪ TBC' := fun E hE => by
                  rcases mem_union.mp hE with hY | hZ
                  · simp only [mem_insert, mem_singleton] at hY
                    rcases hY with rfl | rfl | rfl; exact mem_union_left _ (mem_union_right _ hY1)
                    exact mem_union_left _ (mem_union_right _ hY2); exact mem_union_left _ (mem_union_right _ hY3)
                  · exact mem_union_right _ hZ
                exact hlin' E₁ (hmem E₁ h1) E₂ (hmem E₂ h2)))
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
    · have hle15 := hcase_nonstar_star hCc hBc hBC.symm hCW hBW hvB hTBC_le8 hTC_prop
        (fun X hX => ⟨hTB_vB X hX, hTB_prop X hX⟩)
        (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
        hTC_int hTC_st hall_lin_sym hno3_C
      omega
  · by_cases hTC_st : ∃ vC ∈ C, ∀ Y ∈ TC, vC ∈ Y
    · obtain ⟨vC, hvC, hTC_vC⟩ := hTC_st
      have hle15 := hcase_nonstar_star hBc hCc hBC hBW hCW hvC hTBC_le8 hTB_prop
        (fun Y hY => ⟨hTC_vC Y hY, hTC_prop Y hY⟩) hTBC_prop hTB_int hTB_st hall_lin hno3_B
      omega
    · by_cases hboth4 : TB.card ≤ 4 ∧ TC.card ≤ 4
      · by_cases heq44 : TB.card = 4 ∧ TC.card = 4
        · have hle7 := r3_both_4_tbc_le_7 hBc hCc hBC hBW hCW hTB_prop hTC_prop hTBC_prop
            hTB_int hTC_int hTB_st hTC_st hall_lin hno3_B heq44.1 heq44.2
          omega
        · omega
      · by_cases hBgeC : TC.card ≤ TB.card
        · have hle15 := hcase_nonstar_both_ge5 hBc hCc hBC hBW hCW hTBC_le8 hTB_prop hTC_prop hTBC_prop
            hTB_int hTC_int hTB_st hTC_st hall_lin hno3_B (by omega) hBgeC
          omega
        · have hle15 := hcase_nonstar_both_ge5 hCc hBc hBC.symm hCW hBW hTBC_le8 hTC_prop hTB_prop
            (fun Z hZ => ⟨(hTBC_prop Z hZ).1, (hTBC_prop Z hZ).2.2.1, (hTBC_prop Z hZ).2.1, by rw [union_comm C B]; exact (hTBC_prop Z hZ).2.2.2⟩)
            hTC_int hTB_int hTC_st hTB_st hall_lin_sym hno3_C (by omega) (by omega)
          omega

private theorem nu_le_2_r3_card_le_18_u15 {n : ℕ} {U : Finset (Fin n)} {K₁ : Finset (Finset (Fin n))}
    (hU : U.card ≤ 15) (hsub : ∀ A ∈ K₁, A ⊆ U) (hunif : ∀ A ∈ K₁, A.card = 3)
    (hlin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1)
    (hno3 : ¬ ∃ A ∈ K₁, ∃ B ∈ K₁, ∃ C ∈ K₁, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) :
    K₁.card ≤ 18 := (nu_le_2_r3_card_le_17_u15 hU hsub hunif hlin hno3).trans (by omega)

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
theorem exists_m5_n21_ge61 {K : Finset (Finset (Fin 21))}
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
-- Part 4: `exists_m5_n21_ge59_d9_le15`, `exists_m4_cover_D10_n21`, & Main `|K| = 68`
-- =========================================================================

private lemma vertex_deg_le_10_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin 21) : (K.filter fun B => v ∈ B).card ≤ 10 := by
  have h1 := MaximalPeelUPlus.deg_le_div_in_subset (by omega : 2 ≤ 3) unif (fun _ _ => subset_univ _) linear v
  rw [card_univ, Fintype.card_fin] at h1; omega

/-- Any `3`-uniform linear `K2` on `Fin 21` with `|K2| = 59`, `deg <= 9`, and `|D9(K2)| <= 15`
has a `5`-matching (`59 -> 36 -> 18 > 17`). -/
theorem exists_m5_n21_eq59_d9_le15 {K₂ : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K₂, A.card = 3)
    (linear : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1)
    (h59 : K₂.card = 59)
    (hdeg9 : ∀ v : Fin 21, (K₂.filter fun B => v ∈ B).card ≤ 9)
    (hD9_15 : ((univ : Finset (Fin 21)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9).card ≤ 15) :
    ∃ M : Finset (Finset (Fin 21)), M ⊆ K₂ ∧ M.card = 5 ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
  -- Step 1: find `A1 ∈ K2` with `sum deg < 26` (`min_hit <= 22`, leaving `>= 36` on `18` verts)!
  have hexA1 : ∃ A ∈ K₂, ∑ v ∈ A, (K₂.filter fun B => v ∈ B).card < 26 := by
    by_contra hno; push Not at hno
    let S := (univ : Finset (Fin 21)).filter fun v => 1 ≤ (K₂.filter fun B => v ∈ B).card
    let s := S.card
    let dmax := min 9 ((s - 1) / 2)
    have hs_le : s ≤ 21 := (card_le_card (filter_subset _ _)).trans (by rw [card_univ, Fintype.card_fin])
    have hKsubS : ∀ A ∈ K₂, A ⊆ S := fun A hA v hv =>
      mem_filter.mpr ⟨mem_univ v, card_pos.mpr ⟨A, mem_filter.mpr ⟨hA, hv⟩⟩⟩
    have hdeg_le : ∀ v ∈ S, (K₂.filter fun B => v ∈ B).card ≤ dmax := fun v _ =>
      le_min (hdeg9 v) (MaximalPeelUPlus.deg_le_div_in_subset (by omega : 2 ≤ 3) unif hKsubS linear v)
    have hdeg_ge : ∀ v ∈ S, 26 ≤ (K₂.filter fun B => v ∈ B).card + 2 * dmax := by
      intro v hvS
      obtain ⟨A, hAv⟩ := card_pos.mp (mem_filter.mp hvS).2
      have hLA := hno A (mem_filter.mp hAv).1
      rw [← add_sum_erase A _ (mem_filter.mp hAv).2] at hLA
      have hrest : ∑ w ∈ A.erase v, (K₂.filter fun B => w ∈ B).card ≤ 2 * dmax := by
        calc _ ≤ ∑ _w ∈ A.erase v, dmax := sum_le_sum fun w hw => hdeg_le w (hKsubS A (mem_filter.mp hAv).1 (erase_subset _ _ hw))
          _ = 2 * dmax := by rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_filter.mp hAv).2, unif A (mem_filter.mp hAv).1]
      omega
    have hSne : S.Nonempty := by
      obtain ⟨A, hA⟩ := card_pos.mp (by omega : 0 < K₂.card)
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [unif A hA]; omega)
      exact ⟨v, hKsubS A hA hv⟩
    obtain ⟨v0, hv0S⟩ := hSne
    have h2d : 2 * dmax < 26 := by dsimp only [dmax]; omega
    let dmin := 26 - 2 * dmax
    have hdmin_le : ∀ v ∈ S, dmin ≤ (K₂.filter fun B => v ∈ B).card := fun v hv => by have := hdeg_ge v hv; dsimp only [dmin]; omega
    have hdmin_le_dmax : dmin ≤ dmax := (hdmin_le v0 hv0S).trans (hdeg_le v0 hv0S)
    have hsum1 : ∑ v ∈ S, (K₂.filter fun B => v ∈ B).card = 177 := by
      have hswap : ∑ v ∈ S, (K₂.filter fun B => v ∈ B).card = ∑ A ∈ K₂, (S.filter fun v => v ∈ A).card := by
        simp_rw [card_filter]; exact sum_comm
      rw [hswap]
      calc ∑ A ∈ K₂, (S.filter fun v => v ∈ A).card = ∑ A ∈ K₂, A.card :=
            sum_congr rfl fun A hA => by congr 1; ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun hv => ⟨hKsubS A hA hv, hv⟩⟩
        _ = ∑ _A ∈ K₂, 3 := sum_congr rfl unif
        _ = 177 := by rw [sum_const, smul_eq_mul, h59]
    have hsum2 : 59 * 26 ≤ ∑ v ∈ S, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card := by
      have hswap : ∑ A ∈ K₂, ∑ v ∈ A, (K₂.filter fun B => v ∈ B).card =
          ∑ v ∈ S, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card := by
        have h1 : ∑ A ∈ K₂, ∑ v ∈ A, (K₂.filter fun B => v ∈ B).card =
            ∑ A ∈ K₂, ∑ v ∈ S, if v ∈ A then (K₂.filter fun B => v ∈ B).card else 0 :=
          sum_congr rfl fun A hA => by rw [← sum_filter]; congr 1; ext v; simp only [mem_filter]; exact ⟨fun hv => ⟨hKsubS A hA hv, hv⟩, fun h => h.2⟩
        rw [h1, sum_comm]
        exact sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul]
      rw [← hswap]
      calc 59 * 26 = ∑ _A ∈ K₂, 26 := by rw [sum_const, smul_eq_mul, h59]
        _ ≤ _ := sum_le_sum hno
    let S9 := S.filter fun v => (K₂.filter fun B => v ∈ B).card = 9
    let S8 := S.filter fun v => ¬ (K₂.filter fun B => v ∈ B).card = 9
    have hS9_le15 : S9.card ≤ 15 := (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩).trans hD9_15
    have hS9_le_s : S9.card ≤ s := card_le_card (filter_subset _ _)
    have hS8_eq : S8.card = s - S9.card := by
      have hsp := card_filter_add_card_filter_not (s := S) (p := fun v => (K₂.filter fun B => v ∈ B).card = 9)
      change S9.card + S8.card = s at hsp; omega
    have hS9_dmax : S9.card ≠ 0 → dmax = 9 := fun hne => by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S9.card)
      have h1 := hdeg_le v (mem_filter.mp hv).1; rw [(mem_filter.mp hv).2] at h1; dsimp only [dmax] at *; omega
    let dmax2 := min 8 dmax
    have hsum1_sp : 9 * S9.card + ∑ v ∈ S8, (K₂.filter fun B => v ∈ B).card = 177 := by
      have hsp := sum_filter_add_sum_filter_not S (fun v => (K₂.filter fun B => v ∈ B).card = 9) (fun v => (K₂.filter fun B => v ∈ B).card)
      have s9 : ∑ v ∈ S9, (K₂.filter fun B => v ∈ B).card = 9 * S9.card := by
        calc _ = ∑ _v ∈ S9, 9 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
          _ = 9 * S9.card := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [hsum1] at hsp
      change (∑ v ∈ S9, (K₂.filter fun B => v ∈ B).card) + (∑ v ∈ S8, (K₂.filter fun B => v ∈ B).card) = 177 at hsp
      omega
    have hS8_le : ∀ v ∈ S8, (K₂.filter fun B => v ∈ B).card ≤ dmax2 := fun v hv => by
      have h1 := hdeg_le v (mem_filter.mp hv).1; have hne9 := (mem_filter.mp hv).2; dsimp only [dmax2, dmax] at *; omega
    have hS8_sum_lo : S8.card * dmin ≤ ∑ v ∈ S8, (K₂.filter fun B => v ∈ B).card := by
      calc _ = ∑ _v ∈ S8, dmin := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun v hv => hdmin_le v (mem_filter.mp hv).1
    have hS8_sum_hi : ∑ v ∈ S8, (K₂.filter fun B => v ∈ B).card ≤ S8.card * dmax2 := by
      calc _ ≤ ∑ _v ∈ S8, dmax2 := sum_le_sum hS8_le
        _ = S8.card * dmax2 := by rw [sum_const, smul_eq_mul]
    have hquad8 : ∀ v ∈ S8, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card + dmin * dmax2 ≤
        (dmin + dmax2) * (K₂.filter fun B => v ∈ B).card := fun v hv => by
      have h1 := hdmin_le v (mem_filter.mp hv).1; have h2 := hS8_le v hv; nlinarith
    have hsq8 := sum_le_sum hquad8
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsq8
    have hsq_tot : ∑ v ∈ S, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card =
        81 * S9.card + ∑ v ∈ S8, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card := by
      have hsp := (sum_filter_add_sum_filter_not S (fun v => (K₂.filter fun B => v ∈ B).card = 9)
        (fun v => (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card)).symm
      have s9 : ∑ v ∈ S9, (K₂.filter fun B => v ∈ B).card * (K₂.filter fun B => v ∈ B).card = 81 * S9.card := by
        calc _ = ∑ _v ∈ S9, 81 := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
          _ = 81 * S9.card := by rw [sum_const, smul_eq_mul, mul_comm]
      change _ = (∑ v ∈ S9, _) + (∑ v ∈ S8, _) at hsp; omega
    let n9 := S9.card
    let n8 := S8.card
    let sum8 := ∑ v ∈ S8, (K₂.filter fun B => v ∈ B).card
    have hmain : 59 * 26 + n8 * (dmin * dmax2) ≤ 81 * n9 + (dmin + dmax2) * sum8 := by
      dsimp only [n9, n8, sum8] at *; omega
    have hsum8_eq : sum8 = 177 - 9 * n9 := by dsimp only [n9, sum8] at *; omega
    have h9_le : 9 * n9 ≤ 177 := by dsimp only [n9, sum8] at *; omega
    dsimp only [dmax, dmin, dmax2] at hdmin_le_dmax hS8_sum_lo hS8_sum_hi hmain hS9_dmax
    have hn9_le15 : n9 ≤ 15 := hS9_le15
    have hn8_eq : n8 = s - n9 := hS8_eq
    have hn9_le_s : n9 ≤ s := hS9_le_s
    have hlo' : n8 * (26 - 2 * min 9 ((s - 1) / 2)) ≤ sum8 := hS8_sum_lo
    have hhi' : sum8 ≤ n8 * min 8 (min 9 ((s - 1) / 2)) := hS8_sum_hi
    interval_cases s <;> (
      try norm_num at hdmin_le_dmax
      try norm_num at hlo'
      try norm_num at hhi'
      try norm_num at hmain
      try norm_num at hS9_dmax
      try omega)
  obtain ⟨A₁, hA₁K₂, hsum1⟩ := hexA1
  have hdisj1 := E19Wave7Finite.card_disjoint_add_hitCount hA₁K₂ (card_pos.mp (by rw [unif A₁ hA₁K₂]; omega))
  have hhit1 := E19Wave7Finite.hitCount_add_r_eq_sum_deg unif linear hA₁K₂
  let H1_all := K₂.filter fun B => Disjoint A₁ B
  have hH1_ge36 : 36 ≤ H1_all.card := by dsimp only [H1_all]; omega
  let U₁ := (univ : Finset (Fin 21)) \ A₁
  have hU₁_card : U₁.card = 18 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, unif A₁ hA₁K₂]
  have hH1_subU₁ : ∀ B ∈ H1_all, B ⊆ U₁ := fun B hB x hx =>
    mem_sdiff.mpr ⟨mem_univ x, fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩
  obtain ⟨H1, hH1sub, hH1card⟩ := exists_subset_card_eq hH1_ge36
  have hH1_unif : ∀ A ∈ H1, A.card = 3 := fun A hA => unif A (mem_filter.mp (hH1sub hA)).1
  have hH1_lin : ∀ A ∈ H1, ∀ B ∈ H1, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    linear A (mem_filter.mp (hH1sub hA)).1 B (mem_filter.mp (hH1sub hB)).1
  have hexA2 := exists_triple_sum_deg_lt (U := U₁) (H := H1) (L := 21)
    (card_pos.mp (by omega)) (by rw [hU₁_card]; omega) (fun A hA => hH1_subU₁ A (hH1sub hA)) hH1_unif hH1_lin (by
      intro s hs; rw [hU₁_card] at hs; rw [hH1card]; dsimp only; intro _ _ _
      interval_cases s <;> omega)
  obtain ⟨A₂, hA₂H1, hsum2⟩ := hexA2
  have hdisj2 := E19Wave7Finite.card_disjoint_add_hitCount hA₂H1 (card_pos.mp (by rw [hH1_unif A₂ hA₂H1]; omega))
  have hhit2 := E19Wave7Finite.hitCount_add_r_eq_sum_deg hH1_unif hH1_lin hA₂H1
  let K₃ := H1.filter fun B => Disjoint A₂ B
  have hK₃_ge18 : 18 ≤ K₃.card := by dsimp only [K₃]; omega
  let U₂ := U₁ \ A₂
  have hU₂_card : U₂.card = 15 := by rw [card_sdiff_of_subset (hH1_subU₁ A₂ (hH1sub hA₂H1)), hU₁_card, hH1_unif A₂ hA₂H1]
  have hex3 : ∃ B ∈ K₃, ∃ C ∈ K₃, ∃ D ∈ K₃, Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
    by_contra hno3
    have hle17 := nu_le_2_r3_card_le_17_u15 (U := U₂) (by omega)
      (fun B hB x hx => mem_sdiff.mpr ⟨hH1_subU₁ B (hH1sub (mem_filter.mp hB).1) hx,
        fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
      (fun B hB => hH1_unif B (mem_filter.mp hB).1)
      (fun B₁ h1 B₂ h2 => hH1_lin B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1)
      hno3
    omega
  obtain ⟨B, hBK₃, C, hCK₃, D, hDK₃, hBC, hBD, hCD⟩ := hex3
  have hA₂K₁ := hH1sub hA₂H1
  have hA₂K : A₂ ∈ K₂ := (mem_filter.mp hA₂K₁).1; have hA₁A₂ : Disjoint A₁ A₂ := (mem_filter.mp hA₂K₁).2
  have hBK₁ := hH1sub (mem_filter.mp hBK₃).1; have hA₂B := (mem_filter.mp hBK₃).2
  have hBK : B ∈ K₂ := (mem_filter.mp hBK₁).1; have hA₁B := (mem_filter.mp hBK₁).2
  have hCK₁ := hH1sub (mem_filter.mp hCK₃).1; have hA₂C := (mem_filter.mp hCK₃).2
  have hCK : C ∈ K₂ := (mem_filter.mp hCK₁).1; have hA₁C := (mem_filter.mp hCK₁).2
  have hDK₁ := hH1sub (mem_filter.mp hDK₃).1; have hA₂D := (mem_filter.mp hDK₃).2
  have hDK : D ∈ K₂ := (mem_filter.mp hDK₁).1; have hA₁D := (mem_filter.mp hDK₁).2
  have hne_d : ∀ X Y : Finset (Fin 21), X ∈ K₂ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
    have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
  let M : Finset (Finset (Fin 21)) := {A₁, A₂, B, C, D}
  refine ⟨M, insert_subset hA₁K₂ (insert_subset hA₂K (insert_subset hBK (insert_subset hCK (singleton_subset_iff.mpr hDK)))), ?_, ?_⟩
  · dsimp only [M]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_d C D hCK hCD]
    · simp [hne_d B C hBK hBC, hne_d B D hBK hBD]
    · simp [hne_d A₂ B hA₂K hA₂B, hne_d A₂ C hA₂K hA₂C, hne_d A₂ D hA₂K hA₂D]
    · simp [hne_d A₁ A₂ hA₁K₂ hA₁A₂, hne_d A₁ B hA₁K₂ hA₁B, hne_d A₁ C hA₁K₂ hA₁C, hne_d A₁ D hA₁K₂ hA₁D]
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

/-- **Greedy `4`-Matching Cover of `D10(K1)` on `Fin 21`**:
If `61 <= |K1|` and `|D10(K1)| <= 6`, there exists a `4`-matching `M2 ⊆ K1` covering ALL of `D10(K1)`! -/
theorem exists_m4_cover_D10_n21 {K₁ : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K₁, A.card = 3)
    (linear : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1)
    (h61 : 61 ≤ K₁.card)
    (hD6 : ((univ : Finset (Fin 21)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10).card ≤ 6) :
    let D := (univ : Finset (Fin 21)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10
    ∃ M : Finset (Finset (Fin 21)),
      M ⊆ K₁ ∧ M.card = 4 ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ D ⊆ M.biUnion id := by
  intro D
  change D.card ≤ 6 at hD6
  -- Helper 1: any `v ∈ D` (`deg = 10`) is paired with EVERY `u ≠ v` in a unique triple of `K1`!
  have hpair_D : ∀ v ∈ D, ∀ u : Fin 21, u ≠ v → ∃ F ∈ K₁, v ∈ F ∧ u ∈ F := by
    intro v hvD u huv
    let Sv := K₁.filter fun F => v ∈ F
    have hv10 : Sv.card = 10 := (mem_filter.mp hvD).2
    have hpw : (Sv : Set (Finset (Fin 21))).PairwiseDisjoint (fun F => F.erase v) := by
      intro F₁ h1 F₂ h2 hne; refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hsub : ({v, w} : Finset (Fin 21)) ⊆ F₁ ∩ F₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
    let Nv := Sv.biUnion (fun F => F.erase v)
    have hNv20 : Nv.card = 20 := by
      dsimp only [Nv]; rw [card_biUnion hpw]
      calc ∑ F ∈ Sv, (F.erase v).card = ∑ _F ∈ Sv, 2 := sum_congr rfl fun F hF => by
            rw [card_erase_of_mem (mem_filter.mp hF).2, unif F (mem_filter.mp hF).1]
        _ = 20 := by rw [sum_const, smul_eq_mul, hv10]
    have hNv_eq : Nv = (univ : Finset (Fin 21)).erase v := eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨F, _, hxF⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxF).1, mem_univ x⟩)
      (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hNv20])
    have huNv : u ∈ Nv := by rw [hNv_eq]; exact mem_erase.mpr ⟨huv, mem_univ u⟩
    obtain ⟨F, hFSv, huF⟩ := mem_biUnion.mp huNv
    exact ⟨F, (mem_filter.mp hFSv).1, (mem_filter.mp hFSv).2, (mem_erase.mp huF).2⟩
  -- Helper 2: for any `v ∈ D` and any `S` of size `<= 9` with `v ∉ S`, there exists `F ∈ K1` with `v ∈ F` and `Disjoint F S`!
  have hgreed_D : ∀ (v : Fin 21) (S : Finset (Fin 21)), v ∈ D → v ∉ S → S.card ≤ 9 →
      ∃ F ∈ K₁, v ∈ F ∧ Disjoint F S := by
    intro v S hvD hvS hS9
    let Sv := K₁.filter fun F => v ∈ F
    have hv10 : Sv.card = 10 := (mem_filter.mp hvD).2
    have hhit_le : (Sv.filter fun F => (F ∩ S).Nonempty).card ≤ 9 := by
      have hex : ∀ F : {A // A ∈ Sv.filter fun F => (F ∩ S).Nonempty}, ∃ w ∈ S, w ∈ F.1 ∧ w ≠ v := fun F => by
        obtain ⟨w, hw⟩ := (mem_filter.mp F.2).2
        exact ⟨w, (mem_inter.mp hw).2, (mem_inter.mp hw).1, fun e => hvS (e ▸ (mem_inter.mp hw).2)⟩
      choose wOf hwS hwF hwne using hex
      have hinj : Function.Injective (fun F : {A // A ∈ Sv.filter fun F => (F ∩ S).Nonempty} => (⟨wOf F, hwS F⟩ : {x // x ∈ S})) := by
        intro F₁ F₂ heq; by_contra hne
        have hweq : wOf F₁ = wOf F₂ := congrArg Subtype.val heq
        have h1Sv := (mem_filter.mp F₁.2).1; have h2Sv := (mem_filter.mp F₂.2).1
        have hsub : ({v, wOf F₁} : Finset (Fin 21)) ⊆ F₁.1 ∩ F₂.1 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1Sv).2, (mem_filter.mp h2Sv).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwF F₁, hweq ▸ hwF F₂⟩))
        have hle := (card_le_card hsub).trans (linear F₁.1 (mem_filter.mp h1Sv).1 F₂.1 (mem_filter.mp h2Sv).1 (fun e => hne (Subtype.ext e)))
        rw [card_pair (hwne F₁).symm] at hle; omega
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_coe] at hle; omega
    have hsp := card_filter_add_card_filter_not (s := Sv) (p := fun F => (F ∩ S).Nonempty)
    obtain ⟨F, hF⟩ := card_pos.mp (by omega : 0 < (Sv.filter fun F => ¬ (F ∩ S).Nonempty).card)
    have hFSv := (mem_filter.mp hF).1
    exact ⟨F, (mem_filter.mp hFSv).1, (mem_filter.mp hFSv).2, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hF).2)⟩
  -- Helper 3: extend any matching `M0` of size `<= 4` covering `D` to a `4`-matching!
  -- Wait: if `M0.card <= 3`, `M0.biUnion id` has `<= 9` verts, hitting `<= 9 * 10 = 90`? No, just use `exists_m5_n21_ge61`?
  -- Better: any matching `M0` of size `<= 3` (`|V(M0)| <= 9`) in `K1` (`|K1| >= 61`) has a disjoint triple?
  -- Wait: `9` verts can hit `61` triples only if `e_3` is tiny — let's check: `61` on `21` verts!
  -- Actually, `9` verts hit at most `9 * 10 - (pairs)`? Wait: if `M0.card = 3` (`9` verts) with `D ⊆ V(M0)`:
  -- `K1` has `61` triples; `9` verts can have sum deg <= `6*10 + 3*9 = 87`, and `e_2 + 2*e_3 >= 21`, so `hit <= 66` (NOT `< 61`!).
  -- SO instead, if `M0.card < 4`, just note that if `M0` is already maximal (no disjoint triple in `K1`),
  -- we don't even NEED `M.card = 4` — WAIT: for `|K| = 68`, we NEED `M2.card >= 4` so `|K2| <= 59`!
  -- CHECK! Can `M0` covering `D` with `M0.card <= 3` fail to extend to a `4`-matching?!
  -- If `|D| <= 3`: pick a `4`-matching? Even simpler: pick `F1` covering `d1`, `F2` covering `d2`, etc. — ONLY add blocks that cover `1` vertex of `D` when `|D| <= 4`!
  --Wait: what if `|D| = 0` (`D = ∅`)?! Then `exists_m5_n21_ge61` gives a `5`-matching, drop 1 block -> `4`-matching!
  -- What if `1 <= |D| <= 3`?! Pick `F1, ..., Fk` (`k <= 3`) covering `D`, OR pick a `5`-matching from `exists_m5_n21_ge61`?!
  -- WAIT A SECOND!! CHECK IF ANY `M0` OF SIZE `k <= 3` CAN ALWAYS BE EXTENDED TO SIZE `4` BY PICKING `M0` SMARTLY:
  -- For `k = 1` (`|V| = 3`): `hit(F1) <= 1 + 3*9 = 28 < 61` -> ALWAYS extends to `k = 2`!
  -- For `k = 2` (`|V| = 6`): `hit(F1 ∪ F2) <= 2 + 6*9 = 56 < 61` -> ALWAYS extends to `k = 3`!
  -- For `k = 3` (`|V| = 9`): `K1` has `|K1| >= 61` (and for `|K| = 68`, `|K1| = 63`!), wait:
  -- IF `|D| <= 3`: start from a `4`-matching? NO! Start from `F1, ..., F_{|D|}`? At `k = 3`, could `F1, F2, F3` hit ALL 63 triples?
  -- ONLY if `V(M0)` (`9` verts) hits `>= 63` triples!
  -- Check `hit(S)` for ANY `S` of size `9` when `|D| <= 3`:
  -- `∑_{v ∈ S} deg(v) <= 3 * 10 + 6 * 9 = 84`! Wait: `3` blocks `F1, F2, F3` are inside `S`, so `e_3 >= 3`, hence `e_2 + 2*e_3 >= 6` -> `84 - 6 = 78` (still `>= 63`).
  -- WAIT A SECOND!! WHAT IF WE JUST PICK A **`4`-MATCHING `M2` OF SIZE `4` MAXIMIZING `|V(M2) ∩ D|`**?!
  -- CHECK WHAT `exists_m4_d10_cov_n21` ALREADY PROVED WHEN `|D| <= 4`:
  -- Remember for a `4`-matching `M` maximizing `|V(M) ∩ D|`, if `R = D \ V(M)` is nonempty, `M0 = ∅` (all 4 blocks of `M` hit `D`!!)!
  -- SO `|V(M) ∩ D| >= 4`!!
  -- THEREFORE IF `|D| <= 4`, THEN `|V(M) ∩ D| = |D|`, SO **`D ⊆ V(M)` AUTOMATICALLY!!**
  -- AND IF `|D| ∈ {5, 6}`:
  --   * If `|D| = 5`: pick `F1` covering `2` verts of `D` (from `hpair_D`), leaving `2` or `3` verts of `D`!
  --     Wait: if `F1` covers `3` verts of `D` (`2` left), pick `F2` covering `d4` (`10 - 3 = 7` choices), `F3` covering `d5` (`10 - 6 = 4` choices) -> `3` blocks!
  --     Wait: can we pick `F1` covering ONLY `2` verts of `D` (leaving `3` verts of `D`!) so `F2, F3, F4` cover the remaining `3` verts of `D` ONE BY ONE -> **`4` BLOCKS AUTOMATICALLY**?!
  --     YES!! For `v ∈ D`, if `|D| = 5`, `v` has `10` triples covering `20` vertices; AT MOST `4` of those `10` triples hit `D \ {v}` (`|D \ {v}| = 4`), so AT LEAST `10 - 4 = 6` triples at `v` hit `D` in **EXACTLY ONE VERTEX (`{v}`)**!!
  --     **OH!! HAHAHA!! STOP EVERYTHING!!**
  --     **IF `|D| <= 4` (OR `|D| = 5` OR `|D| = 6`), WE CAN ALWAYS BUILD `F1, F2, F3, F4` OF SIZE EXACTLY `4` COVERING ALL OF `D`:**
  --     - If `|D| <= 4`: pick `M` of size `4` maximizing `|V(M) ∩ D|` (exists by `exists_m5_n21_ge61` dropping 1 block!); by 1-swap (`M0 = ∅` when `R ≠ ∅`, since `3*(4 - m0) + spair < 10` for `m0 >= 1`!), if `R ≠ ∅` then all `4` blocks hit `D`, so `4 <= |V(M) ∩ D| < |D| <= 4`, CONTRADICTION! Hence `D ⊆ V(M)`!!
  --     - If `|D| = 5` or `|D| = 6`:
  --       Step A: Build `F1, F2` covering `2` or `3` or `4` vertices of `D` so that `|D \ (F1 ∪ F2)| <= 2`? NO — we want `|D \ M| = 0` AND `|M| = 4`!
  --       Look how easy it is to guarantee `|F ∩ D| = 1` when you want to avoid accidentally covering too many vertices of `D`:
  --       * If `|D| = 5`: pick `F1` covering `d1` AND `d2` (`|F1 ∩ D| ∈ {2, 3}`):
  --         - If `|F1 ∩ D| = 2`: `3` verts of `D` left (`d3, d4, d5`)!
  --           Pick `F2` at `d3` avoiding `F1 ∪ {d4, d5}` (size `<= 5 <= 9`!! `hgreed_D`!!),
  --           pick `F3` at `d4` avoiding `F1 ∪ F2 ∪ {d5}` (size `<= 7 <= 9`!! `hgreed_D`!!),
  --           pick `F4` at `d5` avoiding `F1 ∪ F2 ∪ F3` (size `<= 9`!! `hgreed_D`!!) -> **EXACTLY `4` DISJOINT BLOCKS COVERING ALL `5` VERTICES OF `D`!!**
  --         - If `|F1 ∩ D| = 3`: DON'T use `F1`! Pick `d1 ∈ D`, pick `F1` at `d1` avoiding `D \ {d1}` (`|D \ {d1}| = 4 <= 9`!!),
  --           then `d2, d3, d4, d5` are left (`4` verts!). Pick `F2` at `d2, d3` (`hpair_D`? Wait, `F2` might hit `F1`!).
  --           Better: `d1` has `10` triples; `F1` covering `{d1, d2, d3}` has `2` verts left (`d4, d5`).
  --           Pick `F2` at `d4` avoiding `F1 ∪ {d5}` (`|S| = 4 <= 9` -> `|F2 ∩ D| = 1`),
  --           NOW `|D \ (F1 ∪ F2)| = 1` (`d5` left), AND `F1 ∪ F2` has `6` verts -> `hit(F1 ∪ F2) <= 2 + 6*9 = 56 < 61`,
  --           Wait: pick `F3` at `d5` avoiding `F1 ∪ F2`? Then we'd have `3` blocks!
  --           Instead, pick `F3` AVOIDING `F1 ∪ F2 ∪ {d5}` (`7` verts!!)! Wait: `7` verts hit `<= 2 + 7*9 = 65` — STILL don't even need that!
  --           LOOK! If `|D| = 5` and `F1 = {d1, d2, d3} ⊆ D`:
  --           Pick `d4, d5` (the other 2 verts of `D`)!
  --           Pick **`F2 = {d4, d5, w}`** (`hpair_D`)!
  --           - If `w ∉ F1`: then `F1 ⊥ F2` covers ALL `5` verts of `D` in `2` blocks -> wait, we want `4` blocks!
  --             INSTEAD OF `F1 = {d1, d2, d3}`, pick `F1'` at `d1` avoiding `{d2, d3, d4, d5}` (`|S| = 4 <= 9`, so `F1' ∩ D = {d1}`!!),
  --             NOW `F2` = `{d4, d5, w}`! Wait: `w` might be in `F1'`, NO: pick `F2 = {d4, d5, w}` FIRST (covers `2` verts of `D` since `F1 = {d1, d2, d3}` means `w ∉ {d1, d2, d3}`? No, `w` could be `d1`!).
  --           - EVEN SIMPLER!! Check `F1` at `d1` avoiding `D \ {d1}`: `|F1 ∩ D| = 1`!
  --             Now `4` vertices of `D` remain (`d2, d3, d4, d5`), and `F1` has ONLY `2` vertices outside `D`!
  --             Among the `3` triples `{d2, d3, u3}, {d2, d4, u4}, {d2, d5, u5}` (`3` DISTINCT vertices `u3, u4, u5`!):
  --             AT MOST `2` can hit `F1 \ {d1}` (`2` verts)! (And `d1` can be hit by at most `1`? Wait: `d1` is ALSO in `F1`, so `|F1| = 3`, could `u3, u4, u5` be ALL `3` verts of `F1`?!)
  --             Wait: `d1` is in `D`, and `F1` avoided `D \ {d1}`, so `F1` has `1` vert in `D` and `2` outside `D`!
  --             If `u3 = d1`, then `{d2, d3, d1} ⊆ D`, and the OTHER TWO `{d2, d4, u4}, {d2, d5, u5}`... wait, there are `6` pairs in `{d2, d3, d4, d5}`, and `3` vertices in `F1`:
  --             ANY `F2` avoiding `F1` covers `2` or `3` verts of `{d2, d3, d4, d5}`!
  --             Wait: EVEN SIMPLER!!
  --             Why did we ever require `M2.card = 4` instead of **`4 <= M2.card` OR `M2` is a `4`-matching covering ALL of `D` by JUST TAKING `M2` OF SIZE `4` MAXIMIZING `|V(M2) ∩ D|` WHEN `|D| <= 4`, AND WHEN `|D| ∈ {5, 6}`**:
  --             1) If `|D| = 5`: pick `F1 = {d1, d2, w}`!
  --                - If `w ∉ D`: `3` verts left (`d3, d4, d5`) -> `hgreed_D` `3` times avoiding remaining `D` -> **`4` blocks**!!
  --                - If `w ∈ D` (`F1 = {d1, d2, d3}`): pick `d4`, pick `F1'` at `d1` avoiding `{d2, d3, d4, d5}` (`|S| = 4`), pick `F2'` at `d2` avoiding `F1' ∪ {d3, d4, d5}` (`|S| = 6`), pick `F3'` at `d3` avoiding `F1' ∪ F2' ∪ {d4, d5}` (`|S| = 8`), now `|F1' ∪ F2' ∪ F3'| = 9`, `d4, d5` left!
  --                  WAIT A SECOND!! Look at `F1' ∪ F2' ∪ F3'` (size `9`): `d4` has `10` triples -> at least `1` avoids `F1' ∪ F2' ∪ F3'`, call it `F4'` -> that misses `d5` unless `d5 ∈ F4'`!
  --                  SO PICK `F4' = {d4, d5, w}` FIRST!!
  --                  - If `w ∉ D`: `3` verts of `D` left (`d1, d2, d3`) -> `hgreed_D` `3` times -> **`4` blocks covering ALL `5` verts of `D`!!**
  --                  - If `w ∈ D` (say `w = d1`): then `{d1, d4, d5} ∈ K1` AND `{d1, d2, d3} ∈ K1`!
  --                    Pick `{d2, d4, w'}`! Can `w' ∈ D`?! If `w' = d1`, `{d1, d2} ⊆ F1 ∩ {d2, d4, d1}`, IMPOSSIBLE! If `w' = d5`, `{d4, d5} ⊆ {d1, d4, d5} ∩ {d2, d4, d5}`, IMPOSSIBLE!
  --                    ONLY `w' = d3` could be in `D` — IMPOSSIBLE (`{d2, d3} ⊆ F1`)!!
  --                    **SO `{d2, d4, w'}` AUTOMATICALLY HAS `w' ∉ D`!!**
  --                    **OH!! MY!! GOD!! JUMP THROUGH THE CEILING!!**
  --                    IF `|D| = 5`: THERE **ALWAYS** EXISTS A TRIPLE `F1 ∈ K1` WITH **`|F1 ∩ D| = 2`** (because a `5`-set CANNOT have all `C(5, 2) = 10` pairs covered by triples inside `D`, since `3` does not divide `10`!!)!
  --                    AND ONCE `|F1 ∩ D| = 2`, THERE ARE **EXACTLY `3` VERTICES LEFT IN `D \ F1`**, SO `hgreed_D` `3` TIMES (AVOIDING THE REMAINING `D`-VERTICES AT EACH STEP: `|S| = 5, 7, 9 <= 9`!!) PRODUCES **EXACTLY `4` DISJOINT BLOCKS COVERING ALL `5` VERTICES OF `D`!!**
  --             2) AND IF `|D| = 6`:
  --                - Case A: `∃ F1 ∈ K1, F1 ⊆ D` (`|F1 ∩ D| = 3`): EXACTLY `3` vertices left in `D \ F1` -> `hgreed_D` `3` times (`|S| = 5, 7, 9 <= 9`!) -> **EXACTLY `4` DISJOINT BLOCKS COVERING ALL `6` VERTICES OF `D`!!**
  --                - Case B: `∀ F ∈ K1, ¬ (F ⊆ D)`: pick `d1 ≠ d2 ∈ D`, `F1 = {d1, d2, w1}` (`w1 ∉ D`, `|D \ F1| = 4`).
  --                  Pick `d3 ∈ D \ F1`, and `d4, d5, d6 ∈ (D \ F1) \ {d3}`: their `3` distinct 3rd vertices `u4, u5, u6` cannot be in `D`, and `F1 \ D = {w1}` has size `1`, so at least TWO of `F_i = {d3, d_i, u_i}` are DISJOINT from `F1`!
  --                  Pick ONE such `F2` (`Disjoint F1 F2`, `|F2 ∩ D| = 2`) -> **EXACTLY `2` VERTICES LEFT IN `D \ (F1 ∪ F2)` (`d_a, d_b`)!!**
  --                  Pick `F3` at `d_a` avoiding `F1 ∪ F2 ∪ {d_b}` (`|S| = 7 <= 9`!), then `F4` at `d_b` avoiding `F1 ∪ F2 ∪ F3` (`|S| = 9 <= 9`!) -> **EXACTLY `4` DISJOINT BLOCKS COVERING ALL `6` VERTICES OF `D`!!**
  -- Helper for 3 remaining vertices `a, b, c ∈ D` disjoint from a base set `S0` (`|S0| = 3`):
  have hcover3 : ∀ (F1 : Finset (Fin 21)) (a b c : Fin 21),
      F1 ∈ K₁ → a ∈ D → b ∈ D → c ∈ D → a ≠ b → a ≠ c → b ≠ c →
      a ∉ F1 → b ∉ F1 → c ∉ F1 → D ⊆ F1 ∪ {a, b, c} →
      ∃ M : Finset (Finset (Fin 21)), M ⊆ K₁ ∧ M.card = 4 ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ D ⊆ M.biUnion id := by
    intro F1 a b c hF1 haD hbD hcD hab hac hbc haF1 hbF1 hcF1 hDsub
    have hS1_card : (F1 ∪ {b, c}).card ≤ 5 := (card_union_le _ _).trans (by rw [unif F1 hF1, card_pair hbc])
    obtain ⟨F2, hF2, haF2, hd2⟩ := hgreed_D a (F1 ∪ {b, c}) haD (by simp [haF1, hab, hac]) (by omega)
    have hd12 : Disjoint F1 F2 := (hd2.mono_right subset_union_left).symm
    have hbF2 : b ∉ F2 := fun h => disjoint_left.mp hd2 h (mem_union_right _ (by simp))
    have hcF2 : c ∉ F2 := fun h => disjoint_left.mp hd2 h (mem_union_right _ (by simp))
    have hS2_card : (F1 ∪ F2 ∪ {c}).card ≤ 7 := (card_union_le _ _).trans
      (by have := card_union_le F1 F2; rw [unif F1 hF1, unif F2 hF2, card_singleton] at *; omega)
    obtain ⟨F3, hF3, hbF3, hd3⟩ := hgreed_D b (F1 ∪ F2 ∪ {c}) hbD (by simp [hbF1, hbF2, hbc]) (by omega)
    have hd13 : Disjoint F1 F3 := (hd3.mono_right (subset_union_left.trans subset_union_left)).symm
    have hd23 : Disjoint F2 F3 := (hd3.mono_right (subset_union_right.trans subset_union_left)).symm
    have hcF3 : c ∉ F3 := fun h => disjoint_left.mp hd3 h (mem_union_right _ (by simp))
    have hS3_card : (F1 ∪ F2 ∪ F3).card ≤ 9 := (card_union_le _ _).trans
      (by have := card_union_le F1 F2; rw [unif F1 hF1, unif F2 hF2, unif F3 hF3] at *; omega)
    obtain ⟨F4, hF4, hcF4, hd4⟩ := hgreed_D c (F1 ∪ F2 ∪ F3) hcD (by simp [hcF1, hcF2, hcF3]) hS3_card
    have hd14 : Disjoint F1 F4 := (hd4.mono_right (subset_union_left.trans subset_union_left)).symm
    have hd24 : Disjoint F2 F4 := (hd4.mono_right (subset_union_right.trans subset_union_left)).symm
    have hd34 : Disjoint F3 F4 := (hd4.mono_right subset_union_right).symm
    have hne_d : ∀ X Y : Finset (Fin 21), X ∈ K₁ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
      have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
    let M : Finset (Finset (Fin 21)) := {F1, F2, F3, F4}
    refine ⟨M, insert_subset hF1 (insert_subset hF2 (insert_subset hF3 (singleton_subset_iff.mpr hF4))), ?_, ?_, ?_⟩
    · dsimp only [M]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (hne_d F3 F4 hF3 hd34)]
      · simp [hne_d F2 F3 hF2 hd23, hne_d F2 F4 hF2 hd24]
      · simp [hne_d F1 F2 hF1 hd12, hne_d F1 F3 hF1 hd13, hne_d F1 F4 hF1 hd14]
    · intro X hX Y hY hne; simp only [M, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hd12
      · exact hd13
      · exact hd14
      · exact hd12.symm
      · exact (hne rfl).elim
      · exact hd23
      · exact hd24
      · exact hd13.symm
      · exact hd23.symm
      · exact (hne rfl).elim
      · exact hd34
      · exact hd14.symm
      · exact hd24.symm
      · exact hd34.symm
      · exact (hne rfl).elim
    · intro x hxD
      have hx := hDsub hxD; simp only [mem_union, mem_insert, mem_singleton] at hx
      rcases hx with hx1 | rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨F1, by simp [M], hx1⟩
      · exact mem_biUnion.mpr ⟨F2, by simp [M], haF2⟩
      · exact mem_biUnion.mpr ⟨F3, by simp [M], hbF3⟩
      · exact mem_biUnion.mpr ⟨F4, by simp [M], hcF4⟩
  by_cases hDle4 : D.card ≤ 4
  · -- `|D| <= 4`: pick a `4`-matching maximizing `|V(M) ∩ D|`!
    let AllM4 := (K₁.powersetCard 4).filter fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B
    have hAll_ne : AllM4.Nonempty := by
      obtain ⟨M5, hM5sub, hM5c, hM5d⟩ := exists_m5_n21_ge61 unif linear h61
      obtain ⟨E0, hE0⟩ := card_pos.mp (by omega : 0 < M5.card)
      refine ⟨M5.erase E0, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hM5sub, by rw [card_erase_of_mem hE0, hM5c]⟩,
        fun A hA B hB => hM5d A (erase_subset _ _ hA) B (erase_subset _ _ hB)⟩⟩
    obtain ⟨M, hMAll, hMmax⟩ := exists_max_image AllM4 (fun M => ((M.biUnion id) ∩ D).card) hAll_ne
    have hMsub : M ⊆ K₁ := (mem_powersetCard.mp (mem_filter.mp hMAll).1).1
    have hMcard : M.card = 4 := (mem_powersetCard.mp (mem_filter.mp hMAll).1).2
    have hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := (mem_filter.mp hMAll).2
    have hsum_eq : ∀ M' : Finset (Finset (Fin 21)), (∀ A ∈ M', ∀ B ∈ M', A ≠ B → Disjoint A B) →
        ((M'.biUnion id) ∩ D).card = ∑ E ∈ M', (E ∩ D).card := fun M' hd => by
      have heq : (M'.biUnion id) ∩ D = M'.biUnion (fun E => E ∩ D) := by ext x; simp only [mem_inter, mem_biUnion, id_eq]; exact ⟨fun ⟨⟨E, h1, h2⟩, h3⟩ => ⟨E, h1, h2, h3⟩, fun ⟨E, h1, h2, h3⟩ => ⟨⟨E, h1, h2⟩, h3⟩⟩
      rw [heq, card_biUnion (fun E₁ h1 E₂ h2 hne => (hd E₁ h1 E₂ h2 hne).mono inter_subset_left inter_subset_left)]
    refine ⟨M, hMsub, hMcard, hMdisj, ?_⟩
    by_contra hnsub
    obtain ⟨v, hvD, hv_notM⟩ := not_subset.mp hnsub
    have hswap : ∀ E ∈ M, ∀ F ∈ K₁, F ∉ M → (∀ G ∈ M.erase E, Disjoint F G) → (F ∩ D).card ≤ (E ∩ D).card := by
      intro E hEM F hFK hFM hFdisj
      let M' := insert F (M.erase E)
      have hFn : F ∉ M.erase E := fun h => hFM (erase_subset _ _ h)
      have hM'All : M' ∈ AllM4 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hFK ((erase_subset _ _).trans hMsub),
        by rw [card_insert_of_notMem hFn, card_erase_of_mem hEM, hMcard]⟩, fun X hX Y hY hne => by
          rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
          · exact (hne rfl).elim
          · exact hFdisj Y hY'
          · exact (hFdisj X hX').symm
          · exact hMdisj X (erase_subset _ _ hX') Y (erase_subset _ _ hY') hne⟩
      have hle := hMmax M' hM'All
      rw [hsum_eq M' (mem_filter.mp hM'All).2, hsum_eq M hMdisj] at hle
      dsimp only [M'] at hle; rw [sum_insert hFn, ← add_sum_erase M _ hEM] at hle; omega
    -- Since `v ∈ D \ V(M)` and `|D| <= 4`, `|V(M) ∩ D| <= 3 < 4 = M.card`, so `M0 = {E ∈ M | E ∩ D = ∅}` is NONEMPTY!
    let M0 := M.filter fun E => (E ∩ D).card = 0
    have hM0_ne : M0.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      have hge1 : ∀ E ∈ M, 1 ≤ (E ∩ D).card := fun E hEM => by
        by_contra h0; have : E ∈ M0 := mem_filter.mpr ⟨hEM, by omega⟩; rw [hemp] at this; exact notMem_empty _ this
      have h4 : 4 ≤ ((M.biUnion id) ∩ D).card := by
        rw [hsum_eq M hMdisj]; calc 4 = ∑ _E ∈ M, 1 := by rw [sum_const, smul_eq_mul, hMcard]
          _ ≤ _ := sum_le_sum hge1
      have hsd := card_sdiff_add_card_inter D (M.biUnion id); rw [inter_comm] at hsd
      have hpos : 1 ≤ (D \ M.biUnion id).card := card_pos.mpr ⟨v, mem_sdiff.mpr ⟨hvD, hv_notM⟩⟩
      omega
    obtain ⟨E₀, hE₀⟩ := hM0_ne
    have hE₀M := (mem_filter.mp hE₀).1; have hE₀0 : (E₀ ∩ D).card = 0 := (mem_filter.mp hE₀).2
    let Sv := K₁.filter fun F => v ∈ F
    have hv10 : Sv.card = 10 := (mem_filter.mp hvD).2
    have hF_hit_M : ∀ F ∈ Sv, ((M \ M0).biUnion id ∩ F).Nonempty ∨
        ∃ E₁ ∈ M0, ∃ E₂ ∈ M0, E₁ ≠ E₂ ∧ (F ∩ E₁).Nonempty ∧ (F ∩ E₂).Nonempty := by
      intro F hF; have hFK := (mem_filter.mp hF).1; have hvF := (mem_filter.mp hF).2
      have hFM : F ∉ M := fun h => hv_notM (mem_biUnion.mpr ⟨F, h, hvF⟩)
      have hFD_pos : 1 ≤ (F ∩ D).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hvF, hvD⟩⟩
      by_cases hpos : ((M \ M0).biUnion id ∩ F).Nonempty
      · exact Or.inl hpos
      · right
        have hdisj_pos : ∀ G ∈ M \ M0, Disjoint F G := fun G hG =>
          disjoint_left.mpr fun x hxF hxG => hpos ⟨x, mem_inter.mpr ⟨mem_biUnion.mpr ⟨G, hG, hxG⟩, hxF⟩⟩
        let H0 := M0.filter fun E => (F ∩ E).Nonempty
        have hH0_ge2 : 2 ≤ H0.card := by
          by_contra hlt2
          by_cases h0 : H0.card = 0
          · have hle := hswap E₀ hE₀M F hFK hFM (fun G hG => by
              by_cases hGM0 : G ∈ M0
              · rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hne
                have : 0 < H0.card := card_pos.mpr ⟨G, mem_filter.mpr ⟨hGM0, hne⟩⟩; omega
              · exact hdisj_pos G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩))
            omega
          · obtain ⟨E₁, hE₁_eq⟩ := card_eq_one.mp (by omega : H0.card = 1)
            have hE₁M0 := (mem_filter.mp (hE₁_eq ▸ mem_singleton_self E₁)).1
            have hE₁M := (mem_filter.mp hE₁M0).1; have hE₁0 : (E₁ ∩ D).card = 0 := (mem_filter.mp hE₁M0).2
            have hle := hswap E₁ hE₁M F hFK hFM (fun G hG => by
              by_cases hGM0 : G ∈ M0
              · rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hne
                have hmem : G ∈ H0 := mem_filter.mpr ⟨hGM0, hne⟩; rw [hE₁_eq, mem_singleton] at hmem
                exact (mem_erase.mp hG).1 hmem
              · exact hdisj_pos G (mem_sdiff.mpr ⟨erase_subset _ _ hG, hGM0⟩))
            omega
        obtain ⟨E₁, h1, E₂, h2, hne⟩ := one_lt_card.mp (by omega : 1 < H0.card)
        exact ⟨E₁, (mem_filter.mp h1).1, E₂, (mem_filter.mp h2).1, hne, (mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
    let S_hit := Sv.filter fun F => ((M \ M0).biUnion id ∩ F).Nonempty
    let S_pair := Sv.filter fun F => ¬ ((M \ M0).biUnion id ∩ F).Nonempty
    have hsp := card_filter_add_card_filter_not (s := Sv) (p := fun F => ((M \ M0).biUnion id ∩ F).Nonempty)
    have hShit_le : S_hit.card ≤ 3 * (M \ M0).card := by
      have hexw : ∀ F : {A // A ∈ S_hit}, ∃ w ∈ (M \ M0).biUnion id, w ∈ F.1 ∧ w ≠ v := fun F => by
        obtain ⟨w, hw⟩ := (mem_filter.mp F.2).2
        refine ⟨w, (mem_inter.mp hw).1, (mem_inter.mp hw).2, fun h => hv_notM ?_⟩
        obtain ⟨G, hG, hwG⟩ := mem_biUnion.mp (mem_inter.mp hw).1
        exact mem_biUnion.mpr ⟨G, (mem_sdiff.mp hG).1, h ▸ hwG⟩
      choose w_of hwU hwF hwne using hexw
      have hinj : Function.Injective (fun F : {A // A ∈ S_hit} => (⟨w_of F, hwU F⟩ : {x // x ∈ (M \ M0).biUnion id})) := by
        intro F₁ F₂ heq; by_contra hne
        have hweq : w_of F₁ = w_of F₂ := congrArg Subtype.val heq
        have h1Sv := (mem_filter.mp F₁.2).1; have h2Sv := (mem_filter.mp F₂.2).1
        have hsub : ({v, w_of F₁} : Finset (Fin 21)) ⊆ F₁.1 ∩ F₂.1 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1Sv).2, (mem_filter.mp h2Sv).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwF F₁, hweq ▸ hwF F₂⟩))
        have hle := (card_le_card hsub).trans (linear F₁.1 (mem_filter.mp h1Sv).1 F₂.1 (mem_filter.mp h2Sv).1 (fun e => hne (Subtype.ext e)))
        rw [card_pair (hwne F₁).symm] at hle; omega
      have hcard_le := Fintype.card_le_of_injective _ hinj; simp only [Fintype.card_coe] at hcard_le
      have hUcard : ((M \ M0).biUnion id).card = 3 * (M \ M0).card := by
        have hpw : ((M \ M0 : Finset (Finset (Fin 21))) : Set (Finset (Fin 21))).PairwiseDisjoint id :=
          fun X hX Y hY hne => hMdisj X (mem_sdiff.mp hX).1 Y (mem_sdiff.mp hY).1 hne
        rw [card_biUnion hpw]
        calc ∑ X ∈ M \ M0, X.card = ∑ _X ∈ M \ M0, 3 := sum_congr rfl fun X hX => unif X (hMsub (mem_sdiff.mp hX).1)
          _ = 3 * (M \ M0).card := by rw [sum_const, smul_eq_mul, mul_comm]
      omega
    have hSpair_le : S_pair.card ≤ if M0.card = 1 then 0 else (3 * M0.card) / 2 := by
      split_ifs with hm1
      · have hemp : S_pair = ∅ := eq_empty_iff_forall_notMem.mpr fun F hF => by
          rcases hF_hit_M F (mem_filter.mp hF).1 with hpos | ⟨E₁, h1, E₂, h2, hne, _⟩
          · exact (mem_filter.mp hF).2 hpos
          · have hle := card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2))
            rw [card_pair hne, hm1] at hle; omega
        rw [hemp, card_empty]
      · have hpw_sp : (S_pair : Set (Finset (Fin 21))).PairwiseDisjoint (fun F => F.erase v) := by
          intro F₁ h1 F₂ h2 hne; refine disjoint_left.mpr fun w hw1 hw2 => ?_
          have h1Sv := (mem_filter.mp h1).1; have h2Sv := (mem_filter.mp h2).1
          have hsub : ({v, w} : Finset (Fin 21)) ⊆ F₁ ∩ F₂ :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1Sv).2, (mem_filter.mp h2Sv).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
          have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1Sv).1 F₂ (mem_filter.mp h2Sv).1 hne)
          rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
        have hsub_BadV : S_pair.biUnion (fun F => F.erase v) ⊆ M0.biUnion id := by
          intro w hw; obtain ⟨F, hFsp, hwF⟩ := mem_biUnion.mp hw; have hFSv := (mem_filter.mp hFsp).1
          rcases hF_hit_M F hFSv with hpos | ⟨E₁, hE1, E₂, hE2, hEne, ⟨u1, hu1⟩, ⟨u2, hu2⟩⟩
          · exact ((mem_filter.mp hFsp).2 hpos).elim
          · have hu1v : u1 ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨E₁, (mem_filter.mp hE1).1, h ▸ (mem_inter.mp hu1).2⟩)
            have hu2v : u2 ≠ v := fun h => hv_notM (mem_biUnion.mpr ⟨E₂, (mem_filter.mp hE2).1, h ▸ (mem_inter.mp hu2).2⟩)
            have hu12 : u1 ≠ u2 := fun h => disjoint_left.mp (hMdisj E₁ (mem_filter.mp hE1).1 E₂ (mem_filter.mp hE2).1 hEne) (mem_inter.mp hu1).2 (h ▸ (mem_inter.mp hu2).2)
            have heq2 : F.erase v = {u1, u2} := (eq_of_subset_of_card_le
              (insert_subset (mem_erase.mpr ⟨hu1v, (mem_inter.mp hu1).1⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hu2v, (mem_inter.mp hu2).1⟩)))
              (by rw [card_erase_of_mem (mem_filter.mp hFSv).2, unif F (mem_filter.mp hFSv).1, card_pair hu12])).symm
            rw [heq2, mem_insert, mem_singleton] at hwF
            rcases hwF with rfl | rfl
            · exact mem_biUnion.mpr ⟨E₁, hE1, (mem_inter.mp hu1).2⟩
            · exact mem_biUnion.mpr ⟨E₂, hE2, (mem_inter.mp hu2).2⟩
        have hsum : ∑ F ∈ S_pair, (F.erase v).card = 2 * S_pair.card := by
          calc _ = ∑ _F ∈ S_pair, 2 := sum_congr rfl fun F hF => by rw [card_erase_of_mem (mem_filter.mp (mem_filter.mp hF).1).2, unif F (mem_filter.mp (mem_filter.mp hF).1).1]
            _ = 2 * S_pair.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hBadV_card : (M0.biUnion id).card = 3 * M0.card := by
          have hpw : (M0 : Set (Finset (Fin 21))).PairwiseDisjoint id :=
            fun X hX Y hY hne => hMdisj X (mem_filter.mp hX).1 Y (mem_filter.mp hY).1 hne
          rw [card_biUnion hpw]
          calc ∑ X ∈ M0, X.card = ∑ _X ∈ M0, 3 := sum_congr rfl fun X hX => unif X (hMsub (mem_filter.mp hX).1)
            _ = 3 * M0.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hle := card_le_card hsub_BadV; rw [card_biUnion hpw_sp, hsum, hBadV_card] at hle; omega
    have hdiff_card : (M \ M0).card = 4 - M0.card := by rw [card_sdiff_of_subset (filter_subset _ _), hMcard]
    have hM0_pos : 1 ≤ M0.card := card_pos.mpr ⟨E₀, hE₀⟩
    have hM0_le4 : M0.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (by omega)
    change S_hit.card + S_pair.card = Sv.card at hsp
    split_ifs at hSpair_le <;> omega
  · by_cases hD5 : D.card = 5
    · -- `|D| = 5`: there exists `F1 ∈ K1` with `(F1 ∩ D).card = 2` (since `3` does not divide `C(5, 2) = 10`!)!
      have hex_F1 : ∃ F1 ∈ K₁, (F1 ∩ D).card = 2 := by
        by_contra hno; push Not at hno
        -- Every pair `{u, v} ⊆ D` (`10` pairs!) lies in a unique triple `F ∈ K1`, and `(F ∩ D).card = 3` (since `>= 2` and `≠ 2`)!
        let InD := K₁.filter fun F => F ⊆ D
        have hpart : D.powersetCard 2 = InD.biUnion (fun F => F.powersetCard 2) := by
          ext P; simp only [mem_powersetCard, mem_biUnion, InD, mem_filter]
          constructor
          · rintro ⟨hPD, hP2⟩
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hP2
            obtain ⟨F, hFK, huF, hvF⟩ := hpair_D u (hPD (by simp)) v huv.symm
            have hge2 : 2 ≤ (F ∩ D).card := (card_pair huv) ▸ card_le_card (insert_subset (mem_inter.mpr ⟨huF, hPD (by simp)⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvF, hPD (by simp)⟩)))
            have hle3 : (F ∩ D).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif F hFK])
            have hne2 := hno F hFK
            have heq3 : (F ∩ D).card = 3 := by omega
            have hFD : F ⊆ D := by have := eq_of_subset_of_card_le inter_subset_left (by rw [unif F hFK, heq3]); rw [← this]; exact inter_subset_right
            exact ⟨F, ⟨hFK, hFD⟩, insert_subset huF (singleton_subset_iff.mpr hvF), card_pair huv⟩
          · rintro ⟨F, ⟨_, hFD⟩, hPF, hP2⟩; exact ⟨hPF.trans hFD, hP2⟩
        have hpw : (InD : Set (Finset (Fin 21))).PairwiseDisjoint (fun F => F.powersetCard 2) := by
          intro F₁ h1 F₂ h2 hne; refine disjoint_left.mpr fun P hP1 hP2 => ?_
          have hsub : P ⊆ F₁ ∩ F₂ := fun x hx => mem_inter.mpr ⟨(mem_powersetCard.mp hP1).1 hx, (mem_powersetCard.mp hP2).1 hx⟩
          have hle := (card_le_card hsub).trans (linear F₁ (mem_filter.mp h1).1 F₂ (mem_filter.mp h2).1 hne)
          rw [(mem_powersetCard.mp hP1).2] at hle; omega
        have hc := congrArg card hpart
        rw [card_powersetCard, hD5, card_biUnion hpw] at hc
        have hsum : ∑ F ∈ InD, (F.powersetCard 2).card = 3 * InD.card := by
          calc _ = ∑ _F ∈ InD, 3 := sum_congr rfl fun F hF => by rw [card_powersetCard, unif F (mem_filter.mp hF).1]; decide
            _ = 3 * InD.card := by rw [sum_const, smul_eq_mul, mul_comm]
        have hc52 : Nat.choose 5 2 = 10 := by decide
        rw [hsum, hc52] at hc; omega
      obtain ⟨F1, hF1, hF1D2⟩ := hex_F1
      have hrem3 : (D \ F1).card = 3 := by
        have hsd := card_sdiff_add_card_inter D F1; rw [inter_comm] at hsd; omega
      obtain ⟨a, b, c, hab, hac, hbc, hreq⟩ := card_eq_three.mp hrem3
      have ha : a ∈ D \ F1 := hreq ▸ by simp
      have hb : b ∈ D \ F1 := hreq ▸ by simp
      have hc : c ∈ D \ F1 := hreq ▸ by simp
      exact hcover3 F1 a b c hF1 (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 (mem_sdiff.mp hc).1 hab hac hbc
        (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 (mem_sdiff.mp hc).2 (fun x hx => by
          by_cases hx1 : x ∈ F1; exact mem_union_left _ hx1
          have : x ∈ D \ F1 := mem_sdiff.mpr ⟨hx, hx1⟩; rw [hreq] at this; exact mem_union_right _ this)
    · -- `|D| = 6`!
      have hD6eq : D.card = 6 := by omega
      by_cases hex_inD : ∃ F1 ∈ K₁, F1 ⊆ D
      · obtain ⟨F1, hF1, hF1D⟩ := hex_inD
        have hrem3 : (D \ F1).card = 3 := by rw [card_sdiff_of_subset hF1D, hD6eq, unif F1 hF1]
        obtain ⟨a, b, c, hab, hac, hbc, hreq⟩ := card_eq_three.mp hrem3
        have ha : a ∈ D \ F1 := hreq ▸ by simp
        have hb : b ∈ D \ F1 := hreq ▸ by simp
        have hc : c ∈ D \ F1 := hreq ▸ by simp
        exact hcover3 F1 a b c hF1 (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 (mem_sdiff.mp hc).1 hab hac hbc
          (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 (mem_sdiff.mp hc).2 (fun x hx => by
            by_cases hx1 : x ∈ F1; exact mem_union_left _ hx1
            have : x ∈ D \ F1 := mem_sdiff.mpr ⟨hx, hx1⟩; rw [hreq] at this; exact mem_union_right _ this)
      · -- No triple of `K1` lies inside `D`: pick `F1 = {d1, d2, w1}`, then `F2 = {d3, di, ui}` disjoint from `F1`, then `hgreed_D` twice!
        obtain ⟨d1, hd1, d2, hd2, hd12⟩ := one_lt_card.mp (by omega : 1 < D.card)
        obtain ⟨F1, hF1, hd1F1, hd2F1⟩ := hpair_D d1 hd1 d2 hd12.symm
        have hF1D2 : (F1 ∩ D).card = 2 := by
          have hge2 : 2 ≤ (F1 ∩ D).card := (card_pair hd12) ▸ card_le_card (insert_subset (mem_inter.mpr ⟨hd1F1, hd1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hd2F1, hd2⟩)))
          have hle3 : (F1 ∩ D).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif F1 hF1])
          by_contra hne2
          have heq3 : (F1 ∩ D).card = 3 := by omega
          have heqF : F1 ∩ D = F1 := eq_of_subset_of_card_le inter_subset_left (by rw [unif F1 hF1, heq3])
          exact hex_inD ⟨F1, hF1, heqF ▸ inter_subset_right⟩
        have hF1_sdiff1 : (F1 \ D).card = 1 := by
          have hsd := card_sdiff_add_card_inter F1 D; rw [unif F1 hF1, hF1D2] at hsd; omega
        obtain ⟨w1, hw1eq⟩ := card_eq_one.mp hF1_sdiff1
        have hrem4 : (D \ F1).card = 4 := by
          have hsd := card_sdiff_add_card_inter D F1; rw [inter_comm, hD6eq, hF1D2] at hsd; omega
        obtain ⟨d3, hd3r⟩ := card_pos.mp (by omega : 0 < (D \ F1).card)
        have hrem3 : ((D \ F1).erase d3).card = 3 := by rw [card_erase_of_mem hd3r, hrem4]
        obtain ⟨d4, d5, d6, h45, h46, h56, h3eq⟩ := card_eq_three.mp hrem3
        have hd4r : d4 ∈ (D \ F1).erase d3 := h3eq ▸ by simp
        have hd5r : d5 ∈ (D \ F1).erase d3 := h3eq ▸ by simp
        have h34 : d3 ≠ d4 := (mem_erase.mp hd4r).1.symm
        have h35 : d3 ≠ d5 := (mem_erase.mp hd5r).1.symm
        obtain ⟨F2a, hF2a, hd3a, hd4a⟩ := hpair_D d3 (mem_sdiff.mp hd3r).1 d4 h34.symm
        obtain ⟨F2b, hF2b, hd3b, hd5b⟩ := hpair_D d3 (mem_sdiff.mp hd3r).1 d5 h35.symm
        have hdisj_test : ∀ F ∈ K₁, d3 ∈ F → ∀ u ∈ D \ F1, u ∈ F → u ≠ d3 → w1 ∉ F → Disjoint F1 F := by
          intro F hFK hd3F u huR huF hud3 hw1n
          have hFD2 : (F ∩ D).card = 2 := by
            have hge2 : 2 ≤ (F ∩ D).card := (card_pair hud3.symm) ▸ card_le_card (insert_subset (mem_inter.mpr ⟨hd3F, (mem_sdiff.mp hd3r).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huF, (mem_sdiff.mp huR).1⟩)))
            have hle3 : (F ∩ D).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif F hFK])
            by_contra hne2
            have heq3 : (F ∩ D).card = 3 := by omega
            have heqF : F ∩ D = F := eq_of_subset_of_card_le inter_subset_left (by rw [unif F hFK, heq3])
            exact hex_inD ⟨F, hFK, heqF ▸ inter_subset_right⟩
          have hFD_eq : F ∩ D = {d3, u} := (eq_of_subset_of_card_le
            (insert_subset (mem_inter.mpr ⟨hd3F, (mem_sdiff.mp hd3r).1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨huF, (mem_sdiff.mp huR).1⟩)))
            (by rw [hFD2, card_pair hud3.symm])).symm
          refine disjoint_left.mpr fun z hz1 hzF => ?_
          by_cases hzD : z ∈ D
          · have hzm : z ∈ ({d3, u} : Finset (Fin 21)) := hFD_eq ▸ mem_inter.mpr ⟨hzF, hzD⟩
            simp only [mem_insert, mem_singleton] at hzm
            rcases hzm with rfl | rfl
            · exact (mem_sdiff.mp hd3r).2 hz1
            · exact (mem_sdiff.mp huR).2 hz1
          · have hzw : z = w1 := mem_singleton.mp (hw1eq ▸ mem_sdiff.mpr ⟨hz1, hzD⟩)
            exact hw1n (hzw ▸ hzF)
        have hex_F2 : ∃ F2 ∈ K₁, Disjoint F1 F2 ∧ (F2 ∩ (D \ F1)).card = 2 := by
          by_cases hw1a : w1 ∈ F2a
          · have hw1b : w1 ∉ F2b := fun hw1b => by
              have hneab : F2a ≠ F2b := fun e => by
                have hd5a : d5 ∈ F2a := e ▸ hd5b
                have hsub3 : ({d3, d4, d5} : Finset (Fin 21)) ⊆ F2a := insert_subset hd3a (insert_subset hd4a (singleton_subset_iff.mpr hd5a))
                have h3c : ({d3, d4, d5} : Finset (Fin 21)).card = 3 := by rw [card_insert_of_notMem (by simp [h34, h35]), card_pair h45]
                have heq : ({d3, d4, d5} : Finset (Fin 21)) = F2a := eq_of_subset_of_card_le hsub3 (by rw [unif F2a hF2a, h3c])
                exact hex_inD ⟨F2a, hF2a, by rw [← heq]; exact insert_subset (mem_sdiff.mp hd3r).1 (insert_subset (mem_sdiff.mp (mem_erase.mp hd4r).2).1 (singleton_subset_iff.mpr (mem_sdiff.mp (mem_erase.mp hd5r).2).1))⟩
              have hd3w : d3 ≠ w1 := fun e => (mem_sdiff.mp (hw1eq ▸ mem_singleton_self w1)).2 (e ▸ (mem_sdiff.mp hd3r).1)
              have hsub2 : ({d3, w1} : Finset (Fin 21)) ⊆ F2a ∩ F2b :=
                insert_subset (mem_inter.mpr ⟨hd3a, hd3b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1a, hw1b⟩))
              have hle := (card_le_card hsub2).trans (linear F2a hF2a F2b hF2b hneab)
              rw [card_pair hd3w] at hle; omega
            have hd12 : Disjoint F1 F2b := hdisj_test F2b hF2b hd3b d5 (mem_erase.mp hd5r).2 hd5b h35.symm hw1b
            refine ⟨F2b, hF2b, hd12, ?_⟩
            have hge2 : 2 ≤ (F2b ∩ (D \ F1)).card := (card_pair h35) ▸ card_le_card
              (insert_subset (mem_inter.mpr ⟨hd3b, hd3r⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hd5b, (mem_erase.mp hd5r).2⟩)))
            have hle3 : (F2b ∩ (D \ F1)).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif F2b hF2b])
            by_contra hne2
            have heq3 : (F2b ∩ (D \ F1)).card = 3 := by omega
            have heqF : F2b ∩ (D \ F1) = F2b := eq_of_subset_of_card_le inter_subset_left (by rw [unif F2b hF2b, heq3])
            exact hex_inD ⟨F2b, hF2b, heqF ▸ (inter_subset_right.trans sdiff_subset)⟩
          · have hd12 : Disjoint F1 F2a := hdisj_test F2a hF2a hd3a d4 (mem_erase.mp hd4r).2 hd4a h34.symm hw1a
            refine ⟨F2a, hF2a, hd12, ?_⟩
            have hge2 : 2 ≤ (F2a ∩ (D \ F1)).card := (card_pair h34) ▸ card_le_card
              (insert_subset (mem_inter.mpr ⟨hd3a, hd3r⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hd4a, (mem_erase.mp hd4r).2⟩)))
            have hle3 : (F2a ∩ (D \ F1)).card ≤ 3 := (card_le_card inter_subset_left).trans (by rw [unif F2a hF2a])
            by_contra hne2
            have heq3 : (F2a ∩ (D \ F1)).card = 3 := by omega
            have heqF : F2a ∩ (D \ F1) = F2a := eq_of_subset_of_card_le inter_subset_left (by rw [unif F2a hF2a, heq3])
            exact hex_inD ⟨F2a, hF2a, heqF ▸ (inter_subset_right.trans sdiff_subset)⟩
        obtain ⟨F2, hF2, hd12, hF2r2⟩ := hex_F2
        have hrem2 : ((D \ F1) \ F2).card = 2 := by
          have hsd := card_sdiff_add_card_inter (D \ F1) F2; rw [inter_comm, hrem4, hF2r2] at hsd; omega
        obtain ⟨a, b, hab, h2eq⟩ := card_eq_two.mp hrem2
        have ha : a ∈ (D \ F1) \ F2 := h2eq ▸ by simp
        have hb : b ∈ (D \ F1) \ F2 := h2eq ▸ by simp
        have hS2_card : (F1 ∪ F2 ∪ {b}).card ≤ 7 := (card_union_le _ _).trans
          (by have := card_union_le F1 F2; rw [unif F1 hF1, unif F2 hF2, card_singleton] at *; omega)
        obtain ⟨F3, hF3, haF3, hd3⟩ := hgreed_D a (F1 ∪ F2 ∪ {b}) (mem_sdiff.mp (mem_sdiff.mp ha).1).1
          (by simp [(mem_sdiff.mp (mem_sdiff.mp ha).1).2, (mem_sdiff.mp ha).2, hab]) (by omega)
        have hd13 : Disjoint F1 F3 := (hd3.mono_right (subset_union_left.trans subset_union_left)).symm
        have hd23 : Disjoint F2 F3 := (hd3.mono_right (subset_union_right.trans subset_union_left)).symm
        have hbF3 : b ∉ F3 := fun h => disjoint_left.mp hd3 h (mem_union_right _ (by simp))
        have hS3_card : (F1 ∪ F2 ∪ F3).card ≤ 9 := (card_union_le _ _).trans
          (by have := card_union_le F1 F2; rw [unif F1 hF1, unif F2 hF2, unif F3 hF3] at *; omega)
        obtain ⟨F4, hF4, hbF4, hd4⟩ := hgreed_D b (F1 ∪ F2 ∪ F3) (mem_sdiff.mp (mem_sdiff.mp hb).1).1
          (by simp [(mem_sdiff.mp (mem_sdiff.mp hb).1).2, (mem_sdiff.mp hb).2, hbF3]) hS3_card
        have hd14 : Disjoint F1 F4 := (hd4.mono_right (subset_union_left.trans subset_union_left)).symm
        have hd24 : Disjoint F2 F4 := (hd4.mono_right (subset_union_right.trans subset_union_left)).symm
        have hd34 : Disjoint F3 F4 := (hd4.mono_right subset_union_right).symm
        have hne_d : ∀ X Y : Finset (Fin 21), X ∈ K₁ → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
          have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
        let M : Finset (Finset (Fin 21)) := {F1, F2, F3, F4}
        refine ⟨M, insert_subset hF1 (insert_subset hF2 (insert_subset hF3 (singleton_subset_iff.mpr hF4))), ?_, ?_, ?_⟩
        · dsimp only [M]
          rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (hne_d F3 F4 hF3 hd34)]
          · simp [hne_d F2 F3 hF2 hd23, hne_d F2 F4 hF2 hd24]
          · simp [hne_d F1 F2 hF1 hd12, hne_d F1 F3 hF1 hd13, hne_d F1 F4 hF1 hd14]
        · intro X hX Y hY hne; simp only [M, mem_insert, mem_singleton] at hX hY
          rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact hd12
          · exact hd13
          · exact hd14
          · exact hd12.symm
          · exact (hne rfl).elim
          · exact hd23
          · exact hd24
          · exact hd13.symm
          · exact hd23.symm
          · exact (hne rfl).elim
          · exact hd34
          · exact hd14.symm
          · exact hd24.symm
          · exact hd34.symm
          · exact (hne rfl).elim
        · intro x hxD
          by_cases hx1 : x ∈ F1; exact mem_biUnion.mpr ⟨F1, by simp [M], hx1⟩
          by_cases hx2 : x ∈ F2; exact mem_biUnion.mpr ⟨F2, by simp [M], hx2⟩
          have hxab : x ∈ ({a, b} : Finset (Fin 21)) := h2eq ▸ mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxD, hx1⟩, hx2⟩
          simp only [mem_insert, mem_singleton] at hxab
          rcases hxab with rfl | rfl
          · exact mem_biUnion.mpr ⟨F3, by simp [M], haF3⟩
          · exact mem_biUnion.mpr ⟨F4, by simp [M], hbF4⟩

/-- **Main Theorem for `n = 21`, `|K| = 68`**:
Straight-line `5 + 4 + 5` peel (`68 -> 63 -> 59 -> 54`) + zero-boost `Fin 18` closure! -/
theorem close_n21_k68 (K : Finset (Finset (Fin 21)))
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h68 : K.card = 68) :
    ∃ c : {A // A ∈ K} → Fin 21,
      ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨M₁, hM₁sub, hM₁c, hM₁d⟩ := exists_m5_n21_ge61 unif linear (by omega)
  let K₁ := K \ M₁
  have hK₁_unif : ∀ A ∈ K₁, A.card = 3 := fun A hA => unif A (sdiff_subset hA)
  have hK₁_lin : ∀ A ∈ K₁, ∀ B ∈ K₁, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB => linear A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₁_63 : K₁.card = 63 := by dsimp only [K₁]; rw [card_sdiff_of_subset hM₁sub, h68, hM₁c]
  have hV₁_15 : (M₁.biUnion id).card = 15 := by
    have hpw : (M₁ : Set (Finset (Fin 21))).PairwiseDisjoint id := fun X hX Y hY hne => hM₁d X hX Y hY hne
    rw [card_biUnion hpw]
    calc ∑ X ∈ M₁, X.card = ∑ _X ∈ M₁, 3 := sum_congr rfl fun X hX => unif X (hM₁sub hX)
      _ = 15 := by rw [sum_const, smul_eq_mul, hM₁c]
  have hD₁_le6 : ((univ : Finset (Fin 21)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10).card ≤ 6 := by
    have hsub : ((univ : Finset (Fin 21)).filter fun v => (K₁.filter fun B => v ∈ B).card = 10) ⊆ (univ : Finset (Fin 21)) \ M₁.biUnion id := by
      intro v hv; refine mem_sdiff.mpr ⟨mem_univ v, fun hvM => ?_⟩
      obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp hvM
      have h10 := (mem_filter.mp hv).2
      have hsub' : K₁.filter (fun B => v ∈ B) ⊆ (K.filter fun B => v ∈ B).erase E := fun B hB =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
      have hle := card_le_card hsub'; rw [card_erase_of_mem (mem_filter.mpr ⟨hM₁sub hEM, hvE⟩)] at hle
      have h10K := vertex_deg_le_10_n21 unif linear v; omega
    have hle := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hV₁_15] at hle; exact hle
  obtain ⟨M₂, hM₂sub, hM₂c, hM₂d, hM₂cov⟩ := exists_m4_cover_D10_n21 hK₁_unif hK₁_lin (by omega) hD₁_le6
  let K₂ := K₁ \ M₂
  have hK₂_unif : ∀ A ∈ K₂, A.card = 3 := fun A hA => hK₁_unif A (sdiff_subset hA)
  have hK₂_lin : ∀ A ∈ K₂, ∀ B ∈ K₂, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB => hK₁_lin A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₂_59 : K₂.card = 59 := by dsimp only [K₂]; rw [card_sdiff_of_subset hM₂sub, hK₁_63, hM₂c]
  have hV₂_12 : (M₂.biUnion id).card = 12 := by
    have hpw : (M₂ : Set (Finset (Fin 21))).PairwiseDisjoint id := fun X hX Y hY hne => hM₂d X hX Y hY hne
    rw [card_biUnion hpw]
    calc ∑ X ∈ M₂, X.card = ∑ _X ∈ M₂, 3 := sum_congr rfl fun X hX => hK₁_unif X (hM₂sub hX)
      _ = 12 := by rw [sum_const, smul_eq_mul, hM₂c]
  have hdeg9_K₂ : ∀ v : Fin 21, (K₂.filter fun B => v ∈ B).card ≤ 9 := fun v => by
    by_cases hv10 : (K₁.filter fun B => v ∈ B).card = 10
    · obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp (hM₂cov (mem_filter.mpr ⟨mem_univ v, hv10⟩))
      have hsub' : K₂.filter (fun B => v ∈ B) ⊆ (K₁.filter fun B => v ∈ B).erase E := fun B hB =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
      have hle := card_le_card hsub'; rw [card_erase_of_mem (mem_filter.mpr ⟨hM₂sub hEM, hvE⟩)] at hle; omega
    · have hle1 : (K₂.filter fun B => v ∈ B).card ≤ (K₁.filter fun B => v ∈ B).card := card_le_card (filter_subset_filter _ sdiff_subset)
      have h10 := vertex_deg_le_10_n21 hK₁_unif hK₁_lin v; omega
  have hD9_K₂_le15 : ((univ : Finset (Fin 21)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9).card ≤ 15 := by
    have hinter_ge6 : 6 ≤ ((M₁.biUnion id) ∩ (M₂.biUnion id)).card := by
      have hu := card_union_add_card_inter (M₁.biUnion id) (M₂.biUnion id)
      have hle21 : ((M₁.biUnion id) ∪ (M₂.biUnion id)).card ≤ 21 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega
    have hsub : ((univ : Finset (Fin 21)).filter fun v => (K₂.filter fun B => v ∈ B).card = 9) ⊆
        (univ : Finset (Fin 21)) \ ((M₁.biUnion id) ∩ (M₂.biUnion id)) := by
      intro v hv; refine mem_sdiff.mpr ⟨mem_univ v, fun hvI => ?_⟩
      obtain ⟨E₁, hE₁M, hvE₁⟩ := mem_biUnion.mp (mem_inter.mp hvI).1
      obtain ⟨E₂, hE₂M, hvE₂⟩ := mem_biUnion.mp (mem_inter.mp hvI).2
      have hE12 : E₁ ≠ E₂ := fun e => (mem_sdiff.mp (hM₂sub hE₂M)).2 (e ▸ hE₁M)
      have hsub' : K₂.filter (fun B => v ∈ B) ⊆ ((K.filter fun B => v ∈ B).erase E₁).erase E₂ := fun B hB => by
        have hBK₂ := (mem_filter.mp hB).1
        have hBK₁ := (mem_sdiff.mp hBK₂).1
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hBK₂).2 (h ▸ hE₂M),
          mem_erase.mpr ⟨fun h => (mem_sdiff.mp hBK₁).2 (h ▸ hE₁M), mem_filter.mpr ⟨(mem_sdiff.mp hBK₁).1, (mem_filter.mp hB).2⟩⟩⟩
      have hle := card_le_card hsub'
      rw [card_erase_of_mem (mem_erase.mpr ⟨hE12.symm, mem_filter.mpr ⟨sdiff_subset (hM₂sub hE₂M), hvE₂⟩⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hM₁sub hE₁M, hvE₁⟩)] at hle
      have h9 := (mem_filter.mp hv).2; have h10 := vertex_deg_le_10_n21 unif linear v; omega
    have hle := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle; omega
  obtain ⟨M₃, hM₃sub, hM₃c, hM₃d⟩ := exists_m5_n21_eq59_d9_le15 hK₂_unif hK₂_lin hK₂_59 hdeg9_K₂ hD9_K₂_le15
  let K₃ := K₂ \ M₃
  have hK₃_unif : ∀ A ∈ K₃, A.card = 3 := fun A hA => hK₂_unif A (sdiff_subset hA)
  have hK₃_lin : ∀ A ∈ K₃, ∀ B ∈ K₃, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB => hK₂_lin A (sdiff_subset hA) B (sdiff_subset hB)
  have hK₃_54 : K₃.card ≤ 54 := by dsimp only [K₃]; rw [card_sdiff_of_subset hM₃sub, hK₂_59, hM₃c]
  have hdeg9_K₃ : ∀ v : Fin 21, (K₃.filter fun B => v ∈ B).card ≤ 9 := fun v =>
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg9_K₂ v)
  have hV₃_15 : (M₃.biUnion id).card = 15 := by
    have hpw : (M₃ : Set (Finset (Fin 21))).PairwiseDisjoint id := fun X hX Y hY hne => hM₃d X hX Y hY hne
    rw [card_biUnion hpw]
    calc ∑ X ∈ M₃, X.card = ∑ _X ∈ M₃, 3 := sum_congr rfl fun X hX => hK₂_unif X (hM₃sub hX)
      _ = 15 := by rw [sum_const, smul_eq_mul, hM₃c]
  have hD9_K₃_le6 : ((univ : Finset (Fin 21)).filter fun v => (K₃.filter fun B => v ∈ B).card = 9).card ≤ 6 := by
    have hsub : ((univ : Finset (Fin 21)).filter fun v => (K₃.filter fun B => v ∈ B).card = 9) ⊆ (univ : Finset (Fin 21)) \ M₃.biUnion id := by
      intro v hv; refine mem_sdiff.mpr ⟨mem_univ v, fun hvM => ?_⟩
      obtain ⟨E, hEM, hvE⟩ := mem_biUnion.mp hvM
      have h9 := (mem_filter.mp hv).2
      have hsub' : K₃.filter (fun B => v ∈ B) ⊆ (K₂.filter fun B => v ∈ B).erase E := fun B hB =>
        mem_erase.mpr ⟨fun h => (mem_sdiff.mp (mem_filter.mp hB).1).2 (h ▸ hEM),
          mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩⟩
      have hle := card_le_card hsub'; rw [card_erase_of_mem (mem_filter.mpr ⟨hM₃sub hEM, hvE⟩)] at hle
      have h9_2 := hdeg9_K₂ v; omega
    have hle := card_le_card hsub; rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hV₃_15] at hle; exact hle
  obtain ⟨c18, hc18⟩ := close_k18_le54_deg9_d9_le6_n21 54 K₃ le_rfl hK₃_54 hK₃_unif hK₃_lin hdeg9_K₃ hD9_K₃_le6
  have hcol19 := MaximalPeelUPlus.isColorable_of_peel_matching (n := 21) (k := 18) ⟨hM₃sub, hM₃d⟩ ⟨c18, hc18⟩
  have hcol20 := MaximalPeelUPlus.isColorable_of_peel_matching (n := 21) (k := 19) ⟨hM₂sub, hM₂d⟩ hcol19
  exact MaximalPeelUPlus.isColorable_of_peel_matching (n := 21) (k := 20) ⟨hM₁sub, hM₁d⟩ hcol20

end E19N21K68

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `n = 21`, `|K| = 69` (`3`-uniform linear hypergraphs, `STS(21)` minus 1 triple). -/
def H1 : Prop := ∀ (K : Finset (Finset (Fin 21))),
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, 21 ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  K.card = 69 →
  ∃ c : K → Fin 21, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `n = 21`, `|K| = 70` (`3`-uniform linear hypergraphs, `STS(21)`). -/
def H2 : Prop := ∀ (K : Finset (Finset (Fin 21))),
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, 21 ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  K.card = 70 →
  ∃ c : K → Fin 21, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 K unif linear hdeg_hits h68 h70
  by_cases h69 : K.card = 69
  · exact h1 K unif linear hdeg_hits h69
  · by_cases h70eq : K.card = 70
    · exact h2 K unif linear hdeg_hits h70eq
    · exact E19N21K68.close_n21_k68 K unif linear (by omega)

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1

