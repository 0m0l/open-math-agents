import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation

/-!
# Reduction `Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1` (`r = 3` Uniform `n = 21`, closes `|K| = 64, 65`)

Closes `|K| = 64` and `|K| = 65` on `Fin 21` (`92.9%` of `STS(21)` closed, up from `90.0%`), splitting
the remaining range into `H1` (`|K| = 66`) and `H2` (`|K| = 67`).

Method (Maximal Matching Peel + Degree-Drop 2-Blocker Kempe-Transfer on `Fin 20`):
1. For `|K| = 64` (resp. `|K| = 65`), extract a maximal matching `M` of size `>= 4` (resp. `>= 5`)
   using `E19Wave7Finite.exists_min_hitCount_star`, `MaximalPeelUPlus.pairwise_intersecting_card_le`,
   `E19Wave7Finite.nu_le_2_r3_card_le_19`, and `MaximalPeelUPlus.exists_maximal_matching_superset`.
2. In `K_rem = K \ M`, we have `|K_rem| <= 60`, every vertex has degree `<= 10`, and by maximality
   of `M` every triple `B in K_rem` hits `V(M)` and hence contains a vertex of degree `<= 9` in `K_rem`.
3. Prove `close_k20_le60_of_drop`: any 3-uniform linear hypergraph with `|K_rem| <= 60`, max vertex
   degree `<= 10`, and a degree-`<= 9` vertex in every triple is `20`-edge-colorable:
   - `|K_rem| <= 58` closes by `Kempe-Bridge` on `Fin 20`;
   - `|K_rem| in {59, 60}` forces `|M(alpha)| >= 3` on all singletons (`20 - 9 = 11 > 10`) and
     narrows all remaining obstructions via `decide +kernel` to `S12` having a 2-blocker `gamma`
     (`M(gamma) = {Bj, Bk}`) with `a0 in {3, 4}`.
   - When `a0 = 3`, `d1 = d2 = 9` and minimum-degree-sum `T` force every neighbor of `v0` in `K_rem \ {T}`
     to have degree `10`, so either `Bj` or `Bk` has all three vertices of degree `10`, contradicting `hdrop`.
   - When `a0 = 4`, applying `hdrop` to `Bj` and `Bk` yields two distinct boosted colors in `S0`
     via `two_blocker_boost_of_drop`, exceeding the `<= 1` excess budget.
-/

namespace E19N21K6465

open Finset
open scoped Classical

private def U {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 20) (v : Fin n) : Finset (Fin 20) :=
  univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ

private def H {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 20)
    (γ : Fin 20) : Finset (Fin n) :=
  T.filter fun v => γ ∈ U K' c v

private def M {n : ℕ} (K' : Finset (Finset (Fin n))) (c : {A // A ∈ K'} → Fin 20) (γ : Fin 20) :
    Finset (Finset (Fin n)) :=
  K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ

private def Aset {n : ℕ} (K' : Finset (Finset (Fin n))) (T : Finset (Fin n)) (c : {A // A ∈ K'} → Fin 20)
    (v : Fin n) : Finset (Fin 20) :=
  univ.filter fun γ => H K' T c γ = {v}

private def Proper20 {n : ℕ} (K : Finset (Finset (Fin n))) (c : {A // A ∈ K} → Fin 20) : Prop :=
  ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma no_free_of_uncolorable {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c)
    (γ : Fin 20) : ¬ ∀ B : {A // A ∈ K.erase T}, c B = γ → Disjoint T B.1 := by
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c) :
    ¬ ∃ (α : Fin 20) (B : {A // A ∈ K.erase T}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K.erase T}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin 20, ∀ E : {A // A ∈ K.erase T}, c E = γ → Disjoint B.1 E.1 := by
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
    {c : {A // A ∈ K'} → Fin 20} (hc : Proper20 K' c) (γ : Fin 20) :
    (M K' c γ : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro E₁ h1 E₂ h2 hne
  obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1
  obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2
  by_contra hnd
  exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
    (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)

private lemma U_card_eq {n : ℕ} {K' : Finset (Finset (Fin n))}
    {c : {A // A ∈ K'} → Fin 20} (hc : Proper20 K' c) (v : Fin n) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c) (γ : Fin 20) :
    (H (K.erase T) T c γ).Nonempty := by
  by_contra hne
  apply no_free_of_uncolorable hfull hc γ
  intro B hcB
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩

private lemma H_card_le_M_card {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {c : {A // A ∈ K.erase T} → Fin 20} (γ : Fin 20) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c)
    (γ : Fin 20) {v : Fin n} (hvT : v ∈ T) (hγv : γ ∉ U (K.erase T) c v) :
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
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 20} (hαA : α ∈ Aset (K.erase T) T c vi) :
    (univ.filter fun γ : Fin 20 => γ ∉ U (K.erase T) c vi).card ≤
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
  let Copp : Finset (Fin 20) := univ.filter fun γ => γ ∉ U K' c vi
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
      let c' : {A // A ∈ K'} → Fin 20 := fun E =>
        if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
      have hc' : Proper20 K' c' := by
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
    (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 20} (hαA : α ∈ Aset (K.erase T) T c vi) :
    3 ≤ (M (K.erase T) c α).card := by
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hU9 : (U (K.erase T) c vi).card ≤ 9 := by
    rw [U_card_eq hc vi]; exact deg_avoid_T_le_9 hTK hdeg10 hviT
  have hcomp : 11 ≤ (univ.filter fun γ : Fin 20 => γ ∉ U (K.erase T) c vi).card := by
    have hs : (univ.filter fun γ : Fin 20 => γ ∉ U (K.erase T) c vi) = univ \ U (K.erase T) c vi := by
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
    (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 20} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    {β : Fin 20} (hβvj : β ∉ U (K.erase T) c vj)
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
  let c' : {A // A ∈ K'} → Fin 20 := fun E =>
    if E = Bj then β else if c E = β ∧ (E.1 ∩ P).Nonempty then γ else c E
  have hCβ_disj_Bk : ∀ E : {A // A ∈ K'}, c E = β → (E.1 ∩ P).Nonempty → Disjoint E.1 Bk.1 := by
    intro E hcE hEP
    refine disjoint_left.mpr fun w hwE hwBk => ?_
    by_cases hwvk : w = vk
    · exact hno1 ⟨E, hcE, hEP, Or.inr (hwvk ▸ hwE)⟩
    · exact hno2 ⟨E, hcE, hEP, ⟨w, mem_inter.mpr ⟨hwE, mem_erase.mpr ⟨hwvk, hwBk⟩⟩⟩⟩
  have hc' : Proper20 K' c' := by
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
    singleton_card_ge_3 hTK unif linear hdeg10 hfull hc' hvjk.symm hvik.symm hvij.symm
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
    singleton_card_ge_3 hTK unif linear hdeg10 hfull hc hvij hvik hvjk hT3 hβAi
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
/-- **2-Blocker Boost with Degree-Drop on `Fin 20`**:
If `M(γ) = {Bj, Bk}`, `|Aset vi| = 4`, and `Bj` contains a vertex of degree `<= 9` in `K`,
then some `α ∈ Aset vi` hits `Bj \ {vj}` and satisfies `|Aset vj| + 6 <= 3 * |M(α)|`. -/
private lemma two_blocker_boost_of_drop {n : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg10 : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10)
    (hdrop : ∀ B ∈ K, ∃ v ∈ B, (K.filter fun A => v ∈ A).card ≤ 9)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c)
    {c : {A // A ∈ K.erase T} → Fin 20} (hc : Proper20 (K.erase T) c)
    {vi vj vk : Fin n} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 20} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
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
    have htr := (two_blocker_kempe_transfer hTK unif linear hdeg10 hfull hc hvik hvij hvjk.symm
      (hT3.trans triple_swap23) hBj_ne_Bk.symm hcBk hcBj hvkBk hvjBj
      (hMγ.trans pair_swap) hα_not_Uvk hno1 hno2).2 hαSi
    have hlt := hno_boost α hαSi (mem_filter.mp hα).2
    omega
  -- Degree-drop on Bj = {vj} ∪ P yields: 2 * |Coppj| > |Tj| + 4!
  let Tj := (K'.erase Bj.1).filter fun E => (E ∩ P).Nonempty
  let Coppj := univ.filter fun β : Fin 20 => β ∉ U K' c vj
  have hTj_vs_Coppj : Tj.card + 4 < 2 * Coppj.card := by
    have hCopp_eq : Coppj.card = 20 - (K'.filter fun B => vj ∈ B).card := by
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
    have hTj_le18 : Tj.card ≤ 18 := by
      have hsum9 : ∑ p ∈ P, ((K.filter fun E => p ∈ E).card - 1) ≤ ∑ _p ∈ P, 9 :=
        sum_le_sum fun p _ => by have := hdeg10 p; omega
      rw [sum_const, smul_eq_mul, hPcard] at hsum9; omega
    obtain ⟨w, hwBj, hwdeg9⟩ := hdrop Bj.1 (erase_subset _ _ Bj.2)
    by_cases hwvj : w = vj
    · have hdvj9 : (K.filter fun B => vj ∈ B).card ≤ 9 := hwvj ▸ hwdeg9
      have hdvj' : (K'.filter fun B => vj ∈ B).card ≤ 8 := by
        have heq : K'.filter (fun B => vj ∈ B) = (K.filter fun B => vj ∈ B).erase T := by
          ext B; simp only [K', mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvjT⟩)]; omega
      omega
    · have hwP : w ∈ P := mem_erase.mpr ⟨hwvj, hwBj⟩
      have hTj_le17 : Tj.card ≤ 17 := by
        have hlt : ∑ p ∈ P, ((K.filter fun E => p ∈ E).card - 1) ≤ 17 := by
          rw [← add_sum_erase P (fun p => (K.filter fun E => p ∈ E).card - 1) hwP]
          have hrest : ∑ p ∈ P.erase w, ((K.filter fun E => p ∈ E).card - 1) ≤ ∑ _p ∈ P.erase w, 9 :=
            sum_le_sum fun p _ => by have := hdeg10 p; omega
          rw [sum_const, smul_eq_mul, card_erase_of_mem hwP, hPcard] at hrest
          omega
        omega
      have hdvj' : (K'.filter fun B => vj ∈ B).card ≤ 9 := deg_avoid_T_le_9 hTK hdeg10 hvjT
      omega
  have hSi_sub_Coppj : Si ⊆ Coppj := by
    intro α hα; refine mem_filter.mpr ⟨mem_univ _, fun hmem => ?_⟩
    have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, hmem⟩
    rw [(mem_filter.mp hα).2, mem_singleton] at hj; exact hvij hj.symm
  let Rest := Coppj \ Si
  let Tcol : Fin 20 → Finset (Finset (Fin n)) := fun β => (M K' c β) ∩ Tj
  have hTcol_pw : (Coppj : Set (Fin 20)).PairwiseDisjoint Tcol := by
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
    have htr := (two_blocker_kempe_transfer hTK unif linear hdeg10 hfull hc hvij hvik hvjk hT3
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
    have htr := (two_blocker_kempe_transfer hTK unif linear hdeg10 hfull hc hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hβ_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq β hβCopp, htr]
  let br_col : Fin 20 → Finset (Finset (Fin n)) := fun β => M K' c β ∩ Br
  have hbr_pw : ((Si ∪ A2 : Finset (Fin 20)) : Set (Fin 20)).PairwiseDisjoint br_col := by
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

/-- Decidable verifier for `Fin 20` colors, `dmax = 9`, `mmax = 10`, `|K| <= K_cap` (`58, 59, 60`). -/
private def checkN20 (K_cap : ℕ) : Bool :=
  (List.range 10).all fun a0 =>
    (List.range 10).all fun a1 =>
      if a1 < a0 then true else
      (List.range 10).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 20 < c1 then true else
        (List.range 10).all fun c3 =>
          if 20 < c1 + c3 then true else
          if 9 < a2 + c3 then true else
          let c2 := 20 - c1 - c3
          let D := 40 - c1 + c3
          if (List.range 10).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 3 * K_cap < m * (D + 4) then true else false) then true else
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              if 9 < a0 + x01 + x02 + c3 then true else
              if 9 < a1 + x01 + x12 + c3 then true else
              if 9 < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 3 ((a2 + 3) / 3) +
                a1 * max 3 ((a2 + 3) / 3) +
                a2 * max 3 ((a1 + 3) / 3) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              if K_cap < lb then true else
              if K_cap <= 58 then false
              else if K_cap == 59 then (a0 == 4 && 5 <= a1 && 6 <= a2 && x12 == 2)
              else ((a0 == 4 && 5 <= a1 && 6 <= a2 && 1 <= x12 && x12 <= 2) ||
                    (a0 == 3 && 6 <= a1 && 7 <= a2 && x12 == 1 &&
                     a1 + x01 + x12 + c3 == 9 && a2 + x02 + x12 + c3 == 9))

set_option maxHeartbeats 8000000 in
private theorem checkN20_58_ok : checkN20 58 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem checkN20_59_ok : checkN20 59 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private theorem checkN20_60_ok : checkN20 60 = true := by decide +kernel

private lemma checkN20_sound {K_cap : ℕ} (hok : checkN20 K_cap = true)
    {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 20)
    (h4 : a0 + x01 + x02 + c3 ≤ 9)
    (h5 : a1 + x01 + x12 + c3 ≤ 9)
    (h6 : a2 + x02 + x12 + c3 ≤ 9)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 10)
    (hD3 : 40 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hst : m * (40 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * K_cap)
    (hlb : a0 * max 3 ((a2 + 3) / 3) +
      a1 * max 3 ((a2 + 3) / 3) +
      a2 * max 3 ((a1 + 3) / 3) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K_cap) :
    (K_cap ≤ 58 → False) ∧
    (K_cap = 59 → a0 = 4 ∧ 5 ≤ a1 ∧ 6 ≤ a2 ∧ x12 = 2) ∧
    (K_cap = 60 →
      (a0 = 4 ∧ 5 ≤ a1 ∧ 6 ≤ a2 ∧ 1 ≤ x12 ∧ x12 ≤ 2) ∨
      (a0 = 3 ∧ 6 ≤ a1 ∧ 7 ≤ a2 ∧ x12 = 1 ∧ a1 + x01 + x12 + c3 = 9 ∧ a2 + x02 + x12 + c3 = 9)) := by
  dsimp only [checkN20] at hok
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
      (if 3 * (x + 1) < 40 - (a0 + a1 + a2) + c3 + 3 then true
       else if (x + 1) * (x + 1) + 3 * K_cap < (x + 1) * (40 - (a0 + a1 + a2) + c3 + 4) then true
       else false) = true := by
    intro hall
    have hx := hall (m - 1) (by omega)
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq, if_neg (by omega), if_neg (by omega)] at hx
    exact Bool.noConfusion hx
  rw [if_neg hm_neg] at hs3
  simp only [List.all_eq_true, List.mem_range] at hs3
  have hs4 := hs3 x01 (by omega) x02 (by omega)
  rw [if_neg (by omega)] at hs4
  have hx12 : 20 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  refine ⟨fun h58 => ?_, fun h59 => ?_, fun h60 => ?_⟩
  · rw [if_pos h58] at hs4; exact Bool.noConfusion hs4
  · rw [if_neg (by omega), if_pos (by simp [h59])] at hs4
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs4
    exact ⟨hs4.1.1.1, hs4.1.1.2, hs4.1.2, hs4.2⟩
  · rw [if_neg (by omega), if_neg (by simp [h60])] at hs4
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs4
    rcases hs4 with h4' | h3'
    · exact Or.inl ⟨h4'.1.1.1.1, h4'.1.1.1.2, h4'.1.1.2, h4'.1.2, h4'.2⟩
    · exact Or.inr ⟨h3'.1.1.1.1.1, h3'.1.1.1.1.2, h3'.1.1.1.2, h3'.1.1.2, h3'.1.2, h3'.2⟩

set_option maxHeartbeats 4800000 in
/-- **Master `Fin 20` Degree-Drop Closure (`|K| <= 60`)**:
Any 3-uniform linear hypergraph `K` on `Fin n` with `|K| <= 60`, max vertex degree `<= 10`,
and a vertex of degree `<= 9` in every triple is `20`-edge-colorable. -/
theorem close_k20_le60_of_drop {n : ℕ} :
    ∀ (M_cap : ℕ) (K : Finset (Finset (Fin n))),
      M_cap ≤ 60 →
      K.card ≤ M_cap →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ 10) →
      (∀ B ∈ K, ∃ v ∈ B, (K.filter fun A => v ∈ A).card ≤ 9) →
      ∃ c : {A // A ∈ K} → Fin 20, Proper20 K c := by
  intro M_cap
  induction M_cap with
  | zero =>
    intro K _ hK0 _ _ _ _
    have hKe : K = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun A => (notMem_empty A.1 (hKe ▸ A.2)).elim, fun A => (notMem_empty A.1 (hKe ▸ A.2)).elim⟩
  | succ M_cap ih =>
    intro K hM60 hKM unif linear hdeg10 hdrop
    by_cases hKle : K.card ≤ M_cap
    · exact ih K (by omega) hKle unif linear hdeg10 hdrop
    have hKeq : K.card = M_cap + 1 := by omega
    by_contra hfull
    have hKne : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨T, hTK, hTmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter fun A => v ∈ A).card) hKne
    let K' := K.erase T
    have hK'card : K'.card = M_cap := by rw [card_erase_of_mem hTK, hKeq]; omega
    have hdeg10' : ∀ v : Fin n, (K'.filter fun B => v ∈ B).card ≤ 10 := fun v =>
      (card_le_card (filter_subset_filter _ (erase_subset T K))).trans (hdeg10 v)
    have hdrop' : ∀ B ∈ K', ∃ v ∈ B, (K'.filter fun A => v ∈ A).card ≤ 9 := fun B hB => by
      obtain ⟨v, hvB, hv9⟩ := hdrop B (erase_subset T K hB)
      exact ⟨v, hvB, (card_le_card (filter_subset_filter _ (erase_subset T K))).trans hv9⟩
    obtain ⟨c, hc⟩ := ih K' (by omega) (by omega)
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      hdeg10' hdrop'
    obtain ⟨u0, u1, u2, hu01, hu02, hu12, hTeq_u⟩ := card_eq_three.mp (unif T hTK)
    have hsort3 : ∃ v0 v1 v2 : Fin n, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧
        (Aset K' T c v0).card ≤ (Aset K' T c v1).card ∧ (Aset K' T c v1).card ≤ (Aset K' T c v2).card := by
      by_cases h01 : (Aset K' T c u0).card ≤ (Aset K' T c u1).card
      · by_cases h12 : (Aset K' T c u1).card ≤ (Aset K' T c u2).card
        · exact ⟨u0, u1, u2, hu01, hu02, hu12, hTeq_u, h01, h12⟩
        · by_cases h02 : (Aset K' T c u0).card ≤ (Aset K' T c u2).card
          · exact ⟨u0, u2, u1, hu02, hu01, hu12.symm, by rw [hTeq_u]; exact triple_swap23, h02, by omega⟩
          · exact ⟨u2, u0, u1, hu02.symm, hu12.symm, hu01, by rw [hTeq_u]; exact triple_rot2, by omega, h01⟩
      · by_cases h02 : (Aset K' T c u0).card ≤ (Aset K' T c u2).card
        · exact ⟨u1, u0, u2, hu01.symm, hu12, hu02, by rw [hTeq_u]; exact triple_swap12, by omega, h02⟩
        · by_cases h12 : (Aset K' T c u1).card ≤ (Aset K' T c u2).card
          · exact ⟨u1, u2, u0, hu12, hu01.symm, hu02.symm, by rw [hTeq_u]; ext x; simp; tauto, h12, by omega⟩
          · exact ⟨u2, u1, u0, hu12.symm, hu02.symm, hu01.symm, by rw [hTeq_u]; exact triple_rev, by omega, by omega⟩
    obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT3, ha01, ha12⟩ := hsort3
    have hv0T : v0 ∈ T := hT3 ▸ by simp
    have hv1T : v1 ∈ T := hT3 ▸ by simp
    have hv2T : v2 ∈ T := hT3 ▸ by simp
    have hcard3 : ({v0, v1, v2} : Finset (Fin n)).card = 3 := by rw [← hT3]; exact unif T hTK
    let S0 := Aset K' T c v0
    let S1 := Aset K' T c v1
    let S2 := Aset K' T c v2
    let S01 := univ.filter fun δ : Fin 20 => H K' T c δ = {v0, v1}
    let S02 := univ.filter fun δ : Fin 20 => H K' T c δ = {v0, v2}
    let S12 := univ.filter fun δ : Fin 20 => H K' T c δ = {v1, v2}
    let C3 := univ.filter fun δ : Fin 20 => H K' T c δ = {v0, v1, v2}
    have hclass : ∀ δ : Fin 20, δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3 := by
      intro δ
      have hne := H_nonempty hfull hc δ
      have hsub : H K' T c δ ⊆ {v0, v1, v2} := hT3 ▸ filter_subset _ _
      by_cases h0 : v0 ∈ H K' T c δ <;> by_cases h1 : v1 ∈ H K' T c δ <;> by_cases h2 : v2 ∈ H K' T c δ
      · right; right; right; right; right; right
        refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm hsub fun x hx => ?_⟩
        simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      · right; right; right; left
        refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
        · have hx' := hsub hx; simp only [mem_insert, mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h2 hx).elim
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · right; right; right; right; left
        refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
        · have hx' := hsub hx; simp only [mem_insert, mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; exact Or.inl rfl; exact (h1 hx).elim; exact Or.inr rfl
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · left
        refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
        · have hx' := hsub hx; simp only [mem_insert, mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; rfl; exact (h1 hx).elim; exact (h2 hx).elim
        · rw [mem_singleton.mp hx]; exact h0
      · right; right; right; right; right; left
        refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
        · have hx' := hsub hx; simp only [mem_insert, mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; exact (h0 hx).elim; exact Or.inl rfl; exact Or.inr rfl
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · right; left
        refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
        · have hx' := hsub hx; simp only [mem_insert, mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; exact (h0 hx).elim; rfl; exact (h2 hx).elim
        · rw [mem_singleton.mp hx]; exact h1
      · right; right; left
        refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
        · have hx' := hsub hx; simp only [mem_insert, mem_singleton] at hx' ⊢
          rcases hx' with rfl | rfl | rfl; exact (h0 hx).elim; exact (h1 hx).elim; rfl
        · rw [mem_singleton.mp hx]; exact h2
      · exfalso; obtain ⟨x, hx⟩ := hne; have hx' := hsub hx
        simp only [mem_insert, mem_singleton] at hx'; rcases hx' with rfl | rfl | rfl <;> contradiction
    have hd_all : ∀ (X : Finset (Fin 20)) (P : Finset (Fin n)),
        (∀ δ ∈ X, H K' T c δ ≠ P) → Disjoint X (univ.filter fun δ : Fin 20 => H K' T c δ = P) :=
      fun X P hne => disjoint_left.mpr fun δ hX hP => hne δ hX (mem_filter.mp hP).2
    have hU_eq_0 : U K' c v0 = S0 ∪ S01 ∪ S02 ∪ C3 := by
      ext δ; simp only [mem_union, S0, S01, S02, C3, Aset, mem_filter, mem_univ, true_and]
      constructor
      · intro hmem; have hvH : v0 ∈ H K' T c δ := mem_filter.mpr ⟨hv0T, hmem⟩
        rcases hclass δ with h | h | h | h | h | h | h <;>
          simp only [S0, S1, S2, S01, S02, S12, C3, Aset, mem_filter, mem_univ, true_and] at h
        · exact Or.inl (Or.inl (Or.inl h))
        · rw [h, mem_singleton] at hvH; exact (hv01 hvH).elim
        · rw [h, mem_singleton] at hvH; exact (hv02 hvH).elim
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · rw [h, mem_insert, mem_singleton] at hvH; rcases hvH with h' | h'; exact (hv01 h').elim; exact (hv02 h').elim
        · exact Or.inr h
      · rintro (((h | h) | h) | h) <;>
        · have hvH : v0 ∈ H K' T c δ := by rw [h]; simp
          exact (mem_filter.mp hvH).2
    have hU_eq_1 : U K' c v1 = S1 ∪ S01 ∪ S12 ∪ C3 := by
      ext δ; simp only [mem_union, S1, S01, S12, C3, Aset, mem_filter, mem_univ, true_and]
      constructor
      · intro hmem; have hvH : v1 ∈ H K' T c δ := mem_filter.mpr ⟨hv1T, hmem⟩
        rcases hclass δ with h | h | h | h | h | h | h <;>
          simp only [S0, S1, S2, S01, S02, S12, C3, Aset, mem_filter, mem_univ, true_and] at h
        · rw [h, mem_singleton] at hvH; exact (hv01 hvH.symm).elim
        · exact Or.inl (Or.inl (Or.inl h))
        · rw [h, mem_singleton] at hvH; exact (hv12 hvH).elim
        · exact Or.inl (Or.inl (Or.inr h))
        · rw [h, mem_insert, mem_singleton] at hvH; rcases hvH with h' | h'; exact (hv01 h'.symm).elim; exact (hv12 h').elim
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro (((h | h) | h) | h) <;>
        · have hvH : v1 ∈ H K' T c δ := by rw [h]; simp
          exact (mem_filter.mp hvH).2
    have hU_eq_2 : U K' c v2 = S2 ∪ S02 ∪ S12 ∪ C3 := by
      ext δ; simp only [mem_union, S2, S02, S12, C3, Aset, mem_filter, mem_univ, true_and]
      constructor
      · intro hmem; have hvH : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, hmem⟩
        rcases hclass δ with h | h | h | h | h | h | h <;>
          simp only [S0, S1, S2, S01, S02, S12, C3, Aset, mem_filter, mem_univ, true_and] at h
        · rw [h, mem_singleton] at hvH; exact (hv02 hvH.symm).elim
        · rw [h, mem_singleton] at hvH; exact (hv12 hvH.symm).elim
        · exact Or.inl (Or.inl (Or.inl h))
        · rw [h, mem_insert, mem_singleton] at hvH; rcases hvH with h' | h'; exact (hv02 h'.symm).elim; exact (hv12 h'.symm).elim
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro (((h | h) | h) | h) <;>
        · have hvH : v2 ∈ H K' T c δ := by rw [h]; simp
          exact (mem_filter.mp hvH).2
    have hU0_eq : (U K' c v0).card = S0.card + S01.card + S02.card + C3.card := by
      rw [hU_eq_0,
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          simp only [mem_union, S0, S01, S02, Aset, mem_filter, mem_univ, true_and] at hδ
          rcases hδ with (h | h) | h <;> (have hc' := congrArg card (h.symm.trans heq); simp [hv01, hv02, hcard3] at hc')),
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          simp only [mem_union, S0, S01, Aset, mem_filter, mem_univ, true_and] at hδ
          rcases hδ with h | h
          · have hc' := congrArg card (h.symm.trans heq); simp [hv02] at hc'
          · have hm : v2 ∈ ({v0, v1} : Finset (Fin n)) := by rw [← h, heq]; simp
            simp [hv02.symm, hv12.symm] at hm),
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          have hc' := congrArg card ((mem_filter.mp hδ).2.symm.trans heq); simp [hv01] at hc')]
    have hU1_eq : (U K' c v1).card = S1.card + S01.card + S12.card + C3.card := by
      rw [hU_eq_1,
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          simp only [mem_union, S1, S01, S12, Aset, mem_filter, mem_univ, true_and] at hδ
          rcases hδ with (h | h) | h <;> (have hc' := congrArg card (h.symm.trans heq); simp [hv01, hv12, hcard3] at hc')),
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          simp only [mem_union, S1, S01, Aset, mem_filter, mem_univ, true_and] at hδ
          rcases hδ with h | h
          · have hc' := congrArg card (h.symm.trans heq); simp [hv12] at hc'
          · have hm : v2 ∈ ({v0, v1} : Finset (Fin n)) := by rw [← h, heq]; simp
            simp [hv02.symm, hv12.symm] at hm),
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          have hc' := congrArg card ((mem_filter.mp hδ).2.symm.trans heq); simp [hv01] at hc')]
    have hU2_eq : (U K' c v2).card = S2.card + S02.card + S12.card + C3.card := by
      rw [hU_eq_2,
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          simp only [mem_union, S2, S02, S12, Aset, mem_filter, mem_univ, true_and] at hδ
          rcases hδ with (h | h) | h <;> (have hc' := congrArg card (h.symm.trans heq); simp [hv02, hv12, hcard3] at hc')),
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          simp only [mem_union, S2, S02, Aset, mem_filter, mem_univ, true_and] at hδ
          rcases hδ with h | h
          · have hc' := congrArg card (h.symm.trans heq); simp [hv12] at hc'
          · have hm : v1 ∈ ({v0, v2} : Finset (Fin n)) := by rw [← h, heq]; simp
            simp [hv01.symm, hv12] at hm),
        card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
          have hc' := congrArg card ((mem_filter.mp hδ).2.symm.trans heq); simp [hv02] at hc')]
    have hd0 : S0.card + S01.card + S02.card + C3.card ≤ 9 := by
      rw [← hU0_eq, U_card_eq hc v0]; exact deg_avoid_T_le_9 hTK hdeg10 hv0T
    have hd1 : S1.card + S01.card + S12.card + C3.card ≤ 9 := by
      rw [← hU1_eq, U_card_eq hc v1]; exact deg_avoid_T_le_9 hTK hdeg10 hv1T
    have hd2 : S2.card + S02.card + S12.card + C3.card ≤ 9 := by
      rw [← hU2_eq, U_card_eq hc v2]; exact deg_avoid_T_le_9 hTK hdeg10 hv2T
    have hall_univ : (univ : Finset (Fin 20)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
      ext δ; simp only [mem_univ, mem_union, true_iff]
      rcases hclass δ with h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hdisj_C3 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12) C3 :=
      hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, S0, S1, S2, S01, S02, S12, Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with ((((h | h) | h) | h) | h) | h <;>
        · have hc' := congrArg card (h.symm.trans heq); simp [hv01, hv02, hv12, hcard3] at hc'
    have hdisj_S12 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02) S12 :=
      hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, S0, S1, S2, S01, S02, Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with (((h | h) | h) | h) | h
        · have hc' := congrArg card (h.symm.trans heq); simp [hv12] at hc'
        · have hc' := congrArg card (h.symm.trans heq); simp [hv12] at hc'
        · have hc' := congrArg card (h.symm.trans heq); simp [hv12] at hc'
        · have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := by rw [← heq, h]; simp
          simp [hv01, hv02] at hm
        · have hm : v0 ∈ ({v1, v2} : Finset (Fin n)) := by rw [← heq, h]; simp
          simp [hv01, hv02] at hm
    have hdisj_S02 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01) S02 :=
      hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, S0, S1, S2, S01, Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with ((h | h) | h) | h
        · have hc' := congrArg card (h.symm.trans heq); simp [hv02] at hc'
        · have hc' := congrArg card (h.symm.trans heq); simp [hv02] at hc'
        · have hc' := congrArg card (h.symm.trans heq); simp [hv02] at hc'
        · have hm : v1 ∈ ({v0, v2} : Finset (Fin n)) := by rw [← heq, h]; simp
          simp [hv01.symm, hv12] at hm
    have hdisj_S01 : Disjoint (S0 ∪ S1 ∪ S2) S01 :=
      hd_all _ _ fun δ hδ heq => by
        simp only [mem_union, S0, S1, S2, Aset, mem_filter, mem_univ, true_and] at hδ
        rcases hδ with (h | h) | h <;>
        · have hc' := congrArg card (h.symm.trans heq); simp [hv01] at hc'
    have hdisj_S2 : Disjoint (S0 ∪ S1) S2 := by
      refine disjoint_left.mpr fun δ hδ h2 => ?_
      have heq : H K' T c δ = {v2} := (mem_filter.mp h2).2
      simp only [mem_union, S0, S1, Aset, mem_filter, mem_univ, true_and] at hδ
      rcases hδ with h | h
      · have hm : v0 ∈ ({v2} : Finset (Fin n)) := by rw [← heq, h]; exact mem_singleton_self v0
        exact hv02 (mem_singleton.mp hm)
      · have hm : v1 ∈ ({v2} : Finset (Fin n)) := by rw [← heq, h]; exact mem_singleton_self v1
        exact hv12 (mem_singleton.mp hm)
    have hdisj_S1 : Disjoint S0 S1 := by
      refine disjoint_left.mpr fun δ hδ h2 => ?_
      have heq : H K' T c δ = {v1} := (mem_filter.mp h2).2
      have h1 : H K' T c δ = {v0} := (mem_filter.mp hδ).2
      have hm : v0 ∈ ({v1} : Finset (Fin n)) := by rw [← heq, h1]; exact mem_singleton_self v0
      exact hv01 (mem_singleton.mp hm)
    have h20_eq : S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 20 := by
      have h20 : (univ : Finset (Fin 20)).card = 20 := by simp
      rw [hall_univ, card_union_of_disjoint hdisj_C3, card_union_of_disjoint hdisj_S12,
          card_union_of_disjoint hdisj_S02, card_union_of_disjoint hdisj_S01,
          card_union_of_disjoint hdisj_S2, card_union_of_disjoint hdisj_S1] at h20
      exact h20
    have hM_sum : ∑ δ : Fin 20, (M K' c δ).card = M_cap := by
      have hpw : ((univ : Finset (Fin 20)) : Set (Fin 20)).PairwiseDisjoint (fun δ => M K' c δ) := by
        intro δ₁ _ δ₂ _ hne; refine disjoint_left.mpr fun B h1 h2 => ?_
        obtain ⟨_, _, hc1⟩ := mem_filter.mp h1; obtain ⟨_, _, hc2⟩ := mem_filter.mp h2
        exact hne (hc1.symm.trans hc2)
      have hcov : univ.biUnion (fun δ => M K' c δ) = K' := by
        ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
        exact ⟨fun ⟨_, hBK', _, _⟩ => hBK', fun hBK' => ⟨c ⟨B, hBK'⟩, hBK', hBK', rfl⟩⟩
      rw [← card_biUnion hpw, hcov, hK'card]
    let D := ∑ v ∈ T, (K'.filter fun B => v ∈ B).card
    have hD_val : D = 40 - (S0.card + S1.card + S2.card) + C3.card := by
      have hsumT : D = (U K' c v0).card + (U K' c v1).card + (U K' c v2).card := by
        dsimp only [D]; rw [hT3, sum_insert (by simp [hv01, hv02]), sum_pair hv12,
          U_card_eq hc v0, U_card_eq hc v1, U_card_eq hc v2]; ring
      rw [hU0_eq, hU1_eq, hU2_eq] at hsumT; omega
    have hD_plus_3 : D + 3 = ∑ v ∈ T, (K.filter fun B => v ∈ B).card := by
      have hpt : ∀ v ∈ T, (K'.filter fun B => v ∈ B).card + 1 = (K.filter fun B => v ∈ B).card := by
        intro v hvT
        have heq : K'.filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
          ext B; simp only [K', mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
        have hpos : 0 < (K.filter fun B => v ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hvT⟩⟩
        omega
      calc D + 3 = (∑ v ∈ T, (K'.filter fun B => v ∈ B).card) + ∑ _v ∈ T, 1 := by
            rw [sum_const, smul_eq_mul, mul_one, unif T hTK]
        _ = ∑ v ∈ T, ((K'.filter fun B => v ∈ B).card + 1) := (sum_add_distrib).symm
        _ = ∑ v ∈ T, (K.filter fun B => v ∈ B).card := sum_congr rfl hpt
    obtain ⟨vstar, _, hvmax⟩ := exists_max_image (univ : Finset (Fin n)) (fun v => (K.filter fun B => v ∈ B).card) ⟨v0, mem_univ _⟩
    let Sstar := K.filter fun B => vstar ∈ B
    let m := Sstar.card
    have hm1 : 1 ≤ m := by
      have hpos : 0 < (K.filter fun B => v0 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0T⟩⟩
      have hle := hvmax v0 (mem_univ v0); change (K.filter fun B => v0 ∈ B).card ≤ m at hle; omega
    have hm2 : m ≤ 10 := hdeg10 vstar
    have hD_3m : D + 3 ≤ 3 * m := by
      rw [hD_plus_3]
      calc ∑ v ∈ T, (K.filter fun B => v ∈ B).card ≤ ∑ _v ∈ T, m := sum_le_sum fun v _ => hvmax v (mem_univ v)
        _ = 3 * m := by rw [sum_const, smul_eq_mul, unif T hTK]
    have hstar_bd : m * (D + 4) ≤ m * m + 3 * (M_cap + 1) := by
      have hstar_pw : (Sstar : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase vstar) := by
        intro B₁ hB₁ B₂ hB₂ hne
        refine disjoint_left.mpr fun w hw1 hw2 => ?_
        have hsub : ({vstar, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
        have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp hB₁).1 B₂ (mem_filter.mp hB₂).1 hne)
        rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
      have hstar_sub : Sstar.biUnion (fun B => B.erase vstar) ⊆ univ.erase vstar := by
        intro w hw; obtain ⟨B, _, hwB⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, mem_univ w⟩
      have hsum_all_deg : ∑ w : Fin n, (K.filter fun B => w ∈ B).card = 3 * (M_cap + 1) := by
        calc ∑ w : Fin n, (K.filter fun B => w ∈ B).card
            = ∑ w : Fin n, ∑ B ∈ K, if w ∈ B then 1 else 0 := sum_congr rfl fun w _ => by rw [card_filter]
          _ = ∑ B ∈ K, ∑ w : Fin n, if w ∈ B then 1 else 0 := sum_comm
          _ = ∑ B ∈ K, B.card := sum_congr rfl fun B _ => by rw [← card_filter]; simp
          _ = ∑ _B ∈ K, 3 := sum_congr rfl unif
          _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 3 * (M_cap + 1) := by rw [hKeq]
      have h1' : m * (D + 3) ≤ ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter fun A => w ∈ A).card := by
        calc m * (D + 3) = ∑ _B ∈ Sstar, (D + 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter fun A => w ∈ A).card :=
              sum_le_sum fun B hB => by rw [hD_plus_3]; exact hTmin B (mem_filter.mp hB).1
      have h2' : ∑ B ∈ Sstar, ∑ w ∈ B, (K.filter fun A => w ∈ A).card =
          m * m + ∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card := by
        have hpt : ∀ B ∈ Sstar, ∑ w ∈ B, (K.filter fun A => w ∈ A).card =
            m + ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card := fun B hB =>
          (add_sum_erase B (fun w => (K.filter fun A => w ∈ A).card) (mem_filter.mp hB).2).symm
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul]
      have h3' : (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card) + m ≤ 3 * (M_cap + 1) := by
        calc (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card) + m
            = (∑ w ∈ Sstar.biUnion (fun B => B.erase vstar), (K.filter fun A => w ∈ A).card) + m := by
              rw [sum_biUnion hstar_pw]
          _ ≤ (∑ w ∈ univ.erase vstar, (K.filter fun A => w ∈ A).card) + m :=
              Nat.add_le_add_right (sum_le_sum_of_subset hstar_sub) m
          _ = ∑ w : Fin n, (K.filter fun A => w ∈ A).card := by
              rw [Nat.add_comm]; exact add_sum_erase univ (fun w => (K.filter fun A => w ∈ A).card) (mem_univ vstar)
          _ = 3 * (M_cap + 1) := hsum_all_deg
      have hmul : m * (D + 4) = m * (D + 3) + m := by ring
      omega
    have hlb_S0 : ∀ δ ∈ S0, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 : 3 ≤ (M K' c δ).card := singleton_card_ge_3 hTK unif linear hdeg10 hfull hc hv01 hv02 hv12 hT3 hδ
      have hnot : δ ∉ U K' c v2 := fun hmem => by
        have h2 : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, hmem⟩
        rw [(mem_filter.mp hδ).2, mem_singleton] at h2; exact hv02 h2.symm
      have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hnot
      rw [(mem_filter.mp hδ).2, card_singleton] at h1m
      change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m; omega
    have hlb_S1 : ∀ δ ∈ S1, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 : 3 ≤ (M K' c δ).card := singleton_card_ge_3 hTK unif linear hdeg10 hfull hc hv01.symm hv12 hv02 (hT3.trans triple_swap12) hδ
      have hnot : δ ∉ U K' c v2 := fun hmem => by
        have h2 : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, hmem⟩
        rw [(mem_filter.mp hδ).2, mem_singleton] at h2; exact hv12 h2.symm
      have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hnot
      rw [(mem_filter.mp hδ).2, card_singleton] at h1m
      change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m; omega
    have hlb_S2 : ∀ δ ∈ S2, max 3 ((S1.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have h3 : 3 ≤ (M K' c δ).card := singleton_card_ge_3 hTK unif linear hdeg10 hfull hc hv02.symm hv12.symm hv01 (hT3.trans triple_rot2) hδ
      have hnot : δ ∉ U K' c v1 := fun hmem => by
        have h1 : v1 ∈ H K' T c δ := mem_filter.mpr ⟨hv1T, hmem⟩
        rw [(mem_filter.mp hδ).2, mem_singleton] at h1; exact hv12 h1
      have h1m := one_move_bound hTK unif linear hfull hc δ hv1T hnot
      rw [(mem_filter.mp hδ).2, card_singleton] at h1m
      change S1.card + 1 ≤ 3 * (M K' c δ).card at h1m; omega
    have hlb_S01 : ∀ δ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have hH := (mem_filter.mp hδ).2
      have h2 : 2 ≤ (M K' c δ).card := by
        have := H_card_le_M_card hTK linear (c := c) δ; rw [hH, card_pair hv01] at this; exact this
      have hnot : δ ∉ U K' c v2 := fun hmem => by
        have hv : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, hmem⟩
        rw [hH, mem_insert, mem_singleton] at hv; rcases hv with h | h; exact hv02 h.symm; exact hv12 h.symm
      have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hnot
      rw [hH, card_pair hv01] at h1m; change S2.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
    have hlb_S02 : ∀ δ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have hH := (mem_filter.mp hδ).2
      have h2 : 2 ≤ (M K' c δ).card := by
        have := H_card_le_M_card hTK linear (c := c) δ; rw [hH, card_pair hv02] at this; exact this
      have hnot : δ ∉ U K' c v1 := fun hmem => by
        have hv : v1 ∈ H K' T c δ := mem_filter.mpr ⟨hv1T, hmem⟩
        rw [hH, mem_insert, mem_singleton] at hv; rcases hv with h | h; exact hv01 h.symm; exact hv12 h
      have h1m := one_move_bound hTK unif linear hfull hc δ hv1T hnot
      rw [hH, card_pair hv02] at h1m; change S1.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
    have hlb_S12 : ∀ δ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M K' c δ).card := fun δ hδ => by
      have hH := (mem_filter.mp hδ).2
      have h2 : 2 ≤ (M K' c δ).card := by
        have := H_card_le_M_card hTK linear (c := c) δ; rw [hH, card_pair hv12] at this; exact this
      have hnot : δ ∉ U K' c v0 := fun hmem => by
        have hv : v0 ∈ H K' T c δ := mem_filter.mpr ⟨hv0T, hmem⟩
        rw [hH, mem_insert, mem_singleton] at hv; rcases hv with h | h; exact hv01 h; exact hv02 h
      have h1m := one_move_bound hTK unif linear hfull hc δ hv0T hnot
      rw [hH, card_pair hv12] at h1m; change S0.card + 2 ≤ 3 * (M K' c δ).card at h1m; omega
    have hlb_C3 : ∀ δ ∈ C3, 3 ≤ (M K' c δ).card := fun δ hδ => by
      have := H_card_le_M_card hTK linear (c := c) δ; rw [(mem_filter.mp hδ).2, hcard3] at this; exact this
    have hM_split : ∑ δ : Fin 20, (M K' c δ).card =
        (∑ δ ∈ S0, (M K' c δ).card) + (∑ δ ∈ S1, (M K' c δ).card) + (∑ δ ∈ S2, (M K' c δ).card) +
        (∑ δ ∈ S01, (M K' c δ).card) + (∑ δ ∈ S02, (M K' c δ).card) + (∑ δ ∈ S12, (M K' c δ).card) +
        (∑ δ ∈ C3, (M K' c δ).card) := by
      rw [hall_univ, sum_union hdisj_C3, sum_union hdisj_S12, sum_union hdisj_S02,
          sum_union hdisj_S01, sum_union hdisj_S2, sum_union hdisj_S1]
    have hlb_tot : S0.card * max 3 ((S2.card + 3) / 3) +
        S1.card * max 3 ((S2.card + 3) / 3) +
        S2.card * max 3 ((S1.card + 3) / 3) +
        S01.card * max 2 ((S2.card + 4) / 3) +
        S02.card * max 2 ((S1.card + 4) / 3) +
        S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card + 1 ≤ M_cap + 1 := by
      have s0 : S0.card * max 3 ((S2.card + 3) / 3) ≤ ∑ δ ∈ S0, (M K' c δ).card := by
        calc S0.card * max 3 ((S2.card + 3) / 3) = ∑ _δ ∈ S0, max 3 ((S2.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ δ ∈ S0, (M K' c δ).card := sum_le_sum hlb_S0
      have s1 : S1.card * max 3 ((S2.card + 3) / 3) ≤ ∑ δ ∈ S1, (M K' c δ).card := by
        calc S1.card * max 3 ((S2.card + 3) / 3) = ∑ _δ ∈ S1, max 3 ((S2.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ δ ∈ S1, (M K' c δ).card := sum_le_sum hlb_S1
      have s2 : S2.card * max 3 ((S1.card + 3) / 3) ≤ ∑ δ ∈ S2, (M K' c δ).card := by
        calc S2.card * max 3 ((S1.card + 3) / 3) = ∑ _δ ∈ S2, max 3 ((S1.card + 3) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ δ ∈ S2, (M K' c δ).card := sum_le_sum hlb_S2
      have s01 : S01.card * max 2 ((S2.card + 4) / 3) ≤ ∑ δ ∈ S01, (M K' c δ).card := by
        calc S01.card * max 2 ((S2.card + 4) / 3) = ∑ _δ ∈ S01, max 2 ((S2.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ δ ∈ S01, (M K' c δ).card := sum_le_sum hlb_S01
      have s02 : S02.card * max 2 ((S1.card + 4) / 3) ≤ ∑ δ ∈ S02, (M K' c δ).card := by
        calc S02.card * max 2 ((S1.card + 4) / 3) = ∑ _δ ∈ S02, max 2 ((S1.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ δ ∈ S02, (M K' c δ).card := sum_le_sum hlb_S02
      have s12 : S12.card * max 2 ((S0.card + 4) / 3) ≤ ∑ δ ∈ S12, (M K' c δ).card := by
        calc S12.card * max 2 ((S0.card + 4) / 3) = ∑ _δ ∈ S12, max 2 ((S0.card + 4) / 3) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ δ ∈ S12, (M K' c δ).card := sum_le_sum hlb_S12
      have sc3 : 3 * C3.card ≤ ∑ δ ∈ C3, (M K' c δ).card := by
        calc 3 * C3.card = ∑ _δ ∈ C3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ δ ∈ C3, (M K' c δ).card := sum_le_sum hlb_C3
      omega
    -- Case split: M_cap + 1 <= 58 vs M_cap + 1 = 59 vs M_cap + 1 = 60!
    by_cases h58 : M_cap + 1 ≤ 58
    · exact (checkN20_sound checkN20_58_ok ha01 ha12 h20_eq hd0 hd1 hd2 hm1 hm2
        (by rw [← hD_val]; exact hD_3m) (by rw [← hD_val]; exact hstar_bd.trans (by omega))
        (hlb_tot.trans h58)).1 (by omega)
    have hcases : (S0.card = 4 ∧ 5 ≤ S1.card ∧ 6 ≤ S2.card ∧ 1 ≤ S12.card ∧ S12.card ≤ 2) ∨
        (S0.card = 3 ∧ 6 ≤ S1.card ∧ 7 ≤ S2.card ∧ S12.card = 1 ∧
         S1.card + S01.card + S12.card + C3.card = 9 ∧ S2.card + S02.card + S12.card + C3.card = 9) := by
      by_cases h59 : M_cap + 1 = 59
      · have hres := (checkN20_sound checkN20_59_ok ha01 ha12 h20_eq hd0 hd1 hd2 hm1 hm2
          (by rw [← hD_val]; exact hD_3m) (by rw [← hD_val, ← h59]; exact hstar_bd)
          (by rw [← h59]; exact hlb_tot)).2.1 rfl
        exact Or.inl ⟨hres.1, hres.2.1, hres.2.2.1, by omega, by omega⟩
      · have h60 : M_cap + 1 = 60 := by omega
        exact (checkN20_sound checkN20_60_ok ha01 ha12 h20_eq hd0 hd1 hd2 hm1 hm2
          (by rw [← hD_val]; exact hD_3m) (by rw [← hD_val, ← h60]; exact hstar_bd)
          (by rw [← h60]; exact hlb_tot)).2.2 rfl
    -- In BOTH cases: every δ ∉ S12 has 3 ≤ (M δ).card, and some γ ∈ S12 has (M γ).card = 2!
    have ha1_ge5 : 5 ≤ S1.card := by rcases hcases with h | h <;> omega
    have ha2_ge6 : 6 ≤ S2.card := by rcases hcases with h | h <;> omega
    have hge3_notS12 : ∀ δ : Fin 20, δ ∉ S12 → 3 ≤ (M K' c δ).card := by
      intro δ hnot
      rcases hclass δ with h | h | h | h | h | h | h
      · have := hlb_S0 δ h; omega
      · have := hlb_S1 δ h; omega
      · have := hlb_S2 δ h; omega
      · have := hlb_S01 δ h; omega
      · have := hlb_S02 δ h; omega
      · exact (hnot h).elim
      · exact hlb_C3 δ h
    let S12_two := S12.filter fun δ => (M K' c δ).card = 2
    have hge3_notTwo : ∀ δ : Fin 20, δ ∉ S12_two → 3 ≤ (M K' c δ).card := by
      intro δ hnot
      by_cases h12 : δ ∈ S12
      · have h2 := hlb_S12 δ h12
        have hne2 : (M K' c δ).card ≠ 2 := fun heq => hnot (mem_filter.mpr ⟨h12, heq⟩)
        omega
      · exact hge3_notS12 δ h12
    have hTwo_ne : S12_two.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hge60 : 60 ≤ ∑ δ : Fin 20, (M K' c δ).card := by
        calc 60 = ∑ _δ : Fin 20, 3 := by simp
          _ ≤ ∑ δ : Fin 20, (M K' c δ).card := sum_le_sum fun δ _ => hge3_notTwo δ (by rw [hemp]; simp)
      omega
    obtain ⟨γ, hγTwo⟩ := hTwo_ne
    have hγ_S12 : γ ∈ S12 := (mem_filter.mp hγTwo).1
    have hMγ_eq2 : (M K' c γ).card = 2 := (mem_filter.mp hγTwo).2
    have hHγ : H K' T c γ = {v1, v2} := (mem_filter.mp hγ_S12).2
    have hv1H : v1 ∈ H K' T c γ := by rw [hHγ]; simp
    have hv2H : v2 ∈ H K' T c γ := by rw [hHγ]; simp
    obtain ⟨Bj, hv1Bj, hcBj⟩ := (mem_filter.mp (mem_filter.mp hv1H).2).2
    obtain ⟨Bk, hv2Bk, hcBk⟩ := (mem_filter.mp (mem_filter.mp hv2H).2).2
    have hBj_ne_Bk : Bj ≠ Bk := by
      intro heq
      have hsub : ({v1, v2} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hv1Bj, hv1T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hv2Bk, hv2T⟩))
      have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
      rw [card_pair hv12] at hle; omega
    have hMγ_eq : M K' c γ = {Bj.1, Bk.1} := by
      have hsub : ({Bj.1, Bk.1} : Finset (Finset (Fin n))) ⊆ M K' c γ :=
        insert_subset (mem_filter.mpr ⟨Bj.2, Bj.2, hcBj⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bk.2, Bk.2, hcBk⟩))
      have h2 : ({Bj.1, Bk.1} : Finset (Finset (Fin n))).card = 2 :=
        card_pair (fun h => hBj_ne_Bk (Subtype.ext h))
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    rcases hcases with ⟨ha0_4, ha1_5, ha2_6, _, hx12_le2⟩ | ⟨ha0_3, _, _, _, hd1_eq9, hd2_eq9⟩
    · -- Case `a0 = 4`: apply `two_blocker_boost_of_drop` on BOTH sides `(Bj, Bk)` and `(Bk, Bj)`!
      obtain ⟨α1, hα1S0, hα1hit, hboost1⟩ := two_blocker_boost_of_drop hTK unif linear hdeg10 hdrop hfull hc
        hv01 hv02 hv12 hT3 hBj_ne_Bk hcBj hcBk hv1Bj hv2Bk hMγ_eq ha0_4
      obtain ⟨α2, hα2S0, hα2hit, hboost2⟩ := two_blocker_boost_of_drop hTK unif linear hdeg10 hdrop hfull hc
        hv02 hv01 hv12.symm (hT3.trans triple_swap23) hBj_ne_Bk.symm hcBk hcBj hv2Bk hv1Bj
        (hMγ_eq.trans pair_swap) ha0_4
      have hα1_ge4 : 4 ≤ (M K' c α1).card := by
        change S1.card + 6 ≤ 3 * (M K' c α1).card at hboost1; omega
      have hα2_ge4 : 4 ≤ (M K' c α2).card := by
        change S2.card + 6 ≤ 3 * (M K' c α2).card at hboost2; omega
      -- Prove `α1 ≠ α2` (because `α1` hits `P = Bj \ {v1}` and `α2` hits `Q = Bk \ {v2}` via unique v0-blockers, and a0 = 4 forces bijection!)
      have hα1_ne_α2 : α1 ≠ α2 := by
        intro heq
        subst heq
        obtain ⟨E1, hE1M, hv0E1, p, hp⟩ := hα1hit
        obtain ⟨E2, hE2M, hv0E2, q, hq⟩ := hα2hit
        obtain ⟨hE1K', _, hcE1⟩ := mem_filter.mp hE1M
        obtain ⟨hE2K', _, hcE2⟩ := mem_filter.mp hE2M
        have hEeq : E1 = E2 := by
          by_contra hne
          exact hc ⟨E1, hE1K'⟩ ⟨E2, hE2K'⟩ (fun e => hne (congrArg Subtype.val e))
            ⟨v0, mem_inter.mpr ⟨hv0E1, hv0E2⟩⟩ (hcE1.trans hcE2.symm)
        subst hEeq
        -- Now E1 = {v0, p, q} with p ∈ Bj.1 \ {v1}, q ∈ Bk.1 \ {v2}, so EVERY OTHER α ∈ S0.erase α1 hits (P ∪ Q) \ {p, q} (size 2)!
        -- Wait: S0.erase α1 has size 3, and (P ∪ Q) \ {p, q} has size 2 -> PIGEONHOLE CONTRADICTION!
        let P := Bj.1.erase v1
        let Q := Bk.1.erase v2
        have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := disjoint_left.mpr fun w hw1 hw2 =>
          hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
        have hPQ_disj : Disjoint P Q := hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)
        have hPQ_card : (P ∪ Q).card = 4 := by
          rw [card_union_of_disjoint hPQ_disj, card_erase_of_mem hv1Bj, card_erase_of_mem hv2Bk,
              unif Bj.1 (erase_subset _ _ Bj.2), unif Bk.1 (erase_subset _ _ Bk.2)]
        have hpPQ : p ∈ P ∪ Q := mem_union_left _ (mem_inter.mp hp).2
        have hqPQ : q ∈ P ∪ Q := mem_union_right _ (mem_inter.mp hq).2
        have hpq_ne : p ≠ q := fun h => disjoint_left.mp hPQ_disj (mem_inter.mp hp).2 (h ▸ (mem_inter.mp hq).2)
        let Rem := (P ∪ Q).erase p |>.erase q
        have hRem_card : Rem.card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hpq_ne.symm, hqPQ⟩), card_erase_of_mem hpPQ, hPQ_card]
        have hγ_not_Uv0 : γ ∉ U K' c v0 := fun hmem => by
          have hv0H : v0 ∈ H K' T c γ := mem_filter.mpr ⟨hv0T, hmem⟩
          rw [hHγ, mem_insert, mem_singleton] at hv0H
          rcases hv0H with h | h; exact hv01 h; exact hv02 h
        have hex_rem : ∀ α : {x // x ∈ S0.erase α1}, ∃ B : {A // A ∈ K'},
            c B = α.1 ∧ v0 ∈ B.1 ∧ ∃ w ∈ Rem, w ∈ B.1 := by
          intro α
          have hαS0 : α.1 ∈ S0 := (mem_erase.mp α.2).2
          have hαne : α.1 ≠ α1 := (mem_erase.mp α.2).1
          have hHα : H K' T c α.1 = {v0} := (mem_filter.mp hαS0).2
          have hv0H : v0 ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self v0
          obtain ⟨B, hv0B, hcB⟩ := (mem_filter.mp (mem_filter.mp hv0H).2).2
          have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
            intro E hcE ⟨u, hu⟩
            have huH : u ∈ H K' T c α.1 := mem_filter.mpr
              ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
            rw [hHα, mem_singleton] at huH
            by_contra hne
            exact hc E B hne ⟨v0, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hv0B⟩⟩ (hcE.trans hcB.symm)
          have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
            no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨v0, mem_inter.mpr ⟨hv0T, hv0B⟩⟩, hBuniq, γ, hfree⟩
          push Not at hnf
          obtain ⟨E, hcE, hnd⟩ := hnf
          obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
          have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
          rw [hMγ_eq, mem_insert, mem_singleton] at hEM
          have hw_notT : w ∉ T := fun hwT => by
            have hwv0 : w ≠ v0 := fun h => hγ_not_Uv0 (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
            have hsub : ({v0, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
              insert_subset (mem_inter.mpr ⟨hv0B, hv0T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
            have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
            rw [card_pair hwv0.symm] at hle; omega
          have hwPQ' : w ∈ P ∪ Q := by
            rcases hEM with hEq | hEq
            · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hv1T), hEq ▸ hwE⟩)
            · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hv2T), hEq ▸ hwE⟩)
          have hBneE1 : B.1 ≠ E1 := fun h => by
            have hBeq : B = ⟨E1, hE1K'⟩ := Subtype.ext h
            exact hαne (hcB.symm.trans (hBeq ▸ hcE1))
          have hwp : w ≠ p := fun h => by
            have hpv0 : p ≠ v0 := fun e => by
              have hsub : ({v1, v0} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
                insert_subset (mem_inter.mpr ⟨hv1Bj, hv1T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ (mem_erase.mp (mem_inter.mp hp).2).2, hv0T⟩))
              have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
              rw [card_pair hv01.symm] at hle; omega
            have hsub : ({v0, p} : Finset (Fin n)) ⊆ B.1 ∩ E1 :=
              insert_subset (mem_inter.mpr ⟨hv0B, hv0E1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hwB, (mem_inter.mp hp).1⟩))
            have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) E1 (erase_subset _ _ hE1K') hBneE1)
            rw [card_pair hpv0.symm] at hle; omega
          have hwq : w ≠ q := fun h => by
            have hqv0 : q ≠ v0 := fun e => by
              have hsub : ({v2, v0} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
                insert_subset (mem_inter.mpr ⟨hv2Bk, hv2T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨e ▸ (mem_erase.mp (mem_inter.mp hq).2).2, hv0T⟩))
              have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
              rw [card_pair hv02.symm] at hle; omega
            have hsub : ({v0, q} : Finset (Fin n)) ⊆ B.1 ∩ E1 :=
              insert_subset (mem_inter.mpr ⟨hv0B, hv0E1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hwB, (mem_inter.mp hq).1⟩))
            have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) E1 (erase_subset _ _ hE1K') hBneE1)
            rw [card_pair hqv0.symm] at hle; omega
          exact ⟨B, hcB, hv0B, w, mem_erase.mpr ⟨hwq, mem_erase.mpr ⟨hwp, hwPQ'⟩⟩, hwB⟩
        choose B_r hBrc hBrv0 w_r hwRem hwBr using hex_rem
        have hrinj : Function.Injective (fun α : {x // x ∈ S0.erase α1} => (⟨w_r α, hwRem α⟩ : {x // x ∈ Rem})) := by
          intro αa αb heq; by_contra hne
          have hweq : w_r αa = w_r αb := congrArg Subtype.val heq
          have hBne : (B_r αa).1 ≠ (B_r αb).1 := fun e => by
            have hBeq : B_r αa = B_r αb := Subtype.ext e
            exact hne (Subtype.ext ((hBrc αa).symm.trans (hBeq ▸ hBrc αb)))
          have hwv0 : w_r αa ≠ v0 := fun h => by
            have hwPQ' : w_r αa ∈ P ∪ Q := erase_subset _ _ (erase_subset _ _ (hwRem αa))
            rcases mem_union.mp hwPQ' with hp' | hq'
            · have hsub : ({v1, v0} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
                insert_subset (mem_inter.mpr ⟨hv1Bj, hv1T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hp').2, hv0T⟩))
              have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
              rw [card_pair hv01.symm] at hle; omega
            · have hsub : ({v2, v0} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
                insert_subset (mem_inter.mpr ⟨hv2Bk, hv2T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hq').2, hv0T⟩))
              have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
              rw [card_pair hv02.symm] at hle; omega
          have hsub : ({v0, w_r αa} : Finset (Fin n)) ⊆ (B_r αa).1 ∩ (B_r αb).1 :=
            insert_subset (mem_inter.mpr ⟨hBrv0 αa, hBrv0 αb⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwBr αa, hweq ▸ hwBr αb⟩))
          have hle := (card_le_card hsub).trans
            (linear (B_r αa).1 (erase_subset _ _ (B_r αa).2) (B_r αb).1 (erase_subset _ _ (B_r αb).2) hBne)
          rw [card_pair hwv0.symm] at hle; omega
        have hle := Fintype.card_le_of_injective _ hrinj
        simp only [Fintype.card_coe] at hle
        rw [card_erase_of_mem hα1S0, ha0_4, hRem_card] at hle; omega
      -- Now sum |M δ| over Fin 20 = S12_two ∪ {α1, α2} ∪ Rest >= 2*|S12_two| + 8 + 3*(18 - |S12_two|) = 62 - |S12_two| >= 60 > 59!
      have hα1_notTwo : α1 ∉ S12_two := fun h => by
        have h12 : α1 ∈ S12 := (mem_filter.mp h).1
        have heq := (mem_filter.mp hα1S0).2.symm.trans (mem_filter.mp h12).2
        have hc' := congrArg card heq; rw [card_singleton, card_pair hv12] at hc'; omega
      have hα2_notTwo : α2 ∉ S12_two := fun h => by
        have h12 : α2 ∈ S12 := (mem_filter.mp h).1
        have heq := (mem_filter.mp hα2S0).2.symm.trans (mem_filter.mp h12).2
        have hc' := congrArg card heq; rw [card_singleton, card_pair hv12] at hc'; omega
      have hTwo_le2 : S12_two.card ≤ 2 := (card_le_card (filter_subset _ _)).trans hx12_le2
      let Big := ({α1, α2} : Finset (Fin 20))
      have hBig_card : Big.card = 2 := card_pair hα1_ne_α2
      have hDisj_TB : Disjoint S12_two Big := disjoint_right.mpr fun δ hδ => by
        simp only [Big, mem_insert, mem_singleton] at hδ
        rcases hδ with rfl | rfl; exact hα1_notTwo; exact hα2_notTwo
      let Other := (univ : Finset (Fin 20)) \ (S12_two ∪ Big)
      have hPart : (univ : Finset (Fin 20)) = (S12_two ∪ Big) ∪ Other := (union_sdiff_of_subset (subset_univ _)).symm
      have hOther_card : Other.card = 18 - S12_two.card := by
        dsimp only [Other]
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_union_of_disjoint hDisj_TB, hBig_card]
        omega
      have hsum_ge60 : 62 - S12_two.card ≤ ∑ δ : Fin 20, (M K' c δ).card := by
        rw [hPart, sum_union disjoint_sdiff_self_right, sum_union hDisj_TB]
        have hsT : 2 * S12_two.card ≤ ∑ δ ∈ S12_two, (M K' c δ).card := by
          calc 2 * S12_two.card = ∑ _δ ∈ S12_two, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ δ ∈ S12_two, (M K' c δ).card := sum_le_sum fun δ hδ => by rw [(mem_filter.mp hδ).2]
        have hsB : 8 ≤ ∑ δ ∈ Big, (M K' c δ).card := by
          dsimp only [Big]; rw [sum_pair hα1_ne_α2]; omega
        have hsO : 3 * Other.card ≤ ∑ δ ∈ Other, (M K' c δ).card := by
          calc 3 * Other.card = ∑ _δ ∈ Other, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ δ ∈ Other, (M K' c δ).card := sum_le_sum fun δ hδ =>
                hge3_notTwo δ (fun h => (mem_sdiff.mp hδ).2 (mem_union_left _ h))
        omega
      omega
    · -- Case `a0 = 3` (with `d1 = 9`, `d2 = 9`): 4-line `hTmin` + `hdrop` contradiction!
      have hdeg_v1 : (K.filter fun B => v1 ∈ B).card = 10 := by
        have heq : K'.filter (fun B => v1 ∈ B) = (K.filter fun B => v1 ∈ B).erase T := by
          ext B; simp only [K', mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        have h9 : (K'.filter fun B => v1 ∈ B).card = 9 := by rw [← U_card_eq hc v1, hU1_eq]; exact hd1_eq9
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv1T⟩)] at h9
        have := hdeg10 v1; omega
      have hdeg_v2 : (K.filter fun B => v2 ∈ B).card = 10 := by
        have heq : K'.filter (fun B => v2 ∈ B) = (K.filter fun B => v2 ∈ B).erase T := by
          ext B; simp only [K', mem_filter, mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        have h9 : (K'.filter fun B => v2 ∈ B).card = 9 := by rw [← U_card_eq hc v2, hU2_eq]; exact hd2_eq9
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hv2T⟩)] at h9
        have := hdeg10 v2; omega
      have hTdeg : ∑ v ∈ T, (K.filter fun A => v ∈ A).card = (K.filter fun A => v0 ∈ A).card + 20 := by
        have hv0_not : v0 ∉ ({v1, v2} : Finset (Fin n)) := fun h => by
          rw [mem_insert, mem_singleton] at h; rcases h with rfl | rfl; exact hv01 rfl; exact hv02 rfl
        rw [hT3, sum_insert hv0_not, sum_pair hv12, hdeg_v1, hdeg_v2]
      -- Every vertex `w ≠ v0` appearing in a triple of `K` with `v0` has `deg_K(w) = 10`!
      have hdeg10_of_v0_pair : ∀ (B : Finset (Fin n)), B ∈ K → v0 ∈ B → ∀ w ∈ B, w ≠ v0 →
          (K.filter fun A => w ∈ A).card = 10 := by
        intro B hBK hv0B w hwB hwv0
        have hmin := hTmin B hBK
        rw [hTdeg] at hmin
        have hB2 : (B.erase v0).card = 2 := by rw [card_erase_of_mem hv0B, unif B hBK]
        have hwEr : w ∈ B.erase v0 := mem_erase.mpr ⟨hwv0, hwB⟩
        obtain ⟨z, hzEq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hwEr, hB2] : ((B.erase v0).erase w).card = 1)
        have hsumB : ∑ v ∈ B, (K.filter fun A => v ∈ A).card =
            (K.filter fun A => v0 ∈ A).card + (K.filter fun A => w ∈ A).card + (K.filter fun A => z ∈ A).card := by
          rw [← add_sum_erase B _ hv0B, ← add_sum_erase (B.erase v0) _ hwEr, hzEq, sum_singleton]; ring
        have hz10 := hdeg10 z
        have hw10 := hdeg10 w
        omega
      -- By `hdrop`, Bj has a vertex p0 ∈ P with deg_K(p0) ≤ 9, and Bk has a vertex q0 ∈ Q with deg_K(q0) ≤ 9!
      obtain ⟨p0, hp0Bj, hp0deg9⟩ := hdrop Bj.1 (erase_subset _ _ Bj.2)
      obtain ⟨q0, hq0Bk, hq0deg9⟩ := hdrop Bk.1 (erase_subset _ _ Bk.2)
      have hp0_ne_v1 : p0 ≠ v1 := fun h => by rw [h, hdeg_v1] at hp0deg9; omega
      have hq0_ne_v2 : q0 ≠ v2 := fun h => by rw [h, hdeg_v2] at hq0deg9; omega
      let P := Bj.1.erase v1
      let Q := Bk.1.erase v2
      have hp0P : p0 ∈ P := mem_erase.mpr ⟨hp0_ne_v1, hp0Bj⟩
      have hq0Q : q0 ∈ Q := mem_erase.mpr ⟨hq0_ne_v2, hq0Bk⟩
      have hBj_disj_Bk : Disjoint Bj.1 Bk.1 := disjoint_left.mpr fun w hw1 hw2 =>
        hc Bj Bk hBj_ne_Bk ⟨w, mem_inter.mpr ⟨hw1, hw2⟩⟩ (hcBj.trans hcBk.symm)
      have hPQ_disj : Disjoint P Q := hBj_disj_Bk.mono (erase_subset _ _) (erase_subset _ _)
      have hp0_ne_q0 : p0 ≠ q0 := fun h => disjoint_left.mp hPQ_disj hp0P (h ▸ hq0Q)
      have hPQ_card : (P ∪ Q).card = 4 := by
        rw [card_union_of_disjoint hPQ_disj, card_erase_of_mem hv1Bj, card_erase_of_mem hv2Bk,
            unif Bj.1 (erase_subset _ _ Bj.2), unif Bk.1 (erase_subset _ _ Bk.2)]
      let Good := ((P ∪ Q).erase p0).erase q0
      have hGood_card : Good.card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hp0_ne_q0.symm, mem_union_right _ hq0Q⟩),
            card_erase_of_mem (mem_union_left _ hp0P), hPQ_card]
      have hγ_not_Uv0 : γ ∉ U K' c v0 := fun hmem => by
        have hv0H : v0 ∈ H K' T c γ := mem_filter.mpr ⟨hv0T, hmem⟩
        rw [hHγ, mem_insert, mem_singleton] at hv0H
        rcases hv0H with h | h; exact hv01 h; exact hv02 h
      -- Every α ∈ S0 (size 3) hits P ∪ Q at a vertex w of deg_K(w) = 10, hence w ∈ Good (size 2) -> PIGEONHOLE CONTRADICTION!
      have hex_good : ∀ α : {x // x ∈ S0}, ∃ B : {A // A ∈ K'},
          c B = α.1 ∧ v0 ∈ B.1 ∧ ∃ w ∈ Good, w ∈ B.1 := by
        intro α
        have hHα : H K' T c α.1 = {v0} := (mem_filter.mp α.2).2
        have hv0H : v0 ∈ H K' T c α.1 := by rw [hHα]; exact mem_singleton_self v0
        obtain ⟨B, hv0B, hcB⟩ := (mem_filter.mp (mem_filter.mp hv0H).2).2
        have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
          intro E hcE ⟨u, hu⟩
          have huH : u ∈ H K' T c α.1 := mem_filter.mpr
            ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
          rw [hHα, mem_singleton] at huH
          by_contra hne
          exact hc E B hne ⟨v0, mem_inter.mpr ⟨huH ▸ (mem_inter.mp hu).2, hv0B⟩⟩ (hcE.trans hcB.symm)
        have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
          no_one_move_of_uncolorable unif hfull hc ⟨α.1, B, hcB, ⟨v0, mem_inter.mpr ⟨hv0T, hv0B⟩⟩, hBuniq, γ, hfree⟩
        push Not at hnf
        obtain ⟨E, hcE, hnd⟩ := hnf
        obtain ⟨w, hwB, hwE⟩ := not_disjoint_iff.mp hnd
        have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
        rw [hMγ_eq, mem_insert, mem_singleton] at hEM
        have hwv0 : w ≠ v0 := fun h => hγ_not_Uv0 (mem_filter.mpr ⟨mem_univ _, E, h ▸ hwE, hcE⟩)
        have hw_notT : w ∉ T := fun hwT => by
          have hsub : ({v0, w} : Finset (Fin n)) ⊆ B.1 ∩ T :=
            insert_subset (mem_inter.mpr ⟨hv0B, hv0T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB, hwT⟩))
          have hle := (card_le_card hsub).trans (linear B.1 (erase_subset _ _ B.2) T hTK (mem_erase.mp B.2).1)
          rw [card_pair hwv0.symm] at hle; omega
        have hwPQ' : w ∈ P ∪ Q := by
          rcases hEM with hEq | hEq
          · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hv1T), hEq ▸ hwE⟩)
          · exact mem_union_right _ (mem_erase.mpr ⟨fun h => hw_notT (h ▸ hv2T), hEq ▸ hwE⟩)
        have hw10 : (K.filter fun A => w ∈ A).card = 10 :=
          hdeg10_of_v0_pair B.1 (erase_subset _ _ B.2) hv0B w hwB hwv0
        have hwp0 : w ≠ p0 := fun h => by rw [h] at hw10; omega
        have hwq0 : w ≠ q0 := fun h => by rw [h] at hw10; omega
        exact ⟨B, hcB, hv0B, w, mem_erase.mpr ⟨hwq0, mem_erase.mpr ⟨hwp0, hwPQ'⟩⟩, hwB⟩
      choose B_g hBgc hBgv0 w_g hwG hwBg using hex_good
      have hginj : Function.Injective (fun α : {x // x ∈ S0} => (⟨w_g α, hwG α⟩ : {x // x ∈ Good})) := by
        intro αa αb heq; by_contra hne
        have hweq : w_g αa = w_g αb := congrArg Subtype.val heq
        have hBne : (B_g αa).1 ≠ (B_g αb).1 := fun e => by
          have hBeq : B_g αa = B_g αb := Subtype.ext e
          exact hne (Subtype.ext ((hBgc αa).symm.trans (hBeq ▸ hBgc αb)))
        have hwv0 : w_g αa ≠ v0 := fun h => by
          have hwPQ' : w_g αa ∈ P ∪ Q := erase_subset _ _ (erase_subset _ _ (hwG αa))
          rcases mem_union.mp hwPQ' with hp' | hq'
          · have hsub : ({v1, v0} : Finset (Fin n)) ⊆ Bj.1 ∩ T :=
              insert_subset (mem_inter.mpr ⟨hv1Bj, hv1T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hp').2, hv0T⟩))
            have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
            rw [card_pair hv01.symm] at hle; omega
          · have hsub : ({v2, v0} : Finset (Fin n)) ⊆ Bk.1 ∩ T :=
              insert_subset (mem_inter.mpr ⟨hv2Bk, hv2T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_erase.mp hq').2, hv0T⟩))
            have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
            rw [card_pair hv02.symm] at hle; omega
        have hsub : ({v0, w_g αa} : Finset (Fin n)) ⊆ (B_g αa).1 ∩ (B_g αb).1 :=
          insert_subset (mem_inter.mpr ⟨hBgv0 αa, hBgv0 αb⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwBg αa, hweq ▸ hwBg αb⟩))
        have hle := (card_le_card hsub).trans
          (linear (B_g αa).1 (erase_subset _ _ (B_g αa).2) (B_g αb).1 (erase_subset _ _ (B_g αb).2) hBne)
        rw [card_pair hwv0.symm] at hle; omega
      have hle := Fintype.card_le_of_injective _ hginj
      simp only [Fintype.card_coe] at hle
      rw [ha0_3, hGood_card] at hle; omega

private lemma vertex_deg_le_10_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin 21) : (K.filter fun B => v ∈ B).card ≤ 10 := by
  have h1 := MaximalPeelUPlus.deg_le_div_in_subset (by omega : 2 ≤ 3) unif (fun _ _ => subset_univ _) linear v
  rw [card_univ, Fintype.card_fin] at h1; omega

private lemma exists_maximal_m4_n21 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h64 : 64 ≤ K.card) :
    ∃ M : Finset (Finset (Fin 21)),
      ((M ⊆ K ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
       ∀ A ∈ K \ M, ∃ E ∈ M, (A ∩ E).Nonempty) ∧ 4 ≤ M.card := by
  obtain ⟨A₁, hA₁K, m₁, hm₁1, hm₁2, _, hD₁m, _, hstar₁⟩ :=
    E19Wave7Finite.exists_min_hitCount_star (by omega : 2 ≤ 3) (U := univ) (card_pos.mp (by omega))
      (fun _ _ => subset_univ _) unif linear
  have hm₁10 : m₁ ≤ 10 := by rw [card_univ, Fintype.card_fin] at hm₁2; omega
  have hdisj₁ := E19Wave7Finite.card_disjoint_add_hitCount hA₁K (card_pos.mp (by rw [unif A₁ hA₁K]; omega))
  let K₁ := K.filter (fun B => Disjoint A₁ B)
  have hK₁_ge38 : 38 ≤ K₁.card := by
    have hhit_le : ((K.erase A₁).filter (fun B => (A₁ ∩ B).Nonempty)).card + 39 ≤ K.card := by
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
  have hK₂_ge19 : 19 ≤ K₂.card := by
    have hhit_le : ((K₁.erase A₂).filter (fun B => (A₂ ∩ B).Nonempty)).card + 20 ≤ K₁.card := by
      interval_cases m₂ <;> omega
    dsimp only [K₂]; omega
  let U₂ := U₁ \ A₂
  have hU₂_card : U₂.card = 15 := by
    rw [card_sdiff_of_subset (hK₁_subU₁ A₂ hA₂K₁), hU₁_card, unif A₂ (mem_filter.mp hA₂K₁).1]
  have hex2 : ∃ B ∈ K₂, ∃ C ∈ K₂, Disjoint B C := by
    by_contra hno2
    have hint : ∀ B ∈ K₂, ∀ C ∈ K₂, (B ∩ C).Nonempty := fun B hB C hC => by
      rw [← not_disjoint_iff_nonempty_inter]; intro hd; exact hno2 ⟨B, hB, C, hC, hd⟩
    have hle := MaximalPeelUPlus.pairwise_intersecting_card_le (by omega : 2 ≤ 3)
      (W := U₂) (fun B hB => unif B (mem_filter.mp (mem_filter.mp hB).1).1)
      (fun B hB x hx => mem_sdiff.mpr ⟨hK₁_subU₁ B (mem_filter.mp hB).1 hx,
        fun hxA => disjoint_left.mp (mem_filter.mp hB).2 hxA hx⟩)
      (fun B₁ h1 B₂ h2 => linear B₁ (mem_filter.mp (mem_filter.mp h1).1).1 B₂ (mem_filter.mp (mem_filter.mp h2).1).1)
      hint
    rw [hU₂_card] at hle; change K₂.card ≤ max 7 ((15 - 1) / 2) at hle; omega
  obtain ⟨B, hBK₂, C, hCK₂, hBC⟩ := hex2
  have hA₂K := (mem_filter.mp hA₂K₁).1; have hA₁A₂ := (mem_filter.mp hA₂K₁).2
  have hBK₁ := (mem_filter.mp hBK₂).1; have hA₂B := (mem_filter.mp hBK₂).2
  have hBK := (mem_filter.mp hBK₁).1; have hA₁B := (mem_filter.mp hBK₁).2
  have hCK₁ := (mem_filter.mp hCK₂).1; have hA₂C := (mem_filter.mp hCK₂).2
  have hCK := (mem_filter.mp hCK₁).1; have hA₁C := (mem_filter.mp hCK₁).2
  have hne_of_disj : ∀ X Y : Finset (Fin 21), X ∈ K → Disjoint X Y → X ≠ Y := fun X Y hX hd e => by
    have : X = ∅ := disjoint_self.mp (e ▸ hd); have hc := unif X hX; rw [this] at hc; simp at hc
  let M₀ : Finset (Finset (Fin 21)) := {A₁, A₂, B, C}
  have hM₀_card : M₀.card = 4 := by
    dsimp only [M₀]
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [hne_of_disj B C hBK hBC]
    · simp [hne_of_disj A₂ B hA₂K hA₂B, hne_of_disj A₂ C hA₂K hA₂C]
    · simp [hne_of_disj A₁ A₂ hA₁K hA₁A₂, hne_of_disj A₁ B hA₁K hA₁B, hne_of_disj A₁ C hA₁K hA₁C]
  have hM₀ : M₀ ⊆ K ∧ ∀ X ∈ M₀, ∀ Y ∈ M₀, X ≠ Y → Disjoint X Y := by
    refine ⟨insert_subset hA₁K (insert_subset hA₂K (insert_subset hBK (singleton_subset_iff.mpr hCK))), ?_⟩
    intro X hX Y hY hne
    simp only [M₀, mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hA₁A₂
    · exact hA₁B
    · exact hA₁C
    · exact hA₁A₂.symm
    · exact (hne rfl).elim
    · exact hA₂B
    · exact hA₂C
    · exact hA₁B.symm
    · exact hA₂B.symm
    · exact (hne rfl).elim
    · exact hBC
    · exact hA₁C.symm
    · exact hA₂C.symm
    · exact hBC.symm
    · exact (hne rfl).elim
  obtain ⟨M, hMmax, hsub⟩ := MaximalPeelUPlus.exists_maximal_matching_superset K (K.card - 4) M₀
    (by rw [hM₀_card]) hM₀
  exact ⟨M, hMmax, hM₀_card ▸ card_le_card hsub⟩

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
  have hcol20 := close_k20_le60_of_drop 60 (K \ M) le_rfl hrem60
    (fun A hA => unif A (sdiff_subset hA))
    (fun A hA B hB => linear A (sdiff_subset hA) B (sdiff_subset hB))
    hdeg10 hdrop
  exact MaximalPeelUPlus.isColorable_of_peel_matching hM.1 hcol20

private theorem close_n21_k64_65 (K : Finset (Finset (Fin 21)))
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h64 : 64 ≤ K.card) (h65 : K.card ≤ 65) :
    ∃ c : {A // A ∈ K} → Fin 21, ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  by_cases h64eq : K.card = 64
  · obtain ⟨M, hM, hM4⟩ := exists_maximal_m4_n21 unif linear h64
    exact colorable_of_peel_to_60_n21 unif linear hM (by rw [card_sdiff_of_subset hM.1.1]; omega)
  · obtain ⟨M, hM, hM5⟩ := exists_maximal_m5_n21 unif linear (by omega)
    exact colorable_of_peel_to_60_n21 unif linear hM (by rw [card_sdiff_of_subset hM.1.1]; omega)

end E19N21K6465

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- H1: `n = 21`, `|K| = 66` (`3`-uniform linear hypergraphs). -/
def H1 : Prop := ∀ (K : Finset (Finset (Fin 21))),
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, 21 ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  K.card = 66 →
  ∃ c : K → Fin 21, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `n = 21`, `|K| = 67` (`3`-uniform linear hypergraphs). -/
def H2 : Prop := ∀ (K : Finset (Finset (Fin 21))),
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, 21 ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  K.card = 67 →
  ∃ c : K → Fin 21, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 K unif linear hdeg_hits h64 h67
  by_cases h66 : K.card = 66
  · exact h1 K unif linear hdeg_hits h66
  · by_cases h67eq : K.card = 67
    · exact h2 K unif linear hdeg_hits h67eq
    · exact E19N21K6465.close_n21_k64_65 K unif linear h64 (by omega)

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
