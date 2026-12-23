import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation

/-!
# Reduction `Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1` (`r = 3` Uniform `34 <= n`, Universal Star-Complement Degree Bound)

Applies the **Universal Star-Complement + Kempe Bridge Theorem** (`E19StarCompH2.kempe_sc_star`) to the infinite
`34 <= n` frontier, establishing explicit `decide +kernel`-verified lower bounds for `n = 34..40` (`+18` triples
over Kempe Bridge alone):
- `n = 34`: closes `|K| <= 134` (`74.0%` of `STS(34)`);
- `n = 35`: closes `|K| <= 138` (`69.7%` of `STS(35)`);
- `n = 36`: closes `|K| <= 154` (`+1`, `75.5%` of `STS(36)`);
- `n = 37`: closes `|K| <= 163` (`+5`, `73.4%` of `STS(37)`);
- `n = 38`: closes `|K| <= 172` (`+4`, `75.4%` of `STS(38)`);
- `n = 39`: closes `|K| <= 179` (`+4`, `72.5%` of `STS(39)`);
- `n = 40`: closes `|K| <= 188` (`+4`, `74.3%` of `STS(40)`).

Splits `34 <= n` into:
- `H1`: finite `34 <= n <= 40` frontier carrying explicit Star-Complement lower bounds (`135, 139, 155, 164, 173, 180, 189`);
- `H2`: infinite `41 <= n` frontier carrying the full Star-Complement + Kempe Bridge obstruction and `U+_max_sharp` bounds.
-/

namespace E19StarCompH2

open Finset
open scoped Classical

private lemma vertex_deg_le_div {n : ℕ} (K : Finset (Finset (Fin n)))
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin n) : (K.filter fun B => v ∈ B).card ≤ (n - 1) / 2 := by
  let S := K.filter fun B => v ∈ B
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
    intro B₁ h1 B₂ h2 hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
    have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp h1).1 B₂ (mem_filter.mp h2).1 hne)
    rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
  have hsub : S.biUnion (fun B => B.erase v) ⊆ univ.erase v := by
    intro w hw; obtain ⟨B, _, hwB⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, mem_univ w⟩
  have hsum : ∑ B ∈ S, (B.erase v).card = S.card * 2 := by
    calc ∑ B ∈ S, (B.erase v).card = ∑ _B ∈ S, 2 :=
          sum_congr rfl fun B hB => by rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (mem_filter.mp hB).1]
      _ = S.card * 2 := by simp
  have hle := card_le_card hsub
  rw [card_biUnion hpw, hsum, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hle
  change S.card ≤ (n - 1) / 2
  omega

private lemma deg_avoid_T_le_div {n : ℕ} (K : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {v : Fin n} (hvT : v ∈ T) :
    ((K.erase T).filter fun B => v ∈ B).card ≤ (n - 3) / 2 := by
  let S := (K.erase T).filter fun B => v ∈ B
  have hpw : (S : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
    intro B₁ h1 B₂ h2 hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
    have hle := (card_le_card hsub).trans
      (linear B₁ (erase_subset _ _ (mem_filter.mp h1).1) B₂ (erase_subset _ _ (mem_filter.mp h2).1) hne)
    rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
  have hsub : S.biUnion (fun B => B.erase v) ⊆ univ \ T := by
    intro w hw; obtain ⟨B, hBS, hwB⟩ := mem_biUnion.mp hw
    have hBK' := (mem_filter.mp hBS).1
    refine mem_sdiff.mpr ⟨mem_univ w, fun hwT => ?_⟩
    have hsub2 : ({v, w} : Finset (Fin n)) ⊆ B ∩ T :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp hBS).2, hvT⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwB).2, hwT⟩))
    have hle := (card_le_card hsub2).trans (linear B (erase_subset _ _ hBK') T hTK (mem_erase.mp hBK').1)
    rw [card_pair (mem_erase.mp hwB).1.symm] at hle; omega
  have hsum : ∑ B ∈ S, (B.erase v).card = S.card * 2 := by
    calc ∑ B ∈ S, (B.erase v).card = ∑ _B ∈ S, 2 :=
          sum_congr rfl fun B hB => by
            rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (erase_subset _ _ (mem_filter.mp hB).1)]
      _ = S.card * 2 := by simp
  have hle := card_le_card hsub
  rw [card_biUnion hpw, hsum, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, unif T hTK] at hle
  change S.card ≤ (n - 3) / 2
  omega

set_option maxHeartbeats 2400000 in
/-- Exact 7-class `r = 3` `1-MOVE` + **Kempe Bridge** extension step. -/
private def scPairOK (n D m K_cap a d_i d_j : ℕ) : Prop :=
  (d_i + 1 ≤ m) ∧
  (1 ≤ d_i → D + 2 - d_i ≤ 2 * m) ∧
  (1 ≤ a → n - d_i + 2 ≤ 2 * m) ∧
  (D + 3) + a * max (n - d_i + 2) (D + 2 - d_i) + (d_i - a) * (D + 2 - d_i) +
    (2 * d_j - 2 * d_i) * max 1 (D + 2 - d_j - m) ≤ 3 * K_cap

set_option maxHeartbeats 3200000 in
theorem kempe_bridge_step {n : ℕ} (K : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (hTK : T ∈ K)
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hTmin : ∀ B ∈ K, ∑ v ∈ T, (K.filter fun A => v ∈ A).card ≤ ∑ v ∈ B, (K.filter fun A => v ∈ A).card)
    (m : ℕ) (hvmax : ∀ v : Fin n, (K.filter fun B => v ∈ B).card ≤ m)
    (hcol' : ∃ c : {A // A ∈ K.erase T} → Fin n,
      ∀ A B : {A // A ∈ K.erase T}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    (∃ c : {A // A ∈ K} → Fin n, ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∨
    (∃ a0 a1 a2 x01 x02 x12 c3 : ℕ,
      a0 ≤ a1 ∧ a1 ≤ a2 ∧
      a0 + a1 + a2 + x01 + x02 + x12 + c3 = n ∧
      a0 + x01 + x02 + c3 ≤ (n - 3) / 2 ∧
      a1 + x01 + x12 + c3 ≤ (n - 3) / 2 ∧
      a2 + x02 + x12 + c3 ≤ (n - 3) / 2 ∧
      (∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card) + (a0 + a1 + a2) = 2 * n + c3 ∧
      a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) +
      3 * c3 ≤ K.card - 1 ∧
      let D := 2 * n - (a0 + a1 + a2) + c3
      let d0 := a0 + x01 + x02 + c3
      let d1 := a1 + x01 + x12 + c3
      let d2 := a2 + x02 + x12 + c3
      scPairOK n D m K.card a0 d0 d0 ∧ scPairOK n D m K.card a0 d0 d1 ∧ scPairOK n D m K.card a0 d0 d2 ∧
      scPairOK n D m K.card a1 d1 d0 ∧ scPairOK n D m K.card a1 d1 d1 ∧ scPairOK n D m K.card a1 d1 d2 ∧
      scPairOK n D m K.card a2 d2 d0 ∧ scPairOK n D m K.card a2 d2 d1 ∧ scPairOK n D m K.card a2 d2 d2) := by
  by_cases hfull : ∃ c : {A // A ∈ K} → Fin n, ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
  · exact Or.inl hfull
  right
  obtain ⟨c, hc⟩ := hcol'
  let K' := K.erase T
  have hK'card : K'.card = K.card - 1 := card_erase_of_mem hTK
  -- Helper: any proper coloring of K' with a free color at T contradicts hfull
  have hno_free : ∀ (c' : {A // A ∈ K'} → Fin n),
      (∀ A B : {A // A ∈ K'}, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B) →
      ∀ γ : Fin n, ¬ ∀ B : {A // A ∈ K'}, c' B = γ → Disjoint T B.1 := by
    intro c' hc' γ hγ
    apply hfull
    refine ⟨fun A => if h : A.1 = T then γ else c' ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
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
      exact hc' ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
        (fun e => hAB (Subtype.ext (by injection e))) hmeet heq
  have h1 : ¬ ∃ (α : Fin n) (B : {A // A ∈ K'}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K'}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin n, ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := by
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
        have hdisj : Disjoint B0.1 B0.1 := hγ B0 (hcB0.trans heq)
        have hemp : B0.1 = ∅ := disjoint_self.mp hdisj
        have hc3 := unif B0.1 (erase_subset _ _ B0.2); rw [hemp] at hc3; simp at hc3
      · rw [if_neg hBB0] at heq
        exact hBB0 (congrArg Subtype.val (hB0uniq ⟨B.1, mem_erase.mpr ⟨hBT, B.2⟩⟩ heq.symm (hAT ▸ hmeet)))
    · rw [dif_neg hAT, dif_pos hBT] at heq
      by_cases hAB0 : A.1 = B0.1
      · rw [if_pos hAB0] at heq
        have hdisj : Disjoint B0.1 B0.1 := hγ B0 (hcB0.trans heq.symm)
        have hemp : B0.1 = ∅ := disjoint_self.mp hdisj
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
  let U : Fin n → Finset (Fin n) := fun v => univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ
  let H : Fin n → Finset (Fin n) := fun γ => T.filter fun v => γ ∈ U v
  let M : Fin n → Finset (Finset (Fin n)) := fun γ => K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ
  let Aset : Fin n → Finset (Fin n) := fun v => univ.filter fun γ => H γ = {v}
  have hMpw : ∀ γ : Fin n, (M γ : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro γ E₁ h1' E₂ h2' hne
    obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1'
    obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2'
    by_contra hnd
    exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
      (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)
  have hU_card : ∀ v ∈ T, (U v).card = (K'.filter fun B => v ∈ B).card := by
    intro v _
    let inc : Finset {A // A ∈ K'} := univ.filter fun B => v ∈ B.1
    have hinc_c : inc.card = (K'.filter fun B => v ∈ B).card := by
      refine card_bij (fun B _ => B.1) (fun B hB => mem_filter.mpr ⟨B.2, (mem_filter.mp hB).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
    rw [← hinc_c]
    have hU_img : U v = inc.image c := by
      ext γ; simp only [U, inc, mem_filter, mem_univ, true_and, mem_image]; exact Iff.rfl
    rw [hU_img, card_image_of_injOn]
    intro B₁ h1' B₂ h2' heq
    by_contra hne
    exact hc B₁ B₂ hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩⟩ heq
  have hH_ne : ∀ γ : Fin n, (H γ).Nonempty := by
    intro γ
    by_contra hne
    apply hno_free c hc γ
    intro B hcB
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    rintro ⟨v, hv⟩
    exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩
  have hH_le_M : ∀ γ : Fin n, (H γ).card ≤ (M γ).card := by
    intro γ
    have hex : ∀ v : {x // x ∈ H γ}, ∃ B ∈ M γ, v.1 ∈ B := fun v => by
      obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp (mem_filter.mp v.2).2).2
      exact ⟨B.1, mem_filter.mpr ⟨B.2, B.2, hcB⟩, hvB⟩
    choose f hfM hvf using hex
    have hinj : Function.Injective (fun v : {x // x ∈ H γ} => (⟨f v, hfM v⟩ : {B // B ∈ M γ})) := by
      intro u v heq; by_contra hne
      have hfeq : f u = f v := congrArg Subtype.val heq
      have hfK' : f u ∈ K' := (mem_filter.mp (hfM u)).1
      have hsub : ({u.1, v.1} : Finset (Fin n)) ⊆ f u ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvf u, (mem_filter.mp u.2).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfeq ▸ hvf v, (mem_filter.mp v.2).1⟩))
      have hle := (card_le_card hsub).trans (linear (f u) (erase_subset _ _ hfK') T hTK (mem_erase.mp hfK').1)
      rw [card_pair (fun e => hne (Subtype.ext e))] at hle; omega
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have h1move_bound : ∀ γ : Fin n, ∀ v ∈ T, γ ∉ U v → (Aset v).card + (H γ).card ≤ 3 * (M γ).card := by
    intro γ v hvT hγv
    have hbiU_card : ((M γ).biUnion id).card = 3 * (M γ).card := by
      rw [card_biUnion (hMpw γ)]
      calc ∑ E ∈ M γ, E.card = ∑ _E ∈ M γ, 3 := sum_congr rfl fun E hE => unif E (erase_subset _ _ (mem_filter.mp hE).1)
        _ = 3 * (M γ).card := by rw [sum_const, smul_eq_mul, mul_comm]
    let W := ((M γ).biUnion id) \ T
    have hbiU_inter : ((M γ).biUnion id) ∩ T = H γ := by
      ext u; simp only [mem_inter, mem_biUnion, id_eq, H, U, M, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨E, ⟨hEK', _, hcE⟩, huE⟩, huT⟩; exact ⟨huT, ⟨E, hEK'⟩, huE, hcE⟩
      · rintro ⟨huT, E, huE, hcE⟩; exact ⟨⟨E.1, ⟨E.2, E.2, hcE⟩, huE⟩, huT⟩
    have hW_card : W.card + (H γ).card = 3 * (M γ).card := by
      have h1' : W.card = ((M γ).biUnion id).card - (((M γ).biUnion id) ∩ T).card := by
        dsimp only [W]; rw [← sdiff_inter_self_left, card_sdiff_of_subset inter_subset_left]
      rw [h1', hbiU_inter, hbiU_card]
      have := hH_le_M γ; omega
    have hex_hit : ∀ α : {x // x ∈ Aset v}, ∃ B : {A // A ∈ K'},
        c B = α.1 ∧ v ∈ B.1 ∧ ∃ w ∈ W, w ∈ B.1 ∧ w ≠ v := by
      intro α
      have hHα : H α.1 = {v} := (mem_filter.mp α.2).2
      have hvH : v ∈ H α.1 := by rw [hHα]; exact mem_singleton_self v
      have hαU : α.1 ∈ U v := (mem_filter.mp hvH).2
      obtain ⟨B, hvB, hcB⟩ := (mem_filter.mp hαU).2
      have hBuniq : ∀ E : {A // A ∈ K'}, c E = α.1 → (T ∩ E.1).Nonempty → E = B := by
        intro E hcE ⟨u, hu⟩
        have huH : u ∈ H α.1 := mem_filter.mpr
          ⟨(mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hu).2, hcE⟩⟩
        rw [hHα] at huH
        have huv : u = v := mem_singleton.mp huH
        by_contra hne
        exact hc E B hne ⟨v, mem_inter.mpr ⟨huv ▸ (mem_inter.mp hu).2, hvB⟩⟩ (hcE.trans hcB.symm)
      have hnotfree : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
        h1 ⟨α.1, B, hcB, ⟨v, mem_inter.mpr ⟨hvT, hvB⟩⟩, hBuniq, γ, hfree⟩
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
    have hwinj : Function.Injective (fun α : {x // x ∈ Aset v} => (⟨w_of α, hwW α⟩ : {x // x ∈ W})) := by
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
    simp only [Fintype.card_coe] at hcard_le; omega
  -- **THE KEMPE BRIDGE BOUND**: for any vi, vj, vk with T = {vi, vj, vk} and α ∈ Aset vi,
  -- |{γ : γ ∉ U vi}| ≤ 4 + 6 * (|M α| - 1)!
  have h_kempe_bridge : ∀ (vi vj vk : Fin n), vi ≠ vj → vi ≠ vk → vj ≠ vk → T = {vi, vj, vk} →
      ∀ α ∈ Aset vi, (univ.filter fun γ : Fin n => γ ∉ U vi).card ≤ 4 + 6 * ((M α).card - 1) := by
    intro vi vj vk hvij hvik hvjk hT3 α hαA
    have hviT : vi ∈ T := hT3 ▸ by simp
    have hHα : H α = {vi} := (mem_filter.mp hαA).2
    have hviH : vi ∈ H α := by rw [hHα]; exact mem_singleton_self vi
    have hαU : α ∈ U vi := (mem_filter.mp hviH).2
    obtain ⟨Bα, hviBα, hcBα⟩ := (mem_filter.mp hαU).2
    have hBα_uniq : ∀ E : {A // A ∈ K'}, c E = α → (T ∩ E.1).Nonempty → E = Bα := by
      intro E hcE ⟨u, hu⟩
      have huH : u ∈ H α := mem_filter.mpr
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
    let Rα : Finset (Finset (Fin n)) := (M α).erase Bα.1
    have hBαM : Bα.1 ∈ M α := mem_filter.mpr ⟨Bα.2, Bα.2, hcBα⟩
    have hRα_card : Rα.card = (M α).card - 1 := card_erase_of_mem hBαM
    let VR : Finset (Fin n) := Rα.biUnion id
    have hRα_pw : (Rα : Set (Finset (Fin n))).PairwiseDisjoint id :=
      (hMpw α).subset (erase_subset _ _)
    have hVR_card : VR.card = 3 * ((M α).card - 1) := by
      rw [card_biUnion hRα_pw, ← hRα_card]
      calc ∑ E ∈ Rα, E.card = ∑ _E ∈ Rα, 3 := sum_congr rfl fun E hE =>
            unif E (erase_subset _ _ (mem_filter.mp (erase_subset _ _ hE)).1)
        _ = 3 * Rα.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hdisj_out_VR : Disjoint Bα_out VR := by
      refine disjoint_left.mpr fun u hu1 hu2 => ?_
      obtain ⟨E, hER, huE⟩ := mem_biUnion.mp hu2
      have hne : E ≠ Bα.1 := (mem_erase.mp hER).1
      have hdisj := hMpw α (erase_subset _ _ hER) hBαM hne
      exact disjoint_left.mp hdisj huE (mem_erase.mp hu1).2
    let Copp : Finset (Fin n) := univ.filter fun γ => γ ∉ U vi
    have hdich : ∀ γ ∈ Copp,
        (∃ u ∈ Bα_out, ∃ b : Bool, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ (if b then vj else vk) ∈ E.1) ∨
        (∃ u ∈ Bα_out, ∃ w ∈ VR, ∃ E : {A // A ∈ K'}, c E = γ ∧ u ∈ E.1 ∧ w ∈ E.1) := by
      intro γ hγ
      have hγU : γ ∉ U vi := (mem_filter.mp hγ).2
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
        let c' : {A // A ∈ K'} → Fin n := fun E =>
          if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
        have hc' : ∀ E₁ E₂ : {A // A ∈ K'}, E₁ ≠ E₂ → (E₁.1 ∩ E₂.1).Nonempty → c' E₁ ≠ c' E₂ := by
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
          · rw [if_neg hr1, if_neg hr2] at heq
            exact hc E₁ E₂ hne hmeet heq
        apply hno_free c' hc' α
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
              have huBα : u ∈ Bα.1 := (mem_inter.mp hu).1
              have hu2 : u ∈ E₂.1 := (mem_inter.mp hu).2
              have huvi : u ≠ vi := fun heq => hγU (mem_filter.mpr ⟨mem_univ _, E₂, heq ▸ hu2, hc2⟩)
              exact Or.inr (Or.inl ⟨hc2, u, mem_erase.mpr ⟨huvi, huBα⟩, hu2⟩)
          · rcases hst.2.1 with hc2 | hc2
            · by_cases hEq : E₂ = Bα
              · exact Or.inl hEq
              · refine Or.inr (Or.inr ⟨u, hu_out, ?_⟩)
                obtain ⟨w, hw⟩ := hst.2.2
                have hw1 : w ∈ E₁.1 := (mem_inter.mp hw).1
                have hw2 : w ∈ E₂.1 := (mem_inter.mp hw).2
                have h2R : E₂.1 ∈ Rα :=
                  mem_erase.mpr ⟨fun e => hEq (Subtype.ext e), mem_filter.mpr ⟨E₂.2, E₂.2, hc2⟩⟩
                exact ⟨w, mem_biUnion.mpr ⟨E₂.1, h2R, hw2⟩, E₁, hc1, hu1, hw1⟩
            · by_cases hEq : E₁ = E₂
              · subst hEq; exact Or.inr (Or.inl ⟨hc1, u, hu_out, hu1⟩)
              · exact (hc E₁ E₂ hEq hst.2.2 (hc1.trans hc2.symm)).elim
          · exact Or.inr (Or.inr hbr)
      have hP : P Bγ := hP_all Bγ hreach
      rcases hP with hEq | ⟨_, u, hu_out, huBγ⟩ | hbr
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
        have hzT : z ∈ T := by
          dsimp only [z]; cases (f γ₁).2 <;> rw [hT3] <;> simp
        have huz : (f γ₁).1.1 ≠ z := fun h => hBα_out_notT (f γ₁).1.1 (f γ₁).1.2 (h ▸ hzT)
        have hu2 : (f γ₁).1.1 ∈ (E1 γ₂).1 := by rw [heq]; exact hEu1 γ₂
        have hz2 : z ∈ (E1 γ₂).1 := by dsimp only [z]; rw [heq]; exact hEb1 γ₂
        have hsub : ({(f γ₁).1.1, z} : Finset (Fin n)) ⊆ (E1 γ₁).1 ∩ (E1 γ₂).1 :=
          insert_subset (mem_inter.mpr ⟨hEu1 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEb1 γ₁, hz2⟩))
        have hle := (card_le_card hsub).trans
          (linear (E1 γ₁).1 (erase_subset _ _ (E1 γ₁).2) (E1 γ₂).1 (erase_subset _ _ (E1 γ₂).2) hEne)
        rw [card_pair huz] at hle; omega
      have hcard := Fintype.card_le_of_injective f hinj1
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, hBα_out_card] at hcard
      omega
    have hC2_le : C2.card ≤ 6 * ((M α).card - 1) := by
      have hex2 : ∀ γ : {x // x ∈ C2}, ∃ p : {x // x ∈ Bα_out} × {x // x ∈ VR},
          ∃ E : {A // A ∈ K'}, c E = γ.1 ∧ p.1.1 ∈ E.1 ∧ p.2.1 ∈ E.1 := fun γ => by
        have hmem := mem_sdiff.mp γ.2
        rcases hdich γ.1 hmem.1 with h1' | ⟨u, hu, w, hw, E, hcE, huE, hwE⟩
        · exact (hmem.2 (mem_filter.mpr ⟨hmem.1, h1'⟩)).elim
        · exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), E, hcE, huE, hwE⟩
      choose f E2 hEc2 hEu2 hEw2 using hex2
      have hinj2 : Function.Injective f := by
        intro γ₁ γ₂ heq; by_contra hne
        have hEne : (E2 γ₁).1 ≠ (E2 γ₂).1 := fun e =>
          hne (Subtype.ext ((hEc2 γ₁).symm.trans (by rw [Subtype.ext e]; exact hEc2 γ₂)))
        have huw : (f γ₁).1.1 ≠ (f γ₁).2.1 := fun h =>
          disjoint_left.mp hdisj_out_VR (f γ₁).1.2 (h ▸ (f γ₁).2.2)
        have hu2 : (f γ₁).1.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEu2 γ₂
        have hw2 : (f γ₁).2.1 ∈ (E2 γ₂).1 := by rw [heq]; exact hEw2 γ₂
        have hsub : ({(f γ₁).1.1, (f γ₁).2.1} : Finset (Fin n)) ⊆ (E2 γ₁).1 ∩ (E2 γ₂).1 :=
          insert_subset (mem_inter.mpr ⟨hEu2 γ₁, hu2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEw2 γ₁, hw2⟩))
        have hle := (card_le_card hsub).trans
          (linear (E2 γ₁).1 (erase_subset _ _ (E2 γ₁).2) (E2 γ₂).1 (erase_subset _ _ (E2 γ₂).2) hEne)
        rw [card_pair huw] at hle; omega
      have hcard := Fintype.card_le_of_injective f hinj2
      simp only [Fintype.card_prod, Fintype.card_coe, hBα_out_card, hVR_card] at hcard
      omega
    have hsplit : C1.card + C2.card = Copp.card := by
      rw [Nat.add_comm]; exact card_sdiff_add_card_eq_card (filter_subset _ _)
    change Copp.card ≤ 4 + 6 * ((M α).card - 1)
    omega
  -- Extract the 3 distinct vertices of T and sort them so (Aset v0).card ≤ (Aset v1).card ≤ (Aset v2).card
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hTeq_u⟩ := card_eq_three.mp (unif T hTK)
  have hsort3 : ∃ v0 v1 v2 : Fin n, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧
      (Aset v0).card ≤ (Aset v1).card ∧ (Aset v1).card ≤ (Aset v2).card := by
    by_cases h01 : (Aset u0).card ≤ (Aset u1).card
    · by_cases h12 : (Aset u1).card ≤ (Aset u2).card
      · exact ⟨u0, u1, u2, hu01, hu02, hu12, hTeq_u, h01, h12⟩
      · by_cases h02 : (Aset u0).card ≤ (Aset u2).card
        · exact ⟨u0, u2, u1, hu02, hu01, hu12.symm, by rw [hTeq_u]; ext x; simp; tauto, h02, by omega⟩
        · exact ⟨u2, u0, u1, hu02.symm, hu12.symm, hu01, by rw [hTeq_u]; ext x; simp; tauto, by omega, h01⟩
    · by_cases h02 : (Aset u0).card ≤ (Aset u2).card
      · exact ⟨u1, u0, u2, hu01.symm, hu12, hu02, by rw [hTeq_u]; ext x; simp; tauto, by omega, h02⟩
      · by_cases h12 : (Aset u1).card ≤ (Aset u2).card
        · exact ⟨u1, u2, u0, hu12, hu01.symm, hu02.symm, by rw [hTeq_u]; ext x; simp; tauto, h12, by omega⟩
        · exact ⟨u2, u1, u0, hu12.symm, hu02.symm, hu01.symm, by rw [hTeq_u]; ext x; simp; tauto, by omega, by omega⟩
  obtain ⟨v0, v1, v2, hv01, hv02, hv12, hTeq, ha01, ha12⟩ := hsort3
  have hv0T : v0 ∈ T := hTeq ▸ by simp
  have hv1T : v1 ∈ T := hTeq ▸ by simp
  have hv2T : v2 ∈ T := hTeq ▸ by simp
  let S0 := univ.filter fun γ : Fin n => H γ = {v0}
  let S1 := univ.filter fun γ : Fin n => H γ = {v1}
  let S2 := univ.filter fun γ : Fin n => H γ = {v2}
  let S01 := univ.filter fun γ : Fin n => H γ = {v0, v1}
  let S02 := univ.filter fun γ : Fin n => H γ = {v0, v2}
  let S12 := univ.filter fun γ : Fin n => H γ = {v1, v2}
  let S3 := univ.filter fun γ : Fin n => H γ = {v0, v1, v2}
  have hH_cases : ∀ γ : Fin n, γ ∈ S0 ∨ γ ∈ S1 ∨ γ ∈ S2 ∨ γ ∈ S01 ∨ γ ∈ S02 ∨ γ ∈ S12 ∨ γ ∈ S3 := by
    intro γ
    have hsub : H γ ⊆ {v0, v1, v2} := hTeq ▸ filter_subset _ _
    have hne := hH_ne γ
    by_cases h0' : v0 ∈ H γ <;> by_cases h1' : v1 ∈ H γ <;> by_cases h2' : v2 ∈ H γ
    · right; right; right; right; right; right
      refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm hsub ?_⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    · right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm ?_ ?_⟩
      · intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h2' hx).elim
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · right; right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm ?_ ?_⟩
      · intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact (h1' hx).elim; exact Or.inr rfl
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · left
      refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm ?_ ?_⟩
      · intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; rfl; exact (h1' hx).elim; exact (h2' hx).elim
      · intro x hx; rw [mem_singleton.mp hx]; exact h0'
    · right; right; right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm ?_ ?_⟩
      · intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; exact (h0' hx).elim; exact Or.inl rfl; exact Or.inr rfl
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · right; left
      refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm ?_ ?_⟩
      · intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; exact (h0' hx).elim; rfl; exact (h2' hx).elim
      · intro x hx; rw [mem_singleton.mp hx]; exact h1'
    · right; right; left
      refine mem_filter.mpr ⟨mem_univ _, Subset.antisymm ?_ ?_⟩
      · intro x hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl; exact (h0' hx).elim; exact (h1' hx).elim; rfl
      · intro x hx; rw [mem_singleton.mp hx]; exact h2'
    · exfalso; obtain ⟨x, hx⟩ := hne; have := hsub hx
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> contradiction
  have hdisj_f : ∀ P Q : Finset (Fin n), P ≠ Q →
      Disjoint (univ.filter fun γ : Fin n => H γ = P) (univ.filter fun γ : Fin n => H γ = Q) := by
    intro P Q hne; rw [disjoint_left]; intro γ h1' h2'
    exact hne ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
  have hne_sets : ({v0} : Finset (Fin n)) ≠ {v1} ∧ ({v0} : Finset (Fin n)) ≠ {v2} ∧
      ({v1} : Finset (Fin n)) ≠ {v2} ∧ ({v0} : Finset (Fin n)) ≠ {v0, v1} ∧
      ({v0} : Finset (Fin n)) ≠ {v0, v2} ∧ ({v0} : Finset (Fin n)) ≠ {v1, v2} ∧
      ({v0} : Finset (Fin n)) ≠ {v0, v1, v2} ∧ ({v1} : Finset (Fin n)) ≠ {v0, v1} ∧
      ({v1} : Finset (Fin n)) ≠ {v0, v2} ∧ ({v1} : Finset (Fin n)) ≠ {v1, v2} ∧
      ({v1} : Finset (Fin n)) ≠ {v0, v1, v2} ∧ ({v2} : Finset (Fin n)) ≠ {v0, v1} ∧
      ({v2} : Finset (Fin n)) ≠ {v0, v2} ∧ ({v2} : Finset (Fin n)) ≠ {v1, v2} ∧
      ({v2} : Finset (Fin n)) ≠ {v0, v1, v2} ∧ ({v0, v1} : Finset (Fin n)) ≠ {v0, v2} ∧
      ({v0, v1} : Finset (Fin n)) ≠ {v1, v2} ∧ ({v0, v1} : Finset (Fin n)) ≠ {v0, v1, v2} ∧
      ({v0, v2} : Finset (Fin n)) ≠ {v1, v2} ∧ ({v0, v2} : Finset (Fin n)) ≠ {v0, v1, v2} ∧
      ({v1, v2} : Finset (Fin n)) ≠ {v0, v1, v2} := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h; have h' := Finset.ext_iff.mp h
      first
        | (have h0 := h' v0; simp [hv01, hv02] at h0; done)
        | (have h1 := h' v1; simp [hv01.symm, hv12] at h1; done)
        | (have h2 := h' v2; simp [hv02.symm, hv12.symm] at h2; done)
  have hsum7 : ∀ f : Fin n → ℕ,
      ∑ γ : Fin n, f γ = (∑ γ ∈ S0, f γ) + (∑ γ ∈ S1, f γ) + (∑ γ ∈ S2, f γ) +
        (∑ γ ∈ S01, f γ) + (∑ γ ∈ S02, f γ) + (∑ γ ∈ S12, f γ) + (∑ γ ∈ S3, f γ) := by
    intro f
    have hpt : ∀ γ : Fin n, f γ =
        (if γ ∈ S0 then f γ else 0) + (if γ ∈ S1 then f γ else 0) + (if γ ∈ S2 then f γ else 0) +
        (if γ ∈ S01 then f γ else 0) + (if γ ∈ S02 then f γ else 0) + (if γ ∈ S12 then f γ else 0) +
        (if γ ∈ S3 then f γ else 0) := by
      intro γ
      rcases hH_cases γ with h | h | h | h | h | h | h
      · have h1' : γ ∉ S1 := disjoint_left.mp (hdisj_f _ _ hne_sets.1) h
        have h2' : γ ∉ S2 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.1) h
        have h3' : γ ∉ S01 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.1) h
        have h4' : γ ∉ S02 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.1) h
        have h5' : γ ∉ S12 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.1) h
        have h6' : γ ∉ S3 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.1) h
        simp [h, h1', h2', h3', h4', h5', h6']
      · have h0' : γ ∉ S0 := disjoint_right.mp (hdisj_f _ _ hne_sets.1) h
        have h2' : γ ∉ S2 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.1) h
        have h3' : γ ∉ S01 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.1) h
        have h4' : γ ∉ S02 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.1) h
        have h5' : γ ∉ S12 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.1) h
        have h6' : γ ∉ S3 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.1) h
        simp [h, h0', h2', h3', h4', h5', h6']
      · have h0' : γ ∉ S0 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.1) h
        have h1' : γ ∉ S1 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.1) h
        have h3' : γ ∉ S01 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h4' : γ ∉ S02 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h5' : γ ∉ S12 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h6' : γ ∉ S3 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        simp [h, h0', h1', h3', h4', h5', h6']
      · have h0' : γ ∉ S0 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.1) h
        have h1' : γ ∉ S1 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.1) h
        have h2' : γ ∉ S2 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h4' : γ ∉ S02 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h5' : γ ∉ S12 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h6' : γ ∉ S3 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        simp [h, h0', h1', h2', h4', h5', h6']
      · have h0' : γ ∉ S0 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.1) h
        have h1' : γ ∉ S1 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.1) h
        have h2' : γ ∉ S2 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h3' : γ ∉ S01 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h5' : γ ∉ S12 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h6' : γ ∉ S3 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        simp [h, h0', h1', h2', h3', h5', h6']
      · have h0' : γ ∉ S0 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.1) h
        have h1' : γ ∉ S1 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.1) h
        have h2' : γ ∉ S2 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h3' : γ ∉ S01 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h4' : γ ∉ S02 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h6' : γ ∉ S3 := disjoint_left.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) h
        simp [h, h0', h1', h2', h3', h4', h6']
      · have h0' : γ ∉ S0 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.1) h
        have h1' : γ ∉ S1 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.1) h
        have h2' : γ ∉ S2 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h3' : γ ∉ S01 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h4' : γ ∉ S02 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) h
        have h5' : γ ∉ S12 := disjoint_right.mp (hdisj_f _ _ hne_sets.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) h
        simp [h, h0', h1', h2', h3', h4', h5']
    calc ∑ γ : Fin n, f γ
        = ∑ γ : Fin n, ((if γ ∈ S0 then f γ else 0) + (if γ ∈ S1 then f γ else 0) + (if γ ∈ S2 then f γ else 0) +
            (if γ ∈ S01 then f γ else 0) + (if γ ∈ S02 then f γ else 0) + (if γ ∈ S12 then f γ else 0) +
            (if γ ∈ S3 then f γ else 0)) := sum_congr rfl fun γ _ => hpt γ
      _ = _ := by simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hsum_n : S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + S3.card = n := by
    have h := hsum7 (fun _ => 1)
    simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h
    exact h.symm
  have hmem_H : ∀ {γ v : Fin n}, v ∈ T → (v ∈ H γ ↔ γ ∈ U v) := fun hvT => by
    simp only [H, mem_filter, hvT, true_and]
  have hU_in : ∀ (v : Fin n) (S P : Finset (Fin n)), v ∈ T → S = (univ.filter fun γ => H γ = P) → v ∈ P →
      (∑ γ ∈ S, if γ ∈ U v then 1 else 0) = S.card := by
    intro v S P hvT hS hvP
    calc ∑ γ ∈ S, (if γ ∈ U v then 1 else 0) = ∑ _γ ∈ S, 1 := sum_congr rfl fun γ hγ => by
          rw [hS] at hγ
          have hHP : H γ = P := (mem_filter.mp hγ).2
          have hvH : v ∈ H γ := by rw [hHP]; exact hvP
          rw [if_pos ((hmem_H hvT).mp hvH)]
      _ = S.card := by simp
  have hU_out : ∀ (v : Fin n) (S P : Finset (Fin n)), v ∈ T → S = (univ.filter fun γ => H γ = P) → v ∉ P →
      (∑ γ ∈ S, if γ ∈ U v then 1 else 0) = 0 := by
    intro v S P hvT hS hvP
    refine sum_eq_zero fun γ hγ => ?_
    rw [hS] at hγ
    have hHP : H γ = P := (mem_filter.mp hγ).2
    refine if_neg fun hU => hvP ?_
    rw [← hHP]; exact (hmem_H hvT).mpr hU
  have hU0_eq : (U v0).card = S0.card + S01.card + S02.card + S3.card := by
    have h := hsum7 (fun γ => if γ ∈ U v0 then 1 else 0)
    have hL : (∑ γ : Fin n, if γ ∈ U v0 then 1 else 0) = (U v0).card := by rw [← card_filter]; congr 1; ext γ; simp
    rw [hL, hU_in v0 S0 {v0} hv0T rfl (by simp), hU_out v0 S1 {v1} hv0T rfl (by simp [hv01]),
      hU_out v0 S2 {v2} hv0T rfl (by simp [hv02]), hU_in v0 S01 {v0, v1} hv0T rfl (by simp),
      hU_in v0 S02 {v0, v2} hv0T rfl (by simp), hU_out v0 S12 {v1, v2} hv0T rfl (by simp [hv01, hv02]),
      hU_in v0 S3 {v0, v1, v2} hv0T rfl (by simp)] at h
    omega
  have hU1_eq : (U v1).card = S1.card + S01.card + S12.card + S3.card := by
    have h := hsum7 (fun γ => if γ ∈ U v1 then 1 else 0)
    have hL : (∑ γ : Fin n, if γ ∈ U v1 then 1 else 0) = (U v1).card := by rw [← card_filter]; congr 1; ext γ; simp
    rw [hL, hU_out v1 S0 {v0} hv1T rfl (by simp [hv01.symm]), hU_in v1 S1 {v1} hv1T rfl (by simp),
      hU_out v1 S2 {v2} hv1T rfl (by simp [hv12]), hU_in v1 S01 {v0, v1} hv1T rfl (by simp),
      hU_out v1 S02 {v0, v2} hv1T rfl (by simp [hv01.symm, hv12]), hU_in v1 S12 {v1, v2} hv1T rfl (by simp),
      hU_in v1 S3 {v0, v1, v2} hv1T rfl (by simp)] at h
    omega
  have hU2_eq : (U v2).card = S2.card + S02.card + S12.card + S3.card := by
    have h := hsum7 (fun γ => if γ ∈ U v2 then 1 else 0)
    have hL : (∑ γ : Fin n, if γ ∈ U v2 then 1 else 0) = (U v2).card := by rw [← card_filter]; congr 1; ext γ; simp
    rw [hL, hU_out v2 S0 {v0} hv2T rfl (by simp [hv02.symm]), hU_out v2 S1 {v1} hv2T rfl (by simp [hv12.symm]),
      hU_in v2 S2 {v2} hv2T rfl (by simp), hU_out v2 S01 {v0, v1} hv2T rfl (by simp [hv02.symm, hv12.symm]),
      hU_in v2 S02 {v0, v2} hv2T rfl (by simp), hU_in v2 S12 {v1, v2} hv2T rfl (by simp),
      hU_in v2 S3 {v0, v1, v2} hv2T rfl (by simp)] at h
    omega
  have hnotU_card : ∀ v : Fin n, (univ.filter fun γ : Fin n => γ ∉ U v).card + (U v).card = n := by
    intro v
    have h1' := card_sdiff_add_card_eq_card (subset_univ (U v))
    have h2' : univ \ U v = univ.filter fun γ : Fin n => γ ∉ U v := by ext γ; simp
    rw [h2', card_univ, Fintype.card_fin] at h1'; exact h1'
  have hD_eq : ∑ v ∈ T, (K'.filter fun B => v ∈ B).card = (U v0).card + (U v1).card + (U v2).card := by
    rw [hTeq, sum_insert (by simp [hv01, hv02]), sum_pair hv12,
      ← hU_card v0 hv0T, ← hU_card v1 hv1T, ← hU_card v2 hv2T]
    omega
  have hsum_M : ∑ γ : Fin n, (M γ).card = K.card - 1 := by
    have hpwM : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint M := by
      intro g1 _ g2 _ hne
      refine disjoint_left.mpr fun B h1' h2' => ?_
      obtain ⟨_, _, hc1⟩ := mem_filter.mp h1'; obtain ⟨_, _, hc2⟩ := mem_filter.mp h2'
      exact hne (hc1.symm.trans hc2)
    have hbiM : (univ : Finset (Fin n)).biUnion M = K' := by
      ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      exact ⟨fun ⟨_, hBK', _, _⟩ => hBK', fun hBK' => ⟨c ⟨B, hBK'⟩, hBK', hBK', rfl⟩⟩
    rw [← card_biUnion hpwM, hbiM, hK'card]
  have hM_S0 : ∀ γ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ (M γ).card := by
    intro γ hγ
    have hHγ : H γ = {v0} := (mem_filter.mp hγ).2
    have hv2_not : γ ∉ U v2 := fun hU => by
      have hvH : v2 ∈ H γ := (hmem_H hv2T).mpr hU; rw [hHγ] at hvH; exact hv02.symm (mem_singleton.mp hvH)
    have h1' := h1move_bound γ v2 hv2T hv2_not
    have h2' := hH_le_M γ
    have hkb := h_kempe_bridge v0 v1 v2 hv01 hv02 hv12 hTeq γ hγ
    have hnu := hnotU_card v0
    rw [hHγ, card_singleton] at h1' h2'
    change S2.card + 1 ≤ 3 * (M γ).card at h1'
    omega
  have hM_S1 : ∀ γ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ (M γ).card := by
    intro γ hγ
    have hHγ : H γ = {v1} := (mem_filter.mp hγ).2
    have hv2_not : γ ∉ U v2 := fun hU => by
      have hvH : v2 ∈ H γ := (hmem_H hv2T).mpr hU; rw [hHγ] at hvH; exact hv12.symm (mem_singleton.mp hvH)
    have h1' := h1move_bound γ v2 hv2T hv2_not
    have h2' := hH_le_M γ
    have hkb := h_kempe_bridge v1 v0 v2 hv01.symm hv12 hv02 (by rw [hTeq]; ext x; simp; tauto) γ hγ
    have hnu := hnotU_card v1
    rw [hHγ, card_singleton] at h1' h2'
    change S2.card + 1 ≤ 3 * (M γ).card at h1'
    omega
  have hM_S2 : ∀ γ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ (M γ).card := by
    intro γ hγ
    have hHγ : H γ = {v2} := (mem_filter.mp hγ).2
    have hv1_not : γ ∉ U v1 := fun hU => by
      have hvH : v1 ∈ H γ := (hmem_H hv1T).mpr hU; rw [hHγ] at hvH; exact hv12 (mem_singleton.mp hvH)
    have h1' := h1move_bound γ v1 hv1T hv1_not
    have h2' := hH_le_M γ
    have hkb := h_kempe_bridge v2 v0 v1 hv02.symm hv12.symm hv01 (by rw [hTeq]; ext x; simp; tauto) γ hγ
    have hnu := hnotU_card v2
    rw [hHγ, card_singleton] at h1' h2'
    change S1.card + 1 ≤ 3 * (M γ).card at h1'
    omega
  have hM_S01 : ∀ γ ∈ S01, max 2 ((S2.card + 4) / 3) ≤ (M γ).card := by
    intro γ hγ
    have hHγ : H γ = {v0, v1} := (mem_filter.mp hγ).2
    have hv2_not : γ ∉ U v2 := fun hU => by
      have hvH : v2 ∈ H γ := (hmem_H hv2T).mpr hU; rw [hHγ] at hvH; simp [hv02.symm, hv12.symm] at hvH
    have h1' := h1move_bound γ v2 hv2T hv2_not
    have h2' := hH_le_M γ
    rw [hHγ, card_pair hv01] at h1' h2'
    change S2.card + 2 ≤ 3 * (M γ).card at h1'
    omega
  have hM_S02 : ∀ γ ∈ S02, max 2 ((S1.card + 4) / 3) ≤ (M γ).card := by
    intro γ hγ
    have hHγ : H γ = {v0, v2} := (mem_filter.mp hγ).2
    have hv1_not : γ ∉ U v1 := fun hU => by
      have hvH : v1 ∈ H γ := (hmem_H hv1T).mpr hU; rw [hHγ] at hvH; simp [hv01.symm, hv12] at hvH
    have h1' := h1move_bound γ v1 hv1T hv1_not
    have h2' := hH_le_M γ
    rw [hHγ, card_pair hv02] at h1' h2'
    change S1.card + 2 ≤ 3 * (M γ).card at h1'
    omega
  have hM_S12 : ∀ γ ∈ S12, max 2 ((S0.card + 4) / 3) ≤ (M γ).card := by
    intro γ hγ
    have hHγ : H γ = {v1, v2} := (mem_filter.mp hγ).2
    have hv0_not : γ ∉ U v0 := fun hU => by
      have hvH : v0 ∈ H γ := (hmem_H hv0T).mpr hU; rw [hHγ] at hvH; simp [hv01, hv02] at hvH
    have h1' := h1move_bound γ v0 hv0T hv0_not
    have h2' := hH_le_M γ
    rw [hHγ, card_pair hv12] at h1' h2'
    change S0.card + 2 ≤ 3 * (M γ).card at h1'
    omega
  have hM_S3 : ∀ γ ∈ S3, 3 ≤ (M γ).card := by
    intro γ hγ
    have hHγ : H γ = {v0, v1, v2} := (mem_filter.mp hγ).2
    have h2' := hH_le_M γ
    rw [hHγ, ← hTeq, unif T hTK] at h2'
    exact h2'
  have hM_lb : S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) +
      S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) +
      S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) +
      S01.card * max 2 ((S2.card + 4) / 3) +
      S02.card * max 2 ((S1.card + 4) / 3) +
      S12.card * max 2 ((S0.card + 4) / 3) +
      3 * S3.card ≤ K.card - 1 := by
    rw [← hsum_M, hsum7 (fun γ => (M γ).card)]
    have h0' : S0.card * max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) ≤ ∑ γ ∈ S0, (M γ).card := by
      calc _ = ∑ _γ ∈ S0, max 1 (max ((S2.card + 3) / 3) ((S1.card + S2.card + S12.card + 7) / 6)) := by simp
        _ ≤ _ := sum_le_sum hM_S0
    have h1' : S1.card * max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) ≤ ∑ γ ∈ S1, (M γ).card := by
      calc _ = ∑ _γ ∈ S1, max 1 (max ((S2.card + 3) / 3) ((S0.card + S2.card + S02.card + 7) / 6)) := by simp
        _ ≤ _ := sum_le_sum hM_S1
    have h2' : S2.card * max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) ≤ ∑ γ ∈ S2, (M γ).card := by
      calc _ = ∑ _γ ∈ S2, max 1 (max ((S1.card + 3) / 3) ((S0.card + S1.card + S01.card + 7) / 6)) := by simp
        _ ≤ _ := sum_le_sum hM_S2
    have h3' : S01.card * max 2 ((S2.card + 4) / 3) ≤ ∑ γ ∈ S01, (M γ).card := by
      calc _ = ∑ _γ ∈ S01, max 2 ((S2.card + 4) / 3) := by simp
        _ ≤ _ := sum_le_sum hM_S01
    have h4' : S02.card * max 2 ((S1.card + 4) / 3) ≤ ∑ γ ∈ S02, (M γ).card := by
      calc _ = ∑ _γ ∈ S02, max 2 ((S1.card + 4) / 3) := by simp
        _ ≤ _ := sum_le_sum hM_S02
    have h5' : S12.card * max 2 ((S0.card + 4) / 3) ≤ ∑ γ ∈ S12, (M γ).card := by
      calc _ = ∑ _γ ∈ S12, max 2 ((S0.card + 4) / 3) := by simp
        _ ≤ _ := sum_le_sum hM_S12
    have h6' : 3 * S3.card ≤ ∑ γ ∈ S3, (M γ).card := by
      calc 3 * S3.card = ∑ _γ ∈ S3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum hM_S3
    omega
  have hd0 := deg_avoid_T_le_div K T hTK unif linear hv0T; rw [← hU_card v0 hv0T] at hd0
  have hd1 := deg_avoid_T_le_div K T hTK unif linear hv1T; rw [← hU_card v1 hv1T] at hd1
  have hd2 := deg_avoid_T_le_div K T hTK unif linear hv2T; rw [← hU_card v2 hv2T] at hd2
  have hD_sum : (∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card) + (S0.card + S1.card + S2.card) =
      2 * n + S3.card := by
    have hDeq' : ∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card =
        (U v0).card + (U v1).card + (U v2).card := hD_eq
    omega
  -- Universal Star-Complement Degree Bound for every ordered pair (vi, vj) in T
  let degK : Fin n → ℕ := fun v => (K.filter fun A => v ∈ A).card
  have hsum_all_deg : ∑ w : Fin n, degK w = 3 * K.card := by
    calc ∑ w : Fin n, degK w
        = ∑ w : Fin n, ∑ B ∈ K, if w ∈ B then 1 else 0 := sum_congr rfl fun w _ => by dsimp only [degK]; rw [card_filter]
      _ = ∑ B ∈ K, ∑ w : Fin n, if w ∈ B then 1 else 0 := sum_comm
      _ = ∑ B ∈ K, B.card := sum_congr rfl fun B _ => by rw [← card_filter]; simp
      _ = ∑ _B ∈ K, 3 := sum_congr rfl unif
      _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
  let Dval := 2 * n - (S0.card + S1.card + S2.card) + S3.card
  have hD_eq_Dval : ∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card = Dval := by
    dsimp only [Dval]; omega
  have hdegT_pt : ∀ v ∈ T, degK v = ((K.erase T).filter fun B => v ∈ B).card + 1 := by
    intro v hvT
    have heq : (K.erase T).filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
      ext B; simp only [mem_filter, mem_erase]; tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
    have hpos : 0 < degK v := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hvT⟩⟩
    dsimp only [degK] at hpos ⊢; omega
  have hT_degsum : ∑ v ∈ T, degK v = Dval + 3 := by
    calc ∑ v ∈ T, degK v = ∑ v ∈ T, (((K.erase T).filter fun B => v ∈ B).card + 1) := sum_congr rfl hdegT_pt
      _ = (∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card) + ∑ _v ∈ T, 1 := sum_add_distrib
      _ = Dval + 3 := by rw [hD_eq_Dval, sum_const, smul_eq_mul, mul_one, unif T hTK]
  have hU_card_all : ∀ x : Fin n, (U x).card = (K'.filter fun B => x ∈ B).card := by
    intro x
    let inc : Finset {A // A ∈ K'} := univ.filter fun B => x ∈ B.1
    have hinc_c : inc.card = (K'.filter fun B => x ∈ B).card := by
      refine card_bij (fun B _ => B.1) (fun B hB => mem_filter.mpr ⟨B.2, (mem_filter.mp hB).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
    rw [← hinc_c]
    have hU_img : U x = inc.image c := by
      ext γ; simp only [U, inc, mem_filter, mem_univ, true_and, mem_image]; exact Iff.rfl
    rw [hU_img, card_image_of_injOn]
    intro B₁ h1' B₂ h2' heq
    by_contra hne
    exact hc B₁ B₂ hne ⟨x, mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩⟩ heq
  have hdeg_notT : ∀ x : Fin n, x ∉ T → (U x).card = degK x := by
    intro x hxT
    rw [hU_card_all x]
    congr 1; ext B; simp only [K', mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hBK⟩, hxB⟩ => ⟨hBK, hxB⟩, fun ⟨hBK, hxB⟩ => ⟨⟨fun h => hxT (h ▸ hxB), hBK⟩, hxB⟩⟩
  have hstar_disj_T : ∀ v ∈ T, ∀ B ∈ K'.filter (fun B => v ∈ B), Disjoint (B.erase v) T := by
    intro v hvT B hB
    obtain ⟨hBK', hvB⟩ := mem_filter.mp hB
    refine disjoint_left.mpr fun w hwB hwT => ?_
    have hsub : ({v, w} : Finset (Fin n)) ⊆ B ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvB, hvT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hwB).2, hwT⟩))
    have hle := (card_le_card hsub).trans (linear B (erase_subset _ _ hBK') T hTK (mem_erase.mp hBK').1)
    rw [card_pair (mem_erase.mp hwB).1.symm] at hle; omega
  have hstar_pw : ∀ v : Fin n, ((K'.filter fun B => v ∈ B) : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
    intro v B₁ h1' B₂ h2' hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hsub : ({v, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
    have hle := (card_le_card hsub).trans
      (linear B₁ (erase_subset _ _ (mem_filter.mp h1').1) B₂ (erase_subset _ _ (mem_filter.mp h2').1) hne)
    rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
  have hB_min_sum : ∀ v ∈ T, ∀ B ∈ K'.filter (fun B => v ∈ B),
      Dval + 2 - (U v).card ≤ ∑ w ∈ B.erase v, degK w ∧
      (∑ w ∈ B.erase v, degK w ≤ 2 * m) ∧
      ∀ w ∈ B.erase v, max 1 (Dval + 2 - (U v).card - m) ≤ degK w := by
    intro v hvT B hB
    obtain ⟨hBK', hvB⟩ := mem_filter.mp hB
    have hB3 : B.card = 3 := unif B (erase_subset _ _ hBK')
    have hBer2 : (B.erase v).card = 2 := by rw [card_erase_of_mem hvB, hB3]
    have hle_sum : Dval + 3 ≤ degK v + ∑ w ∈ B.erase v, degK w := by
      rw [← hT_degsum, add_sum_erase B degK hvB]
      exact hTmin B (erase_subset _ _ hBK')
    have hdv : degK v = (U v).card + 1 := by rw [hdegT_pt v hvT, hU_card v hvT]
    have hsum_ge : Dval + 2 - (U v).card ≤ ∑ w ∈ B.erase v, degK w := by omega
    have hsum_le : ∑ w ∈ B.erase v, degK w ≤ 2 * m := by
      calc ∑ w ∈ B.erase v, degK w ≤ ∑ _w ∈ B.erase v, m := sum_le_sum fun w _ => hvmax w
        _ = 2 * m := by rw [sum_const, smul_eq_mul, hBer2]
    refine ⟨hsum_ge, hsum_le, fun w hw => ?_⟩
    have hw_pos : 1 ≤ degK w := card_pos.mpr ⟨B, mem_filter.mpr ⟨erase_subset _ _ hBK', (mem_erase.mp hw).2⟩⟩
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hw, hBer2] : ((B.erase v).erase w).card = 1)
    have hsplit : degK w + degK u = ∑ x ∈ B.erase v, degK x := by
      rw [← add_sum_erase (B.erase v) degK hw, hu_eq, sum_singleton]
    have hu_le : degK u ≤ m := hvmax u
    omega
  have hB_1move_sum : ∀ v ∈ T, ∀ B : {A // A ∈ K'}, v ∈ B.1 → c B ∈ Aset v →
      n - (U v).card + 2 ≤ ∑ w ∈ B.1.erase v, degK w := by
    intro v hvT B hvB hcBA
    have hB3 : B.1.card = 3 := unif B.1 (erase_subset _ _ B.2)
    have hBer2 : (B.1.erase v).card = 2 := by rw [card_erase_of_mem hvB, hB3]
    obtain ⟨u, w, huw, hBer_eq⟩ := card_eq_two.mp hBer2
    have huB : u ∈ B.1 := (mem_erase.mp (hBer_eq ▸ mem_insert_self u {w})).2
    have hwB : w ∈ B.1 := (mem_erase.mp (hBer_eq ▸ mem_insert_of_mem (mem_singleton_self w))).2
    have hdisjT := hstar_disj_T v hvT B.1 (mem_filter.mpr ⟨B.2, hvB⟩)
    have hu_notT : u ∉ T := disjoint_left.mp hdisjT (hBer_eq ▸ mem_insert_self u {w})
    have hw_notT : w ∉ T := disjoint_left.mp hdisjT (hBer_eq ▸ mem_insert_of_mem (mem_singleton_self w))
    have hBuniq : ∀ E : {A // A ∈ K'}, c E = c B → (T ∩ E.1).Nonempty → E = B := by
      intro E hcE ⟨x, hx⟩
      have hxH : x ∈ H (c B) := mem_filter.mpr ⟨(mem_inter.mp hx).1, mem_filter.mpr ⟨mem_univ _, E, (mem_inter.mp hx).2, hcE⟩⟩
      have hHcb : H (c B) = {v} := (mem_filter.mp hcBA).2
      rw [hHcb, mem_singleton] at hxH
      by_contra hne
      exact hc E B hne ⟨v, mem_inter.mpr ⟨hxH ▸ (mem_inter.mp hx).2, hvB⟩⟩ hcE
    have hsub : univ \ U v ⊆ (U u).erase (c B) ∪ (U w).erase (c B) := by
      intro γ hγ
      have hγ_notU : γ ∉ U v := (mem_sdiff.mp hγ).2
      have hγ_ne : γ ≠ c B := fun h => hγ_notU (mem_filter.mpr ⟨mem_univ _, B, hvB, h.symm⟩)
      have hnf : ¬ ∀ E : {A // A ∈ K'}, c E = γ → Disjoint B.1 E.1 := fun hfree =>
        h1 ⟨c B, B, rfl, ⟨v, mem_inter.mpr ⟨hvT, hvB⟩⟩, hBuniq, γ, hfree⟩
      push_neg at hnf
      obtain ⟨E, hcE, hnd⟩ := hnf
      obtain ⟨x, hxB, hxE⟩ := not_disjoint_iff.mp hnd
      have hxv : x ≠ v := fun h => hγ_notU (mem_filter.mpr ⟨mem_univ _, E, h ▸ hxE, hcE⟩)
      have hxBer : x ∈ B.1.erase v := mem_erase.mpr ⟨hxv, hxB⟩
      rw [hBer_eq, mem_insert, mem_singleton] at hxBer
      rcases hxBer with rfl | rfl
      · exact mem_union_left _ (mem_erase.mpr ⟨hγ_ne, mem_filter.mpr ⟨mem_univ _, E, hxE, hcE⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hγ_ne, mem_filter.mpr ⟨mem_univ _, E, hxE, hcE⟩⟩)
    have hαu : c B ∈ U u := mem_filter.mpr ⟨mem_univ _, B, huB, rfl⟩
    have hαw : c B ∈ U w := mem_filter.mpr ⟨mem_univ _, B, hwB, rfl⟩
    have hposu : 1 ≤ degK u := by rw [← hdeg_notT u hu_notT]; exact card_pos.mpr ⟨c B, hαu⟩
    have hposw : 1 ≤ degK w := by rw [← hdeg_notT w hw_notT]; exact card_pos.mpr ⟨c B, hαw⟩
    have hcard_le := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_erase_of_mem hαu, card_erase_of_mem hαw, hdeg_notT u hu_notT, hdeg_notT w hw_notT] at hcard_le
    rw [hBer_eq, sum_pair huw]; omega
  have hsc_pair : ∀ vi ∈ T, ∀ vj ∈ T,
      scPairOK n Dval m K.card (Aset vi).card (U vi).card (U vj).card := by
    intro vi hviT vj hvjT
    let Si_star := K'.filter fun B => vi ∈ B
    let Sj_star := K'.filter fun B => vj ∈ B
    have hSi_card : Si_star.card = (U vi).card := (hU_card vi hviT).symm
    have hSj_card : Sj_star.card = (U vj).card := (hU_card vj hvjT).symm
    have hd_le_m : (U vi).card + 1 ≤ m := by
      have h1 : (U vi).card = ((K.erase T).filter fun B => vi ∈ B).card := hU_card vi hviT
      have h2 := hdegT_pt vi hviT
      have h3 : degK vi ≤ m := hvmax vi
      omega
    have hD2_le : 1 ≤ (U vi).card → Dval + 2 - (U vi).card ≤ 2 * m := by
      intro hpos
      obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < Si_star.card)
      have ⟨hge, hle, _⟩ := hB_min_sum vi hviT B hB
      omega
    have h1m_le : 1 ≤ (Aset vi).card → n - (U vi).card + 2 ≤ 2 * m := by
      intro hpos
      obtain ⟨α, hα⟩ := card_pos.mp hpos
      have hviH : vi ∈ H α := by rw [(mem_filter.mp hα).2]; exact mem_singleton_self vi
      obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp (mem_filter.mp hviH).2).2
      have hge := hB_1move_sum vi hviT B hviB (hcB.symm ▸ hα)
      have ⟨_, hle, _⟩ := hB_min_sum vi hviT B.1 (mem_filter.mpr ⟨B.2, hviB⟩)
      omega
    let Si_sing := Si_star.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ ∈ Aset vi
    have hSing_card : Si_sing.card = (Aset vi).card := by
      refine card_bij (fun B hB => c ⟨B, (mem_filter.mp (mem_filter.mp hB).1).1⟩)
        (fun B hB => by obtain ⟨h, hmem⟩ := (mem_filter.mp hB).2; exact hmem)
        (fun B₁ h1' B₂ h2' heq => by
          by_contra hne
          exact hc ⟨B₁, (mem_filter.mp (mem_filter.mp h1').1).1⟩ ⟨B₂, (mem_filter.mp (mem_filter.mp h2').1).1⟩
            (fun e => hne (congrArg Subtype.val e))
            ⟨vi, mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp h1').1).2, (mem_filter.mp (mem_filter.mp h2').1).2⟩⟩ heq)
        (fun α hα => ?_)
      have hviH : vi ∈ H α := by rw [(mem_filter.mp hα).2]; exact mem_singleton_self vi
      obtain ⟨B, hviB, hcB⟩ := (mem_filter.mp (mem_filter.mp hviH).2).2
      exact ⟨B.1, mem_filter.mpr ⟨mem_filter.mpr ⟨B.2, hviB⟩, B.2, hcB.symm ▸ hα⟩, hcB⟩
    let Ni := Si_star.biUnion fun B => B.erase vi
    let Nj := Sj_star.biUnion fun B => B.erase vj
    have hNi_card : Ni.card = 2 * (U vi).card := by
      rw [card_biUnion (hstar_pw vi)]
      calc ∑ B ∈ Si_star, (B.erase vi).card = ∑ _B ∈ Si_star, 2 :=
            sum_congr rfl fun B hB => by rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (erase_subset _ _ (mem_filter.mp hB).1)]
        _ = 2 * (U vi).card := by rw [sum_const, smul_eq_mul, mul_comm, hSi_card]
    have hNj_card : Nj.card = 2 * (U vj).card := by
      rw [card_biUnion (hstar_pw vj)]
      calc ∑ B ∈ Sj_star, (B.erase vj).card = ∑ _B ∈ Sj_star, 2 :=
            sum_congr rfl fun B hB => by rw [card_erase_of_mem (mem_filter.mp hB).2, unif B (erase_subset _ _ (mem_filter.mp hB).1)]
        _ = 2 * (U vj).card := by rw [sum_const, smul_eq_mul, mul_comm, hSj_card]
    have hNi_disj_T : Disjoint Ni T := disjoint_left.mpr fun w hw hwT => by
      obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp hw
      exact disjoint_left.mp (hstar_disj_T vi hviT B hB) hwB hwT
    have hNj_disj_T : Disjoint Nj T := disjoint_left.mpr fun w hw hwT => by
      obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp hw
      exact disjoint_left.mp (hstar_disj_T vj hvjT B hB) hwB hwT
    have hsum_Ni : (Aset vi).card * max (n - (U vi).card + 2) (Dval + 2 - (U vi).card) +
        ((U vi).card - (Aset vi).card) * (Dval + 2 - (U vi).card) ≤ ∑ w ∈ Ni, degK w := by
      rw [sum_biUnion (hstar_pw vi)]
      have hsplit : Si_star = Si_sing ∪ (Si_star \ Si_sing) := (union_sdiff_of_subset (filter_subset _ _)).symm
      have hrem_card : (Si_star \ Si_sing).card = (U vi).card - (Aset vi).card := by
        rw [card_sdiff_of_subset (filter_subset _ _), hSi_card, hSing_card]
      rw [show (K'.filter fun B => vi ∈ B) = Si_star from rfl, hsplit, sum_union disjoint_sdiff_self_right]
      have h1' : (Aset vi).card * max (n - (U vi).card + 2) (Dval + 2 - (U vi).card) ≤
          ∑ B ∈ Si_sing, ∑ w ∈ B.erase vi, degK w := by
        calc _ = ∑ _B ∈ Si_sing, max (n - (U vi).card + 2) (Dval + 2 - (U vi).card) := by
              rw [sum_const, smul_eq_mul, hSing_card]
          _ ≤ ∑ B ∈ Si_sing, ∑ w ∈ B.erase vi, degK w := by
              refine sum_le_sum fun B hB => ?_
              obtain ⟨hBstar, hBK', hcBA⟩ := mem_filter.mp hB
              have hm1 := (hB_min_sum vi hviT B hBstar).1
              have hm2 := hB_1move_sum vi hviT ⟨B, hBK'⟩ (mem_filter.mp hBstar).2 hcBA
              exact max_le hm2 hm1
      have h2' : ((U vi).card - (Aset vi).card) * (Dval + 2 - (U vi).card) ≤
          ∑ B ∈ Si_star \ Si_sing, ∑ w ∈ B.erase vi, degK w := by
        calc _ = ∑ _B ∈ Si_star \ Si_sing, (Dval + 2 - (U vi).card) := by
              rw [sum_const, smul_eq_mul, hrem_card]
          _ ≤ ∑ B ∈ Si_star \ Si_sing, ∑ w ∈ B.erase vi, degK w :=
              sum_le_sum fun B hB => (hB_min_sum vi hviT B (mem_sdiff.mp hB).1).1
      omega
    have hsum_Nj_diff : (2 * (U vj).card - 2 * (U vi).card) * max 1 (Dval + 2 - (U vj).card - m) ≤
        ∑ w ∈ Nj \ Ni, degK w := by
      have hcard_ge : 2 * (U vj).card - 2 * (U vi).card ≤ (Nj \ Ni).card := by
        have h1' : Nj.card ≤ (Nj \ Ni).card + Ni.card := by
          have := card_le_card (show Nj ⊆ (Nj \ Ni) ∪ Ni from fun x hx => by by_cases h : x ∈ Ni; exact mem_union_right _ h; exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩))
          exact this.trans (card_union_le _ _)
        omega
      calc (2 * (U vj).card - 2 * (U vi).card) * max 1 (Dval + 2 - (U vj).card - m)
          ≤ (Nj \ Ni).card * max 1 (Dval + 2 - (U vj).card - m) := Nat.mul_le_mul_right _ hcard_ge
        _ = ∑ _w ∈ Nj \ Ni, max 1 (Dval + 2 - (U vj).card - m) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ Nj \ Ni, degK w := by
            refine sum_le_sum fun w hw => ?_
            obtain ⟨B, hB, hwB⟩ := mem_biUnion.mp (mem_sdiff.mp hw).1
            exact (hB_min_sum vj hvjT B hB).2.2 w hwB
    have htot : (∑ w ∈ T, degK w) + (∑ w ∈ Ni, degK w) + (∑ w ∈ Nj \ Ni, degK w) ≤ 3 * K.card := by
      have hd1 : Disjoint T Ni := hNi_disj_T.symm
      have hd2 : Disjoint (T ∪ Ni) (Nj \ Ni) := disjoint_union_left.mpr
        ⟨(hNj_disj_T.symm).mono_right sdiff_subset, disjoint_sdiff_self_right⟩
      calc (∑ w ∈ T, degK w) + (∑ w ∈ Ni, degK w) + (∑ w ∈ Nj \ Ni, degK w)
          = ∑ w ∈ (T ∪ Ni) ∪ (Nj \ Ni), degK w := by rw [sum_union hd2, sum_union hd1]
        _ ≤ ∑ w : Fin n, degK w := sum_le_sum_of_subset (subset_univ _)
        _ = 3 * K.card := hsum_all_deg
    refine ⟨hd_le_m, hD2_le, h1m_le, ?_⟩
    omega
  have hsc00 := hsc_pair v0 hv0T v0 hv0T; rw [hU0_eq] at hsc00
  have hsc01 := hsc_pair v0 hv0T v1 hv1T; rw [hU0_eq, hU1_eq] at hsc01
  have hsc02 := hsc_pair v0 hv0T v2 hv2T; rw [hU0_eq, hU2_eq] at hsc02
  have hsc10 := hsc_pair v1 hv1T v0 hv0T; rw [hU1_eq, hU0_eq] at hsc10
  have hsc11 := hsc_pair v1 hv1T v1 hv1T; rw [hU1_eq] at hsc11
  have hsc12 := hsc_pair v1 hv1T v2 hv2T; rw [hU1_eq, hU2_eq] at hsc12
  have hsc20 := hsc_pair v2 hv2T v0 hv0T; rw [hU2_eq, hU0_eq] at hsc20
  have hsc21 := hsc_pair v2 hv2T v1 hv1T; rw [hU2_eq, hU1_eq] at hsc21
  have hsc22 := hsc_pair v2 hv2T v2 hv2T; rw [hU2_eq] at hsc22
  refine ⟨S0.card, S1.card, S2.card, S01.card, S02.card, S12.card, S3.card,
    ha01, ha12, hsum_n, by omega, by omega, by omega, hD_sum, hM_lb,
    hsc00, hsc01, hsc02, hsc10, hsc11, hsc12, hsc20, hsc21, hsc22⟩

/-- Master Exact 7-Class `1-MOVE` + **Kempe Bridge** + **Star-Complement** Theorem for all `n`. -/
theorem kempe_sc_star {n : ℕ} :
    ∀ (M : ℕ) (K : Finset (Finset (Fin n))),
      K.card ≤ M →
      (∀ A ∈ K, A.card = 3) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
      (¬ ∃ a0 a1 a2 x01 x02 x12 c3 m : ℕ,
        a0 ≤ a1 ∧ a1 ≤ a2 ∧
        a0 + a1 + a2 + x01 + x02 + x12 + c3 = n ∧
        a0 + x01 + x02 + c3 ≤ (n - 3) / 2 ∧
        a1 + x01 + x12 + c3 ≤ (n - 3) / 2 ∧
        a2 + x02 + x12 + c3 ≤ (n - 3) / 2 ∧
        1 ≤ m ∧ m ≤ (n - 1) / 2 ∧
        2 * n - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m ∧
        m * (2 * n - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * M ∧
        a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
        a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
        a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
        x01 * max 2 ((a2 + 4) / 3) +
        x02 * max 2 ((a1 + 4) / 3) +
        x12 * max 2 ((a0 + 4) / 3) +
        3 * c3 + 1 ≤ M ∧
        let D := 2 * n - (a0 + a1 + a2) + c3
        let d0 := a0 + x01 + x02 + c3
        let d1 := a1 + x01 + x12 + c3
        let d2 := a2 + x02 + x12 + c3
        scPairOK n D m M a0 d0 d0 ∧ scPairOK n D m M a0 d0 d1 ∧ scPairOK n D m M a0 d0 d2 ∧
        scPairOK n D m M a1 d1 d0 ∧ scPairOK n D m M a1 d1 d1 ∧ scPairOK n D m M a1 d1 d2 ∧
        scPairOK n D m M a2 d2 d0 ∧ scPairOK n D m M a2 d2 d1 ∧ scPairOK n D m M a2 d2 d2) →
      ∃ c : {A // A ∈ K} → Fin n, ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  intro M
  induction M with
  | zero =>
    intro K hK0 _ _ _
    have hKe : K = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun A => (notMem_empty A.1 (hKe ▸ A.2)).elim, fun A => (notMem_empty A.1 (hKe ▸ A.2)).elim⟩
  | succ M ih =>
    intro K hKM unif linear hno
    have hsc_mono : ∀ {n D m K1 K2 a di dj : ℕ}, K1 ≤ K2 → scPairOK n D m K1 a di dj → scPairOK n D m K2 a di dj := by
      intro n D m K1 K2 a di dj hle ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by omega⟩
    have hmono : ¬ ∃ a0 a1 a2 x01 x02 x12 c3 m : ℕ,
        a0 ≤ a1 ∧ a1 ≤ a2 ∧
        a0 + a1 + a2 + x01 + x02 + x12 + c3 = n ∧
        a0 + x01 + x02 + c3 ≤ (n - 3) / 2 ∧
        a1 + x01 + x12 + c3 ≤ (n - 3) / 2 ∧
        a2 + x02 + x12 + c3 ≤ (n - 3) / 2 ∧
        1 ≤ m ∧ m ≤ (n - 1) / 2 ∧
        2 * n - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m ∧
        m * (2 * n - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * M ∧
        a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
        a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
        a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
        x01 * max 2 ((a2 + 4) / 3) +
        x02 * max 2 ((a1 + 4) / 3) +
        x12 * max 2 ((a0 + 4) / 3) +
        3 * c3 + 1 ≤ M ∧
        let D := 2 * n - (a0 + a1 + a2) + c3
        let d0 := a0 + x01 + x02 + c3
        let d1 := a1 + x01 + x12 + c3
        let d2 := a2 + x02 + x12 + c3
        scPairOK n D m M a0 d0 d0 ∧ scPairOK n D m M a0 d0 d1 ∧ scPairOK n D m M a0 d0 d2 ∧
        scPairOK n D m M a1 d1 d0 ∧ scPairOK n D m M a1 d1 d1 ∧ scPairOK n D m M a1 d1 d2 ∧
        scPairOK n D m M a2 d2 d0 ∧ scPairOK n D m M a2 d2 d1 ∧ scPairOK n D m M a2 d2 d2 := by
      rintro ⟨a0, a1, a2, x01, x02, x12, c3, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩
      exact hno ⟨a0, a1, a2, x01, x02, x12, c3, m, h1, h2, h3, h4, h5, h6, h7, h8, h9, by omega, by omega,
        hsc_mono (Nat.le_succ M) s00, hsc_mono (Nat.le_succ M) s01, hsc_mono (Nat.le_succ M) s02,
        hsc_mono (Nat.le_succ M) s10, hsc_mono (Nat.le_succ M) s11, hsc_mono (Nat.le_succ M) s12,
        hsc_mono (Nat.le_succ M) s20, hsc_mono (Nat.le_succ M) s21, hsc_mono (Nat.le_succ M) s22⟩
    by_cases hKle : K.card ≤ M
    · exact ih K hKle unif linear hmono
    have hKeq : K.card = M + 1 := by omega
    have hKne : K.Nonempty := card_pos.mp (by omega)
    obtain ⟨T, hTK, hTmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter fun A => v ∈ A).card) hKne
    have huniv_ne : (univ : Finset (Fin n)).Nonempty := by
      obtain ⟨v, _⟩ := card_pos.mp (by rw [unif T hTK]; omega : 0 < T.card); exact ⟨v, mem_univ v⟩
    obtain ⟨vstar, _, hvmax⟩ := exists_max_image (univ : Finset (Fin n)) (fun v => (K.filter fun B => v ∈ B).card) huniv_ne
    let Sstar := K.filter fun B => vstar ∈ B
    let m := Sstar.card
    have hcol' := ih (K.erase T) (by rw [card_erase_of_mem hTK, hKeq]; omega)
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB)) hmono
    rcases kempe_bridge_step K T hTK unif linear hTmin m (fun v => hvmax v (mem_univ v)) hcol' with hcol | hobs
    · exact hcol
    · exfalso
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, h1, h2, h3, h4, h5, h6, hDsum, hMlb,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      let D := ∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card
      have hD_val : D = 2 * n - (a0 + a1 + a2) + c3 := by
        change D + (a0 + a1 + a2) = 2 * n + c3 at hDsum; omega
      have hD_plus_3 : D + 3 = ∑ v ∈ T, (K.filter fun B => v ∈ B).card := by
        have hpt : ∀ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card + 1 = (K.filter fun B => v ∈ B).card := by
          intro v hvT
          have heq : (K.erase T).filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
            ext B; simp only [mem_filter, mem_erase]; tauto
          rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
          have hpos : 0 < (K.filter fun B => v ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hvT⟩⟩
          omega
        calc D + 3 = (∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card) + ∑ _v ∈ T, 1 := by
              rw [sum_const, smul_eq_mul, mul_one, unif T hTK]
          _ = ∑ v ∈ T, (((K.erase T).filter fun B => v ∈ B).card + 1) := (sum_add_distrib).symm
          _ = ∑ v ∈ T, (K.filter fun B => v ∈ B).card := sum_congr rfl hpt
      have hm1 : 1 ≤ m := by
        obtain ⟨v0, hv0⟩ := card_pos.mp (by rw [unif T hTK]; omega : 0 < T.card)
        have hpos : 0 < (K.filter fun B => v0 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0⟩⟩
        have hle := hvmax v0 (mem_univ v0)
        change (K.filter fun B => v0 ∈ B).card ≤ m at hle; omega
      have hm2 : m ≤ (n - 1) / 2 := vertex_deg_le_div K unif linear vstar
      have hD_3m : D + 3 ≤ 3 * m := by
        rw [hD_plus_3]
        calc ∑ v ∈ T, (K.filter fun B => v ∈ B).card ≤ ∑ _v ∈ T, m := sum_le_sum fun v _ => hvmax v (mem_univ v)
          _ = 3 * m := by rw [sum_const, smul_eq_mul, unif T hTK]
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
      have hsum_all_deg : ∑ w : Fin n, (K.filter fun B => w ∈ B).card = 3 * K.card := by
        calc ∑ w : Fin n, (K.filter fun B => w ∈ B).card
            = ∑ w : Fin n, ∑ B ∈ K, if w ∈ B then 1 else 0 := sum_congr rfl fun w _ => by rw [card_filter]
          _ = ∑ B ∈ K, ∑ w : Fin n, if w ∈ B then 1 else 0 := sum_comm
          _ = ∑ B ∈ K, B.card := sum_congr rfl fun B _ => by rw [← card_filter]; simp
          _ = ∑ _B ∈ K, 3 := sum_congr rfl unif
          _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have hstar_bd : m * (D + 4) ≤ m * m + 3 * (M + 1) := by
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
        have h3' : (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card) + m ≤ 3 * K.card := by
          calc (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card) + m
              = (∑ w ∈ Sstar.biUnion (fun B => B.erase vstar), (K.filter fun A => w ∈ A).card) + m := by
                rw [sum_biUnion hstar_pw]
            _ ≤ (∑ w ∈ univ.erase vstar, (K.filter fun A => w ∈ A).card) + m :=
                Nat.add_le_add_right (sum_le_sum_of_subset hstar_sub) m
            _ = ∑ w : Fin n, (K.filter fun A => w ∈ A).card := by
                rw [Nat.add_comm]; exact add_sum_erase univ (fun w => (K.filter fun A => w ∈ A).card) (mem_univ vstar)
            _ = 3 * K.card := hsum_all_deg
        have hmul : m * (D + 4) = m * (D + 3) + m := by ring
        rw [hKeq] at h3'; omega
      rw [hD_val] at hD_3m hstar_bd
      rw [hKeq] at s00 s01 s02 s10 s11 s12 s20 s21 s22 hMlb
      exact hno ⟨a0, a1, a2, x01, x02, x12, c3, m, h1, h2, h3, h4, h5, h6, hm1, hm2,
        hD_3m, hstar_bd, by omega, s00, s01, s02, s10, s11, s12, s20, s21, s22⟩

private def scPairB (n D m K_cap a d_i d_j : ℕ) : Bool :=
  decide (d_i + 1 ≤ m) &&
  (if 1 ≤ d_i then decide (D + 2 - d_i ≤ 2 * m) else true) &&
  (if 1 ≤ a then decide (n - d_i + 2 ≤ 2 * m) else true) &&
  decide ((D + 3) + a * max (n - d_i + 2) (D + 2 - d_i) + (d_i - a) * (D + 2 - d_i) +
    (2 * d_j - 2 * d_i) * max 1 (D + 2 - d_j - m) ≤ 3 * K_cap)

private lemma scPairB_of_ok {n D m K_cap a d_i d_j : ℕ}
    (h : scPairOK n D m K_cap a d_i d_j) : scPairB n D m K_cap a d_i d_j = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [scPairB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h1, ?_⟩, ?_⟩, h4⟩
  · split_ifs with hd; exact decide_eq_true (h2 hd); rfl
  · split_ifs with ha; exact decide_eq_true (h3 ha); rfl

private def checkNoObsSC (n K_cap : ℕ) : Bool :=
  let dmax := (n - 3) / 2
  let mmax := (n - 1) / 2
  (List.range (dmax + 1)).all fun a0 =>
    (List.range (dmax + 1)).all fun a1 =>
      if a1 < a0 then true else
      (List.range (dmax + 1)).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if n < c1 then true else
        (List.range (dmax + 1)).all fun c3 =>
          if n < c1 + c3 then true else
          if dmax < a2 + c3 then true else
          let c2 := n - c1 - c3
          let D := 2 * n - c1 + c3
          if (List.range mmax).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 3 * K_cap < m * (D + 4) then true else false) then true else
          (List.range (c2 + 1)).all fun x01 =>
            (List.range (c2 + 1)).all fun x02 =>
              if c2 < x01 + x02 then true else
              let x12 := c2 - x01 - x02
              let d0 := a0 + x01 + x02 + c3
              let d1 := a1 + x01 + x12 + c3
              let d2 := a2 + x02 + x12 + c3
              if dmax < d0 then true else
              if dmax < d1 then true else
              if dmax < d2 then true else
              let lb :=
                a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
                a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
                a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              if K_cap < lb then true else
              (List.range mmax).all fun m0 =>
                let m := m0 + 1
                if 3 * m < D + 3 then true else
                if m * m + 3 * K_cap < m * (D + 4) then true else
                if !(scPairB n D m K_cap a0 d0 d0 && scPairB n D m K_cap a0 d0 d1 && scPairB n D m K_cap a0 d0 d2 &&
                     scPairB n D m K_cap a1 d1 d0 && scPairB n D m K_cap a1 d1 d1 && scPairB n D m K_cap a1 d1 d2 &&
                     scPairB n D m K_cap a2 d2 d0 && scPairB n D m K_cap a2 d2 d1 && scPairB n D m K_cap a2 d2 d2)
                then true else false

private lemma checkNoObsSC_sound {n K_cap : ℕ} (hok : checkNoObsSC n K_cap = true)
    {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = n)
    (h4 : a0 + x01 + x02 + c3 ≤ (n - 3) / 2)
    (h5 : a1 + x01 + x12 + c3 ≤ (n - 3) / 2)
    (h6 : a2 + x02 + x12 + c3 ≤ (n - 3) / 2)
    (hm1 : 1 ≤ m) (hm2 : m ≤ (n - 1) / 2)
    (hD3 : 2 * n - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hst : m * (2 * n - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * K_cap)
    (hlb : a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K_cap)
    (s00 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a0 (a0 + x01 + x02 + c3) (a0 + x01 + x02 + c3))
    (s01 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a0 (a0 + x01 + x02 + c3) (a1 + x01 + x12 + c3))
    (s02 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a0 (a0 + x01 + x02 + c3) (a2 + x02 + x12 + c3))
    (s10 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a1 (a1 + x01 + x12 + c3) (a0 + x01 + x02 + c3))
    (s11 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a1 (a1 + x01 + x12 + c3) (a1 + x01 + x12 + c3))
    (s12 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a1 (a1 + x01 + x12 + c3) (a2 + x02 + x12 + c3))
    (s20 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a2 (a2 + x02 + x12 + c3) (a0 + x01 + x02 + c3))
    (s21 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a2 (a2 + x02 + x12 + c3) (a1 + x01 + x12 + c3))
    (s22 : scPairOK n (2 * n - (a0 + a1 + a2) + c3) m K_cap a2 (a2 + x02 + x12 + c3) (a2 + x02 + x12 + c3)) : False := by
  dsimp only [checkNoObsSC] at hok
  simp only [List.all_eq_true, List.mem_range] at hok
  have hs1 := hok a0 (by omega) a1 (by omega)
  rw [if_neg (by omega)] at hs1
  simp only [List.all_eq_true, List.mem_range] at hs1
  have hs2 := hs1 a2 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs2
  simp only [List.all_eq_true, List.mem_range] at hs2
  have hs3 := hs2 c3 (by omega)
  rw [if_neg (by omega), if_neg (by omega)] at hs3
  have hm_neg : ¬ ∀ x < (n - 1) / 2,
      (if 3 * (x + 1) < 2 * n - (a0 + a1 + a2) + c3 + 3 then true
        else if (x + 1) * (x + 1) + 3 * K_cap < (x + 1) * (2 * n - (a0 + a1 + a2) + c3 + 4) then true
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
  have hx12 : n - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  simp only [List.all_eq_true, List.mem_range] at hs4
  have hs5 := hs4 (m - 1) (by omega)
  have hmeq : m - 1 + 1 = m := by omega
  rw [hmeq, if_neg (by omega), if_neg (by omega)] at hs5
  rw [scPairB_of_ok s00, scPairB_of_ok s01, scPairB_of_ok s02,
      scPairB_of_ok s10, scPairB_of_ok s11, scPairB_of_ok s12,
      scPairB_of_ok s20, scPairB_of_ok s21, scPairB_of_ok s22] at hs5
  simp at hs5

set_option maxHeartbeats 16000000 in
private theorem noObsSC_34 : checkNoObsSC 34 134 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private theorem noObsSC_35 : checkNoObsSC 35 138 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private theorem noObsSC_36 : checkNoObsSC 36 154 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private theorem noObsSC_37 : checkNoObsSC 37 163 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private theorem noObsSC_38 : checkNoObsSC 38 172 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private theorem noObsSC_39 : checkNoObsSC 39 179 = true := by decide +kernel
set_option maxHeartbeats 16000000 in
private theorem noObsSC_40 : checkNoObsSC 40 188 = true := by decide +kernel

end E19StarCompH2

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: finite `34 <= n <= 40` frontier after Kempe Bridge + Star-Complement (`135..189`). -/
def H1 : Prop := ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
  34 ≤ n → n ≤ 40 →
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (n = 34 → 135 ≤ K.card) → (n = 35 → 139 ≤ K.card) → (n = 36 → 155 ≤ K.card) →
  (n = 37 → 164 ≤ K.card) → (n = 38 → 173 ≤ K.card) → (n = 39 → 180 ≤ K.card) →
  (n = 40 → 189 ≤ K.card) →
  K.card ≤ n * ((n - 1) / 2) / 3 →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: infinite `41 <= n` frontier carrying the full Star-Complement + Kempe Bridge obstruction and `U+_max_sharp` bounds. -/
def H2 : Prop := ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
  41 ≤ n →
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  (∀ M ⊆ K, M.Nonempty → (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → 2 * n + M.card ≤ K.card + 1) →
  (∃ a0 a1 a2 x01 x02 x12 c3 m : ℕ,
    a0 ≤ a1 ∧ a1 ≤ a2 ∧ a0 + a1 + a2 + x01 + x02 + x12 + c3 = n ∧
    a0 + x01 + x02 + c3 ≤ (n - 3) / 2 ∧
    a1 + x01 + x12 + c3 ≤ (n - 3) / 2 ∧
    a2 + x02 + x12 + c3 ≤ (n - 3) / 2 ∧
    1 ≤ m ∧ m ≤ (n - 1) / 2 ∧
    2 * n - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m ∧
    m * (2 * n - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * K.card ∧
    a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
    a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
    a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
    x01 * max 2 ((a2 + 4) / 3) + x02 * max 2 ((a1 + 4) / 3) +
    x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K.card ∧
    let D := 2 * n - (a0 + a1 + a2) + c3
    let d0 := a0 + x01 + x02 + c3
    let d1 := a1 + x01 + x12 + c3
    let d2 := a2 + x02 + x12 + c3
    E19StarCompH2.scPairOK n D m K.card a0 d0 d0 ∧ E19StarCompH2.scPairOK n D m K.card a0 d0 d1 ∧ E19StarCompH2.scPairOK n D m K.card a0 d0 d2 ∧
    E19StarCompH2.scPairOK n D m K.card a1 d1 d0 ∧ E19StarCompH2.scPairOK n D m K.card a1 d1 d1 ∧ E19StarCompH2.scPairOK n D m K.card a1 d1 d2 ∧
    E19StarCompH2.scPairOK n D m K.card a2 d2 d0 ∧ E19StarCompH2.scPairOK n D m K.card a2 d2 d1 ∧ E19StarCompH2.scPairOK n D m K.card a2 d2 d2) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n K hn34 unif linear hdeg_hits hthree hU1M _
  by_cases hobs : ∃ a0 a1 a2 x01 x02 x12 c3 m : ℕ,
      a0 ≤ a1 ∧ a1 ≤ a2 ∧ a0 + a1 + a2 + x01 + x02 + x12 + c3 = n ∧
      a0 + x01 + x02 + c3 ≤ (n - 3) / 2 ∧
      a1 + x01 + x12 + c3 ≤ (n - 3) / 2 ∧
      a2 + x02 + x12 + c3 ≤ (n - 3) / 2 ∧
      1 ≤ m ∧ m ≤ (n - 1) / 2 ∧
      2 * n - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m ∧
      m * (2 * n - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * K.card ∧
      a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
      a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
      a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
      x01 * max 2 ((a2 + 4) / 3) + x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K.card ∧
      let D := 2 * n - (a0 + a1 + a2) + c3
      let d0 := a0 + x01 + x02 + c3
      let d1 := a1 + x01 + x12 + c3
      let d2 := a2 + x02 + x12 + c3
      E19StarCompH2.scPairOK n D m K.card a0 d0 d0 ∧ E19StarCompH2.scPairOK n D m K.card a0 d0 d1 ∧ E19StarCompH2.scPairOK n D m K.card a0 d0 d2 ∧
      E19StarCompH2.scPairOK n D m K.card a1 d1 d0 ∧ E19StarCompH2.scPairOK n D m K.card a1 d1 d1 ∧ E19StarCompH2.scPairOK n D m K.card a1 d1 d2 ∧
      E19StarCompH2.scPairOK n D m K.card a2 d2 d0 ∧ E19StarCompH2.scPairOK n D m K.card a2 d2 d1 ∧ E19StarCompH2.scPairOK n D m K.card a2 d2 d2
  swap
  · exact E19StarCompH2.kempe_sc_star K.card K le_rfl unif linear hobs
  by_cases hn40 : n ≤ 40
  · have hKcap : K.card ≤ n * ((n - 1) / 2) / 3 :=
      MaximalPeelUPlus.card_le_of_uniform_linear (by omega : 2 ≤ 3) unif linear
    have hsc_le : ∀ {n D m K1 K2 a di dj : ℕ}, K1 ≤ K2 → E19StarCompH2.scPairOK n D m K1 a di dj → E19StarCompH2.scPairOK n D m K2 a di dj := by
      intro n D m K1 K2 a di dj hle ⟨c1, c2, c3, c4⟩; exact ⟨c1, c2, c3, by omega⟩
    have h34 : n = 34 → 135 ≤ K.card := by
      rintro rfl; by_contra hlt
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      exact E19StarCompH2.checkNoObsSC_sound E19StarCompH2.noObsSC_34 c1 c2 c3' c4 c5 c6 c7 c8 c9 (by omega) (by omega)
        (hsc_le (by omega) s00) (hsc_le (by omega) s01) (hsc_le (by omega) s02)
        (hsc_le (by omega) s10) (hsc_le (by omega) s11) (hsc_le (by omega) s12)
        (hsc_le (by omega) s20) (hsc_le (by omega) s21) (hsc_le (by omega) s22)
    have h35 : n = 35 → 139 ≤ K.card := by
      rintro rfl; by_contra hlt
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      exact E19StarCompH2.checkNoObsSC_sound E19StarCompH2.noObsSC_35 c1 c2 c3' c4 c5 c6 c7 c8 c9 (by omega) (by omega)
        (hsc_le (by omega) s00) (hsc_le (by omega) s01) (hsc_le (by omega) s02)
        (hsc_le (by omega) s10) (hsc_le (by omega) s11) (hsc_le (by omega) s12)
        (hsc_le (by omega) s20) (hsc_le (by omega) s21) (hsc_le (by omega) s22)
    have h36 : n = 36 → 155 ≤ K.card := by
      rintro rfl; by_contra hlt
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      exact E19StarCompH2.checkNoObsSC_sound E19StarCompH2.noObsSC_36 c1 c2 c3' c4 c5 c6 c7 c8 c9 (by omega) (by omega)
        (hsc_le (by omega) s00) (hsc_le (by omega) s01) (hsc_le (by omega) s02)
        (hsc_le (by omega) s10) (hsc_le (by omega) s11) (hsc_le (by omega) s12)
        (hsc_le (by omega) s20) (hsc_le (by omega) s21) (hsc_le (by omega) s22)
    have h37 : n = 37 → 164 ≤ K.card := by
      rintro rfl; by_contra hlt
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      exact E19StarCompH2.checkNoObsSC_sound E19StarCompH2.noObsSC_37 c1 c2 c3' c4 c5 c6 c7 c8 c9 (by omega) (by omega)
        (hsc_le (by omega) s00) (hsc_le (by omega) s01) (hsc_le (by omega) s02)
        (hsc_le (by omega) s10) (hsc_le (by omega) s11) (hsc_le (by omega) s12)
        (hsc_le (by omega) s20) (hsc_le (by omega) s21) (hsc_le (by omega) s22)
    have h38 : n = 38 → 173 ≤ K.card := by
      rintro rfl; by_contra hlt
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      exact E19StarCompH2.checkNoObsSC_sound E19StarCompH2.noObsSC_38 c1 c2 c3' c4 c5 c6 c7 c8 c9 (by omega) (by omega)
        (hsc_le (by omega) s00) (hsc_le (by omega) s01) (hsc_le (by omega) s02)
        (hsc_le (by omega) s10) (hsc_le (by omega) s11) (hsc_le (by omega) s12)
        (hsc_le (by omega) s20) (hsc_le (by omega) s21) (hsc_le (by omega) s22)
    have h39 : n = 39 → 180 ≤ K.card := by
      rintro rfl; by_contra hlt
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      exact E19StarCompH2.checkNoObsSC_sound E19StarCompH2.noObsSC_39 c1 c2 c3' c4 c5 c6 c7 c8 c9 (by omega) (by omega)
        (hsc_le (by omega) s00) (hsc_le (by omega) s01) (hsc_le (by omega) s02)
        (hsc_le (by omega) s10) (hsc_le (by omega) s11) (hsc_le (by omega) s12)
        (hsc_le (by omega) s20) (hsc_le (by omega) s21) (hsc_le (by omega) s22)
    have h40 : n = 40 → 189 ≤ K.card := by
      rintro rfl; by_contra hlt
      obtain ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11,
        s00, s01, s02, s10, s11, s12, s20, s21, s22⟩ := hobs
      exact E19StarCompH2.checkNoObsSC_sound E19StarCompH2.noObsSC_40 c1 c2 c3' c4 c5 c6 c7 c8 c9 (by omega) (by omega)
        (hsc_le (by omega) s00) (hsc_le (by omega) s01) (hsc_le (by omega) s02)
        (hsc_le (by omega) s10) (hsc_le (by omega) s11) (hsc_le (by omega) s12)
        (hsc_le (by omega) s20) (hsc_le (by omega) s21) (hsc_le (by omega) s22)
    exact h1 n K hn34 hn40 unif linear hdeg_hits h34 h35 h36 h37 h38 h39 h40 hKcap
  · exact h2 n K (by omega) unif linear hdeg_hits hthree hU1M hobs

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
