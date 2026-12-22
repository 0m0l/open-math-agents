import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation

/-!
# Reduction `Erdos19.erdos_19.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1` (`r = 3` Uniform `n = 21`, closes `|K| = 63`)

Applies the **2-Blocker Kempe-Transfer Theorem** (`E19N21K63.two_blocker_boost_exists`) on `Fin 21` to close
the `|K| = 63` case (`90.0%` of `STS(21)` closed, up from `88.6%`), splitting the remaining `64 <= |K| <= 70`
range into two disjoint sub-leaves:
- `H1`: `64 <= |K| <= 67`;
- `H2`: `68 <= |K| <= 70` (near-`STS(21)` top).
-/

namespace E19N21K63

open Finset
open scoped Classical

private def checkNoObsKB (n K_cap : ℕ) : Bool :=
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
              if dmax < a0 + x01 + x02 + c3 then true else
              if dmax < a1 + x01 + x12 + c3 then true else
              if dmax < a2 + x02 + x12 + c3 then true else
              let lb :=
                a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
                a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
                a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
                x01 * max 2 ((a2 + 4) / 3) +
                x02 * max 2 ((a1 + 4) / 3) +
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1
              if K_cap < lb then true else false

private lemma checkNoObsKB_sound {n K_cap : ℕ} (hok : checkNoObsKB n K_cap = true)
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
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K_cap) : False := by
  dsimp only [checkNoObsKB] at hok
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
  exact Bool.noConfusion hs4

set_option maxHeartbeats 4000000 in
private theorem noObsKB_21 : checkNoObsKB 21 62 = true := by decide +kernel

private def U (K' : Finset (Finset (Fin 21))) (c : {A // A ∈ K'} → Fin 21) (v : Fin 21) : Finset (Fin 21) :=
  univ.filter fun γ => ∃ B : {A // A ∈ K'}, v ∈ B.1 ∧ c B = γ

private def H (K' : Finset (Finset (Fin 21))) (T : Finset (Fin 21)) (c : {A // A ∈ K'} → Fin 21)
    (γ : Fin 21) : Finset (Fin 21) :=
  T.filter fun v => γ ∈ U K' c v

private def M (K' : Finset (Finset (Fin 21))) (c : {A // A ∈ K'} → Fin 21) (γ : Fin 21) :
    Finset (Finset (Fin 21)) :=
  K'.filter fun B => ∃ h : B ∈ K', c ⟨B, h⟩ = γ

private def Aset (K' : Finset (Finset (Fin 21))) (T : Finset (Fin 21)) (c : {A // A ∈ K'} → Fin 21)
    (v : Fin 21) : Finset (Fin 21) :=
  univ.filter fun γ => H K' T c γ = {v}

private def Proper (K : Finset (Finset (Fin 21))) (c : {A // A ∈ K} → Fin 21) : Prop :=
  ∀ A B : {A // A ∈ K}, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private lemma no_free_of_uncolorable {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c)
    (γ : Fin 21) : ¬ ∀ B : {A // A ∈ K.erase T}, c B = γ → Disjoint T B.1 := by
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

private lemma no_one_move_of_uncolorable {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (unif : ∀ A ∈ K, A.card = 3)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c) :
    ¬ ∃ (α : Fin 21) (B : {A // A ∈ K.erase T}), c B = α ∧ (T ∩ B.1).Nonempty ∧
      (∀ E : {A // A ∈ K.erase T}, c E = α → (T ∩ E.1).Nonempty → E = B) ∧
      ∃ γ : Fin 21, ∀ E : {A // A ∈ K.erase T}, c E = γ → Disjoint B.1 E.1 := by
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

private lemma M_pairwiseDisjoint {K' : Finset (Finset (Fin 21))}
    {c : {A // A ∈ K'} → Fin 21} (hc : Proper K' c) (γ : Fin 21) :
    (M K' c γ : Set (Finset (Fin 21))).PairwiseDisjoint id := by
  intro E₁ h1 E₂ h2 hne
  obtain ⟨hE1, _, hc1⟩ := mem_filter.mp h1
  obtain ⟨hE2, _, hc2⟩ := mem_filter.mp h2
  by_contra hnd
  exact hc ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ (fun e => hne (congrArg Subtype.val e))
    (not_disjoint_iff_nonempty_inter.mp hnd) (hc1.trans hc2.symm)

private lemma U_card_eq {K' : Finset (Finset (Fin 21))}
    {c : {A // A ∈ K'} → Fin 21} (hc : Proper K' c) (v : Fin 21) :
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

private lemma vertex_deg_le_10 {K : Finset (Finset (Fin 21))}
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (v : Fin 21) : (K.filter fun B => v ∈ B).card ≤ 10 := by
  let S := K.filter fun B => v ∈ B
  have hpw : (S : Set (Finset (Fin 21))).PairwiseDisjoint (fun B => B.erase v) := by
    intro B₁ h1 B₂ h2 hne
    refine disjoint_left.mpr fun w hw1 hw2 => ?_
    have hsub : ({v, w} : Finset (Fin 21)) ⊆ B₁ ∩ B₂ :=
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
  change S.card ≤ 10; omega

private lemma deg_avoid_T_le_9 {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {v : Fin 21} (hvT : v ∈ T) :
    ((K.erase T).filter fun B => v ∈ B).card ≤ 9 := by
  have heq : (K.erase T).filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase T := by
    ext B; simp only [mem_filter, mem_erase]; tauto
  rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
  have := vertex_deg_le_10 unif linear v; omega

private lemma H_nonempty {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c) (γ : Fin 21) :
    (H (K.erase T) T c γ).Nonempty := by
  by_contra hne
  apply no_free_of_uncolorable hfull hc γ
  intro B hcB
  rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
  rintro ⟨v, hv⟩
  exact hne ⟨v, mem_filter.mpr ⟨(mem_inter.mp hv).1, mem_filter.mpr ⟨mem_univ _, B, (mem_inter.mp hv).2, hcB⟩⟩⟩

private lemma H_card_le_M_card {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hTK : T ∈ K) (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {c : {A // A ∈ K.erase T} → Fin 21} (γ : Fin 21) :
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
    have hsub : ({u.1, v.1} : Finset (Fin 21)) ⊆ f u ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvf u, (mem_filter.mp u.2).1⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfeq ▸ hvf v, (mem_filter.mp v.2).1⟩))
    have hle := (card_le_card hsub).trans (linear (f u) (erase_subset _ _ hfK') T hTK (mem_erase.mp hfK').1)
    rw [card_pair (fun e => hne (Subtype.ext e))] at hle; omega
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj

private lemma one_move_bound {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c)
    (γ : Fin 21) {v : Fin 21} (hvT : v ∈ T) (hγv : γ ∉ U (K.erase T) c v) :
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
      have hsub : ({v, w} : Finset (Fin 21)) ⊆ B.1 ∩ T :=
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
    have hsub : ({v, w_of α₁} : Finset (Fin 21)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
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
private lemma kempe_bridge_bound {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 21} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 21} (hαA : α ∈ Aset (K.erase T) T c vi) :
    (univ.filter fun γ : Fin 21 => γ ∉ U (K.erase T) c vi).card ≤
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
  let Bα_out : Finset (Fin 21) := Bα.1.erase vi
  have hBα_out_card : Bα_out.card = 2 := by
    rw [card_erase_of_mem hviBα, unif Bα.1 (erase_subset _ _ Bα.2)]
  have hBα_out_notT : ∀ u ∈ Bα_out, u ∉ T := by
    intro u hu huT
    have hne : u ≠ vi := (mem_erase.mp hu).1
    have hsub : ({vi, u} : Finset (Fin 21)) ⊆ Bα.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hviBα, hviT⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bα.1 (erase_subset _ _ Bα.2) T hTK (mem_erase.mp Bα.2).1)
    rw [card_pair hne.symm] at hle; omega
  let Rα : Finset (Finset (Fin 21)) := (M K' c α).erase Bα.1
  have hBαM : Bα.1 ∈ M K' c α := mem_filter.mpr ⟨Bα.2, Bα.2, hcBα⟩
  have hRα_card : Rα.card = (M K' c α).card - 1 := card_erase_of_mem hBαM
  let VR : Finset (Fin 21) := Rα.biUnion id
  have hRα_pw : (Rα : Set (Finset (Fin 21))).PairwiseDisjoint id :=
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
  let Copp : Finset (Fin 21) := univ.filter fun γ => γ ∉ U K' c vi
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
      let c' : {A // A ∈ K'} → Fin 21 := fun E =>
        if kreach Bα E then (if c E = α then γ else if c E = γ then α else c E) else c E
      have hc' : Proper K' c' := by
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
      have hsub : ({(f γ₁).1.1, z} : Finset (Fin 21)) ⊆ (E1 γ₁).1 ∩ (E1 γ₂).1 :=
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
      have hsub : ({(g γ₁).1.1, (g γ₁).2.1} : Finset (Fin 21)) ⊆ (E2 γ₁).1 ∩ (E2 γ₂).1 :=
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

private lemma triple_swap12 {a b c : Fin 21} : ({a, b, c} : Finset (Fin 21)) = {b, a, c} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_swap23 {a b c : Fin 21} : ({a, b, c} : Finset (Fin 21)) = {a, c, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot1 {a b c : Fin 21} : ({a, b, c} : Finset (Fin 21)) = {b, c, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rot2 {a b c : Fin 21} : ({a, b, c} : Finset (Fin 21)) = {c, a, b} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma triple_rev {a b c : Fin 21} : ({a, b, c} : Finset (Fin 21)) = {c, b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma pair_swap {α : Type*} [DecidableEq α] {a b : α} : ({a, b} : Finset α) = {b, a} := by
  ext x; simp only [mem_insert, mem_singleton]; tauto

private lemma singleton_card_ge_3 {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 21} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {α : Fin 21} (hαA : α ∈ Aset (K.erase T) T c vi) :
    3 ≤ (M (K.erase T) c α).card := by
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hU9 : (U (K.erase T) c vi).card ≤ 9 := by
    rw [U_card_eq hc vi]; exact deg_avoid_T_le_9 hTK unif linear hviT
  have hcomp : 12 ≤ (univ.filter fun γ : Fin 21 => γ ∉ U (K.erase T) c vi).card := by
    have hs : (univ.filter fun γ : Fin 21 => γ ∉ U (K.erase T) c vi) = univ \ U (K.erase T) c vi := by
      ext γ; simp
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have hkb := kempe_bridge_bound hTK unif linear hfull hc hvij hvik hvjk hT3 hαA
  have hpos : 1 ≤ (M (K.erase T) c α).card := by
    have h1 := H_card_le_M_card hTK linear (c := c) α
    rw [(mem_filter.mp hαA).2, card_singleton] at h1; exact h1
  omega

set_option maxHeartbeats 1600000 in
/-- **2-Blocker Kempe-Transfer Lemma**:
If `γ` hits `T = {vi, vj, vk}` at `{vj, vk}` with `M(γ) = {Bj, Bk}` (`|M(γ)| = 2`), and `β ∉ U(vj)`
has neither a triple joining `Bj \ {vj}` to `{vi, vk}` nor a triple joining `Bj \ {vj}` to `Bk \ {vk}`,
then `β` hits BOTH vertices of `Bj \ {vj}` (via two triples disjoint from `T`), and if `β ∈ Aset vi`
then `|Aset vk| + 6 <= 3 * |M(β)|`. -/
private lemma two_blocker_kempe_transfer {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 21} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 21} {Bj Bk : {A // A ∈ K.erase T}}
    (hBj_ne_Bk : Bj ≠ Bk) (hcBj : c Bj = γ) (hcBk : c Bk = γ)
    (hvjBj : vj ∈ Bj.1) (hvkBk : vk ∈ Bk.1)
    (hMγ : M (K.erase T) c γ = {Bj.1, Bk.1})
    {β : Fin 21} (hβvj : β ∉ U (K.erase T) c vj)
    (hno1 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (vi ∈ E.1 ∨ vk ∈ E.1))
    (hno2 : ¬ ∃ E : {A // A ∈ K.erase T}, c E = β ∧ (E.1 ∩ Bj.1.erase vj).Nonempty ∧ (E.1 ∩ Bk.1.erase vk).Nonempty) :
    ((M (K.erase T) c β).filter fun E => (E ∩ Bj.1.erase vj).Nonempty).card = 2 ∧
    (β ∈ Aset (K.erase T) T c vi → (Aset (K.erase T) T c vk).card + 6 ≤ 3 * (M (K.erase T) c β).card) := by
  let K' := K.erase T
  let P := Bj.1.erase vj
  let Q := Bk.1.erase vk
  have hviT : vi ∈ T := hT3 ▸ by simp
  have hvjT : vj ∈ T := hT3 ▸ by simp
  have hvkT : vk ∈ T := hT3 ▸ by simp
  have hγU_vj : γ ∈ U K' c vj := mem_filter.mpr ⟨mem_univ _, Bj, hvjBj, hcBj⟩
  have hβneγ : β ≠ γ := fun h => hβvj (h ▸ hγU_vj)
  have hBj_notT : ∀ z ∈ T, z ∈ Bj.1 → z = vj := by
    intro z hzT hzBj; by_contra hne
    have hsub : ({vj, z} : Finset (Fin 21)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBj, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hBk_notT : ∀ z ∈ T, z ∈ Bk.1 → z = vk := by
    intro z hzT hzBk; by_contra hne
    have hsub : ({vk, z} : Finset (Fin 21)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzBk, hzT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (Ne.symm hne)] at hle; omega
  have hPcard : P.card = 2 := by rw [card_erase_of_mem hvjBj, unif Bj.1 (erase_subset _ _ Bj.2)]
  -- Swap γ and β on {Bj} ∪ Cβ
  let c' : {A // A ∈ K'} → Fin 21 := fun E =>
    if E = Bj then β else if c E = β ∧ (E.1 ∩ P).Nonempty then γ else c E
  have hCβ_disj_Bk : ∀ E : {A // A ∈ K'}, c E = β → (E.1 ∩ P).Nonempty → Disjoint E.1 Bk.1 := by
    intro E hcE hEP
    refine disjoint_left.mpr fun w hwE hwBk => ?_
    by_cases hwvk : w = vk
    · exact hno1 ⟨E, hcE, hEP, Or.inr (hwvk ▸ hwE)⟩
    · exact hno2 ⟨E, hcE, hEP, ⟨w, mem_inter.mpr ⟨hwE, mem_erase.mpr ⟨hwvk, hwBk⟩⟩⟩⟩
  have hc' : Proper K' c' := by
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
  -- Describe M c' γ and H c' γ
  let S_hit := (M K' c β).filter fun E => (E ∩ P).Nonempty
  have hBk_not_Shit : Bk.1 ∉ S_hit := by
    intro hmem
    have hβEq : c Bk = β := by
      obtain ⟨_, _, hcB⟩ := mem_filter.mp (mem_filter.mp hmem).1
      exact hcB
    exact hβneγ (hβEq.symm.trans hcBk)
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
    singleton_card_ge_3 hTK unif linear hfull hc' hvjk.symm hvik.symm hvij.symm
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
  -- Now prove |Aset vk| + 6 ≤ 3 * |M β| using one_move_bound on (c', β, vk)!
  have hHβ : H K' T c β = {vi} := (mem_filter.mp hβAi).2
  have hβM_ge3 : 3 ≤ (M K' c β).card :=
    singleton_card_ge_3 hTK unif linear hfull hc hvij hvik hvjk hT3 hβAi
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
/-- **2-Blocker Counting Lemma**:
Under `STS(19)` (`9`-regular) with `H(γ) = {vj, vk}`, `M(γ) = {Bj, Bk}`, and `|Aset vi| = 4`,
there exists a color `α ∈ Aset vi` whose `vi`-blocker hits `Bj \ {vj}` AND whose `|M(α)|` satisfies
`|Aset vj| + 6 <= 3 * |M(α)|` (via `two_blocker_kempe_transfer` at `Bk`). -/
private lemma two_blocker_boost_exists {K : Finset (Finset (Fin 21))} {T : Finset (Fin 21)}
    (hTK : T ∈ K) (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hfull : ¬ ∃ c : {A // A ∈ K} → Fin 21, Proper K c)
    {c : {A // A ∈ K.erase T} → Fin 21} (hc : Proper (K.erase T) c)
    {vi vj vk : Fin 21} (hvij : vi ≠ vj) (hvik : vi ≠ vk) (hvjk : vj ≠ vk) (hT3 : T = {vi, vj, vk})
    {γ : Fin 21} {Bj Bk : {A // A ∈ K.erase T}}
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
    have hsub : ({vj, u} : Finset (Fin 21)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hQ_notT : ∀ u ∈ Q, u ∉ T := by
    intro u hu huT
    have hsub : ({vk, u} : Finset (Fin 21)) ⊆ Bk.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hu).2, huT⟩))
    have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
    rw [card_pair (mem_erase.mp hu).1.symm] at hle; omega
  have hγ_not_Uvi : γ ∉ U K' c vi := by
    intro hmem; obtain ⟨E, hviE, hcE⟩ := (mem_filter.mp hmem).2
    have hEM : E.1 ∈ M K' c γ := mem_filter.mpr ⟨E.2, E.2, hcE⟩
    rw [hMγ, mem_insert, mem_singleton] at hEM
    rcases hEM with hEq | hEq
    · have hsub : ({vj, vi} : Finset (Fin 21)) ⊆ Bj.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvjBj, hvjT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
      rw [card_pair hvij.symm] at hle; omega
    · have hsub : ({vk, vi} : Finset (Fin 21)) ⊆ Bk.1 ∩ T :=
        insert_subset (mem_inter.mpr ⟨hvkBk, hvkT⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hEq ▸ hviE, hviT⟩))
      have hle := (card_le_card hsub).trans (linear Bk.1 (erase_subset _ _ Bk.2) T hTK (mem_erase.mp Bk.2).1)
      rw [card_pair hvik.symm] at hle; omega
  -- Every α ∈ Aset vi has its unique vi-blocker hitting P ∪ Q, forming a bijection Aset vi -> P ∪ Q!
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
      have hsub : ({vi, w} : Finset (Fin 21)) ⊆ B.1 ∩ T :=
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
    have hsub : ({vi, w_of α₁} : Finset (Fin 21)) ⊆ (B_of α₁).1 ∩ (B_of α₂).1 :=
      insert_subset (mem_inter.mpr ⟨hBvi α₁, hBvi α₂⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwB α₁, hweq ▸ hwB α₂⟩))
    have hle := (card_le_card hsub).trans
      (linear (B_of α₁).1 (erase_subset _ _ (B_of α₁).2) (B_of α₂).1 (erase_subset _ _ (B_of α₂).2) hBne)
    rw [card_pair hwvi.symm] at hle; omega
  have hPQ_card : (P ∪ Q).card = 4 := by rw [card_union_of_disjoint hPQ_disj, hPcard, hQcard]
  have hwbij : Function.Bijective (fun α : {x // x ∈ Si} => (⟨w_of α, hwPQ α⟩ : {x // x ∈ P ∪ Q})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hwinj, ?_⟩
    simp only [Fintype.card_coe]; rw [hAi4, hPQ_card]
  -- Every triple E ∈ K' containing vi and w ∈ P ∪ Q MUST equal B_of (α_w) with color in Si!
  have h_vi_w_uniq : ∀ (E : {A // A ∈ K'}) (w : Fin 21) (hw : w ∈ P ∪ Q),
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
    have hsub : ({vi, w} : Finset (Fin 21)) ⊆ E.1 ∩ (B_of α).1 :=
      insert_subset (mem_inter.mpr ⟨hviE, hBvi α⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwE, hwa ▸ hwB α⟩))
    have hle := (card_le_card hsub).trans
      (linear E.1 (erase_subset _ _ E.2) (B_of α).1 (erase_subset _ _ (B_of α).2) (fun e => hne (Subtype.ext e)))
    rw [card_pair hwvi.symm] at hle; omega
  -- Split Si into Si_j (w ∈ P, size 2) and Si_k (w ∈ Q, size 2)
  let Si_j := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ P).Nonempty
  let Si_k := Si.filter fun α => ∃ E ∈ M K' c α, vi ∈ E ∧ (E ∩ Q).Nonempty
  have hSij_iff : ∀ α : {x // x ∈ Si}, α.1 ∈ Si_j ↔ w_of α ∈ P := by
    intro α; constructor
    · intro hmem
      obtain ⟨E, hEM, hviE, u, hu⟩ := (mem_filter.mp hmem).2
      obtain ⟨hEK', _, hcE⟩ := mem_filter.mp hEM
      obtain ⟨α', hEeq, hw'⟩ := h_vi_w_uniq ⟨E, hEK'⟩ u (mem_union_left _ (mem_inter.mp hu).2) hviE (mem_inter.mp hu).1
      have hαeq : α' = α := by
        have hce : α'.1 = α.1 := (hBc α').symm.trans (hEeq ▸ hcE)
        exact Subtype.ext hce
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
  -- Bridge triples Br = {E ∈ K' | (E ∩ P).Nonempty ∧ (E ∩ Q).Nonempty}: |Br| ≤ 4, disjoint from T!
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
      have hsub : ({(g E₁).1.1, (g E₁).2.1} : Finset (Fin 21)) ⊆ E₁.1 ∩ E₂.1 :=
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
      have hsub : ({vj, p} : Finset (Fin 21)) ⊆ E ∩ Bj.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvjBj⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpE, (mem_erase.mp hpP).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bj.1 (erase_subset _ _ Bj.2) hEne)
      rw [card_pair (mem_erase.mp hpP).1.symm] at hle; omega
    · rw [hz] at hzE
      have hEne : E ≠ Bk.1 := fun h => disjoint_left.mp hBj_disj_Bk (mem_erase.mp hpP).2 (h ▸ hpE)
      have hsub : ({vk, q} : Finset (Fin 21)) ⊆ E ∩ Bk.1 :=
        insert_subset (mem_inter.mpr ⟨hzE, hvkBk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqE, (mem_erase.mp hqQ).2⟩))
      have hle := (card_le_card hsub).trans (linear E (erase_subset _ _ hEK') Bk.1 (erase_subset _ _ Bk.2) hEne)
      rw [card_pair (mem_erase.mp hqQ).1.symm] at hle; omega
  -- Suppose for contradiction NO α ∈ Si_j satisfies (Aset vj).card + 6 ≤ 3 * (M α).card!
  by_contra hno_boost
  push Not at hno_boost
  -- Then EVERY α ∈ Si_j MUST have a triple in Br!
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
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hvik hvij hvjk.symm
      (hT3.trans triple_swap23) hBj_ne_Bk.symm hcBk hcBj hvkBk hvjBj
      (hMγ.trans pair_swap) hα_not_Uvk hno1 hno2).2 hαSi
    have hlt := hno_boost α hαSi (mem_filter.mp hα).2
    omega
  -- Now count triples in Tj = (K'.erase Bj.1).filter (fun E => (E ∩ P).Nonempty)!
  let Tj := (K'.erase Bj.1).filter fun E => (E ∩ P).Nonempty
  have hTj_le18 : Tj.card ≤ 18 := by
    have hsub : Tj ⊆ P.biUnion (fun p => (K'.erase Bj.1).filter fun E => p ∈ E) := by
      intro E hE
      obtain ⟨hE1, p, hp⟩ := mem_filter.mp hE
      exact mem_biUnion.mpr ⟨p, (mem_inter.mp hp).2, mem_filter.mpr ⟨hE1, (mem_inter.mp hp).1⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ p ∈ P, ((K'.erase Bj.1).filter fun E => p ∈ E).card ≤ ∑ _p ∈ P, 9 := by
      refine sum_le_sum fun p hp => ?_
      have hpK : ((K'.erase Bj.1).filter fun E => p ∈ E) ⊆ (K.filter fun E => p ∈ E).erase Bj.1 := by
        intro E hE
        obtain ⟨hE1, hpE⟩ := mem_filter.mp hE
        exact mem_erase.mpr ⟨(mem_erase.mp hE1).1, mem_filter.mpr ⟨erase_subset _ _ (mem_erase.mp hE1).2, hpE⟩⟩
      have hle := card_le_card hpK
      rw [card_erase_of_mem (mem_filter.mpr ⟨erase_subset _ _ Bj.2, (mem_erase.mp hp).2⟩)] at hle
      have hp10 := vertex_deg_le_10 unif linear p; omega
    have h3 : ∑ _p ∈ P, 9 = 18 := by rw [sum_const, smul_eq_mul, hPcard]
    omega
  -- Partition color contributions to Tj over Copp_j = univ.filter (· ∉ U K' c vj) (size >= 12)!
  let Coppj := univ.filter fun β : Fin 21 => β ∉ U K' c vj
  have hCoppj_card : 12 ≤ Coppj.card := by
    have hs : Coppj = univ \ U K' c vj := by ext β; simp [Coppj]
    rw [hs, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, U_card_eq hc vj]
    have := deg_avoid_T_le_9 hTK unif linear hvjT; omega
  have hSi_sub_Coppj : Si ⊆ Coppj := by
    intro α hα; refine mem_filter.mpr ⟨mem_univ _, fun hmem => ?_⟩
    have hj : vj ∈ H K' T c α := mem_filter.mpr ⟨hvjT, hmem⟩
    rw [(mem_filter.mp hα).2, mem_singleton] at hj; exact hvij hj.symm
  let Rest := Coppj \ Si
  have hRest_card : 8 ≤ Rest.card := by
    rw [card_sdiff_of_subset hSi_sub_Coppj, hAi4]; omega
  -- Define T_col β = (M K' c β) ∩ Tj; note disjoint across distinct β!
  let Tcol : Fin 21 → Finset (Finset (Fin 21)) := fun β => (M K' c β) ∩ Tj
  have hTcol_pw : (Coppj : Set (Fin 21)).PairwiseDisjoint Tcol := by
    intro β₁ _ β₂ _ hne
    refine disjoint_left.mpr fun E h1 h2 => ?_
    obtain ⟨_, _, hc1⟩ := mem_filter.mp (mem_inter.mp h1).1
    obtain ⟨_, _, hc2⟩ := mem_filter.mp (mem_inter.mp h2).1
    exact hne (hc1.symm.trans hc2)
  have hTcol_sub : Coppj.biUnion Tcol ⊆ Tj := by
    intro E hE; obtain ⟨_, _, h2⟩ := mem_biUnion.mp hE; exact (mem_inter.mp h2).2
  have hsum_le18 : ∑ β ∈ Coppj, (Tcol β).card ≤ 18 := by
    have hle := card_le_card hTcol_sub
    rw [card_biUnion hTcol_pw] at hle; omega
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
  -- Lower bound Tcol on Si_j: each α ∈ Si_j has B_α ∈ Tcol α \ Br PLUS M α ∩ Br ⊆ Tcol α!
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
  -- Split Si_k into those with M α ∩ Br nonempty (Sik_br) and empty (Sik_no)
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
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hα_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq α (hSi_sub_Coppj hαSi), htr]
  -- Split Rest (size 7) into A1 (hits vk at P, <= 2), A2 (not in A1, hits Br), A3 (rest -> Tcol >= 2!)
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
      have hsub : ({(f β₁).1, vk} : Finset (Fin 21)) ⊆ (Ef β₁).1 ∩ (Ef β₂).1 :=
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
    have htr := (two_blocker_kempe_transfer hTK unif linear hfull hc hvij hvik hvjk hT3
      hBj_ne_Bk hcBj hcBk hvjBj hvkBk hMγ hβ_not_Uvj hno1 hno2).1
    rw [hM_Tj_eq β hβCopp, htr]
  -- Count Br usage by Si and A2: (∑ α ∈ Si, |M α ∩ Br|) + A2.card ≤ |Br| ≤ 4!
  let br_col : Fin 21 → Finset (Finset (Fin 21)) := fun β => M K' c β ∩ Br
  have hbr_pw : ((Si ∪ A2 : Finset (Fin 21)) : Set (Fin 21)).PairwiseDisjoint br_col := by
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
  have hbr_sum_le4 : (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) + A2.card ≤ 4 := by
    have h1 := (card_le_card hbr_sub).trans hBr_le4
    rw [card_biUnion hbr_pw, sum_union hSi_disj_A2] at h1
    have hA2_br : A2.card ≤ ∑ β ∈ A2, (br_col β).card := by
      calc A2.card = ∑ _β ∈ A2, 1 := by simp
        _ ≤ ∑ β ∈ A2, (br_col β).card := sum_le_sum fun β hβ => card_pos.mpr (mem_filter.mp hβ).2
    have hSi_eq : Si = Si_j ∪ Si_k := by
      ext α; constructor
      · intro hα
        rcases mem_union.mp (hwPQ ⟨α, hα⟩) with hp | hq
        · exact mem_union_left _ ((hSij_iff ⟨α, hα⟩).mpr hp)
        · exact mem_union_right _ ((hSik_iff ⟨α, hα⟩).mpr hq)
      · intro hα; rcases mem_union.mp hα with h | h
        · exact (mem_filter.mp h).1
        · exact (mem_filter.mp h).1
    have hSik_sub : Sik_br ⊆ Si_k := filter_subset _ _
    have hSik_le : ∑ α ∈ Sik_br, (br_col α).card ≤ ∑ α ∈ Si_k, (br_col α).card :=
      sum_le_sum_of_subset hSik_sub
    rw [hSi_eq, sum_union hSij_disj_Sik] at h1
    dsimp only [br_col] at h1 hA2_br hSik_le
    omega
  -- Sum lower bounds on Tcol over Coppj = Si_j ∪ Sik_br ∪ Sik_no ∪ A1 ∪ A2 ∪ A3!
  have hbi_ge : 2 + Sik_br.card ≤ (∑ α ∈ Si_j, (M K' c α ∩ Br).card) + (∑ α ∈ Sik_br, (M K' c α ∩ Br).card) := by
    have h1 : 2 ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := by
      calc 2 = ∑ _α ∈ Si_j, 1 := by simp [hSij_card]
        _ ≤ ∑ α ∈ Si_j, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (hSij_in_Br α hα)
    have h2 : Sik_br.card ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := by
      calc Sik_br.card = ∑ _α ∈ Sik_br, 1 := by simp
        _ ≤ ∑ α ∈ Sik_br, (M K' c α ∩ Br).card := sum_le_sum fun α hα => card_pos.mpr (mem_filter.mp hα).2
    omega
  have hSi_eq : Si = Si_j ∪ Si_k := by
    ext α; constructor
    · intro hα
      rcases mem_union.mp (hwPQ ⟨α, hα⟩) with hp | hq
      · exact mem_union_left _ ((hSij_iff ⟨α, hα⟩).mpr hp)
      · exact mem_union_right _ ((hSik_iff ⟨α, hα⟩).mpr hq)
    · intro hα; rcases mem_union.mp hα with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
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
  have hRest_sum : 8 ≤ A1.card + A2.card + A3.card := by
    have h1 : (Rest \ A1).card = A2.card + A3.card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRA1_eq]
    have h2 : Rest.card = A1.card + (Rest \ A1).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, ← hRest_eq]
    omega
  omega


private def checkN21K63 : Bool :=
  (List.range 10).all fun a0 =>
    (List.range 10).all fun a1 =>
      if a1 < a0 then true else
      (List.range 10).all fun a2 =>
        if a2 < a1 then true else
        let c1 := a0 + a1 + a2
        if 21 < c1 then true else
        (List.range 10).all fun c3 =>
          if 21 < c1 + c3 then true else
          if 9 < a2 + c3 then true else
          let c2 := 21 - c1 - c3
          let D := 42 - c1 + c3
          if (List.range 10).all (fun m0 =>
              let m := m0 + 1
              if 3 * m < D + 3 then true else
              if m * m + 189 < m * (D + 4) then true else false) then true else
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
                x12 * max 2 ((a0 + 4) / 3) + 3 * c3
              if 62 < lb then true else
              (a0 == 4 && 7 <= a1 && 7 <= a2 && x12 == 1 && c3 == 0)

set_option maxHeartbeats 8000000 in
private theorem checkN21K63_ok : checkN21K63 = true := by decide +kernel

private lemma n21_k63_forces {a0 a1 a2 x01 x02 x12 c3 m : ℕ}
    (h1 : a0 ≤ a1) (h2 : a1 ≤ a2)
    (h3 : a0 + a1 + a2 + x01 + x02 + x12 + c3 = 21)
    (h4 : a0 + x01 + x02 + c3 ≤ 9)
    (h5 : a1 + x01 + x12 + c3 ≤ 9)
    (h6 : a2 + x02 + x12 + c3 ≤ 9)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 10)
    (hD3 : 42 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m)
    (hst : m * (42 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 189)
    (hlb : a0 * max 3 ((a2 + 3) / 3) +
      a1 * max 3 ((a2 + 3) / 3) +
      a2 * max 3 ((a1 + 3) / 3) +
      x01 * max 2 ((a2 + 4) / 3) +
      x02 * max 2 ((a1 + 4) / 3) +
      x12 * max 2 ((a0 + 4) / 3) + 3 * c3 ≤ 62) :
    a0 = 4 ∧ 7 ≤ a1 ∧ 7 ≤ a2 ∧ x12 = 1 ∧ c3 = 0 := by
  have hok := checkN21K63_ok
  dsimp only [checkN21K63] at hok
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
      (if 3 * (x + 1) < 42 - (a0 + a1 + a2) + c3 + 3 then true
       else if (x + 1) * (x + 1) + 189 < (x + 1) * (42 - (a0 + a1 + a2) + c3 + 4) then true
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
  have hx12 : 21 - (a0 + a1 + a2) - c3 - x01 - x02 = x12 := by omega
  rw [hx12, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hs4
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs4
  exact ⟨hs4.1.1.1.1, hs4.1.1.1.2, hs4.1.1.2, hs4.1.2, hs4.2⟩

set_option maxHeartbeats 2400000 in
private theorem close_n21_k63 (K : Finset (Finset (Fin 21)))
    (unif : ∀ A ∈ K, A.card = 3)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (h63 : K.card = 63) :
    ∃ c : {A // A ∈ K} → Fin 21, Proper K c := by
  by_contra hfull
  have hKne : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨T, hTK, hTmin⟩ := exists_min_image K (fun B => ∑ v ∈ B, (K.filter fun A => v ∈ A).card) hKne
  let K' := K.erase T
  have hK'card : K'.card = 62 := by rw [card_erase_of_mem hTK, h63]
  have hcol' : ∃ c : {A // A ∈ K'} → Fin 21, Proper K' c := by
    have hno_obs : ¬ ∃ a0 a1 a2 x01 x02 x12 c3 m : ℕ,
        a0 ≤ a1 ∧ a1 ≤ a2 ∧ a0 + a1 + a2 + x01 + x02 + x12 + c3 = 21 ∧
        a0 + x01 + x02 + c3 ≤ (21 - 3) / 2 ∧
        a1 + x01 + x12 + c3 ≤ (21 - 3) / 2 ∧
        a2 + x02 + x12 + c3 ≤ (21 - 3) / 2 ∧
        1 ≤ m ∧ m ≤ (21 - 1) / 2 ∧
        2 * 21 - (a0 + a1 + a2) + c3 + 3 ≤ 3 * m ∧
        m * (2 * 21 - (a0 + a1 + a2) + c3 + 4) ≤ m * m + 3 * K'.card ∧
        a0 * max 1 (max ((a2 + 3) / 3) ((a1 + a2 + x12 + 7) / 6)) +
        a1 * max 1 (max ((a2 + 3) / 3) ((a0 + a2 + x02 + 7) / 6)) +
        a2 * max 1 (max ((a1 + 3) / 3) ((a0 + a1 + x01 + 7) / 6)) +
        x01 * max 2 ((a2 + 4) / 3) +
        x02 * max 2 ((a1 + 4) / 3) +
        x12 * max 2 ((a0 + 4) / 3) + 3 * c3 + 1 ≤ K'.card := by
      rintro ⟨a0, a1, a2, x01, x02, x12, c3, m, c1, c2, c3', c4, c5, c6, c7, c8, c9, c10, c11⟩
      exact checkNoObsKB_sound noObsKB_21 c1 c2 c3' c4 c5 c6 c7 c8 c9
        (by rw [hK'card] at c10; omega) (by rw [hK'card] at c11; omega)
    exact E19KempeBridge.kempe_bridge_star K'.card K' le_rfl
      (fun A hA => unif A (erase_subset _ _ hA))
      (fun A hA B hB => linear A (erase_subset _ _ hA) B (erase_subset _ _ hB))
      hno_obs
  obtain ⟨c, hc⟩ := hcol'
  -- Name the 3 vertices of T and sort by |Aset| so a0 ≤ a1 ≤ a2
  obtain ⟨w0, w1, w2, hw01, hw02, hw12, hTw⟩ := card_eq_three.mp (unif T hTK)
  have hex_sorted : ∃ v0 v1 v2 : Fin 21, v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 ∧ T = {v0, v1, v2} ∧
      (Aset K' T c v0).card ≤ (Aset K' T c v1).card ∧
      (Aset K' T c v1).card ≤ (Aset K' T c v2).card := by
    by_cases h01 : (Aset K' T c w0).card ≤ (Aset K' T c w1).card
    · by_cases h12 : (Aset K' T c w1).card ≤ (Aset K' T c w2).card
      · exact ⟨w0, w1, w2, hw01, hw02, hw12, hTw, h01, h12⟩
      · by_cases h02 : (Aset K' T c w0).card ≤ (Aset K' T c w2).card
        · exact ⟨w0, w2, w1, hw02, hw01, hw12.symm, hTw.trans triple_swap23, h02, by omega⟩
        · exact ⟨w2, w0, w1, hw02.symm, hw12.symm, hw01, hTw.trans triple_rot2, by omega, h01⟩
    · by_cases h02 : (Aset K' T c w0).card ≤ (Aset K' T c w2).card
      · exact ⟨w1, w0, w2, hw01.symm, hw12, hw02, hTw.trans triple_swap12, by omega, h02⟩
      · by_cases h12 : (Aset K' T c w1).card ≤ (Aset K' T c w2).card
        · exact ⟨w1, w2, w0, hw12, hw01.symm, hw02.symm, (hTw.trans triple_swap12).trans triple_swap23, h12, by omega⟩
        · exact ⟨w2, w1, w0, hw12.symm, hw02.symm, hw01.symm, hTw.trans triple_rev, by omega, by omega⟩
  obtain ⟨v0, v1, v2, hv01, hv02, hv12, hT3, ha01, ha12⟩ := hex_sorted
  have hv0T : v0 ∈ T := hT3 ▸ by simp
  have hv1T : v1 ∈ T := hT3 ▸ by simp
  have hv2T : v2 ∈ T := hT3 ▸ by simp
  let S0 := Aset K' T c v0
  let S1 := Aset K' T c v1
  let S2 := Aset K' T c v2
  let S01 := univ.filter fun δ : Fin 21 => H K' T c δ = {v0, v1}
  let S02 := univ.filter fun δ : Fin 21 => H K' T c δ = {v0, v2}
  let S12 := univ.filter fun δ : Fin 21 => H K' T c δ = {v1, v2}
  let C3 := univ.filter fun δ : Fin 21 => H K' T c δ = {v0, v1, v2}
  have hclass : ∀ δ : Fin 21,
      δ ∈ S0 ∨ δ ∈ S1 ∨ δ ∈ S2 ∨ δ ∈ S01 ∨ δ ∈ S02 ∨ δ ∈ S12 ∨ δ ∈ C3 := by
    intro δ
    have hne := H_nonempty hfull hc δ
    have hsub : H K' T c δ ⊆ {v0, v1, v2} := by rw [← hT3]; exact filter_subset _ _
    by_cases h1 : v0 ∈ H K' T c δ <;> by_cases h2 : v1 ∈ H K' T c δ <;> by_cases h3 : v2 ∈ H K' T c δ
    · right; right; right; right; right; right
      refine mem_filter.mpr ⟨mem_univ _, subset_antisymm hsub ?_⟩
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact (h3 hx).elim
      · rintro (rfl | rfl) <;> assumption
    · right; right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact Or.inl rfl; exact (h2 hx).elim; exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    · left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; rfl; exact (h2 hx).elim; exact (h3 hx).elim
      · rintro rfl; exact h1
    · right; right; right; right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_insert, mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact (h1 hx).elim; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    · right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact (h1 hx).elim; rfl; exact (h3 hx).elim
      · rintro rfl; exact h2
    · right; right; left
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext x; simp only [mem_singleton]; constructor
      · intro hx; have := hsub hx; simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl; exact (h1 hx).elim; exact (h2 hx).elim; rfl
      · rintro rfl; exact h3
    · exfalso; obtain ⟨x, hx⟩ := hne
      have := hsub hx; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl; exact h1 hx; exact h2 hx; exact h3 hx
  have hcard3 : ({v0, v1, v2} : Finset (Fin 21)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hv01, hv02]), card_pair hv12]
  have hd_all : ∀ (S : Finset (Fin 21)) (X : Finset (Fin 21)),
      (∀ δ ∈ X, H K' T c δ ≠ S) →
      Disjoint X (univ.filter fun δ => H K' T c δ = S) := by
    intro S X hX; refine disjoint_left.mpr fun δ h1 h2 => hX δ h1 (mem_filter.mp h2).2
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
        · have hm : v2 ∈ ({v0, v1} : Finset (Fin 21)) := by rw [← h, heq]; simp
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
        · have hm : v2 ∈ ({v0, v1} : Finset (Fin 21)) := by rw [← h, heq]; simp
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
        · have hm : v1 ∈ ({v0, v2} : Finset (Fin 21)) := by rw [← h, heq]; simp
          simp [hv01.symm, hv12] at hm),
      card_union_of_disjoint (hd_all _ _ fun δ hδ heq => by
        have hc' := congrArg card ((mem_filter.mp hδ).2.symm.trans heq); simp [hv02] at hc')]
  have hd0 : S0.card + S01.card + S02.card + C3.card ≤ 9 := by
    rw [← hU0_eq, U_card_eq hc v0]; exact deg_avoid_T_le_9 hTK unif linear hv0T
  have hd1 : S1.card + S01.card + S12.card + C3.card ≤ 9 := by
    rw [← hU1_eq, U_card_eq hc v1]; exact deg_avoid_T_le_9 hTK unif linear hv1T
  have hd2 : S2.card + S02.card + S12.card + C3.card ≤ 9 := by
    rw [← hU2_eq, U_card_eq hc v2]; exact deg_avoid_T_le_9 hTK unif linear hv2T
  have hall_univ : (univ : Finset (Fin 21)) = S0 ∪ S1 ∪ S2 ∪ S01 ∪ S02 ∪ S12 ∪ C3 := by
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
      · have hm : v0 ∈ ({v1, v2} : Finset (Fin 21)) := by rw [← heq, h]; simp
        simp [hv01, hv02] at hm
      · have hm : v0 ∈ ({v1, v2} : Finset (Fin 21)) := by rw [← heq, h]; simp
        simp [hv01, hv02] at hm
  have hdisj_S02 : Disjoint (S0 ∪ S1 ∪ S2 ∪ S01) S02 :=
    hd_all _ _ fun δ hδ heq => by
      simp only [mem_union, S0, S1, S2, S01, Aset, mem_filter, mem_univ, true_and] at hδ
      rcases hδ with ((h | h) | h) | h
      · have hc' := congrArg card (h.symm.trans heq); simp [hv02] at hc'
      · have hc' := congrArg card (h.symm.trans heq); simp [hv02] at hc'
      · have hc' := congrArg card (h.symm.trans heq); simp [hv02] at hc'
      · have hm : v1 ∈ ({v0, v2} : Finset (Fin 21)) := by rw [← heq, h]; simp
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
    · have hm : v0 ∈ ({v2} : Finset (Fin 21)) := by rw [← heq, h]; exact mem_singleton_self v0
      exact hv02 (mem_singleton.mp hm)
    · have hm : v1 ∈ ({v2} : Finset (Fin 21)) := by rw [← heq, h]; exact mem_singleton_self v1
      exact hv12 (mem_singleton.mp hm)
  have hdisj_S1 : Disjoint S0 S1 := by
    refine disjoint_left.mpr fun δ hδ h2 => ?_
    have heq : H K' T c δ = {v1} := (mem_filter.mp h2).2
    have h1 : H K' T c δ = {v0} := (mem_filter.mp hδ).2
    have hm : v0 ∈ ({v1} : Finset (Fin 21)) := by rw [← heq, h1]; exact mem_singleton_self v0
    exact hv01 (mem_singleton.mp hm)
  have h21_eq : S0.card + S1.card + S2.card + S01.card + S02.card + S12.card + C3.card = 21 := by
    have h21 : (univ : Finset (Fin 21)).card = 21 := by simp
    rw [hall_univ, card_union_of_disjoint hdisj_C3, card_union_of_disjoint hdisj_S12,
        card_union_of_disjoint hdisj_S02, card_union_of_disjoint hdisj_S01,
        card_union_of_disjoint hdisj_S2, card_union_of_disjoint hdisj_S1] at h21
    exact h21
  -- Sum of |M δ| across all 21 colors equals |K'| = 62
  have hM_sum62 : ∑ δ : Fin 21, (M K' c δ).card = 62 := by
    have hpw : ((univ : Finset (Fin 21)) : Set (Fin 21)).PairwiseDisjoint (fun δ => M K' c δ) := by
      intro δ₁ _ δ₂ _ hne; refine disjoint_left.mpr fun B h1 h2 => ?_
      obtain ⟨_, _, hc1⟩ := mem_filter.mp h1; obtain ⟨_, _, hc2⟩ := mem_filter.mp h2
      exact hne (hc1.symm.trans hc2)
    have hcov : univ.biUnion (fun δ => M K' c δ) = K' := by
      ext B; simp only [mem_biUnion, mem_univ, true_and, M, mem_filter]
      exact ⟨fun ⟨_, hBK', _, _⟩ => hBK', fun hBK' => ⟨c ⟨B, hBK'⟩, hBK', hBK', rfl⟩⟩
    rw [← card_biUnion hpw, hcov, hK'card]
  -- m-bound from hTmin!
  let D := ∑ v ∈ T, (K'.filter fun B => v ∈ B).card
  have hD_val : D = 42 - (S0.card + S1.card + S2.card) + C3.card := by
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
  obtain ⟨vstar, _, hvmax⟩ := exists_max_image (univ : Finset (Fin 21)) (fun v => (K.filter fun B => v ∈ B).card) ⟨v0, mem_univ _⟩
  let Sstar := K.filter fun B => vstar ∈ B
  let m := Sstar.card
  have hm1 : 1 ≤ m := by
    have hpos : 0 < (K.filter fun B => v0 ∈ B).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hv0T⟩⟩
    have hle := hvmax v0 (mem_univ v0); change (K.filter fun B => v0 ∈ B).card ≤ m at hle; omega
  have hm2 : m ≤ 10 := vertex_deg_le_10 unif linear vstar
  have hD_3m : D + 3 ≤ 3 * m := by
    rw [hD_plus_3]
    calc ∑ v ∈ T, (K.filter fun B => v ∈ B).card ≤ ∑ _v ∈ T, m := sum_le_sum fun v _ => hvmax v (mem_univ v)
      _ = 3 * m := by rw [sum_const, smul_eq_mul, unif T hTK]
  have hstar_bd : m * (D + 4) ≤ m * m + 189 := by
    have hstar_pw : (Sstar : Set (Finset (Fin 21))).PairwiseDisjoint (fun B => B.erase vstar) := by
      intro B₁ hB₁ B₂ hB₂ hne
      refine disjoint_left.mpr fun w hw1 hw2 => ?_
      have hsub : ({vstar, w} : Finset (Fin 21)) ⊆ B₁ ∩ B₂ :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
      have hle := (card_le_card hsub).trans (linear B₁ (mem_filter.mp hB₁).1 B₂ (mem_filter.mp hB₂).1 hne)
      rw [card_pair (mem_erase.mp hw1).1.symm] at hle; omega
    have hstar_sub : Sstar.biUnion (fun B => B.erase vstar) ⊆ univ.erase vstar := by
      intro w hw; obtain ⟨B, _, hwB⟩ := mem_biUnion.mp hw; exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, mem_univ w⟩
    have hsum_all_deg : ∑ w : Fin 21, (K.filter fun B => w ∈ B).card = 189 := by
      calc ∑ w : Fin 21, (K.filter fun B => w ∈ B).card
          = ∑ w : Fin 21, ∑ B ∈ K, if w ∈ B then 1 else 0 := sum_congr rfl fun w _ => by rw [card_filter]
        _ = ∑ B ∈ K, ∑ w : Fin 21, if w ∈ B then 1 else 0 := sum_comm
        _ = ∑ B ∈ K, B.card := sum_congr rfl fun B _ => by rw [← card_filter]; simp
        _ = ∑ _B ∈ K, 3 := sum_congr rfl unif
        _ = 3 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 189 := by rw [h63]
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
    have h3' : (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card) + m ≤ 189 := by
      calc (∑ B ∈ Sstar, ∑ w ∈ B.erase vstar, (K.filter fun A => w ∈ A).card) + m
          = (∑ w ∈ Sstar.biUnion (fun B => B.erase vstar), (K.filter fun A => w ∈ A).card) + m := by
            rw [sum_biUnion hstar_pw]
        _ ≤ (∑ w ∈ univ.erase vstar, (K.filter fun A => w ∈ A).card) + m :=
            Nat.add_le_add_right (sum_le_sum_of_subset hstar_sub) m
        _ = ∑ w : Fin 21, (K.filter fun A => w ∈ A).card := by
            rw [Nat.add_comm]; exact add_sum_erase univ (fun w => (K.filter fun A => w ∈ A).card) (mem_univ vstar)
        _ = 189 := hsum_all_deg
    have hmul : m * (D + 4) = m * (D + 3) + m := by ring
    omega
  -- Per-class lower bounds on |M δ|
  have hlb_S0 : ∀ δ ∈ S0, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
    have h3 : 3 ≤ (M K' c δ).card := singleton_card_ge_3 hTK unif linear hfull hc hv01 hv02 hv12 hT3 hδ
    have hnot : δ ∉ U K' c v2 := fun hmem => by
      have h2 : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, hmem⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at h2; exact hv02 h2.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hnot
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_S1 : ∀ δ ∈ S1, max 3 ((S2.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
    have h3 : 3 ≤ (M K' c δ).card := singleton_card_ge_3 hTK unif linear hfull hc hv01.symm hv12 hv02 (hT3.trans triple_swap12) hδ
    have hnot : δ ∉ U K' c v2 := fun hmem => by
      have h2 : v2 ∈ H K' T c δ := mem_filter.mpr ⟨hv2T, hmem⟩
      rw [(mem_filter.mp hδ).2, mem_singleton] at h2; exact hv12 h2.symm
    have h1m := one_move_bound hTK unif linear hfull hc δ hv2T hnot
    rw [(mem_filter.mp hδ).2, card_singleton] at h1m
    change S2.card + 1 ≤ 3 * (M K' c δ).card at h1m; omega
  have hlb_S2 : ∀ δ ∈ S2, max 3 ((S1.card + 3) / 3) ≤ (M K' c δ).card := fun δ hδ => by
    have h3 : 3 ≤ (M K' c δ).card := singleton_card_ge_3 hTK unif linear hfull hc hv02.symm hv12.symm hv01 (hT3.trans triple_rot2) hδ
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
  have hM_split : ∑ δ : Fin 21, (M K' c δ).card =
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
      S12.card * max 2 ((S0.card + 4) / 3) + 3 * C3.card ≤ 62 := by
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
  obtain ⟨ha0_4, ha1_7, ha2_7, hx12_1, hc3_0⟩ :=
    n21_k63_forces ha01 ha12 h21_eq hd0 hd1 hd2 hm1 hm2 (by rw [← hD_val]; exact hD_3m) (by rw [← hD_val]; exact hstar_bd) hlb_tot
  change 7 ≤ S1.card at ha1_7
  change 7 ≤ S2.card at ha2_7
  -- Extract unique γ ∈ S12, prove |M γ| = 2 and ∀ δ ≠ γ, 3 ≤ |M δ| (hence |M δ| = 3)!
  obtain ⟨γ, hS12_eq⟩ := card_eq_one.mp hx12_1
  have hγ_S12 : γ ∈ S12 := hS12_eq ▸ mem_singleton_self γ
  have hHγ : H K' T c γ = {v1, v2} := (mem_filter.mp hγ_S12).2
  have hge3_ne : ∀ δ : Fin 21, δ ≠ γ → 3 ≤ (M K' c δ).card := by
    intro δ hne
    rcases hclass δ with h | h | h | h | h | h | h
    · have := hlb_S0 δ h; omega
    · have := hlb_S1 δ h; omega
    · have := hlb_S2 δ h; omega
    · have := hlb_S01 δ h; omega
    · have := hlb_S02 δ h; omega
    · rw [hS12_eq, mem_singleton] at h; exact (hne h).elim
    · exact hlb_C3 δ h
  have hMγ_ge2 : 2 ≤ (M K' c γ).card := by have := hlb_S12 γ hγ_S12; omega
  have hsum_er : ∑ δ ∈ univ.erase γ, (M K' c δ).card + (M K' c γ).card = 62 := by
    rw [add_comm, add_sum_erase univ (fun δ => (M K' c δ).card) (mem_univ γ), hM_sum62]
  have hsum_er_ge60 : 60 ≤ ∑ δ ∈ univ.erase γ, (M K' c δ).card := by
    calc 60 = ∑ _δ ∈ univ.erase γ, 3 := by
          rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin]
      _ ≤ ∑ δ ∈ univ.erase γ, (M K' c δ).card := sum_le_sum fun δ hδ => hge3_ne δ (mem_erase.mp hδ).1
  have hMγ_eq2 : (M K' c γ).card = 2 := by omega
  have hM_eq3_ne : ∀ δ : Fin 21, δ ≠ γ → (M K' c δ).card = 3 := by
    intro δ hne
    have hge := hge3_ne δ hne
    by_contra hne3
    have hge4 : 4 ≤ (M K' c δ).card := by omega
    have hδ_in : δ ∈ univ.erase γ := mem_erase.mpr ⟨hne, mem_univ δ⟩
    have hrest : 57 ≤ ∑ x ∈ (univ.erase γ).erase δ, (M K' c x).card := by
      calc 57 = ∑ _x ∈ (univ.erase γ).erase δ, 3 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem hδ_in, card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin]
        _ ≤ ∑ x ∈ (univ.erase γ).erase δ, (M K' c x).card :=
            sum_le_sum fun x hx => hge3_ne x (mem_erase.mp (erase_subset _ _ hx)).1
    have hadd := add_sum_erase (univ.erase γ) (fun x => (M K' c x).card) hδ_in
    omega
  -- Extract Bj, Bk ∈ M(γ) with v1 ∈ Bj, v2 ∈ Bk and apply two_blocker_boost_exists!
  have hv1H : v1 ∈ H K' T c γ := by rw [hHγ]; simp
  have hv2H : v2 ∈ H K' T c γ := by rw [hHγ]; simp
  obtain ⟨Bj, hv1Bj, hcBj⟩ := (mem_filter.mp (mem_filter.mp hv1H).2).2
  obtain ⟨Bk, hv2Bk, hcBk⟩ := (mem_filter.mp (mem_filter.mp hv2H).2).2
  have hBj_ne_Bk : Bj ≠ Bk := by
    intro heq
    have hsub : ({v1, v2} : Finset (Fin 21)) ⊆ Bj.1 ∩ T :=
      insert_subset (mem_inter.mpr ⟨hv1Bj, hv1T⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hv2Bk, hv2T⟩))
    have hle := (card_le_card hsub).trans (linear Bj.1 (erase_subset _ _ Bj.2) T hTK (mem_erase.mp Bj.2).1)
    rw [card_pair hv12] at hle; omega
  have hMγ_eq : M K' c γ = {Bj.1, Bk.1} := by
    have hsub : ({Bj.1, Bk.1} : Finset (Finset (Fin 21))) ⊆ M K' c γ :=
      insert_subset (mem_filter.mpr ⟨Bj.2, Bj.2, hcBj⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨Bk.2, Bk.2, hcBk⟩))
    have h2 : ({Bj.1, Bk.1} : Finset (Finset (Fin 21))).card = 2 :=
      card_pair (fun h => hBj_ne_Bk (Subtype.ext h))
    exact (eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨α, hαS0, _, hboost⟩ := two_blocker_boost_exists hTK unif linear hfull hc hv01 hv02 hv12 hT3
    hBj_ne_Bk hcBj hcBk hv1Bj hv2Bk hMγ_eq ha0_4
  have hα_ne_γ : α ≠ γ := fun h => by
    have h1 := (mem_filter.mp hαS0).2
    rw [h, hHγ] at h1
    have hc' := congrArg card h1; rw [card_pair hv12, card_singleton] at hc'; omega
  have hMα3 := hM_eq3_ne α hα_ne_γ
  change S1.card + 6 ≤ 3 * (M K' c α).card at hboost
  omega

end E19N21K63

namespace OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `n = 21`, `64 <= |K| <= 67` (`3`-uniform linear hypergraphs). -/
def H1 : Prop := ∀ (K : Finset (Finset (Fin 21))),
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, 21 ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  64 ≤ K.card → K.card ≤ 67 →
  ∃ c : K → Fin 21, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- H2: `n = 21`, `68 <= |K| <= 70` (`3`-uniform linear hypergraphs, near-`STS(21)`). -/
def H2 : Prop := ∀ (K : Finset (Finset (Fin 21))),
  (∀ A ∈ K, A.card = 3) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, 21 ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  68 ≤ K.card → K.card ≤ 70 →
  ∃ c : K → Fin 21, ∀ A B : K, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 K unif linear hdeg_hits h63 h70 _
  by_cases h64 : 64 ≤ K.card
  · by_cases h67 : K.card ≤ 67
    · exact h1 K unif linear hdeg_hits h64 h67
    · exact h2 K unif linear hdeg_hits (by omega) h70
  · exact E19N21K63.close_n21_k63 K unif linear (by omega)

end OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
