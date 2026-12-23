import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1

namespace E19H21Shared_H2

open Finset
open scoped Classical

theorem sum_ex_le_30 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hLcard : 36 ≤ L.card) :
    ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card.choose 2 - 1) ≤ 30 := by
  have hsum : ∑ a ∈ L, a.card.choose 2 = 66 := by
    have hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (a.powersetCard 2) (b.powersetCard 2) := by
      intro a ha b hb hne
      rw [Finset.disjoint_left]; intro p hpa hpb
      obtain ⟨hpa_sub, hpa2⟩ := Finset.mem_powersetCard.mp hpa
      obtain ⟨hpb_sub, _⟩ := Finset.mem_powersetCard.mp hpb
      have hsub : p ⊆ a ∩ b := fun x hx => Finset.mem_inter.mpr ⟨hpa_sub hx, hpb_sub hx⟩
      have := Finset.card_le_card hsub; have := hlin a ha b hb hne; omega
    have hbi : L.biUnion (fun a => a.powersetCard 2) = (Finset.univ : Finset (Fin 12)).powersetCard 2 := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨_, _, _, h2⟩; exact h2
      · intro h2
        obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
        obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
        refine ⟨e, heL, ?_, Finset.card_pair hij⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    have hc := congrArg Finset.card hbi
    rw [Finset.card_biUnion hdisj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hc
    have h66 : Nat.choose 12 2 = 66 := by decide
    rw [h66] at hc
    calc ∑ a ∈ L, a.card.choose 2 = ∑ a ∈ L, (a.powersetCard 2).card :=
          Finset.sum_congr rfl (fun a _ => (Finset.card_powersetCard 2 a).symm)
      _ = 66 := hc
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := by
    intro a ha
    have h2 := hsize a ha
    calc 1 = Nat.choose 2 2 := by decide
      _ ≤ a.card.choose 2 := Nat.choose_le_choose 2 h2
  have hsub_sum : ∑ a ∈ L, (a.card.choose 2 - 1) + L.card = 66 := by
    have h1 : ∑ a ∈ L, (a.card.choose 2 - 1) + ∑ _ ∈ L, 1 = ∑ a ∈ L, a.card.choose 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a ha; have := hge1 a ha; omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hle := Finset.sum_le_sum_of_subset (f := fun a => a.card.choose 2 - 1) (Finset.filter_subset (fun b => 3 ≤ b.card) L)
  omega

theorem deg3_le_4 (L : Finset (Finset (Fin 12)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (v : Fin 12) :
    (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 4 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Bv := L.filter fun b => 3 ≤ b.card ∧ v ∈ b
  change Bv.card ≤ 4
  by_cases hv : Bv.card = 0
  · omega
  have hvW : v ∈ L3.biUnion id := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Bv.card)
    obtain ⟨hbL, hb3, hvb⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, hb3⟩, hvb⟩
  let F := Bv.biUnion fun b => b.erase v
  have hdisj : ∀ b₁ ∈ Bv, ∀ b₂ ∈ Bv, b₁ ≠ b₂ → Disjoint (b₁.erase v) (b₂.erase v) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.disjoint_left]; intro z hz₁ hz₂
    have hzv : z ≠ v := (Finset.mem_erase.mp hz₁).1
    have hsub : ({v, z} : Finset (Fin 12)) ⊆ b₁ ∩ b₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hb₁).2.2, (Finset.mem_filter.mp hb₂).2.2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz₁).2, (Finset.mem_erase.mp hz₂).2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hzv.symm] at this
    have := hlin b₁ (Finset.mem_filter.mp hb₁).1 b₂ (Finset.mem_filter.mp hb₂).1 hne
    omega
  have hF_ge : 2 * Bv.card ≤ F.card := by
    rw [Finset.card_biUnion hdisj]
    calc 2 * Bv.card = ∑ _ ∈ Bv, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ Bv, (b.erase v).card := by
        apply Finset.sum_le_sum; intro b hb
        have ⟨_, hb3, hvb⟩ := Finset.mem_filter.mp hb
        rw [Finset.card_erase_of_mem hvb]; omega
  have hF_sub : F ⊆ (L3.biUnion id).erase v := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hbL, hb3, _⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzb).1,
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨hbL, hb3⟩, (Finset.mem_erase.mp hzb).2⟩⟩
  have hF_le : F.card ≤ 9 := by
    have := Finset.card_le_card hF_sub
    rw [Finset.card_erase_of_mem hvW, hw10] at this; omega
  omega

/-- Generic relabeling: map a `Nodup` list `xs` of vertices in `W` (`|W| = 10`) to `0, 1, ..., xs.length - 1`,
and map all of `W` to `< 10`. -/
theorem exists_equiv_of_list (W : Finset (Fin 12)) (hW : W.card = 10)
    (xs : List (Fin 12)) (hnd : xs.Nodup) (hxsW : ∀ x ∈ xs, x ∈ W) :
    ∃ e : Fin 12 ≃ Fin 12,
      (∀ x ∈ W, (e x).val < 10) ∧
      (∀ (i : Nat) (hi : i < xs.length), (e xs[i]).val = i) := by
  have hlen_le : xs.length ≤ 10 := by
    have hsub : xs.toFinset ⊆ W := fun x hx => hxsW x (List.mem_toFinset.mp hx)
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, hW] at this; exact this
  let S1 : Finset (Fin 12) := xs.toFinset
  let S2 : Finset (Fin 12) := W \ S1
  let S3 : Finset (Fin 12) := Finset.univ \ W
  let P1 : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 => i.val < xs.length)
  let P2 : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 => xs.length ≤ i.val ∧ i.val < 10)
  let P3 : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 => 10 ≤ i.val)
  have hP1 : P1.card = xs.length := by
    have heq : P1 = (Finset.range xs.length).attach.image (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin 12)) := by
      ext i; simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
      constructor
      · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hP12_union : P1 ∪ P2 = Finset.univ.filter (fun i : Fin 12 => i.val < 10) := by
    ext i; simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hP12_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hP10 : (Finset.univ.filter (fun i : Fin 12 => i.val < 10)).card = 10 := by decide
  have hP2 : P2.card = 10 - xs.length := by
    have hc := Finset.card_union_of_disjoint hP12_disj
    rw [hP12_union, hP10, hP1] at hc; omega
  have hP3 : P3.card = 2 := by decide
  have hS1 : S1.card = xs.length := List.toFinset_card_of_nodup hnd
  have hS1_sub : S1 ⊆ W := fun x hx => hxsW x (List.mem_toFinset.mp hx)
  have hS2 : S2.card = 10 - xs.length := by
    rw [Finset.card_sdiff_of_subset hS1_sub, hW, hS1]
  have hS3 : S3.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin, hW]
  have e2 : ↥S2 ≃ ↥P2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS2, hP2])
  have e3 : ↥S3 ≃ ↥P3 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS3, hP3])
  let f : Fin 12 → Fin 12 := fun x =>
    if hx1 : x ∈ S1 then ⟨xs.idxOf x, lt_trans (List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx1)) (by omega)⟩
    else if hxW : x ∈ W then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hx1⟩⟩).val
    else (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxW⟩⟩).val
  have hf_lt1 : ∀ x (hx1 : x ∈ S1), (f x).val < xs.length := by
    intro x hx1; simp only [f, dif_pos hx1]; exact List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx1)
  have hf_rng2 : ∀ x (hx1 : x ∉ S1) (hxW : x ∈ W), xs.length ≤ (f x).val ∧ (f x).val < 10 := by
    intro x hx1 hxW; simp only [f, dif_neg hx1, dif_pos hxW]
    exact (Finset.mem_filter.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hxW, hx1⟩⟩).2).2
  have hf_rng3 : ∀ x (hxW : x ∉ W), 10 ≤ (f x).val := by
    intro x hxW
    have hx1 : x ∉ S1 := fun h => hxW (hS1_sub h)
    simp only [f, dif_neg hx1, dif_neg hxW]
    exact (Finset.mem_filter.mp (e3 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxW⟩⟩).2).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha1 : a ∈ S1 <;> by_cases hb1 : b ∈ S1
    · simp only [f, dif_pos ha1, dif_pos hb1] at hab
      have hidx : xs.idxOf a = xs.idxOf b := congrArg Fin.val hab
      have ha_lt := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp ha1)
      have hb_lt := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hb1)
      have hga := List.getElem_idxOf ha_lt
      have hgb := List.getElem_idxOf hb_lt
      rw [← hga, ← hgb]; congr
    · by_cases hbW : b ∈ W
      · have h1 := hf_lt1 a ha1; have h2 := (hf_rng2 b hb1 hbW).1; rw [hab] at h1; omega
      · have h1 := hf_lt1 a ha1; have h2 := hf_rng3 b hbW; rw [hab] at h1; omega
    · by_cases haW : a ∈ W
      · have h1 := (hf_rng2 a ha1 haW).1; have h2 := hf_lt1 b hb1; rw [hab] at h1; omega
      · have h1 := hf_rng3 a haW; have h2 := hf_lt1 b hb1; rw [hab] at h1; omega
    · by_cases haW : a ∈ W <;> by_cases hbW : b ∈ W
      · simp only [f, dif_neg ha1, dif_pos haW, dif_neg hb1, dif_pos hbW] at hab
        exact congrArg Subtype.val (e2.injective (Subtype.ext hab))
      · have h1 := (hf_rng2 a ha1 haW).2; have h2 := hf_rng3 b hbW; rw [hab] at h1; omega
      · have h1 := hf_rng3 a haW; have h2 := (hf_rng2 b hb1 hbW).2; rw [hab] at h1; omega
      · simp only [f, dif_neg ha1, dif_neg haW, dif_neg hb1, dif_neg hbW] at hab
        exact congrArg Subtype.val (e3.injective (Subtype.ext hab))
  refine ⟨Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩, ?_, ?_⟩
  · intro x hxW; change (f x).val < 10
    by_cases hx1 : x ∈ S1
    · exact lt_of_lt_of_le (hf_lt1 x hx1) hlen_le
    · exact (hf_rng2 x hx1 hxW).2
  · intro i hi; change (f xs[i]).val = i
    have hmem : xs[i] ∈ S1 := List.mem_toFinset.mpr (List.getElem_mem hi)
    simp only [f, dif_pos hmem]
    exact List.Nodup.idxOf_getElem hnd i hi


theorem card_eq_four {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ s = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h3 : (s.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := Finset.card_eq_three.mp h3
  have hb : b ∈ s.erase a := heq ▸ by simp
  have hc : c ∈ s.erase a := heq ▸ by simp
  have hd : d ∈ s.erase a := heq ▸ by simp
  refine ⟨a, b, c, d, (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm,
    (Finset.mem_erase.mp hd).1.symm, hbc, hbd, hcd, ?_⟩
  rw [← Finset.insert_erase ha, heq]

theorem card_eq_five {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 5) :
    ∃ a b c d f, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ f ∧ c ≠ d ∧ c ≠ f ∧ d ≠ f ∧ s = {a, b, c, d, f} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h4 : (s.erase a).card = 4 := by rw [Finset.card_erase_of_mem ha, h]
  obtain ⟨b, c, d, f, hbc, hbd, hbf, hcd, hcf, hdf, heq⟩ := card_eq_four h4
  have hb : b ∈ s.erase a := heq ▸ by simp
  have hc : c ∈ s.erase a := heq ▸ by simp
  have hd : d ∈ s.erase a := heq ▸ by simp
  have hf : f ∈ s.erase a := heq ▸ by simp
  refine ⟨a, b, c, d, f, (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm,
    (Finset.mem_erase.mp hd).1.symm, (Finset.mem_erase.mp hf).1.symm, hbc, hbd, hbf, hcd, hcf, hdf, ?_⟩
  rw [← Finset.insert_erase ha, heq]


end E19H21Shared_H2

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

open scoped Classical
open E19H21Shared_H2

def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    (1 ≤ (L.filter fun b => b.card = 5).card ∨
      ((L.filter fun b => b.card = 5).card = 0 ∧ 2 ≤ (L.filter fun b => b.card = 4).card)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    (L.filter fun b => b.card = 5).card = 0 →
    (L.filter fun b => b.card = 4).card = 1 →
    (∃ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 4) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H3 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    (L.filter fun b => b.card = 5).card = 0 →
    (L.filter fun b => b.card = 4).card = 1 →
    (∀ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def H4 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    36 ≤ L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    (L.filter fun b => b.card = 5).card = 0 →
    (L.filter fun b => b.card = 4).card = 0 →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 _k _hklo _hkhi L hsize hlin hcov hle5 hLcard hm4 hw10 _c3 _hc3 _hFc _hm0 _hm1 _N _hNL2 _hNmatch _hNL3 _hc12 _hc11 _hw
  by_cases hm5 : 1 ≤ (L.filter fun b => b.card = 5).card
  · exact h1 L hsize hlin hcov hle5 hLcard hm4 hw10 (Or.inl hm5)
  · have hm5_0 : (L.filter fun b => b.card = 5).card = 0 := by omega
    by_cases hm4_2 : 2 ≤ (L.filter fun b => b.card = 4).card
    · exact h1 L hsize hlin hcov hle5 hLcard hm4 hw10 (Or.inr ⟨hm5_0, hm4_2⟩)
    · by_cases hm4_1 : (L.filter fun b => b.card = 4).card = 1
      · by_cases hdeg4 : ∃ v : Fin 12, (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 4
        · exact h2 L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_1 hdeg4
        · refine h3 L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_1 ?_
          intro v
          have hle := deg3_le_4 L hlin hw10 v
          have hne : (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≠ 4 := fun h => hdeg4 ⟨v, h⟩
          omega
      · have hm4_0 : (L.filter fun b => b.card = 4).card = 0 := by omega
        exact h4 L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_0

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
