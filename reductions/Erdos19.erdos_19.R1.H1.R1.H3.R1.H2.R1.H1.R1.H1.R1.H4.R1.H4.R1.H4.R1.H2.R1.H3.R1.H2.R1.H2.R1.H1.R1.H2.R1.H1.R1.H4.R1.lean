import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace E19K7L9

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

private def colorSupp {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k) (c : Fin k) : Block13 :=
  (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1

private lemma colorSupp_card_eq_sum {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin k) :
    (colorSupp c3 c).card = ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card := by
  dsimp only [colorSupp]
  refine card_biUnion fun A hA B hB hne => ?_
  have hAc := (mem_filter.mp hA).2
  have hBc := (mem_filter.mp hB).2
  refine disjoint_iff_inter_eq_empty.mpr ?_
  by_contra hneI
  exact hc3 A B hne (nonempty_iff_ne_empty.mpr hneI) (hAc.trans hBc.symm)

private lemma card_class_le_two_of_ind3free {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hInd3Free : ¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (c : Fin k) :
    (L3.attach.filter fun A => c3 A = c).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ (L3.attach.filter fun A => c3 A = c).card := by omega
  obtain ⟨S, hSsub, hS3⟩ := exists_subset_card_eq h3
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hS3
  have hAf := mem_filter.mp (hSsub (mem_insert_self A {B, C}))
  have hBf := mem_filter.mp (hSsub (mem_insert_of_mem (mem_insert_self B {C})))
  have hCf := mem_filter.mp (hSsub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self C))))
  have hdisj : ∀ X Y : ↑L3, X ≠ Y → c3 X = c → c3 Y = c → Disjoint X.1 Y.1 := fun X Y hXY hXc hYc => by
    refine disjoint_iff_inter_eq_empty.mpr ?_
    by_contra hne
    exact hc3 X Y hXY (nonempty_iff_ne_empty.mpr hne) (hXc.trans hYc.symm)
  exact hInd3Free ⟨A.1, A.2, B.1, B.2, C.1, C.2,
    hdisj A B hAB hAf.2 hBf.2, hdisj A C hAC hAf.2 hCf.2, hdisj B C hBC hBf.2 hCf.2⟩

private lemma non6col_singleton_hits_all {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c : Fin 7) (A : ↑L3) (hcls : L3.attach.filter (fun X => c3 X = c) = {A})
    (c' : Fin 7) (hne : c' ≠ c) :
    ∃ B : ↑L3, c3 B = c' ∧ (A.1 ∩ B.1).Nonempty := by
  by_contra hno
  push Not at hno
  let f : ↑L3 → Fin 7 := fun X => if X = A then c' else c3 X
  have hf_ne_c : ∀ X : ↑L3, f X ≠ c := by
    intro X; dsimp only [f]; split_ifs with hXA
    · exact hne
    · intro hXc
      have hmem : X ∈ ({A} : Finset ↑L3) := hcls ▸ mem_filter.mpr ⟨mem_attach _ _, hXc⟩
      exact hXA (mem_singleton.mp hmem)
  have hf_prop : ∀ X Y : ↑L3, X ≠ Y → (X.1 ∩ Y.1).Nonempty → f X ≠ f Y := by
    intro X Y hXY hI; dsimp only [f]
    by_cases hXA : X = A <;> by_cases hYA : Y = A
    · exact absurd (hXA.trans hYA.symm) hXY
    · rw [if_pos hXA, if_neg hYA]; subst hXA
      intro hYc'; exact hI.ne_empty (hno Y hYc'.symm)
    · rw [if_neg hXA, if_pos hYA]; subst hYA
      intro hXc'; exact hI.ne_empty (by rw [inter_comm]; exact hno X hXc')
    · rw [if_neg hXA, if_neg hYA]; exact hc3 X Y hXY hI
  let comp (x : Fin 7) (hx : x ≠ c) : Fin 6 :=
    if hlt : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
  have hcomp_inj : ∀ x y (hx : x ≠ c) (hy : y ≠ c), comp x hx = comp y hy → x = y := by
    intro x y hx hy heq
    dsimp only [comp] at heq
    by_cases h1 : x.1 < c.1 <;> by_cases h2 : y.1 < c.1
    · rw [dif_pos h1, dif_pos h2] at heq; exact Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
    · rw [dif_pos h1, dif_neg h2] at heq
      have hval := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hval
      have hne_y : y.1 ≠ c.1 := fun h => hy (Fin.ext h); omega
    · rw [dif_neg h1, dif_pos h2] at heq
      have hval := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hval
      have hne_x : x.1 ≠ c.1 := fun h => hx (Fin.ext h); omega
    · rw [dif_neg h1, dif_neg h2] at heq
      have hval := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hval
      have hne_x : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
      have hne_y : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
      exact Fin.ext (by omega)
  exact hno6 ⟨fun X => comp (f X) (hf_ne_c X), fun X Y hXY hI heq =>
    hf_prop X Y hXY hI (hcomp_inj (f X) (f Y) (hf_ne_c X) (hf_ne_c Y) heq)⟩

private lemma non6col_color_nonempty {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c : Fin 7) :
    (L3.attach.filter fun X => c3 X = c).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hne : ∀ X : ↑L3, c3 X ≠ c := fun X hXc => by
    have : X ∈ (∅ : Finset ↑L3) := hemp ▸ mem_filter.mpr ⟨mem_attach _ _, hXc⟩
    exact notMem_empty X this
  let comp (x : Fin 7) (hx : x ≠ c) : Fin 6 :=
    if hlt : x.1 < c.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩
  have hcomp_inj : ∀ x y (hx : x ≠ c) (hy : y ≠ c), comp x hx = comp y hy → x = y := by
    intro x y hx hy heq; dsimp only [comp] at heq
    by_cases h1 : x.1 < c.1 <;> by_cases h2 : y.1 < c.1
    · rw [dif_pos h1, dif_pos h2] at heq; exact Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
    · rw [dif_pos h1, dif_neg h2] at heq; have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have : y.1 ≠ c.1 := fun h => hy (Fin.ext h); omega
    · rw [dif_neg h1, dif_pos h2] at heq; have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have : x.1 ≠ c.1 := fun h => hx (Fin.ext h); omega
    · rw [dif_neg h1, dif_neg h2] at heq; have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have : x.1 ≠ c.1 := fun h => hx (Fin.ext h)
      have : y.1 ≠ c.1 := fun h => hy (Fin.ext h)
      exact Fin.ext (by omega)
  exact hno6 ⟨fun X => comp (c3 X) (hne X), fun X Y hXY hI heq =>
    hc3 X Y hXY hI (hcomp_inj (c3 X) (c3 Y) (hne X) (hne Y) heq)⟩

private lemma sum_deg_sub_one_eq_block_deg {L3 : Finset Block13}
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    {A : Block13} (hA : A ∈ L3) :
    ∑ v ∈ A, ((L3.filter fun b => v ∈ b).card - 1) =
      ((L3.erase A).filter fun B => (A ∩ B).Nonempty).card := by
  have h1 : ∀ v ∈ A, (L3.filter fun b => v ∈ b).card - 1 =
      ((L3.erase A).filter fun b => v ∈ b).card := fun v hv => by
    have hEq : L3.filter (fun b => v ∈ b) = insert A ((L3.erase A).filter fun b => v ∈ b) := by
      ext b; simp only [mem_filter, mem_insert, mem_erase]
      by_cases hbA : b = A
      · subst hbA; simp [hA, hv]
      · simp [hbA]
    have hnot : A ∉ (L3.erase A).filter (fun b => v ∈ b) := by simp
    rw [hEq, card_insert_of_notMem hnot, Nat.add_sub_cancel]
  rw [sum_congr rfl h1]
  have hpw : (A : Set (Fin 13)).PairwiseDisjoint (fun v => (L3.erase A).filter fun b => v ∈ b) := by
    intro u hu v hv huv
    refine disjoint_left.mpr fun b hb1 hb2 => ?_
    have hbL : b ∈ L3 := mem_of_mem_erase (mem_filter.mp hb1).1
    have hbne : b ≠ A := (mem_erase.mp (mem_filter.mp hb1).1).1
    have hsub : ({u, v} : Block13) ⊆ A ∩ b :=
      insert_subset (mem_inter.mpr ⟨hu, (mem_filter.mp hb1).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, (mem_filter.mp hb2).2⟩))
    have h2 : 2 ≤ (A ∩ b).card := (card_pair huv).symm ▸ card_le_card hsub
    have hle := hlin A hA b hbL hbne.symm
    omega
  rw [← card_biUnion hpw]
  congr 1; ext B
  simp only [mem_biUnion, mem_filter, mem_erase, Finset.Nonempty, mem_inter]
  constructor
  · rintro ⟨v, hvA, ⟨hBA, hBL⟩, hvB⟩; exact ⟨⟨hBA, hBL⟩, v, hvA, hvB⟩
  · rintro ⟨⟨hBA, hBL⟩, v, hvA, hvB⟩; exact ⟨v, hvA, ⟨hBA, hBL⟩, hvB⟩

private lemma col6_of_disjoint_pairs {L3 : Finset Block13} {m : ℕ}
    (hm : m ≤ 6) (hcard : L3.card ≤ m + 6)
    (a b : Fin m → Block13)
    (haL : ∀ i, a i ∈ L3) (hbL : ∀ i, b i ∈ L3)
    (hdisj : ∀ i, Disjoint (a i) (b i))
    (hab : ∀ i j, a i ≠ b j)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) :
    ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B := by
  let S : Finset Block13 := Finset.univ.image a ∪ Finset.univ.image b
  have hSsub : S ⊆ L3 := union_subset (image_subset_iff.mpr fun i _ => haL i)
    (image_subset_iff.mpr fun i _ => hbL i)
  have hdisjAB : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    refine disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp h1
    obtain ⟨j, _, heq⟩ := mem_image.mp h2
    exact hab i j heq.symm
  have hScard : S.card = 2 * m := by
    rw [card_union_of_disjoint hdisjAB, card_image_of_injective _ ha_inj,
      card_image_of_injective _ hb_inj, card_univ, Fintype.card_fin]; omega
  let R : Finset Block13 := L3 \ S
  have hRcard : R.card ≤ 6 - m := by
    dsimp only [R]
    rw [card_sdiff, inter_eq_left.mpr hSsub]
    omega
  obtain ⟨eR⟩ : Nonempty (↑R ≃ Fin R.card) := ⟨Fintype.equivFinOfCardEq (Fintype.card_coe R)⟩
  let c6 : ↑L3 → Fin 6 := fun X =>
    if ha : ∃ i : Fin m, a i = X.1 then ⟨ha.choose.1, by omega⟩
    else if hb : ∃ i : Fin m, b i = X.1 then ⟨hb.choose.1, by omega⟩
    else
      have hXR : X.1 ∈ R := mem_sdiff.mpr ⟨X.2, fun hS => by
        rcases mem_union.mp hS with h1 | h2
        · obtain ⟨i, _, hi⟩ := mem_image.mp h1; exact ha ⟨i, hi⟩
        · obtain ⟨i, _, hi⟩ := mem_image.mp h2; exact hb ⟨i, hi⟩⟩
      ⟨m + (eR ⟨X.1, hXR⟩).1, by have := (eR ⟨X.1, hXR⟩).2; omega⟩
  refine ⟨c6, fun X Y hXY hI heq => ?_⟩
  dsimp only [c6] at heq
  by_cases haX : ∃ i : Fin m, a i = X.1 <;> by_cases haY : ∃ i : Fin m, a i = Y.1
  · rw [dif_pos haX, dif_pos haY] at heq
    have hi : haX.choose = haY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
    exact hXY (Subtype.ext (haX.choose_spec.symm.trans (hi ▸ haY.choose_spec)))
  · by_cases hbY : ∃ i : Fin m, b i = Y.1
    · rw [dif_pos haX, dif_neg haY, dif_pos hbY] at heq
      have hi : haX.choose = hbY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
      have hd := hdisj haX.choose
      rw [haX.choose_spec, hi, hbY.choose_spec] at hd
      exact (disjoint_iff_inter_eq_empty.mp hd) |> hI.ne_empty
    · rw [dif_pos haX, dif_neg haY, dif_neg hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := haX.choose.2; omega
  · by_cases hbX : ∃ i : Fin m, b i = X.1
    · rw [dif_neg haX, dif_pos hbX, dif_pos haY] at heq
      have hi : hbX.choose = haY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
      have hd := (hdisj haY.choose).symm
      rw [haY.choose_spec, ← hi, hbX.choose_spec] at hd
      exact (disjoint_iff_inter_eq_empty.mp hd) |> hI.ne_empty
    · rw [dif_neg haX, dif_neg hbX, dif_pos haY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := haY.choose.2; omega
  · by_cases hbX : ∃ i : Fin m, b i = X.1 <;> by_cases hbY : ∃ i : Fin m, b i = Y.1
    · rw [dif_neg haX, dif_pos hbX, dif_neg haY, dif_pos hbY] at heq
      have hi : hbX.choose = hbY.choose := Fin.ext (congrArg (fun z : Fin 6 => z.1) heq)
      exact hXY (Subtype.ext (hbX.choose_spec.symm.trans (hi ▸ hbY.choose_spec)))
    · rw [dif_neg haX, dif_pos hbX, dif_neg haY, dif_neg hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := hbX.choose.2; omega
    · rw [dif_neg haX, dif_neg hbX, dif_neg haY, dif_pos hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have := hbY.choose.2; omega
    · rw [dif_neg haX, dif_neg hbX, dif_neg haY, dif_neg hbY] at heq
      have hv := congrArg (fun z : Fin 6 => z.1) heq; dsimp only at hv
      have heR : eR ⟨X.1, _⟩ = eR ⟨Y.1, _⟩ := Fin.ext (by omega)
      have hsub := eR.injective heR
      exact hXY (Subtype.ext (congrArg (fun z : ↑R => z.1) hsub))

set_option maxHeartbeats 2000000 in
private lemma k7_L3_eq_9_K4_C5 {L3 : Finset Block13}
    (hcard9 : L3.card = 9)
    (hInd3Free : ¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hnoK7 : ¬ ∃ K ⊆ L3, K.card = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hno6 : ¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    (∀ A ∈ L3, 6 ≤ ((L3.erase A).filter fun B => (A ∩ B).Nonempty).card) ∧
    (let S1 := Finset.univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 1
     (S1.filter fun c => ∀ A : ↑L3, c3 A = c → ∀ B ∈ L3, B ≠ A.1 → (A.1 ∩ B).Nonempty).card ≥ 4) := by
  let cls (c : Fin 7) : Finset ↑L3 := L3.attach.filter fun X => c3 X = c
  have hle2 : ∀ c : Fin 7, (cls c).card ≤ 2 := fun c =>
    card_class_le_two_of_ind3free c3 hc3 hInd3Free c
  have hge1 : ∀ c : Fin 7, 1 ≤ (cls c).card := fun c =>
    card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 c)
  have hsum9 : ∑ c : Fin 7, (cls c).card = 9 := by
    have h1 : ∑ c : Fin 7, (cls c).card = L3.attach.card := by
      rw [← card_biUnion]
      · congr 1; ext X; simp [cls]
      · intro c1 _ c2 _ hne; exact disjoint_left.mpr fun X h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [h1, card_attach, hcard9]
  let S2 : Finset (Fin 7) := Finset.univ.filter fun c => (cls c).card = 2
  let S1 : Finset (Fin 7) := Finset.univ.filter fun c => (cls c).card = 1
  have hS2_card : S2.card = 2 := by
    have hdisj : Disjoint S1 S2 := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : S1 ∪ S2 = Finset.univ := by
      ext c; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := hge1 c; have := hle2 c; omega
    have htot : S1.card + S2.card = 7 := by
      have := congrArg Finset.card hun
      rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at this; exact this
    have hsum2 : ∑ c ∈ S1, (cls c).card + ∑ c ∈ S2, (cls c).card = 9 := by
      rw [← sum_union hdisj, hun]; exact hsum9
    rw [sum_congr rfl (fun c hc => (mem_filter.mp hc).2),
      sum_congr rfl (fun c hc => (mem_filter.mp hc).2), sum_const, sum_const] at hsum2
    simp only [smul_eq_mul, mul_one] at hsum2
    change S1.card + S2.card * 2 = 9 at hsum2
    omega
  have hS1_card : S1.card = 5 := by
    have hdisj : Disjoint S1 S2 := disjoint_left.mpr fun c h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hun : S1 ∪ S2 = Finset.univ := by
      ext c; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := hge1 c; have := hle2 c; omega
    have := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at this; omega
  obtain ⟨c0, c1, hc01, hS2_eq⟩ := card_eq_two.mp hS2_card
  have hc0_2 : (cls c0).card = 2 := (mem_filter.mp (show c0 ∈ S2 by rw [hS2_eq]; simp)).2
  have hc1_2 : (cls c1).card = 2 := (mem_filter.mp (show c1 ∈ S2 by rw [hS2_eq]; simp)).2
  obtain ⟨X0, Y0, hXY0, hcls0⟩ := card_eq_two.mp hc0_2
  obtain ⟨X1, Y1, hXY1, hcls1⟩ := card_eq_two.mp hc1_2
  have hX0c : c3 X0 = c0 := (mem_filter.mp (show X0 ∈ cls c0 by rw [hcls0]; exact mem_insert_self _ _)).2
  have hY0c : c3 Y0 = c0 := (mem_filter.mp (show Y0 ∈ cls c0 by rw [hcls0]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hX1c : c3 X1 = c1 := (mem_filter.mp (show X1 ∈ cls c1 by rw [hcls1]; exact mem_insert_self _ _)).2
  have hY1c : c3 Y1 = c1 := (mem_filter.mp (show Y1 ∈ cls c1 by rw [hcls1]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hdisj0 : Disjoint X0.1 Y0.1 := disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 X0 Y0 hXY0 (nonempty_iff_ne_empty.mpr hne) (hX0c.trans hY0c.symm))
  have hdisj1 : Disjoint X1.1 Y1.1 := disjoint_iff_inter_eq_empty.mpr (by
    by_contra hne; exact hc3 X1 Y1 hXY1 (nonempty_iff_ne_empty.mpr hne) (hX1c.trans hY1c.symm))
  let Sverts : Finset Block13 := S1.biUnion fun c => (cls c).image Subtype.val
  have hSverts_sub : Sverts ⊆ L3 := by
    intro b hb; obtain ⟨c, _, hbi⟩ := mem_biUnion.mp hb
    obtain ⟨X, _, rfl⟩ := mem_image.mp hbi; exact X.2
  have hSverts_card : Sverts.card = 5 := by
    dsimp only [Sverts]
    rw [card_biUnion]
    · rw [sum_congr rfl fun c hc => by
        rw [card_image_of_injective _ Subtype.val_injective, (mem_filter.mp hc).2]]
      simp [hS1_card]
    · intro a _ b _ hne; refine disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨X, hX, rfl⟩ := mem_image.mp h1; obtain ⟨Y, hY, heq⟩ := mem_image.mp h2
      have hXY : X = Y := Subtype.ext heq.symm
      exact hne ((mem_filter.mp hX).2.symm.trans (hXY ▸ (mem_filter.mp hY).2))
  have h4_not_S : ∀ Z : ↑L3, c3 Z = c0 ∨ c3 Z = c1 → Z.1 ∉ Sverts := by
    intro Z hZc hZin
    obtain ⟨c, hcS1, hbi⟩ := mem_biUnion.mp hZin
    obtain ⟨W, hWc, hWZ⟩ := mem_image.mp hbi
    have hZW : Z = W := Subtype.ext hWZ.symm
    have hcc : c3 Z = c := hZW ▸ (mem_filter.mp hWc).2
    have h1 := (mem_filter.mp hcS1).2
    rcases hZc with h | h <;> rw [h] at hcc <;> subst hcc <;> omega
  have hno3pairs : ∀ (A0 B0 A1 B1 A2 B2 : Block13),
      A0 ∈ L3 → B0 ∈ L3 → A1 ∈ L3 → B1 ∈ L3 → A2 ∈ L3 → B2 ∈ L3 →
      Disjoint A0 B0 → Disjoint A1 B1 → Disjoint A2 B2 →
      ([A0, B0, A1, B1, A2, B2] : List Block13).Nodup → False := by
    intro A0 B0 A1 B1 A2 B2 hA0 hB0 hA1 hB1 hA2 hB2 hd0 hd1 hd2 hnd
    let L6 : List Block13 := [A0, B0, A1, B1, A2, B2]
    have hL6_len : L6.length = 6 := rfl
    let a : Fin 3 → Block13 := fun i => L6[2 * i.1]'(by omega)
    let b : Fin 3 → Block13 := fun i => L6[2 * i.1 + 1]'(by omega)
    refine hno6 (col6_of_disjoint_pairs (m := 3) (by omega) (by omega) a b ?_ ?_ ?_ ?_ ?_ ?_)
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i j heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      omega
    · intro i j heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext (by omega)
    · intro i j heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact Fin.ext (by omega)
  have hne_of_c : ∀ (U V : ↑L3), c3 U ≠ c3 V → U.1 ≠ V.1 := fun U V h heq => h (congrArg c3 (Subtype.ext heq))
  have hS_clique : ∀ u ∈ Sverts, ∀ v ∈ Sverts, u ≠ v → (u ∩ v).Nonempty := by
    intro u hu v hv huv
    by_contra hno
    have hduv : Disjoint u v := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hno)
    refine hno3pairs X0.1 Y0.1 X1.1 Y1.1 u v X0.2 Y0.2 X1.2 Y1.2 (hSverts_sub hu) (hSverts_sub hv) hdisj0 hdisj1 hduv ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h => hXY0 (Subtype.ext h), hne_of_c X0 X1 (by rw [hX0c, hX1c]; exact hc01),
      hne_of_c X0 Y1 (by rw [hX0c, hY1c]; exact hc01), fun h => h4_not_S X0 (Or.inl hX0c) (h ▸ hu),
      fun h => h4_not_S X0 (Or.inl hX0c) (h ▸ hv)⟩,
      ⟨hne_of_c Y0 X1 (by rw [hY0c, hX1c]; exact hc01), hne_of_c Y0 Y1 (by rw [hY0c, hY1c]; exact hc01),
      fun h => h4_not_S Y0 (Or.inl hY0c) (h ▸ hu), fun h => h4_not_S Y0 (Or.inl hY0c) (h ▸ hv)⟩,
      ⟨fun h => hXY1 (Subtype.ext h), fun h => h4_not_S X1 (Or.inr hX1c) (h ▸ hu),
      fun h => h4_not_S X1 (Or.inr hX1c) (h ▸ hv)⟩,
      ⟨fun h => h4_not_S Y1 (Or.inr hY1c) (h ▸ hu), fun h => h4_not_S Y1 (Or.inr hY1c) (h ▸ hv)⟩, huv⟩
  have hno_cross : ∀ (A B C D : ↑L3), A ≠ B → C ≠ D → c3 A = c3 B → c3 C = c3 D → c3 A ≠ c3 C →
      (c3 A = c0 ∨ c3 A = c1) → (c3 C = c0 ∨ c3 C = c1) →
      Disjoint A.1 B.1 → Disjoint C.1 D.1 →
      ∀ u ∈ Sverts, ∀ v ∈ Sverts, Disjoint u A.1 → Disjoint v B.1 → False := by
    intro A B C D hAB hCD hcAB hcCD hcAC hA01 hC01 hdAB hdCD u hu v hv hduA hdvB
    by_cases huv : u = v
    · subst huv; exact hInd3Free ⟨A.1, A.2, B.1, B.2, u, hSverts_sub hu, hdAB, hduA.symm, hdvB.symm⟩
    · refine hno3pairs u A.1 v B.1 C.1 D.1 (hSverts_sub hu) A.2 (hSverts_sub hv) B.2 C.2 D.2 hduA hdvB hdCD ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨fun h => h4_not_S A hA01 (h ▸ hu), huv, fun h => h4_not_S B (hcAB ▸ hA01) (h ▸ hu),
        fun h => h4_not_S C hC01 (h ▸ hu), fun h => h4_not_S D (hcCD ▸ hC01) (h ▸ hu)⟩,
        ⟨fun h => h4_not_S A hA01 (h ▸ hv), fun h => hAB (Subtype.ext h), hne_of_c A C hcAC,
        hne_of_c A D (hcCD ▸ hcAC)⟩,
        ⟨fun h => h4_not_S B (hcAB ▸ hA01) (h ▸ hv), fun h => h4_not_S C hC01 (h ▸ hv),
        fun h => h4_not_S D (hcCD ▸ hC01) (h ▸ hv)⟩,
        ⟨hne_of_c B C (hcAB ▸ hcAC), hne_of_c B D (hcAB ▸ hcCD ▸ hcAC)⟩, fun h => hCD (Subtype.ext h)⟩
  have hpick0 : ∃ P0 Q0 : ↑L3, (P0 = X0 ∧ Q0 = Y0 ∨ P0 = Y0 ∧ Q0 = X0) ∧
      ∀ u ∈ Sverts, (u ∩ Q0.1).Nonempty := by
    by_cases hY : ∀ u ∈ Sverts, (u ∩ Y0.1).Nonempty
    · exact ⟨X0, Y0, Or.inl ⟨rfl, rfl⟩, hY⟩
    · push Not at hY; obtain ⟨v, hvS, hvY⟩ := hY
      refine ⟨Y0, X0, Or.inr ⟨rfl, rfl⟩, fun u huS => ?_⟩
      by_contra huX
      exact hno_cross X0 Y0 X1 Y1 hXY0 hXY1 (hX0c.trans hY0c.symm) (hX1c.trans hY1c.symm)
        (by rw [hX0c, hX1c]; exact hc01) (Or.inl hX0c) (Or.inr hX1c) hdisj0 hdisj1 u huS v hvS
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp huX))
        (disjoint_iff_inter_eq_empty.mpr hvY)
  have hpick1 : ∃ P1 Q1 : ↑L3, (P1 = X1 ∧ Q1 = Y1 ∨ P1 = Y1 ∧ Q1 = X1) ∧
      ∀ u ∈ Sverts, (u ∩ Q1.1).Nonempty := by
    by_cases hY : ∀ u ∈ Sverts, (u ∩ Y1.1).Nonempty
    · exact ⟨X1, Y1, Or.inl ⟨rfl, rfl⟩, hY⟩
    · push Not at hY; obtain ⟨v, hvS, hvY⟩ := hY
      refine ⟨Y1, X1, Or.inr ⟨rfl, rfl⟩, fun u huS => ?_⟩
      by_contra huX
      exact hno_cross X1 Y1 X0 Y0 hXY1 hXY0 (hX1c.trans hY1c.symm) (hX0c.trans hY0c.symm)
        (by rw [hX1c, hX0c]; exact hc01.symm) (Or.inr hX1c) (Or.inl hX0c) hdisj1 hdisj0 u huS v hvS
        (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp huX))
        (disjoint_iff_inter_eq_empty.mpr hvY)
  obtain ⟨P0, Q0, hPQ0, hQ0_hit⟩ := hpick0
  obtain ⟨P1, Q1, hPQ1, hQ1_hit⟩ := hpick1
  have hP0c : c3 P0 = c0 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hX0c; exact hY0c
  have hQ0c : c3 Q0 = c0 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hY0c; exact hX0c
  have hP1c : c3 P1 = c1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hX1c; exact hY1c
  have hQ1c : c3 Q1 = c1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hY1c; exact hX1c
  have hPQ0_ne : P0 ≠ Q0 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hXY0; exact hXY0.symm
  have hPQ1_ne : P1 ≠ Q1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hXY1; exact hXY1.symm
  have hdisjPQ0 : Disjoint P0.1 Q0.1 := by rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj0; exact hdisj0.symm
  have hdisjPQ1 : Disjoint P1.1 Q1.1 := by rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hdisj1; exact hdisj1.symm
  have hdisjQ0Q1 : Disjoint Q0.1 Q1.1 := by
    by_contra hnd
    have hI : (Q0.1 ∩ Q1.1).Nonempty := not_disjoint_iff_nonempty_inter.mp hnd
    let K : Finset Block13 := insert Q0.1 (insert Q1.1 Sverts)
    have hQ0not : Q0.1 ∉ insert Q1.1 Sverts := fun h => by
      rcases mem_insert.mp h with heq | hS
      · exact hc01 (hQ0c.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hQ1c))
      · exact h4_not_S Q0 (Or.inl hQ0c) hS
    have hQ1not : Q1.1 ∉ Sverts := h4_not_S Q1 (Or.inr hQ1c)
    refine hnoK7 ⟨K, insert_subset Q0.2 (insert_subset Q1.2 hSverts_sub), ?_, ?_⟩
    · rw [card_insert_of_notMem hQ0not, card_insert_of_notMem hQ1not, hSverts_card]
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rcases mem_insert.mp hb' with rfl | hbS
        · exact hI
        · rw [inter_comm]; exact hQ0_hit b hbS
      · rcases mem_insert.mp ha' with rfl | haS
        · rw [inter_comm]; exact hI
        · exact hQ0_hit a haS
      · rcases mem_insert.mp ha' with rfl | haS <;> rcases mem_insert.mp hb' with rfl | hbS
        · exact absurd rfl hab
        · rw [inter_comm]; exact hQ1_hit b hbS
        · exact hQ1_hit a haS
        · exact hS_clique a haS b hbS hab
  have hno_diff_P : ∀ u ∈ Sverts, ∀ v ∈ Sverts, u ≠ v → Disjoint u P0.1 → Disjoint v P1.1 → False := by
    intro u hu v hv huv hduP0 hdvP1
    refine hno3pairs u P0.1 v P1.1 Q0.1 Q1.1 (hSverts_sub hu) P0.2 (hSverts_sub hv) P1.2 Q0.2 Q1.2 hduP0 hdvP1 hdisjQ0Q1 ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h => h4_not_S P0 (Or.inl hP0c) (h ▸ hu), huv, fun h => h4_not_S P1 (Or.inr hP1c) (h ▸ hu),
      fun h => h4_not_S Q0 (Or.inl hQ0c) (h ▸ hu), fun h => h4_not_S Q1 (Or.inr hQ1c) (h ▸ hu)⟩,
      ⟨fun h => h4_not_S P0 (Or.inl hP0c) (h ▸ hv), hne_of_c P0 P1 (by rw [hP0c, hP1c]; exact hc01),
      fun h => hPQ0_ne (Subtype.ext h), hne_of_c P0 Q1 (by rw [hP0c, hQ1c]; exact hc01)⟩,
      ⟨fun h => h4_not_S P1 (Or.inr hP1c) (h ▸ hv), fun h => h4_not_S Q0 (Or.inl hQ0c) (h ▸ hv),
      fun h => h4_not_S Q1 (Or.inr hQ1c) (h ▸ hv)⟩,
      ⟨hne_of_c P1 Q0 (by rw [hP1c, hQ0c]; exact hc01.symm), fun h => hPQ1_ne (Subtype.ext h)⟩,
      hne_of_c Q0 Q1 (by rw [hQ0c, hQ1c]; exact hc01)⟩
  have hex_P0 : ∃ u ∈ Sverts, Disjoint u P0.1 := by
    by_contra hno; push Not at hno
    have hall : ∀ u ∈ Sverts, (u ∩ P0.1).Nonempty := fun u hu => not_disjoint_iff_nonempty_inter.mp (hno u hu)
    have hP0Q1 : (P0.1 ∩ Q1.1).Nonempty := by
      by_contra hne
      exact hInd3Free ⟨P0.1, P0.2, Q0.1, Q0.2, Q1.1, Q1.2, hdisjPQ0,
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne), hdisjQ0Q1⟩
    let K : Finset Block13 := insert P0.1 (insert Q1.1 Sverts)
    have hP0not : P0.1 ∉ insert Q1.1 Sverts := fun h => by
      rcases mem_insert.mp h with heq | hS
      · exact hc01 (hP0c.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hQ1c))
      · exact h4_not_S P0 (Or.inl hP0c) hS
    refine hnoK7 ⟨K, insert_subset P0.2 (insert_subset Q1.2 hSverts_sub), ?_, ?_⟩
    · rw [card_insert_of_notMem hP0not, card_insert_of_notMem (h4_not_S Q1 (Or.inr hQ1c)), hSverts_card]
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rcases mem_insert.mp hb' with rfl | hbS; exact hP0Q1; rw [inter_comm]; exact hall b hbS
      · rcases mem_insert.mp ha' with rfl | haS; rw [inter_comm]; exact hP0Q1; exact hall a haS
      · rcases mem_insert.mp ha' with rfl | haS <;> rcases mem_insert.mp hb' with rfl | hbS
        · exact absurd rfl hab
        · rw [inter_comm]; exact hQ1_hit b hbS
        · exact hQ1_hit a haS
        · exact hS_clique a haS b hbS hab
  have hex_P1 : ∃ v ∈ Sverts, Disjoint v P1.1 := by
    by_contra hno; push Not at hno
    have hall : ∀ v ∈ Sverts, (v ∩ P1.1).Nonempty := fun v hv => not_disjoint_iff_nonempty_inter.mp (hno v hv)
    have hP1Q0 : (P1.1 ∩ Q0.1).Nonempty := by
      by_contra hne
      exact hInd3Free ⟨P1.1, P1.2, Q1.1, Q1.2, Q0.1, Q0.2, hdisjPQ1,
        disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne), hdisjQ0Q1.symm⟩
    let K : Finset Block13 := insert P1.1 (insert Q0.1 Sverts)
    have hP1not : P1.1 ∉ insert Q0.1 Sverts := fun h => by
      rcases mem_insert.mp h with heq | hS
      · exact hc01 ((hQ0c.symm.trans ((congrArg c3 (Subtype.ext heq.symm)).trans hP1c)))
      · exact h4_not_S P1 (Or.inr hP1c) hS
    refine hnoK7 ⟨K, insert_subset P1.2 (insert_subset Q0.2 hSverts_sub), ?_, ?_⟩
    · rw [card_insert_of_notMem hP1not, card_insert_of_notMem (h4_not_S Q0 (Or.inl hQ0c)), hSverts_card]
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rcases mem_insert.mp hb' with rfl | hbS; exact hP1Q0; rw [inter_comm]; exact hall b hbS
      · rcases mem_insert.mp ha' with rfl | haS; rw [inter_comm]; exact hP1Q0; exact hall a haS
      · rcases mem_insert.mp ha' with rfl | haS <;> rcases mem_insert.mp hb' with rfl | hbS
        · exact absurd rfl hab
        · rw [inter_comm]; exact hQ0_hit b hbS
        · exact hQ0_hit a haS
        · exact hS_clique a haS b hbS hab
  obtain ⟨u0, hu0S, hdu0P0⟩ := hex_P0
  obtain ⟨v0, hv0S, hdv0P1⟩ := hex_P1
  have huv_eq : u0 = v0 := by
    by_contra hne; exact hno_diff_P u0 hu0S v0 hv0S hne hdu0P0 hdv0P1
  subst huv_eq
  have hK4 : ∀ w ∈ Sverts, w ≠ u0 → ∀ B ∈ L3, B ≠ w → (w ∩ B).Nonempty := by
    intro w hwS hwu B hBL hBw
    by_cases hBS : B ∈ Sverts
    · exact hS_clique w hwS B hBS hBw.symm
    ·
      have hBc : c3 ⟨B, hBL⟩ = c0 ∨ c3 ⟨B, hBL⟩ = c1 := by
        by_contra hnot; push Not at hnot
        have hcS1 : c3 ⟨B, hBL⟩ ∈ S1 := by
          have : c3 ⟨B, hBL⟩ ∉ S2 := by rw [hS2_eq]; simp [hnot.1, hnot.2]
          have h1 := hge1 (c3 ⟨B, hBL⟩); have h2 := hle2 (c3 ⟨B, hBL⟩)
          have hne2 : (cls (c3 ⟨B, hBL⟩)).card ≠ 2 := fun h => this (mem_filter.mpr ⟨mem_univ _, h⟩)
          exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact hBS (mem_biUnion.mpr ⟨c3 ⟨B, hBL⟩, hcS1, mem_image.mpr ⟨⟨B, hBL⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩)
      rcases hBc with h0 | h1
      · have hB0 : (⟨B, hBL⟩ : ↑L3) = P0 ∨ (⟨B, hBL⟩ : ↑L3) = Q0 := by
          have hm : (⟨B, hBL⟩ : ↑L3) ∈ cls c0 := mem_filter.mpr ⟨mem_attach _ _, h0⟩
          rw [hcls0] at hm
          rcases mem_insert.mp hm with hX | hY
          · rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hX; exact Or.inr hX
          · have hY' := mem_singleton.mp hY
            rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr hY'; exact Or.inl hY'
        rcases hB0 with hP | hQ
        · have hB_eq : B = P0.1 := congrArg Subtype.val hP; rw [hB_eq]; by_contra hno
          exact hno_diff_P w hwS u0 hu0S hwu (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hno)) hdv0P1
        · have hB_eq : B = Q0.1 := congrArg Subtype.val hQ; rw [hB_eq]; exact hQ0_hit w hwS
      · have hB1 : (⟨B, hBL⟩ : ↑L3) = P1 ∨ (⟨B, hBL⟩ : ↑L3) = Q1 := by
          have hm : (⟨B, hBL⟩ : ↑L3) ∈ cls c1 := mem_filter.mpr ⟨mem_attach _ _, h1⟩
          rw [hcls1] at hm
          rcases mem_insert.mp hm with hX | hY
          · rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hX; exact Or.inr hX
          · have hY' := mem_singleton.mp hY
            rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr hY'; exact Or.inl hY'
        rcases hB1 with hP | hQ
        · have hB_eq : B = P1.1 := congrArg Subtype.val hP; rw [hB_eq]; by_contra hno
          exact hno_diff_P u0 hu0S w hwS hwu.symm hdu0P0 (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hno))
        · have hB_eq : B = Q1.1 := congrArg Subtype.val hQ; rw [hB_eq]; exact hQ1_hit w hwS
  have hu0L : u0 ∈ L3 := hSverts_sub hu0S
  let cu0 : Fin 7 := c3 ⟨u0, hu0L⟩
  have hpart2 : (S1.filter fun c => ∀ A : ↑L3, c3 A = c → ∀ B ∈ L3, B ≠ A.1 → (A.1 ∩ B).Nonempty).card ≥ 4 := by
    have hsub : S1.erase cu0 ⊆ S1.filter fun c => ∀ A : ↑L3, c3 A = c → ∀ B ∈ L3, B ≠ A.1 → (A.1 ∩ B).Nonempty := by
      intro c hc
      have hne_c : c ≠ cu0 := (mem_erase.mp hc).1
      have hcS1 : c ∈ S1 := (mem_erase.mp hc).2
      refine mem_filter.mpr ⟨hcS1, fun A hAc B hBL hBA => ?_⟩
      have hAS : A.1 ∈ Sverts := mem_biUnion.mpr ⟨c, hcS1, mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hAc⟩, rfl⟩⟩
      have hAu0 : A.1 ≠ u0 := fun heq => hne_c (hAc.symm.trans (congrArg c3 (Subtype.ext heq)))
      exact hK4 A.1 hAS hAu0 B hBL hBA
    have hc1 := card_le_card hsub
    have hc2 : 4 ≤ (S1.erase cu0).card := by
      by_cases hm : cu0 ∈ S1
      · rw [card_erase_of_mem hm, hS1_card]
      · rw [erase_eq_of_notMem hm, hS1_card]; omega
    omega
  have hP0Q1 : (P0.1 ∩ Q1.1).Nonempty := by
    by_contra h; exact hInd3Free ⟨P0.1, P0.2, Q0.1, Q0.2, Q1.1, Q1.2, hdisjPQ0,
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h), hdisjQ0Q1⟩
  have hP1Q0 : (P1.1 ∩ Q0.1).Nonempty := by
    by_contra h; exact hInd3Free ⟨P1.1, P1.2, Q1.1, Q1.2, Q0.1, Q0.2, hdisjPQ1,
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h), hdisjQ0Q1.symm⟩
  have hP0P1 : (P0.1 ∩ P1.1).Nonempty := by
    by_contra h; exact hInd3Free ⟨u0, hu0L, P0.1, P0.2, P1.1, P1.2, hdu0P0, hdv0P1,
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)⟩
  have hK4_card : (Sverts.erase u0).card = 4 := by rw [card_erase_of_mem hu0S, hSverts_card]
  have hpart1 : ∀ A ∈ L3, 6 ≤ ((L3.erase A).filter fun B => (A ∩ B).Nonempty).card := by
    intro A hAL
    by_cases hAK4 : A ∈ Sverts.erase u0
    · have hEq : (L3.erase A).filter (fun B => (A ∩ B).Nonempty) = L3.erase A := by
        ext B; simp only [mem_filter, mem_erase, and_iff_left_iff_imp]
        rintro ⟨hBA, hBL⟩; exact hK4 A (mem_of_mem_erase hAK4) (mem_erase.mp hAK4).1 B hBL hBA
      rw [hEq, card_erase_of_mem hAL, hcard9]; omega
    ·
      have hge6_of : ∀ (X Y : Block13), X ∈ L3 → Y ∈ L3 → X ≠ Y → X ≠ A → Y ≠ A →
          X ∉ Sverts.erase u0 → Y ∉ Sverts.erase u0 →
          (A ∩ X).Nonempty → (A ∩ Y).Nonempty →
          6 ≤ ((L3.erase A).filter fun B => (A ∩ B).Nonempty).card := by
        intro X Y hXL hYL hXY hXA hYA hXn hYn hAX hAY
        have hsub : insert X (insert Y (Sverts.erase u0)) ⊆ (L3.erase A).filter fun B => (A ∩ B).Nonempty := by
          intro B hB
          rcases mem_insert.mp hB with rfl | hB'
          · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hXA, hXL⟩, hAX⟩
          · rcases mem_insert.mp hB' with rfl | hBK4
            · exact mem_filter.mpr ⟨mem_erase.mpr ⟨hYA, hYL⟩, hAY⟩
            · have hBA : B ≠ A := fun h => hAK4 (h ▸ hBK4)
              exact mem_filter.mpr ⟨mem_erase.mpr ⟨hBA, hSverts_sub (mem_of_mem_erase hBK4)⟩,
                by rw [inter_comm]; exact hK4 B (mem_of_mem_erase hBK4) (mem_erase.mp hBK4).1 A hAL hBA.symm⟩
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (fun h => by rcases mem_insert.mp h with h1 | h2; exact hXY h1; exact hXn h2),
          card_insert_of_notMem hYn, hK4_card] at hc
        exact hc
      by_cases hAu0 : A = u0
      · subst hAu0
        exact hge6_of Q0.1 Q1.1 Q0.2 Q1.2
          (fun h => hc01 (hQ0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hQ1c)))
          (fun h => h4_not_S Q0 (Or.inl hQ0c) (h ▸ hu0S))
          (fun h => h4_not_S Q1 (Or.inr hQ1c) (h ▸ hu0S))
          (fun h => h4_not_S Q0 (Or.inl hQ0c) (mem_of_mem_erase h))
          (fun h => h4_not_S Q1 (Or.inr hQ1c) (mem_of_mem_erase h))
          (hQ0_hit A hu0S) (hQ1_hit A hu0S)
      · have hAnotS : A ∉ Sverts := fun h => hAK4 (mem_erase.mpr ⟨hAu0, h⟩)
        have hA4 : (⟨A, hAL⟩ : ↑L3) = P0 ∨ (⟨A, hAL⟩ : ↑L3) = Q0 ∨ (⟨A, hAL⟩ : ↑L3) = P1 ∨ (⟨A, hAL⟩ : ↑L3) = Q1 := by
          have hc : c3 ⟨A, hAL⟩ = c0 ∨ c3 ⟨A, hAL⟩ = c1 := by
            by_contra hnot; push Not at hnot
            have hS1c : c3 ⟨A, hAL⟩ ∈ S1 := by
              have hne2 : (cls (c3 ⟨A, hAL⟩)).card ≠ 2 := fun h => by
                have hm : c3 ⟨A, hAL⟩ ∈ S2 := mem_filter.mpr ⟨mem_univ _, h⟩
                rw [hS2_eq] at hm; simp [hnot.1, hnot.2] at hm
              have := hge1 (c3 ⟨A, hAL⟩); have := hle2 (c3 ⟨A, hAL⟩)
              exact mem_filter.mpr ⟨mem_univ _, by omega⟩
            exact hAnotS (mem_biUnion.mpr ⟨c3 ⟨A, hAL⟩, hS1c, mem_image.mpr ⟨⟨A, hAL⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩⟩)
          rcases hc with h0 | h1
          · have hm : (⟨A, hAL⟩ : ↑L3) ∈ cls c0 := mem_filter.mpr ⟨mem_attach _ _, h0⟩
            rw [hcls0] at hm
            rcases mem_insert.mp hm with hX | hY
            · rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl hX; exact Or.inr (Or.inl hX)
            · have hY' := mem_singleton.mp hY
              rcases hPQ0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inl hY'); exact Or.inl hY'
          · have hm : (⟨A, hAL⟩ : ↑L3) ∈ cls c1 := mem_filter.mpr ⟨mem_attach _ _, h1⟩
            rw [hcls1] at hm
            rcases mem_insert.mp hm with hX | hY
            · rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inl hX)); exact Or.inr (Or.inr (Or.inr hX))
            · have hY' := mem_singleton.mp hY
              rcases hPQ1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr hY')); exact Or.inr (Or.inr (Or.inl hY'))
        rcases hA4 with hP0 | hQ0 | hP1 | hQ1
        · have hEqA : A = P0.1 := congrArg Subtype.val hP0; subst hEqA
          exact hge6_of Q1.1 P1.1 Q1.2 P1.2
            (fun h => hPQ1_ne (Subtype.ext h.symm))
            (fun h => hc01 ((hP0c.symm.trans ((congrArg c3 (Subtype.ext h.symm)).trans hQ1c))))
            (fun h => hc01 ((hP0c.symm.trans ((congrArg c3 (Subtype.ext h.symm)).trans hP1c))))
            (fun h => h4_not_S Q1 (Or.inr hQ1c) (mem_of_mem_erase h))
            (fun h => h4_not_S P1 (Or.inr hP1c) (mem_of_mem_erase h))
            hP0Q1 hP0P1
        · have hEqA : A = Q0.1 := congrArg Subtype.val hQ0; subst hEqA
          exact hge6_of u0 P1.1 hu0L P1.2
            (fun h => h4_not_S P1 (Or.inr hP1c) (h ▸ hu0S))
            (fun h => h4_not_S Q0 (Or.inl hQ0c) (h ▸ hu0S))
            (fun h => hc01 (hQ0c.symm.trans ((congrArg c3 (Subtype.ext h.symm)).trans hP1c)))
            (notMem_erase u0 Sverts)
            (fun h => h4_not_S P1 (Or.inr hP1c) (mem_of_mem_erase h))
            (by rw [inter_comm]; exact hQ0_hit u0 hu0S) (by rw [inter_comm]; exact hP1Q0)
        · have hEqA : A = P1.1 := congrArg Subtype.val hP1; subst hEqA
          exact hge6_of Q0.1 P0.1 Q0.2 P0.2
            (fun h => hPQ0_ne (Subtype.ext h.symm))
            (fun h => hc01 (hQ0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hP1c)))
            (fun h => hc01 (hP0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hP1c)))
            (fun h => h4_not_S Q0 (Or.inl hQ0c) (mem_of_mem_erase h))
            (fun h => h4_not_S P0 (Or.inl hP0c) (mem_of_mem_erase h))
            hP1Q0 (by rw [inter_comm]; exact hP0P1)
        · have hEqA : A = Q1.1 := congrArg Subtype.val hQ1; subst hEqA
          exact hge6_of u0 P0.1 hu0L P0.2
            (fun h => h4_not_S P0 (Or.inl hP0c) (h ▸ hu0S))
            (fun h => h4_not_S Q1 (Or.inr hQ1c) (h ▸ hu0S))
            (fun h => hc01 (hP0c.symm.trans ((congrArg c3 (Subtype.ext h)).trans hQ1c)))
            (notMem_erase u0 Sverts)
            (fun h => h4_not_S P0 (Or.inl hP0c) (mem_of_mem_erase h))
            (by rw [inter_comm]; exact hQ1_hit u0 hu0S) (by rw [inter_comm]; exact hP0Q1)
  exact ⟨hpart1, hpart2⟩

set_option maxHeartbeats 2000000 in
private lemma k7_b4_cap (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hnoK7 : ¬ ∃ K ⊆ L.filter fun b => 3 ≤ b.card, K.card = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (b : Block13) (hbL3 : b ∈ L.filter fun b => 3 ≤ b.card) (hbc : b.card = 4) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let cb := c3 ⟨b, hbL3⟩
    let cap := if L3.card = 9 then 2 else 4 - ((if (colorSupp c3 cb).card = 4 then 6 else L3.card - 8) + 3) / 4
    (b.filter fun v => (L3.filter fun x => v ∈ x).card = 1).card ≤ cap := by
  intro L3 cb cap
  have hdeg_lb : (if L3.card = 9 then 6 else if (colorSupp c3 cb).card = 4 then 6 else L3.card - 8) ≤
      ((L3.erase b).filter fun B => (b ∩ B).Nonempty).card := by
    by_cases h9 : L3.card = 9
    · rw [if_pos h9]
      exact (k7_L3_eq_9_K4_C5 h9 hInd3Free hnoK7 hno6 c3 hc3).1 b hbL3
    · rw [if_neg h9]
      have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free
      have hge1 : ∀ c : Fin 7, 1 ≤ (L3.attach.filter fun X => c3 X = c).card := fun c =>
        card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 c)
      by_cases hw4 : (colorSupp c3 cb).card = 4
      · rw [if_pos hw4]
        have h1 : (L3.attach.filter fun X => c3 X = cb).card = 1 := by
          have hle_cb : (L3.attach.filter fun X => c3 X = cb).card ≤ 2 := hle2 cb
          have hge_cb : 1 ≤ (L3.attach.filter fun X => c3 X = cb).card := hge1 cb
          by_contra hne1
          have h2 : (L3.attach.filter fun X => c3 X = cb).card = 2 := by omega
          obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp h2
          have hs := colorSupp_card_eq_sum c3 hc3 cb; rw [hABeq, sum_pair hAB] at hs
          have := (mem_filter.mp A.2).2; have := (mem_filter.mp B.2).2; omega
        have hcls_eq : L3.attach.filter (fun X => c3 X = cb) = {⟨b, hbL3⟩} := by
          obtain ⟨W, hW⟩ := card_eq_one.mp h1
          have hm : (⟨b, hbL3⟩ : ↑L3) ∈ L3.attach.filter fun X => c3 X = cb := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
          rw [hW, mem_singleton] at hm; rw [hW, hm]
        have hex : ∀ c ∈ Finset.univ.erase cb, ∃ B ∈ (L3.erase b).filter (fun B => (b ∩ B).Nonempty),
            ∃ hb : B ∈ L3, c3 ⟨B, hb⟩ = c := fun c hc => by
          obtain ⟨B, hBc, hI⟩ := non6col_singleton_hits_all c3 hc3 hno6 cb ⟨b, hbL3⟩ hcls_eq c (mem_erase.mp hc).1
          have hBb : B.1 ≠ b := fun h => (mem_erase.mp hc).1 (hBc.symm.trans (congrArg c3 (Subtype.ext h)))
          exact ⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hBb, B.2⟩, hI⟩, B.2, hBc⟩
        have hcard6 : (Finset.univ.erase cb).card = 6 := by rw [card_erase_of_mem (mem_univ cb), card_univ, Fintype.card_fin]
        rw [← hcard6]
        refine card_le_card_of_injOn (fun c => if h : c ∈ Finset.univ.erase cb then (hex c h).choose else ∅)
          (fun c hc => by have h' := mem_coe.mp hc; simp only [dif_pos h']; exact mem_coe.mpr (hex c h').choose_spec.1)
          (fun c1 h1 c2 h2 heq => by
            have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; simp only [dif_pos h1', dif_pos h2'] at heq
            obtain ⟨_, hb1, hc1⟩ := (hex c1 h1').choose_spec; obtain ⟨_, hb2, hc2⟩ := (hex c2 h2').choose_spec
            have hsub : (⟨(hex c1 h1').choose, hb1⟩ : ↑L3) = ⟨(hex c2 h2').choose, hb2⟩ := Subtype.ext heq
            rw [← hc1, ← hc2, hsub])
      · rw [if_neg hw4]
        let S2 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 2
        have hS2_card : S2.card = L3.card - 7 := by
          let S1 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 1
          have hd : Disjoint S1 S2 := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hu : S1 ∪ S2 = Finset.univ := by
            ext c; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
            have hge_c : 1 ≤ (L3.attach.filter fun X => c3 X = c).card := hge1 c
            have hle_c : (L3.attach.filter fun X => c3 X = c).card ≤ 2 := hle2 c
            omega
          have htot : S1.card + S2.card = 7 := by
            have := congrArg Finset.card hu; rw [card_union_of_disjoint hd, card_univ, Fintype.card_fin] at this; exact this
          have hsum : ∑ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = L3.card := by
            rw [← card_biUnion]
            · rw [show (Finset.univ.biUnion fun c : Fin 7 => L3.attach.filter fun X => c3 X = c) = L3.attach by ext X; simp]
              exact card_attach
            · intro a _ c' _ hne; exact disjoint_left.mpr fun X h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
          rw [← hu, sum_union hd] at hsum
          rw [sum_congr rfl (fun c hc => (mem_filter.mp hc).2), sum_congr rfl (fun c hc => (mem_filter.mp hc).2),
            sum_const, sum_const] at hsum
          simp only [smul_eq_mul, mul_one] at hsum
          change S1.card + S2.card * 2 = L3.card at hsum; omega
        have hS2er : L3.card - 8 ≤ (S2.erase cb).card := by
          by_cases hm : cb ∈ S2; rw [card_erase_of_mem hm, hS2_card]; omega
          rw [erase_eq_of_notMem hm, hS2_card]; omega
        have hex : ∀ c ∈ S2.erase cb, ∃ B ∈ (L3.erase b).filter (fun B => (b ∩ B).Nonempty),
            ∃ hb : B ∈ L3, c3 ⟨B, hb⟩ = c := fun c hc => by
          have hne := (mem_erase.mp hc).1
          have h2 : (L3.attach.filter fun X => c3 X = c).card = 2 := (mem_filter.mp (mem_erase.mp hc).2).2
          obtain ⟨A1, A2, h12, hcls_eq⟩ := card_eq_two.mp h2
          have h1c : c3 A1 = c := (mem_filter.mp (show A1 ∈ L3.attach.filter (fun X => c3 X = c) by rw [hcls_eq]; simp)).2
          have h2c : c3 A2 = c := (mem_filter.mp (show A2 ∈ L3.attach.filter (fun X => c3 X = c) by rw [hcls_eq]; simp)).2
          have hd12 : Disjoint A1.1 A2.1 := disjoint_iff_inter_eq_empty.mpr (by
            by_contra h; exact hc3 A1 A2 h12 (nonempty_iff_ne_empty.mpr h) (h1c.trans h2c.symm))
          by_cases hi1 : (b ∩ A1.1).Nonempty
          · exact ⟨A1.1, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (h1c.symm.trans (congrArg c3 (Subtype.ext h))), A1.2⟩, hi1⟩, A1.2, h1c⟩
          · by_cases hi2 : (b ∩ A2.1).Nonempty
            · exact ⟨A2.1, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (h2c.symm.trans (congrArg c3 (Subtype.ext h))), A2.2⟩, hi2⟩, A2.2, h2c⟩
            · exfalso; exact hInd3Free ⟨b, hbL3, A1.1, A1.2, A2.1, A2.2,
                disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hi1),
                disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hi2), hd12⟩
        refine hS2er.trans (card_le_card_of_injOn (fun c => if h : c ∈ S2.erase cb then (hex c h).choose else ∅)
          (fun c hc => by have h' := mem_coe.mp hc; simp only [dif_pos h']; exact mem_coe.mpr (hex c h').choose_spec.1)
          (fun c1 h1 c2 h2 heq => by
            have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; simp only [dif_pos h1', dif_pos h2'] at heq
            obtain ⟨_, hb1, hc1⟩ := (hex c1 h1').choose_spec; obtain ⟨_, hb2, hc2⟩ := (hex c2 h2').choose_spec
            have hsub : (⟨(hex c1 h1').choose, hb1⟩ : ↑L3) = ⟨(hex c2 h2').choose, hb2⟩ := Subtype.ext heq
            rw [← hc1, ← hc2, hsub]))
  have hsum_eq := sum_deg_sub_one_eq_block_deg (L3 := L3)
    (fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab) hbL3
  rw [← hsum_eq] at hdeg_lb
  let B1 := b.filter fun v => (L3.filter fun x => v ∈ x).card = 1
  have hsum_ub : ∑ v ∈ b, ((L3.filter fun x => v ∈ x).card - 1) ≤ 4 * (4 - B1.card) := by
    rw [← sum_filter_add_sum_filter_not b (fun v => (L3.filter fun x => v ∈ x).card = 1)]
    have h0 : ∑ v ∈ B1, ((L3.filter fun x => v ∈ x).card - 1) = 0 :=
      sum_eq_zero fun v hv => by rw [(mem_filter.mp hv).2]; rfl
    have hrest : ∑ v ∈ b.filter (fun v => ¬ (L3.filter fun x => v ∈ x).card = 1), ((L3.filter fun x => v ∈ x).card - 1) ≤
        4 * (b.filter fun v => ¬ (L3.filter fun x => v ∈ x).card = 1).card :=
      (sum_le_sum (g := fun _ => 4) fun v _ => by have := hle5 v; dsimp only [L3]; omega).trans
        (by rw [sum_const, smul_eq_mul, mul_comm])
    have hpart := card_filter_add_card_filter_not (s := b) (p := fun v => (L3.filter fun x => v ∈ x).card = 1)
    rw [h0, zero_add]; dsimp only [B1] at hpart ⊢; omega
  have hB1_le : B1.card ≤ 4 := (card_le_card (filter_subset _ _)).trans_eq hbc
  dsimp only [cap]
  change B1.card ≤ _
  by_cases h9 : L3.card = 9
  · rw [if_pos h9] at hdeg_lb ⊢; omega
  · rw [if_neg h9] at hdeg_lb ⊢; omega

private lemma exists_enum_fin6_4 (c_last : Fin 7) (A1 A2 A3 A4 : Finset (Fin 7))
    (hd12 : Disjoint A1 A2) (hd13 : Disjoint A1 A3) (hd14 : Disjoint A1 A4)
    (hd23 : Disjoint A2 A3) (hd24 : Disjoint A2 A4) (hd34 : Disjoint A3 A4)
    (hu : A1 ∪ A2 ∪ A3 ∪ A4 = Finset.univ.erase c_last) :
    ∃ cAct : Fin 6 → Fin 7, Function.Injective cAct ∧ (∀ i, cAct i ≠ c_last) ∧
      (∀ i : Fin 6, i.1 < A1.card → cAct i ∈ A1) ∧
      (∀ i : Fin 6, A1.card ≤ i.1 → i.1 < A1.card + A2.card → cAct i ∈ A2) ∧
      (∀ i : Fin 6, A1.card + A2.card ≤ i.1 → i.1 < A1.card + A2.card + A3.card → cAct i ∈ A3) ∧
      (∀ i : Fin 6, A1.card + A2.card + A3.card ≤ i.1 → cAct i ∈ A4) := by
  let l1 := A1.toList; let l2 := A2.toList; let l3 := A3.toList; let l4 := A4.toList
  have hn1 : l1.Nodup := nodup_toList A1
  have hn2 : l2.Nodup := nodup_toList A2
  have hn3 : l3.Nodup := nodup_toList A3
  have hn4 : l4.Nodup := nodup_toList A4
  have hl1 : l1.length = A1.card := length_toList A1
  have hl2 : l2.length = A2.card := length_toList A2
  have hl3 : l3.length = A3.card := length_toList A3
  have hl4 : l4.length = A4.card := length_toList A4
  have hsum : A1.card + A2.card + A3.card + A4.card = 6 := by
    have hc := congrArg Finset.card hu
    rw [card_union_of_disjoint (by rw [disjoint_union_left, disjoint_union_left]; exact ⟨⟨hd14, hd24⟩, hd34⟩),
      card_union_of_disjoint (by rw [disjoint_union_left]; exact ⟨hd13, hd23⟩),
      card_union_of_disjoint hd12, card_erase_of_mem (mem_univ c_last), card_univ, Fintype.card_fin] at hc
    exact hc
  let l := l1 ++ l2 ++ l3 ++ l4
  have hlen : l.length = 6 := by simp only [l, List.length_append, hl1, hl2, hl3, hl4]; exact hsum
  have hnd12 : (l1 ++ l2).Nodup := List.nodup_append.mpr ⟨hn1, hn2, fun x h1 y h2 heq =>
    disjoint_left.mp hd12 (mem_toList.mp h1) (heq ▸ mem_toList.mp h2)⟩
  have hnd123 : (l1 ++ l2 ++ l3).Nodup := List.nodup_append.mpr ⟨hnd12, hn3, fun x h1 y h2 heq => by
    rcases List.mem_append.mp h1 with h1' | h1'
    · exact disjoint_left.mp hd13 (mem_toList.mp h1') (heq ▸ mem_toList.mp h2)
    · exact disjoint_left.mp hd23 (mem_toList.mp h1') (heq ▸ mem_toList.mp h2)⟩
  have hnd : l.Nodup := List.nodup_append.mpr ⟨hnd123, hn4, fun x h1 y h2 heq => by
    rcases List.mem_append.mp h1 with h1' | h1'
    · rcases List.mem_append.mp h1' with h1'' | h1''
      · exact disjoint_left.mp hd14 (mem_toList.mp h1'') (heq ▸ mem_toList.mp h2)
      · exact disjoint_left.mp hd24 (mem_toList.mp h1'') (heq ▸ mem_toList.mp h2)
    · exact disjoint_left.mp hd34 (mem_toList.mp h1') (heq ▸ mem_toList.mp h2)⟩
  let cAct : Fin 6 → Fin 7 := fun i => l[i.1]'(by rw [hlen]; exact i.2)
  have hmem_u : ∀ i : Fin 6, cAct i ∈ A1 ∪ A2 ∪ A3 ∪ A4 := fun i => by
    have hm : cAct i ∈ l := List.getElem_mem _
    simp only [l, l1, l2, l3, l4, List.mem_append, mem_toList, mem_union] at hm ⊢
    exact hm
  refine ⟨cAct, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have heq := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext heq
  · intro i; have hm := hmem_u i; rw [hu] at hm; exact (mem_erase.mp hm).1
  · intro i hi
    have h1 : cAct i = l1[i.1]'(hl1 ▸ hi) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
        List.getElem_append_left (by simp [hl1, hl2]; omega),
        List.getElem_append_left (hl1 ▸ hi)]
    rw [h1]; exact mem_toList.mp (List.getElem_mem _)
  · intro i hlo hhi
    have h2 : cAct i = l2[i.1 - l1.length]'(by omega) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
        List.getElem_append_left (by simp [hl1, hl2]; omega),
        List.getElem_append_right (by omega)]
    rw [h2]; exact mem_toList.mp (List.getElem_mem _)
  · intro i hlo hhi
    have h3 : cAct i = l3[i.1 - (l1 ++ l2).length]'(by simp [hl1, hl2, hl3]; omega) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_left (by simp [hl1, hl2, hl3]; omega),
        List.getElem_append_right (by simp [hl1, hl2]; omega)]
    rw [h3]; exact mem_toList.mp (List.getElem_mem _)
  · intro i hlo
    have h4 : cAct i = l4[i.1 - (l1 ++ l2 ++ l3).length]'(by simp [hl1, hl2, hl3, hl4]; omega) := by
      dsimp only [cAct, l]
      rw [List.getElem_append_right (by simp [hl1, hl2, hl3]; omega)]
    rw [h4]; exact mem_toList.mp (List.getElem_mem _)

private lemma union_filter_not {α : Type*} [DecidableEq α] (S : Finset α) (p : α → Prop) :
    (S.filter p) ∪ (S.filter fun x => ¬ p x) = S := by
  ext x; simp only [mem_union, mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h; by_cases hp : p x; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩

private lemma union_4_erase_pair (S1 S2 : Finset (Fin 7)) (hdisj : Disjoint S1 S2) (hu : S1 ∪ S2 = Finset.univ)
    (c1 c2 : Fin 7) (hc1 : c1 ∈ S1) (hc12 : c1 ≠ c2) (hpref : Fin 7 → Prop) :
    S2 ∪ {c2} ∪ (((S1.erase c1).erase c2).filter hpref) ∪ (((S1.erase c1).erase c2).filter fun c => ¬ hpref c) =
      Finset.univ.erase c1 := by
  rw [union_assoc (S2 ∪ {c2}), union_filter_not]
  ext c; simp only [mem_union, mem_singleton, mem_erase, mem_univ, and_true]
  have hm : c ∈ S1 ∨ c ∈ S2 := by rw [← mem_union, hu]; exact mem_univ c
  constructor
  · rintro ((h2 | rfl) | ⟨_, hne1, _⟩)
    · exact fun h => disjoint_left.mp hdisj hc1 (h ▸ h2)
    · exact hc12.symm
    · exact hne1
  · intro hne1
    by_cases hcc2 : c = c2
    · exact Or.inl (Or.inr hcc2)
    · rcases hm with h1 | h2
      · exact Or.inr ⟨hcc2, hne1, h1⟩
      · exact Or.inl (Or.inl h2)

private lemma union_4_erase_mixed (S1 S2 : Finset (Fin 7)) (hdisj : Disjoint S1 S2) (hu : S1 ∪ S2 = Finset.univ)
    (c1 c2 : Fin 7) (hc1 : c1 ∈ S1) (hc2 : c2 ∈ S2) (hpref : Fin 7 → Prop) :
    ({c2} : Finset (Fin 7)) ∪ (S2.erase c2) ∪ ((S1.erase c1).filter hpref) ∪ ((S1.erase c1).filter fun c => ¬ hpref c) =
      Finset.univ.erase c1 := by
  rw [union_assoc ({c2} ∪ S2.erase c2), union_filter_not]
  have hs2 : ({c2} : Finset (Fin 7)) ∪ S2.erase c2 = S2 := by
    ext c; simp only [mem_union, mem_singleton, mem_erase]
    constructor
    · rintro (rfl | ⟨_, h⟩); exact hc2; exact h
    · intro h; by_cases hcc : c = c2; exact Or.inl hcc; exact Or.inr ⟨hcc, h⟩
  rw [hs2]
  ext c; simp only [mem_union, mem_erase, mem_univ, and_true]
  have hm : c ∈ S1 ∨ c ∈ S2 := by rw [← mem_union, hu]; exact mem_univ c
  constructor
  · rintro (h2 | ⟨hne1, _⟩)
    · exact fun h => disjoint_left.mp hdisj hc1 (h ▸ h2)
    · exact hne1
  · intro hne1
    rcases hm with h1 | h2
    · exact Or.inr ⟨hne1, h1⟩
    · exact Or.inl h2

set_option maxHeartbeats 2000000 in
private lemma k7_canon_coloring (L : Finset Block13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hge9 : 9 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpref : Fin 7 → Prop)
    (hpref_ex : ∀ S : Finset (Fin 7), S.Nonempty → (∀ c ∈ S, ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c).card = 1) →
      ∃ c ∈ S, (∃ c' ∈ S, hpref c') → hpref c) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let n2 := L3.card - 7
    ∃ (b₁' b₂' : Block13), ((b₁' = b₁ ∧ b₂' = b₂) ∨ (b₁' = b₂ ∧ b₂' = b₁)) ∧
      ∃ (hb1' : b₁' ∈ L3) (hb2' : b₂' ∈ L3) (c_last : Fin 7) (cAct : Fin 6 → Fin 7),
        Function.Injective cAct ∧ (∀ i, cAct i ≠ c_last) ∧
        (L3.attach.filter fun X => c3 X = c_last).card = 1 ∧
        ( (c3 ⟨b₁', hb1'⟩ = cAct 0 ∧ c3 ⟨b₂', hb2'⟩ = cAct 0 ∧ Disjoint b₁' b₂' ∧
            (colorSupp c3 c_last).card = 3 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 = 0 then 8 else if i.1 < n2 then 6 else 3) ∧
            ((∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧ hpref c) → hpref c_last) ∧
            ∀ i j : Fin 6, n2 ≤ i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ∨
          (c3 ⟨b₁', hb1'⟩ = cAct 0 ∧ c3 ⟨b₂', hb2'⟩ = cAct 1 ∧
            (colorSupp c3 c_last).card = 3 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 < 2 then 7 else if i.1 < n2 then 6 else 3) ∧
            ((∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧ hpref c) → hpref c_last) ∧
            ∀ i j : Fin 6, n2 ≤ i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ∨
          (c3 ⟨b₁', hb1'⟩ = c_last ∧ c3 ⟨b₂', hb2'⟩ = cAct 0 ∧
            (colorSupp c3 c_last).card = 4 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 = 0 then 7 else if i.1 < n2 then 6 else 3) ∧
            ∀ i j : Fin 6, n2 ≤ i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ∨
          (∃ hle12 : L3.card ≤ 12, c3 ⟨b₁', hb1'⟩ = c_last ∧ c3 ⟨b₂', hb2'⟩ = cAct ⟨n2, by dsimp only [n2]; omega⟩ ∧
            (colorSupp c3 c_last).card = 4 ∧
            (∀ i : Fin 6, (colorSupp c3 (cAct i)).card = if i.1 < n2 then 6 else if i.1 = n2 then 4 else 3) ∧
            ∀ i j : Fin 6, n2 < i.1 → i.1 < j.1 → hpref (cAct j) → hpref (cAct i)) ) := by
  intro L3 n2
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free
  have hge1 : ∀ c : Fin 7, 1 ≤ (L3.attach.filter fun X => c3 X = c).card := fun c =>
    card_pos.mpr (non6col_color_nonempty c3 hc3 hno6 c)
  let S1 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 1
  let S2 : Finset (Fin 7) := Finset.univ.filter fun c => (L3.attach.filter fun X => c3 X = c).card = 2
  have hd12 : Disjoint S1 S2 := disjoint_left.mpr fun c h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hu12 : S1 ∪ S2 = Finset.univ := by
    ext c; simp only [S1, S2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    have h1 := hge1 c; have h2 := hle2 c; dsimp only [L3] at h1 h2 ⊢; omega
  have htot7 : S1.card + S2.card = 7 := by
    have := congrArg Finset.card hu12; rw [card_union_of_disjoint hd12, card_univ, Fintype.card_fin] at this; exact this
  have hS2_card : S2.card = n2 := by
    have hsum : ∑ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = L3.card := by
      rw [← card_biUnion]
      · rw [show (Finset.univ.biUnion fun c : Fin 7 => L3.attach.filter fun X => c3 X = c) = L3.attach by ext X; simp]
        exact card_attach
      · intro a _ c' _ hne; exact disjoint_left.mpr fun X h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← hu12, sum_union hd12, sum_congr rfl (fun c hc => (mem_filter.mp hc).2),
      sum_congr rfl (fun c hc => (mem_filter.mp hc).2), sum_const, sum_const] at hsum
    simp only [smul_eq_mul, mul_one] at hsum
    change S1.card + S2.card * 2 = L3.card at hsum; dsimp only [n2]; omega
  have hS1_card : S1.card = 7 - n2 := by omega
  let c1 := c3 ⟨b₁, hb1L3⟩
  let c2 := c3 ⟨b₂, hb2L3⟩
  have hw_formula : ∀ c : Fin 7,
      (colorSupp c3 c).card = 3 * (L3.attach.filter fun X => c3 X = c).card +
        (if c = c1 then 1 else 0) + (if c = c2 then 1 else 0) := fun c => by
    rw [colorSupp_card_eq_sum c3 hc3 c]
    let cls := L3.attach.filter fun X => c3 X = c
    have hpt : ∀ X ∈ cls, X.1.card = 3 + (if X = ⟨b₁, hb1L3⟩ then 1 else 0) + (if X = ⟨b₂, hb2L3⟩ then 1 else 0) := fun X _ => by
      have hge3 := (mem_filter.mp X.2).2
      have hL := (mem_filter.mp X.2).1
      by_cases e1 : X.1 = b₁
      · have e1' : X = ⟨b₁, hb1L3⟩ := Subtype.ext e1
        have e2' : X ≠ ⟨b₂, hb2L3⟩ := fun h => hb12 (e1.symm.trans (congrArg Subtype.val h))
        rw [if_pos e1', if_neg e2', e1, hb1c]
      · by_cases e2 : X.1 = b₂
        · have e1' : X ≠ ⟨b₁, hb1L3⟩ := fun h => e1 (congrArg Subtype.val h)
          have e2' : X = ⟨b₂, hb2L3⟩ := Subtype.ext e2
          rw [if_neg e1', if_pos e2', e2, hb2c]
        · have e1' : X ≠ ⟨b₁, hb1L3⟩ := fun h => e1 (congrArg Subtype.val h)
          have e2' : X ≠ ⟨b₂, hb2L3⟩ := fun h => e2 (congrArg Subtype.val h)
          rw [if_neg e1', if_neg e2']; have := hb3 X.1 hL e1 e2; omega
    change ∑ X ∈ cls, X.1.card = 3 * cls.card + (if c = c1 then 1 else 0) + (if c = c2 then 1 else 0)
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have h1 : (∑ X ∈ cls, if X = ⟨b₁, hb1L3⟩ then 1 else 0) = if c = c1 then 1 else 0 := by
      by_cases hc : c = c1
      · have hm : (⟨b₁, hb1L3⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_attach _ _, hc.symm⟩
        rw [if_pos hc, ← add_sum_erase _ _ hm, if_pos rfl, sum_eq_zero (fun X hX => if_neg (mem_erase.mp hX).1), add_zero]
      · rw [if_neg hc]; exact sum_eq_zero fun X hX => if_neg (fun h => hc ((mem_filter.mp hX).2.symm.trans (congrArg c3 h)))
    have h2 : (∑ X ∈ cls, if X = ⟨b₂, hb2L3⟩ then 1 else 0) = if c = c2 then 1 else 0 := by
      by_cases hc : c = c2
      · have hm : (⟨b₂, hb2L3⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_attach _ _, hc.symm⟩
        rw [if_pos hc, ← add_sum_erase _ _ hm, if_pos rfl, sum_eq_zero (fun X hX => if_neg (mem_erase.mp hX).1), add_zero]
      · rw [if_neg hc]; exact sum_eq_zero fun X hX => if_neg (fun h => hc ((mem_filter.mp hX).2.symm.trans (congrArg c3 h)))
    rw [h1, h2]
  by_cases hc1S1 : c1 ∈ S1
  · by_cases hc2S1 : c2 ∈ S1
    ·
      have hc12 : c1 ≠ c2 := by
        intro heq
        have hcard1 := (mem_filter.mp hc1S1).2
        have hsub : ({⟨b₁, hb1L3⟩, ⟨b₂, hb2L3⟩} : Finset ↑L3) ⊆ L3.attach.filter fun X => c3 X = c1 :=
          insert_subset (mem_filter.mpr ⟨mem_attach _ _, rfl⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩))
        have hle := card_le_card hsub
        rw [card_pair (fun h => hb12 (congrArg Subtype.val h))] at hle; rw [hcard1] at hle; omega
      have hL3_12 : L3.card ≤ 12 := by
        have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ S1 := insert_subset hc1S1 (singleton_subset_iff.mpr hc2S1)
        have hle := card_le_card hsub; rw [card_pair hc12] at hle; omega
      let S1' := (S1.erase c1).erase c2
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      have hu : S2 ∪ {c2} ∪ A3 ∪ A4 = Finset.univ.erase c1 :=
        union_4_erase_pair S1 S2 hd12 hu12 c1 c2 hc1S1 hc12 hpref
      obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c1 S2 {c2} A3 A4
        (disjoint_singleton_right.mpr fun h => disjoint_left.mp hd12 hc2S1 h)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_erase.mp (mem_filter.mp h2).1).2).2 h1)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_erase.mp (mem_filter.mp h2).1).2).2 h1)
        (disjoint_singleton_left.mpr fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)
        (disjoint_singleton_left.mpr fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)
        (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
      refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c1, cAct, hinj, hne, (mem_filter.mp hc1S1).2, Or.inr (Or.inr (Or.inr ?_))⟩
      have hc2_eq : cAct ⟨n2, by omega⟩ = c2 := mem_singleton.mp (hA2 ⟨n2, by omega⟩ (by simp [hS2_card]) (by simp [hS2_card]))
      refine ⟨hL3_12, rfl, hc2_eq.symm, ?_, ?_, ?_⟩
      · rw [hw_formula c1, (mem_filter.mp hc1S1).2, if_pos rfl, if_neg hc12]
      · intro i
        by_cases hlt : i.1 < n2
        · have hm := hA1 i (hS2_card.symm ▸ hlt)
          have hne1 : cAct i ≠ c1 := hne i
          have hne2 : cAct i ≠ c2 := fun h => disjoint_left.mp hd12 hc2S1 (h ▸ hm)
          rw [if_pos hlt, hw_formula, (mem_filter.mp hm).2, if_neg hne1, if_neg hne2]
        · by_cases heq : i.1 = n2
          · rw [if_neg hlt, if_pos heq]
            have : cAct i = c2 := by rw [show i = ⟨n2, by omega⟩ from Fin.ext heq]; exact hc2_eq
            rw [this, hw_formula, (mem_filter.mp hc2S1).2, if_neg hc12.symm, if_pos rfl]
          · rw [if_neg hlt, if_neg heq]
            have hmemS1' : cAct i ∈ S1' := by
              by_cases h3 : i.1 < S2.card + ({c2} : Finset (Fin 7)).card + A3.card
              · exact (mem_filter.mp (hA3 i (by simp [hS2_card]; omega) h3)).1
              · exact (mem_filter.mp (hA4 i (by omega))).1
            have hne2 := (mem_erase.mp hmemS1').1
            have hne1 := (mem_erase.mp (mem_erase.mp hmemS1').2).1
            have hS1m := (mem_erase.mp (mem_erase.mp hmemS1').2).2
            rw [hw_formula, (mem_filter.mp hS1m).2, if_neg hne1, if_neg hne2]
      · intro i j hi hij hj
        by_contra hnot
        have hi_ge : S2.card + ({c2} : Finset (Fin 7)).card + A3.card ≤ i.1 := by
          by_contra hlt
          exact hnot (mem_filter.mp (hA3 i (by simp [hS2_card]; omega) (by omega))).2
        exact (mem_filter.mp (hA4 j (by omega))).2 hj
    ·
      have hc2S2 : c2 ∈ S2 := by
        have : c2 ∈ S1 ∪ S2 := hu12.symm ▸ mem_univ c2; exact (mem_union.mp this).resolve_left hc2S1
      have hc12 : c1 ≠ c2 := fun h => disjoint_left.mp hd12 hc1S1 (h ▸ hc2S2)
      let S2' := S2.erase c2
      let S1' := S1.erase c1
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      have hu : {c2} ∪ S2' ∪ A3 ∪ A4 = Finset.univ.erase c1 :=
        union_4_erase_mixed S1 S2 hd12 hu12 c1 c2 hc1S1 hc2S2 hpref
      obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c1 {c2} S2' A3 A4
        (disjoint_singleton_left.mpr (notMem_erase c2 S2))
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc2S2)
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc2S2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
      have hc0 : cAct 0 = c2 := mem_singleton.mp (hA1 0 (by simp))
      have hn2_ge1 : 1 ≤ n2 := hS2_card ▸ card_pos.mpr ⟨c2, hc2S2⟩
      have hS2'_card : S2'.card = n2 - 1 := by rw [card_erase_of_mem hc2S2, hS2_card]
      refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c1, cAct, hinj, hne, (mem_filter.mp hc1S1).2, Or.inr (Or.inr (Or.inl ?_))⟩
      refine ⟨rfl, hc0.symm, ?_, ?_, ?_⟩
      · rw [hw_formula c1, (mem_filter.mp hc1S1).2, if_pos rfl, if_neg hc12]
      · intro i
        by_cases h0 : i.1 = 0
        · rw [if_pos h0, show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc2S2).2, if_neg hc12.symm, if_pos rfl]
        · by_cases hlt : i.1 < n2
          · rw [if_neg h0, if_pos hlt]
            have hm := hA2 i (by simp; omega) (by simp [hS2'_card]; omega)
            rw [hw_formula, (mem_filter.mp (mem_erase.mp hm).2).2, if_neg (hne i), if_neg (mem_erase.mp hm).1]
          · rw [if_neg h0, if_neg hlt]
            have hmS1' : cAct i ∈ S1' := by
              by_cases h3 : i.1 < ({c2} : Finset (Fin 7)).card + S2'.card + A3.card
              · exact (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) h3)).1
              · exact (mem_filter.mp (hA4 i (by omega))).1
            have hS1m := (mem_erase.mp hmS1').2
            rw [hw_formula, (mem_filter.mp hS1m).2, if_neg (hne i), if_neg (fun (h : cAct i = c2) => disjoint_left.mp hd12 hS1m (h ▸ hc2S2))]
      · intro i j hi hij hj
        by_contra hnot
        have hi_ge : ({c2} : Finset (Fin 7)).card + S2'.card + A3.card ≤ i.1 := by
          by_contra hlt
          exact hnot (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) (by omega))).2
        exact (mem_filter.mp (hA4 j (by omega))).2 hj
  ·
    have hc1S2 : c1 ∈ S2 := by
      have : c1 ∈ S1 ∪ S2 := hu12.symm ▸ mem_univ c1; exact (mem_union.mp this).resolve_left hc1S1
    by_cases hc2S1 : c2 ∈ S1
    ·
      have hc21 : c2 ≠ c1 := fun h => disjoint_left.mp hd12 hc2S1 (h ▸ hc1S2)
      let S2' := S2.erase c1
      let S1' := S1.erase c2
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      have hu : {c1} ∪ S2' ∪ A3 ∪ A4 = Finset.univ.erase c2 :=
        union_4_erase_mixed S1 S2 hd12 hu12 c2 c1 hc2S1 hc1S2 hpref
      obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c2 {c1} S2' A3 A4
        (disjoint_singleton_left.mpr (notMem_erase c1 S2))
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
        (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
        (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
      have hc0 : cAct 0 = c1 := mem_singleton.mp (hA1 0 (by simp))
      have hn2_ge1 : 1 ≤ n2 := hS2_card ▸ card_pos.mpr ⟨c1, hc1S2⟩
      have hS2'_card : S2'.card = n2 - 1 := by rw [card_erase_of_mem hc1S2, hS2_card]
      refine ⟨b₂, b₁, Or.inr ⟨rfl, rfl⟩, hb2L3, hb1L3, c2, cAct, hinj, hne, (mem_filter.mp hc2S1).2, Or.inr (Or.inr (Or.inl ?_))⟩
      refine ⟨rfl, hc0.symm, ?_, ?_, ?_⟩
      · rw [hw_formula c2, (mem_filter.mp hc2S1).2, if_neg hc21, if_pos rfl]
      · intro i
        by_cases h0 : i.1 = 0
        · rw [if_pos h0, show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc1S2).2, if_pos rfl, if_neg hc21.symm]
        · by_cases hlt : i.1 < n2
          · rw [if_neg h0, if_pos hlt]
            have hm := hA2 i (by simp; omega) (by simp [hS2'_card]; omega)
            rw [hw_formula, (mem_filter.mp (mem_erase.mp hm).2).2, if_neg (mem_erase.mp hm).1, if_neg (hne i)]
          · rw [if_neg h0, if_neg hlt]
            have hmS1' : cAct i ∈ S1' := by
              by_cases h3 : i.1 < ({c1} : Finset (Fin 7)).card + S2'.card + A3.card
              · exact (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) h3)).1
              · exact (mem_filter.mp (hA4 i (by omega))).1
            have hS1m := (mem_erase.mp hmS1').2
            rw [hw_formula, (mem_filter.mp hS1m).2, if_neg (fun (h : cAct i = c1) => disjoint_left.mp hd12 hS1m (h ▸ hc1S2)), if_neg (hne i)]
      · intro i j hi hij hj
        by_contra hnot
        have hi_ge : ({c1} : Finset (Fin 7)).card + S2'.card + A3.card ≤ i.1 := by
          by_contra hlt
          exact hnot (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) (by omega))).2
        exact (mem_filter.mp (hA4 j (by omega))).2 hj
    ·
      have hc2S2 : c2 ∈ S2 := by
        have : c2 ∈ S1 ∪ S2 := hu12.symm ▸ mem_univ c2; exact (mem_union.mp this).resolve_left hc2S1
      have hS1_ne : S1.Nonempty := card_pos.mp (by dsimp only [n2, L3] at hS1_card; omega)
      obtain ⟨c_last, hclS1, hcl_pref⟩ := hpref_ex S1 hS1_ne (fun c hc => (mem_filter.mp hc).2)
      have hcl_ne1 : c_last ≠ c1 := fun h => disjoint_left.mp hd12 hclS1 (h ▸ hc1S2)
      have hcl_ne2 : c_last ≠ c2 := fun h => disjoint_left.mp hd12 hclS1 (h ▸ hc2S2)
      have hcl_w : (colorSupp c3 c_last).card = 3 := by
        rw [hw_formula c_last, (mem_filter.mp hclS1).2, if_neg hcl_ne1, if_neg hcl_ne2]
      have hcl_pref' : (∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧ hpref c) → hpref c_last := by
        rintro ⟨c, hc1, hcp⟩; exact hcl_pref ⟨c, mem_filter.mpr ⟨mem_univ c, hc1⟩, hcp⟩
      let S1' := S1.erase c_last
      let A3 := S1'.filter fun c => hpref c
      let A4 := S1'.filter fun c => ¬ hpref c
      by_cases hc12 : c1 = c2
      ·
        have hdisj12 : Disjoint b₁ b₂ := disjoint_iff_inter_eq_empty.mpr (by
          by_contra hne; exact hc3 ⟨b₁, hb1L3⟩ ⟨b₂, hb2L3⟩ (fun h => hb12 (congrArg Subtype.val h))
            (nonempty_iff_ne_empty.mpr hne) hc12)
        let S2' := S2.erase c1
        have hu : {c1} ∪ S2' ∪ A3 ∪ A4 = Finset.univ.erase c_last :=
          union_4_erase_mixed S1 S2 hd12 hu12 c_last c1 hclS1 hc1S2 hpref
        obtain ⟨cAct, hinj, hne, hA1, hA2, hA3, hA4⟩ := exists_enum_fin6_4 c_last {c1} S2' A3 A4
          (disjoint_singleton_left.mpr (notMem_erase c1 S2))
          (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
          (disjoint_singleton_left.mpr fun h => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h).1).2 hc1S2)
          (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
          (disjoint_left.mpr fun c h1 h2 => disjoint_left.mp hd12 (mem_erase.mp (mem_filter.mp h2).1).2 (mem_erase.mp h1).2)
          (disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2) hu
        have hc0 : cAct 0 = c1 := mem_singleton.mp (hA1 0 (by simp))
        have hn2_ge1 : 1 ≤ n2 := hS2_card ▸ card_pos.mpr ⟨c1, hc1S2⟩
        have hS2'_card : S2'.card = n2 - 1 := by rw [card_erase_of_mem hc1S2, hS2_card]
        refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c_last, cAct, hinj, hne, (mem_filter.mp hclS1).2, Or.inl ?_⟩
        refine ⟨hc0.symm, hc12.symm.trans hc0.symm, hdisj12, hcl_w, ?_, hcl_pref', ?_⟩
        · intro i
          by_cases h0 : i.1 = 0
          · rw [if_pos h0, show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc1S2).2, if_pos rfl, if_pos hc12]
          · by_cases hlt : i.1 < n2
            · rw [if_neg h0, if_pos hlt]
              have hm := hA2 i (by simp; omega) (by simp [hS2'_card]; omega)
              have hne1 := (mem_erase.mp hm).1
              rw [hw_formula, (mem_filter.mp (mem_erase.mp hm).2).2, if_neg hne1, if_neg (hc12 ▸ hne1)]
            · rw [if_neg h0, if_neg hlt]
              have hmS1' : cAct i ∈ S1' := by
                by_cases h3 : i.1 < ({c1} : Finset (Fin 7)).card + S2'.card + A3.card
                · exact (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) h3)).1
                · exact (mem_filter.mp (hA4 i (by omega))).1
              have hS1m := (mem_erase.mp hmS1').2
              rw [hw_formula, (mem_filter.mp hS1m).2,
                if_neg (fun (h : cAct i = c1) => disjoint_left.mp hd12 hS1m (h ▸ hc1S2)),
                if_neg (fun (h : cAct i = c2) => disjoint_left.mp hd12 hS1m (h ▸ hc2S2))]
        · intro i j hi hij hj
          by_contra hnot
          have hi_ge : ({c1} : Finset (Fin 7)).card + S2'.card + A3.card ≤ i.1 := by
            by_contra hlt
            exact hnot (mem_filter.mp (hA3 i (by simp [hS2'_card]; omega) (by omega))).2
          exact (mem_filter.mp (hA4 j (by omega))).2 hj
      ·
        let S2' := (S2.erase c1).erase c2
        have hS2'_card : S2'.card = n2 - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hc12, hc2S2⟩), card_erase_of_mem hc1S2, hS2_card]; omega
        have hn2_ge2 : 2 ≤ n2 := by
          have hsub : ({c1, c2} : Finset (Fin 7)) ⊆ S2 := insert_subset hc1S2 (singleton_subset_iff.mpr hc2S2)
          have hle := card_le_card hsub; rw [card_pair hc12, hS2_card] at hle; exact hle
        let l := [c1, c2] ++ S2'.toList ++ A3.toList ++ A4.toList
        have hl_len : l.length = 6 := by
          have hA34 : A3.card + A4.card = S1'.card := by
            have hd : Disjoint A3 A4 := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
            have hu' : A3 ∪ A4 = S1' := union_filter_not S1' hpref
            rw [← card_union_of_disjoint hd, hu']
          have hS1'_c : S1'.card = 6 - n2 := by rw [card_erase_of_mem hclS1]; dsimp only [n2, L3] at hS1_card ⊢; omega
          simp only [l, List.length_append, List.length_cons, List.length_nil, length_toList]
          dsimp only [n2, L3] at hS2'_card hS1'_c hn2_ge2 ⊢; omega
        have hnd : l.Nodup := by
          have hnd0 : ([c1, c2] : List (Fin 7)).Nodup := by simp [hc12]
          have hnd1 : ([c1, c2] ++ S2'.toList).Nodup := List.nodup_append.mpr ⟨hnd0, nodup_toList _, fun x hx y hy heq => by
            subst heq; have hy' := mem_toList.mp hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl; exact (mem_erase.mp (mem_erase.mp hy').2).1 rfl; exact (mem_erase.mp hy').1 rfl⟩
          have hnd2 : ([c1, c2] ++ S2'.toList ++ A3.toList).Nodup := List.nodup_append.mpr ⟨hnd1, nodup_toList _, fun x hx y hy heq => by
            subst heq; have hy' := (mem_erase.mp (mem_filter.mp (mem_toList.mp hy)).1).2
            rcases List.mem_append.mp hx with hx' | hx'
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
              rcases hx' with rfl | rfl; exact disjoint_left.mp hd12 hy' hc1S2; exact disjoint_left.mp hd12 hy' hc2S2
            · exact disjoint_left.mp hd12 hy' (mem_erase.mp (mem_erase.mp (mem_toList.mp hx')).2).2⟩
          exact List.nodup_append.mpr ⟨hnd2, nodup_toList _, fun x hx y hy heq => by
            subst heq; have hyf := mem_filter.mp (mem_toList.mp hy); have hy' := (mem_erase.mp hyf.1).2
            rcases List.mem_append.mp hx with hx' | hx'
            · rcases List.mem_append.mp hx' with hx'' | hx''
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx''
                rcases hx'' with rfl | rfl; exact disjoint_left.mp hd12 hy' hc1S2; exact disjoint_left.mp hd12 hy' hc2S2
              · exact disjoint_left.mp hd12 hy' (mem_erase.mp (mem_erase.mp (mem_toList.mp hx'')).2).2
            · exact hyf.2 (mem_filter.mp (mem_toList.mp hx')).2⟩
        let cAct : Fin 6 → Fin 7 := fun i => l[i.1]'(by rw [hl_len]; exact i.2)
        have hc0 : cAct 0 = c1 := rfl
        have hc1_eq : cAct 1 = c2 := rfl
        have hinj : Function.Injective cAct := fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
        have hne : ∀ i, cAct i ≠ c_last := fun i => by
          have hm : cAct i ∈ l := List.getElem_mem _
          simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_toList] at hm
          rcases hm with (((h1 | h2) | h3) | h4) | h5
          · rw [h1]; exact hcl_ne1.symm
          · rw [h2]; exact hcl_ne2.symm
          · exact fun h => disjoint_left.mp hd12 hclS1 (h ▸ (mem_erase.mp (mem_erase.mp h3).2).2)
          · exact (mem_erase.mp (mem_filter.mp h4).1).1
          · exact (mem_erase.mp (mem_filter.mp h5).1).1
        refine ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, hb1L3, hb2L3, c_last, cAct, hinj, hne, (mem_filter.mp hclS1).2, Or.inr (Or.inl ?_)⟩
        refine ⟨hc0.symm, hc1_eq.symm, hcl_w, ?_, hcl_pref', ?_⟩
        · intro i
          by_cases h0 : i.1 = 0
          · rw [if_pos (by omega), show i = 0 from Fin.ext h0, hc0, hw_formula, (mem_filter.mp hc1S2).2, if_pos rfl, if_neg hc12]
          · by_cases h1 : i.1 = 1
            · rw [if_pos (by omega), show i = 1 from Fin.ext h1, hc1_eq, hw_formula, (mem_filter.mp hc2S2).2, if_neg (Ne.symm hc12), if_pos rfl]
            · rw [if_neg (by omega)]
              by_cases hlt : i.1 < n2
              · rw [if_pos hlt]
                have hm : cAct i ∈ S2' := by
                  have hget : cAct i = S2'.toList[i.1 - 2]'(by rw [length_toList, hS2'_card]; omega) := by
                    dsimp only [cAct, l]
                    rw [List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                      List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                      List.getElem_append_right (by simp; omega)]
                    rfl
                  rw [hget]; exact mem_toList.mp (List.getElem_mem _)
                have hne2 := (mem_erase.mp hm).1
                have hne1 := (mem_erase.mp (mem_erase.mp hm).2).1
                have hS2m := (mem_erase.mp (mem_erase.mp hm).2).2
                rw [hw_formula, (mem_filter.mp hS2m).2, if_neg hne1, if_neg hne2]
              · rw [if_neg hlt]
                have hmS1' : cAct i ∈ S1' := by
                  by_cases h3 : i.1 < n2 + A3.card
                  · have hget : cAct i = A3.toList[i.1 - n2]'(by rw [length_toList]; omega) := by
                      dsimp only [cAct, l]
                      rw [List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                        List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
                      congr 1; simp [length_toList, hS2'_card]; omega
                    rw [hget]; exact (mem_filter.mp (mem_toList.mp (List.getElem_mem _))).1
                  · have hget : cAct i = A4.toList[i.1 - (n2 + A3.card)]'(by
                      have hA34 : A3.card + A4.card = S1'.card := by
                        have hd : Disjoint A3 A4 := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
                        have hu' : A3 ∪ A4 = S1' := union_filter_not S1' hpref
                        rw [← card_union_of_disjoint hd, hu']
                      have hS1'_c : S1'.card = 6 - n2 := by rw [card_erase_of_mem hclS1]; omega
                      rw [length_toList]; omega) := by
                      dsimp only [cAct, l]
                      rw [List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
                      congr 1; simp [length_toList, hS2'_card]; omega
                    rw [hget]; exact (mem_filter.mp (mem_toList.mp (List.getElem_mem _))).1
                have hS1m := (mem_erase.mp hmS1').2
                rw [hw_formula, (mem_filter.mp hS1m).2,
                  if_neg (fun (h : cAct i = c1) => disjoint_left.mp hd12 hS1m (h ▸ hc1S2)),
                  if_neg (fun (h : cAct i = c2) => disjoint_left.mp hd12 hS1m (h ▸ hc2S2))]
        · intro i j hi hij hj
          by_contra hnot
          have hi_ge : n2 + A3.card ≤ i.1 := by
            by_contra hlt
            have hget : cAct i = A3.toList[i.1 - n2]'(by rw [length_toList]; omega) := by
              dsimp only [cAct, l]
              rw [List.getElem_append_left (by simp [length_toList, hS2'_card]; omega),
                List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
              congr 1; simp [length_toList, hS2'_card]; omega
            have hm3 : cAct i ∈ A3 := by rw [hget]; exact mem_toList.mp (List.getElem_mem _)
            exact hnot (mem_filter.mp hm3).2
          have hget : cAct j = A4.toList[j.1 - (n2 + A3.card)]'(by
            have hA34 : A3.card + A4.card = S1'.card := by
              have hd : Disjoint A3 A4 := disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
              have hu' : A3 ∪ A4 = S1' := union_filter_not S1' hpref
              rw [← card_union_of_disjoint hd, hu']
            have hS1'_c : S1'.card = 6 - n2 := by rw [card_erase_of_mem hclS1]; omega
            rw [length_toList]; omega) := by
            dsimp only [cAct, l]
            rw [List.getElem_append_right (by simp [length_toList, hS2'_card]; omega)]
            congr 1; simp [length_toList, hS2'_card]; omega
          have hm4 : cAct j ∈ A4 := by rw [hget]; exact mem_toList.mp (List.getElem_mem _)
          exact (mem_filter.mp hm4).2 hj

end E19K7L9

open Finset

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 9 → (∀ X : ↑L3, X.1 = b₁ → c3 X = cAct 0) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 0) → Disjoint b₁ b₂ → (∀ i, #(S (cAct i)) = if i.1 = 0 then 8 else if i.1 = 1 then 6 else 3) → #(b₁.filter fun v => d3 v = 1) + #(b₂.filter fun v => d3 v = 1) ≤ 4 → (∀ A : ↑L3, c3 A = c_last → 8 ≤ #((L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty)) →
∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cAct i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cAct i) ∧ (if 6 ≤ #(S (cAct i)) ∨ (2 ≤ i.1 ∧ i.1 ≤ 4) then d2 v + d3 v - #(S (cAct i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cAct j) ∧ #(S (cAct j)) ≤ 4) - #(S (cAct i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cAct j)) ≤ b), x v i ≤ b * D

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 9 → (∀ X : ↑L3, X.1 = b₁ → c3 X = cAct 0) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 1) → (∀ i, #(S (cAct i)) = if i.1 < 2 then 7 else 3) → #(b₁.filter fun v => d3 v = 1) ≤ 2 → #(b₂.filter fun v => d3 v = 1) ≤ 2 → (∀ A : ↑L3, c3 A = c_last → 8 ≤ #((L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty)) →
∃ (sw : Bool) (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), let cA (i : Fin 6) := if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i; 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cA i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cA i) ∧ (if 6 ≤ #(S (cA i)) ∨ (2 ≤ i.1 ∧ i.1 ≤ 4) then d2 v + d3 v - #(S (cA i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cA j) ∧ #(S (cA j)) ≤ 4) - #(S (cA i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cA j)) ≤ b), x v i ≤ b * D

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 9 → (∀ X : ↑L3, X.1 = b₁ → c3 X = c_last) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 0) → (∀ i, #(S (cAct i)) = if i.1 = 0 then 7 else if i.1 = 1 then 6 else 3) → #(b₂.filter fun v => d3 v = 1) ≤ 2 →
∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cAct i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cAct i) ∧ (if 6 ≤ #(S (cAct i)) ∨ (2 ≤ i.1 ∧ (i.1 ≤ 4 ∨ #((L3.erase b₁).filter fun B => (b₁ ∩ B).Nonempty) < 8)) then d2 v + d3 v - #(S (cAct i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cAct j) ∧ #(S (cAct j)) ≤ 4) - #(S (cAct i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cAct j)) ≤ b), x v i ≤ b * D

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))), let L3 := L.filter fun b : Finset (Fin 13) => 3 ≤ #b
let d2 (v : Fin 13) := #(L.filter fun e => #e = 2 ∧ v ∈ e); let d3 (v : Fin 13) := #(L3.filter fun b => v ∈ b)
(∀ a ∈ L, 2 ≤ #a) → (∀ a ∈ L, ∀ b ∈ L, a ≠ b → #(a ∩ b) ≤ 1) → (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
12 ≤ #(L3.biUnion id) → (∀ v, d3 v ≤ 5) →
(¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) →
(¬ ∃ c6 : ↑L3 → Fin 6, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B) →
∀ b₁ b₂, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → #b₁ = 4 → #b₂ = 4 → (∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → #b ≤ 3) →
∀ (c3 : ↑L3 → Fin 7), (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
∀ c_last (cAct : Fin 6 → Fin 7), #(L3.attach.filter fun X => c3 X = c_last) = 1 → cAct.Injective → (∀ i, cAct i ≠ c_last) →
let S (c : Fin 7) := (L3.attach.filter fun X => c3 X = c).biUnion (·.1); let Sl := S c_last;
#L3 = 9 → (∀ X : ↑L3, X.1 = b₁ → c3 X = c_last) → (∀ X : ↑L3, X.1 = b₂ → c3 X = cAct 2) → (∀ i, #(S (cAct i)) = if i.1 < 2 then 6 else if i.1 = 2 then 4 else 3) → #(b₂.filter fun v => d3 v = 1) ≤ 2 →
∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ), 0 < D ∧ s ∉ Sl ∧ d2 s - need s ≤ 7 ∧ (∀ v, v ≠ s → d2 v - need v ≤ 6) ∧ (∀ v ∈ Sl, d2 v - need v ≤ 5) ∧
(∀ v i, x v i ≤ D) ∧ (∀ v i, v ∈ S (cAct i) → x v i = 0) ∧ (∀ v, need v * D ≤ ∑ i, x v i) ∧
∀ i, ∀ b, ∑ v ∈ univ.filter (fun v => v ∉ S (cAct i) ∧ (if 6 ≤ #(S (cAct i)) ∨ (3 ≤ i.1 ∧ (i.1 ≤ 4 ∨ #((L3.erase b₁).filter fun B => (b₁ ∩ B).Nonempty) < 8)) then d2 v + d3 v - #(S (cAct i)) else d2 v + (if v ∈ Sl then 1 else 0) + #(univ.filter fun j : Fin 6 => v ∈ S (cAct j) ∧ #(S (cAct j)) ≤ 4) - #(S (cAct i))) - min (need v - 1) #(univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ S (cAct j)) ≤ b), x v i ≤ b * D

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hW12 hle5 hInd3Free hnoK7 hno6 h9 hex4 hc7
  have h9' : ∀ [DecidablePred (fun b : Finset (Fin 13) => 3 ≤ b.card)], (L.filter fun b => 3 ≤ b.card).card = 9 := fun {_} => by convert h9
  rcases hex4 with ⟨b₁, hb1L, b₂, hb2L, hb12, hb1c, hb2c, hb3⟩
  rcases hc7 with ⟨c3, hc3⟩
  obtain ⟨_, h4univ⟩ := E19K7L9.k7_L3_eq_9_K4_C5 h9 hInd3Free hnoK7 hno6 c3 hc3
  let hpref (c : Fin 7) : Prop := ∀ A : ↑L3, c3 A = c → ∀ B ∈ L3, B ≠ A.1 → (A.1 ∩ B).Nonempty
  obtain ⟨b₁', b₂', hswap, hb1', hb2', c_last, cAct, hcAct_inj, hcAct_ne, hc_last_1, hcases⟩ :=
    E19K7L9.k7_canon_coloring L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 (by rw [h9'] <;> decide) (by rw [h9'] <;> decide) hInd3Free hno6 c3 hc3
      hpref (fun S hS _ => by by_cases hex : ∃ c' ∈ S, hpref c'; rcases hex with ⟨c', hc', hp⟩; exact ⟨c', hc', fun _ => hp⟩; rcases hS with ⟨c, hc⟩; exact ⟨c, hc, fun h => absurd h hex⟩)
  have ⟨hb1'L, hb2'L, hb12', hb1'c, hb2'c, hb3'⟩ :
      b₁' ∈ L ∧ b₂' ∈ L ∧ b₁' ≠ b₂' ∧ b₁'.card = 4 ∧ b₂'.card = 4 ∧ ∀ b ∈ L, b ≠ b₁' → b ≠ b₂' → b.card ≤ 3 := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hb1L, hb2L, hb12, hb1c, hb2c, hb3⟩
    · exact ⟨hb2L, hb1L, hb12.symm, hb2c, hb1c, fun b hb ha hb' => hb3 b hb hb' ha⟩
  have hc1_eq : ∀ X : ↑L3, X.1 = b₁' → c3 X = c3 ⟨b₁', hb1'⟩ := fun X hX => congrArg c3 (Subtype.ext hX)
  have hc2_eq : ∀ X : ↑L3, X.1 = b₂' → c3 X = c3 ⟨b₂', hb2'⟩ := fun X hX => congrArg c3 (Subtype.ext hX)
  have hcb1 := E19K7L9.k7_b4_cap L hlin hle5 hInd3Free hnoK7 hno6 c3 hc3 b₁' hb1' hb1'c
  have hcb2 := E19K7L9.k7_b4_cap L hlin hle5 hInd3Free hnoK7 hno6 c3 hc3 b₂' hb2' hb2'c
  dsimp only at hcb1 hcb2; rw [h9'] at hcb1 hcb2; simp only [↓reduceIte] at hcb1 hcb2
  have hc1_le : (b₁'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2 := by convert hcb1
  have hc2_le : (b₂'.filter fun v => (L3.filter fun b => v ∈ b).card = 1).card ≤ 2 := by convert hcb2
  have hS1_card5 : (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 1).card = 5 := by
    have hle2 : ∀ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card ≤ 2 := fun c => by
      have := E19K7L9.card_class_le_two_of_ind3free c3 hc3 hInd3Free c; convert this
    have hge1 : ∀ c : Fin 7, 1 ≤ (L3.attach.filter fun X => c3 X = c).card := fun c =>
      card_pos.mpr (by convert E19K7L9.non6col_color_nonempty c3 hc3 hno6 c)
    have hsum : ∑ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 9 := by
      have : ∑ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = L3.attach.card := by
        rw [← card_biUnion]; · congr 1; ext X; simp
        · intro c1 _ c2 _ hne; exact disjoint_left.mpr fun X h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [this, card_attach, h9]
    have hsum' : ∑ c : Fin 7, ((L3.attach.filter fun X => c3 X = c).card - 1) = 2 := by
      have := sum_add_distrib (s := (univ : Finset (Fin 7))) (f := fun c => (L3.attach.filter fun X => c3 X = c).card - 1) (g := fun _ => 1)
      have heq : ∑ c : Fin 7, (((L3.attach.filter fun X => c3 X = c).card - 1) + 1) = 9 := by
        rw [← hsum]; exact sum_congr rfl fun c _ => Nat.sub_add_cancel (hge1 c)
      rw [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at heq; omega
    have hS2 : (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 2).card = 2 := by
      have h1 : (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 2).card =
          ∑ c ∈ univ.filter (fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 2),
            ((L3.attach.filter fun X => c3 X = c).card - 1) := by
        rw [sum_congr rfl (fun c hc => show (L3.attach.filter fun X => c3 X = c).card - 1 = 1 by have := (mem_filter.mp hc).2; omega), sum_const, smul_eq_mul, mul_one]
      rw [h1, sum_filter_of_ne (fun c _ hne => by have := hge1 c; have := hle2 c; omega), hsum']
    have hdisj : Disjoint (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 1)
        (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 2) :=
      disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hunion : (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 1) ∪
        (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 2) = univ := by
      ext c; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; have := hge1 c; have := hle2 c; omega
    have := card_union_of_disjoint hdisj; rw [hunion, card_univ, Fintype.card_fin, hS2] at this; omega
  have hat_most_one_bad : ∀ c1 c2 : Fin 7, c1 ≠ c2 →
      (L3.attach.filter fun X => c3 X = c1).card = 1 → (L3.attach.filter fun X => c3 X = c2).card = 1 →
      ¬ hpref c1 → hpref c2 := fun c1 c2 hne h1s h2s hnb1 => by
    by_contra hnb2
    let S1 := univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 1
    have hsub : S1.filter hpref ⊆ S1 \ {c1, c2} := fun c hc => by
      have hm := mem_filter.mp hc
      refine mem_sdiff.mpr ⟨hm.1, fun h12 => ?_⟩
      rcases mem_insert.mp h12 with rfl | h2m
      · exact hnb1 hm.2
      · exact hnb2 (mem_singleton.mp h2m ▸ hm.2)
    have h12sub : ({c1, c2} : Finset (Fin 7)) ⊆ S1 := by
      intro c hc; rcases mem_insert.mp hc with rfl | h2m
      · exact mem_filter.mpr ⟨mem_univ _, h1s⟩
      · exact mem_singleton.mp h2m ▸ mem_filter.mpr ⟨mem_univ _, h2s⟩
    have hc : (S1.filter hpref).card ≤ S1.card - ({c1, c2} : Finset (Fin 7)).card :=
      (card_le_card hsub).trans (by rw [card_sdiff, inter_eq_left.mpr h12sub])
    have h4u : 4 ≤ (S1.filter hpref).card := by convert h4univ
    rw [card_pair hne, hS1_card5] at hc; omega
  have hsing_of_w3 : ∀ i : Fin 6, (E19K7L9.colorSupp c3 (cAct i)).card ≤ 4 →
      (L3.attach.filter fun X => c3 X = cAct i).card = 1 := fun i hw => by
    have hge1 : 1 ≤ (L3.attach.filter fun X => c3 X = cAct i).card :=
      card_pos.mpr (by convert E19K7L9.non6col_color_nonempty c3 hc3 hno6 (cAct i))
    have hle2 : (L3.attach.filter fun X => c3 X = cAct i).card ≤ 2 := by
      have := E19K7L9.card_class_le_two_of_ind3free c3 hc3 hInd3Free (cAct i); convert this
    by_contra hne1
    have h2 : (L3.attach.filter fun X => c3 X = cAct i).card = 2 := by omega
    obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp h2
    have hdisj : Disjoint A.1 B.1 := by
      rw [disjoint_iff_inter_eq_empty]; by_contra hne'
      have hA : A ∈ L3.attach.filter fun X => c3 X = cAct i := by rw [hABeq]; simp
      have hB : B ∈ L3.attach.filter fun X => c3 X = cAct i := by rw [hABeq]; simp
      exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    have hw' : ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card ≤ 4 := by dsimp only [E19K7L9.colorSupp] at hw; convert hw
    rw [hABeq, biUnion_insert, singleton_biUnion, card_union_of_disjoint hdisj] at hw'
    have hA3 := (mem_filter.mp A.2).2; have hB3 := (mem_filter.mp B.2).2; omega
  have hdeg8_of_pref : ∀ c, hpref c → ∀ A : ↑L3, c3 A = c → 8 ≤ ((L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty).card := fun c hp A hAc => by
    have hsub : L3.erase A.1 ⊆ (L3.erase A.1).filter fun B => (A.1 ∩ B).Nonempty := fun B hB =>
      mem_filter.mpr ⟨hB, hp A hAc B (mem_erase.mp hB).2 (mem_erase.mp hB).1⟩
    have := card_le_card hsub; rw [card_erase_of_mem A.2, h9] at this; exact this
  have hpref_of_deg8 : c3 ⟨b₁', hb1'⟩ = c_last → ((L3.erase b₁').filter fun B => (b₁' ∩ B).Nonempty).card < 8 → ¬ hpref c_last := fun hc hlt hp => by
    have h : 8 ≤ ((L3.erase b₁').filter fun B => (b₁' ∩ B).Nonempty).card := by convert hdeg8_of_pref c_last hp ⟨b₁', hb1'⟩ hc
    omega
  have hex_pref_S1 : ∃ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card = 1 ∧ hpref c := by
    have h4u : 4 ≤ (Finset.filter hpref (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 1)).card := by convert h4univ
    have hpos : (Finset.filter hpref (univ.filter fun c : Fin 7 => (L3.attach.filter fun X => c3 X = c).card = 1)).Nonempty :=
      card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hpos; exact ⟨c, (mem_filter.mp (mem_filter.mp hc).1).2, (mem_filter.mp hc).2⟩
  rcases hcases with ⟨h0a, h0b, hdisj, _, hw, hpref_last, hsort⟩ | ⟨h1a, h1b, _, hw, hpref_last, hsort⟩ | ⟨h2a, h2b, _, hw, hsort⟩ | ⟨_, h3a, h3b, _, hw, hsort⟩
  · have hpl : hpref c_last := hpref_last (by convert hex_pref_S1)
    have hsing : ∀ i : Fin 6, 2 ≤ i.1 → (L3.attach.filter fun X => c3 X = cAct i).card = 1 := fun i hi =>
      hsing_of_w3 i (by have := hw i; rw [h9'] at this; rw [this]; split_ifs <;> omega)
    have hp234 : ∀ i : Fin 6, 2 ≤ i.1 → i.1 ≤ 4 → hpref (cAct i) := fun i hi2 hi4 => by
      by_contra hnb
      have hp5 : hpref (cAct 5) := hat_most_one_bad (cAct i) (cAct 5) (fun h => by have := congrArg Fin.val (hcAct_inj h); simp at this; omega) (hsing i hi2) (hsing 5 (by decide)) hnb
      exact hnb (hsort i 5 (by rw [h9']; omega) (by omega) hp5)
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 = 0 then 8 else if i.1 = 1 then 6 else 3 := fun i => by
      have h' : (E19K7L9.colorSupp c3 (cAct i)).card = if i.1 = 0 then 8 else if i.1 = 1 then 6 else 3 := by
        have := hw i; rw [h9'] at this; rw [this] <;> (fin_cases i <;> decide)
      dsimp only [E19K7L9.colorSupp] at h'; convert h'
    obtain ⟨s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h1 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h9 (fun X hX => (hc1_eq X hX).trans h0a)
        (fun X hX => (hc2_eq X hX).trans h0b) hdisj hw' (Nat.add_le_add hc1_le hc2_le) (hdeg8_of_pref c_last hpl)
    exact ⟨c3, c_last, cAct, fun i => decide (2 ≤ i.1 ∧ i.1 ≤ 4), s, need, D, x, hc3, hc_last_1, hcAct_inj, hcAct_ne,
      fun i hi => hp234 i (of_decide_eq_true hi).1 (of_decide_eq_true hi).2, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd,
      fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, decide_eq_true_eq]; congr!) fun _ _ => rfl).trans_le (hxc i b)⟩
  · have hpl : hpref c_last := hpref_last (by convert hex_pref_S1)
    have hsing : ∀ i : Fin 6, 2 ≤ i.1 → (L3.attach.filter fun X => c3 X = cAct i).card = 1 := fun i hi =>
      hsing_of_w3 i (by have := hw i; rw [h9'] at this; rw [this]; split_ifs <;> omega)
    have hp234 : ∀ i : Fin 6, 2 ≤ i.1 → i.1 ≤ 4 → hpref (cAct i) := fun i hi2 hi4 => by
      by_contra hnb
      have hp5 : hpref (cAct 5) := hat_most_one_bad (cAct i) (cAct 5) (fun h => by have := congrArg Fin.val (hcAct_inj h); simp at this; omega) (hsing i hi2) (hsing 5 (by decide)) hnb
      exact hnb (hsort i 5 (by rw [h9']; omega) (by omega) hp5)
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 < 2 then 7 else 3 := fun i => by
      have h' : (E19K7L9.colorSupp c3 (cAct i)).card = if i.1 < 2 then 7 else 3 := by
        have := hw i; rw [h9'] at this; rw [this] <;> (fin_cases i <;> decide)
      dsimp only [E19K7L9.colorSupp] at h'; convert h'
    obtain ⟨sw, s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h2 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h9 (fun X hX => (hc1_eq X hX).trans h1a)
        (fun X hX => (hc2_eq X hX).trans h1b) hw' hc1_le hc2_le (hdeg8_of_pref c_last hpl)
    have hcA_inj : Function.Injective (fun i : Fin 6 => if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i) := by
      cases sw
      · exact hcAct_inj
      · intro i j heq; fin_cases i <;> fin_cases j <;> simp only [↓reduceIte] at heq ⊢ <;> first | rfl | exact absurd (hcAct_inj heq) (by decide)
    have hcA_ne : ∀ i : Fin 6, (if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i) ≠ c_last := fun i => by
      cases sw
      · exact hcAct_ne i
      · split_ifs <;> exact hcAct_ne _
    have hge2_eq : ∀ i : Fin 6, 2 ≤ i.1 → (if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i) = cAct i := fun i hi => by
      cases sw; rfl; simp only [↓reduceIte]; rw [if_neg (fun h => by subst h; omega), if_neg (fun h => by subst h; omega)]
    exact ⟨c3, c_last, fun i => if sw then (if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i) else cAct i,
      fun i => decide (2 ≤ i.1 ∧ i.1 ≤ 4), s, need, D, x, hc3, hc_last_1, hcA_inj, hcA_ne,
      fun i hi => by dsimp only; rw [hge2_eq i (of_decide_eq_true hi).1]; exact hp234 i (of_decide_eq_true hi).1 (of_decide_eq_true hi).2,
      hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, decide_eq_true_eq]; congr!) fun _ _ => rfl).trans_le (hxc i b)⟩
  · have hsing : ∀ i : Fin 6, 2 ≤ i.1 → (L3.attach.filter fun X => c3 X = cAct i).card = 1 := fun i hi =>
      hsing_of_w3 i (by have := hw i; rw [h9'] at this; rw [this]; split_ifs <;> omega)
    have hp17 : ∀ i : Fin 6, 2 ≤ i.1 → (i.1 ≤ 4 ∨ ((L3.erase b₁').filter fun B => (b₁' ∩ B).Nonempty).card < 8) → hpref (cAct i) := fun i hi2 hcond => by
      rcases hcond with hi4 | hlt8
      · by_contra hnb
        have hp5 : hpref (cAct 5) := hat_most_one_bad (cAct i) (cAct 5) (fun h => by have := congrArg Fin.val (hcAct_inj h); simp at this; omega) (hsing i hi2) (hsing 5 (by decide)) hnb
        exact hnb (hsort i 5 (by rw [h9']; omega) (by omega) hp5)
      · exact hat_most_one_bad c_last (cAct i) (hcAct_ne i).symm hc_last_1 (hsing i hi2) (hpref_of_deg8 h2a hlt8)
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 = 0 then 7 else if i.1 = 1 then 6 else 3 := fun i => by
      have h' : (E19K7L9.colorSupp c3 (cAct i)).card = if i.1 = 0 then 7 else if i.1 = 1 then 6 else 3 := by
        have := hw i; rw [h9'] at this; rw [this] <;> (fin_cases i <;> decide)
      dsimp only [E19K7L9.colorSupp] at h'; convert h'
    obtain ⟨s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h3 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h9 (fun X hX => (hc1_eq X hX).trans h2a)
        (fun X hX => (hc2_eq X hX).trans h2b) hw' hc2_le
    exact ⟨c3, c_last, cAct, fun i => decide (2 ≤ i.1 ∧ (i.1 ≤ 4 ∨ ((L3.erase b₁').filter fun B => (b₁' ∩ B).Nonempty).card < 8)),
      s, need, D, x, hc3, hc_last_1, hcAct_inj, hcAct_ne,
      fun i hi => hp17 i (of_decide_eq_true hi).1 (of_decide_eq_true hi).2, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd,
      fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, decide_eq_true_eq]; congr!) fun _ _ => rfl).trans_le (hxc i b)⟩
  · have h2eq : (⟨(L.filter fun b => 3 ≤ b.card).card - 7, by rw [h9'] <;> decide⟩ : Fin 6) = 2 := Fin.ext (by dsimp only; rw [h9']; rfl)
    rw [h2eq] at h3b
    have hsing : ∀ i : Fin 6, 3 ≤ i.1 → (L3.attach.filter fun X => c3 X = cAct i).card = 1 := fun i hi =>
      hsing_of_w3 i (by have := hw i; rw [h9'] at this; rw [this]; split_ifs <;> omega)
    have hp18 : ∀ i : Fin 6, 3 ≤ i.1 → (i.1 ≤ 4 ∨ ((L3.erase b₁').filter fun B => (b₁' ∩ B).Nonempty).card < 8) → hpref (cAct i) := fun i hi3 hcond => by
      rcases hcond with hi4 | hlt8
      · by_contra hnb
        have hp5 : hpref (cAct 5) := hat_most_one_bad (cAct i) (cAct 5) (fun h => by have := congrArg Fin.val (hcAct_inj h); simp at this; omega) (hsing i hi3) (hsing 5 (by decide)) hnb
        exact hnb (hsort i 5 (by rw [h9']; omega) (by omega) hp5)
      · exact hat_most_one_bad c_last (cAct i) (hcAct_ne i).symm hc_last_1 (hsing i hi3) (hpref_of_deg8 h3a hlt8)
    have hw' : ∀ i : Fin 6, ((L3.attach.filter fun X => c3 X = cAct i).biUnion (·.1)).card = if i.1 < 2 then 6 else if i.1 = 2 then 4 else 3 := fun i => by
      have h' : (E19K7L9.colorSupp c3 (cAct i)).card = if i.1 < 2 then 6 else if i.1 = 2 then 4 else 3 := by
        have := hw i; rw [h9'] at this; rw [this] <;> (fin_cases i <;> decide)
      dsimp only [E19K7L9.colorSupp] at h'; convert h'
    obtain ⟨s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ :=
      h4 L hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁' b₂' hb1'L hb2'L hb12' hb1'c hb2'c hb3'
        c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne h9 (fun X hX => (hc1_eq X hX).trans h3a)
        (fun X hX => (hc2_eq X hX).trans h3b) hw' hc2_le
    exact ⟨c3, c_last, cAct, fun i => decide (3 ≤ i.1 ∧ (i.1 ≤ 4 ∨ ((L3.erase b₁').filter fun B => (b₁' ∩ B).Nonempty).card < 8)),
      s, need, D, x, hc3, hc_last_1, hcAct_inj, hcAct_ne,
      fun i hi => hp18 i (of_decide_eq_true hi).1 (of_decide_eq_true hi).2, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd,
      fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, decide_eq_true_eq]; congr!) fun _ _ => rfl).trans_le (hxc i b)⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
