import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Avoidant-envelope injectivity and binomial capacity, pairwise joint-avoidance dominance and
size-at-least-three joint-avoidant envelopes, triple intersection-profile dominance, and
universal symmetric-difference reflection obstruction for union-closed counterexamples
(mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H3).
-/

namespace OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H3

open Finset

private lemma biUnion_mem {α : Type*} [DecidableEq α] {F B : Finset (Finset α)}
    (huc : ∀ A ∈ F, ∀ C ∈ F, A ∪ C ∈ F) (hsub : B ⊆ F) (hne : B.Nonempty) :
    B.biUnion id ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert X B _ ih =>
    have hXF : X ∈ F := hsub (mem_insert_self X B)
    by_cases hBne : B.Nonempty
    · rw [biUnion_insert]
      exact huc X hXF (B.biUnion id) (ih (fun Y hY => hsub (mem_insert_of_mem hY)) hBne)
    · rw [not_nonempty_iff_eq_empty.mp hBne]
      simpa using hXF

private def refl {n : ℕ} (S X : Finset (Fin n)) : Finset (Fin n) :=
  (X \ S) ∪ (S \ X)

private lemma refl_invol {n : ℕ} (S X : Finset (Fin n)) :
    refl S (refl S X) = X := by
  ext a
  simp only [refl, mem_union, mem_sdiff]
  by_cases haX : a ∈ X <;> by_cases haS : a ∈ S <;> simp [haX, haS]

private lemma refl_inter {n : ℕ} (S X : Finset (Fin n)) :
    refl S X ∩ S = S \ (X ∩ S) := by
  ext a
  simp only [refl, mem_inter, mem_union, mem_sdiff]
  by_cases haX : a ∈ X <;> by_cases haS : a ∈ S <;> simp [haX, haS]

private lemma refl_score {n : ℕ} (S X : Finset (Fin n)) :
    ((S.card : ℤ) - 2 * ((refl S X ∩ S).card : ℤ)) =
      -((S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)) := by
  have hsub : X ∩ S ⊆ S := inter_subset_right
  have hle : (X ∩ S).card ≤ S.card := card_le_card hsub
  have hcard : (refl S X ∩ S).card = S.card - (X ∩ S).card := by
    rw [refl_inter, card_sdiff_of_subset hsub]
  rw [hcard]
  omega

private lemma refl_disjoint_eq_union {n : ℕ} {S X : Finset (Fin n)}
    (hzero : (X ∩ S).card = 0) :
    refl S X = X ∪ S := by
  have hemp : X ∩ S = ∅ := card_eq_zero.mp hzero
  ext a
  simp only [refl, mem_union, mem_sdiff]
  by_cases haX : a ∈ X <;> by_cases haS : a ∈ S
  · have hmem : a ∈ X ∩ S := mem_inter.mpr ⟨haX, haS⟩
    rw [hemp] at hmem
    exact (notMem_empty a hmem).elim
  · simp [haX, haS]
  · simp [haX, haS]
  · simp [haX, haS]

private lemma trace_incidence {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    (∑ i ∈ S, ((F.filter (i ∈ ·)).card : ℤ)) = ∑ X ∈ F, ((X ∩ S).card : ℤ) := by
  calc
    _ = ∑ i ∈ S, ∑ X ∈ F, if i ∈ X then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp
    _ = ∑ X ∈ F, ∑ i ∈ S, if i ∈ X then (1 : ℤ) else 0 := sum_comm
    _ = ∑ X ∈ F, ((X ∩ S).card : ℤ) := by
      apply sum_congr rfl
      intro X _
      have h : S.filter (· ∈ X) = X ∩ S := by
        ext a
        simp [and_comm]
      rw [← sum_filter, h]
      simp

private lemma reflection_bound {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (hSF : S ∈ F) (_hS3 : 3 ≤ S.card)
    (hstrict : ∀ k : Fin n, 2 * (F.filter (k ∈ ·)).card < F.card) :
    S.card ≤ (S.card - 2) * (F.filter (fun X =>
      1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card := by
  classical
  have hdefect : (S.card : ℤ) ≤ ∑ X ∈ F, ((S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)) := by
    have h1 : ∑ _i ∈ S, (1 : ℤ) ≤
        ∑ i ∈ S, ((F.card : ℤ) - 2 * ((F.filter (i ∈ ·)).card : ℤ)) := by
      apply sum_le_sum
      intro i _
      have hst := hstrict i
      omega
    simp only [sum_const, nsmul_eq_mul, mul_one, sum_sub_distrib, ← mul_sum] at h1
    rw [trace_incidence] at h1
    have h2 : ((S.card : ℤ) * (F.card : ℤ) - 2 * ∑ X ∈ F, ((X ∩ S).card : ℤ)) =
        ∑ X ∈ F, ((S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm (F.card : ℤ)]
    linarith
  let score (X : Finset (Fin n)) : ℤ := (S.card : ℤ) - 2 * ((X ∩ S).card : ℤ)
  let Fsym := F.filter (fun X => refl S X ∈ F)
  let Fasym := F.filter (fun X => refl S X ∉ F)
  have hsplit : (∑ X ∈ F, score X) = (∑ X ∈ Fsym, score X) + (∑ X ∈ Fasym, score X) :=
    (sum_filter_add_sum_filter_not F (fun X => refl S X ∈ F) score).symm
  have hsym_zero : (∑ X ∈ Fsym, score X) = 0 := by
    have himg : Fsym.image (refl S) = Fsym := by
      ext Y
      simp only [Fsym, mem_image, mem_filter]
      constructor
      · rintro ⟨X, ⟨hXF, hrXF⟩, rfl⟩
        exact ⟨hrXF, by rwa [refl_invol]⟩
      · rintro ⟨hYF, hrYF⟩
        exact ⟨refl S Y, ⟨hrYF, by rwa [refl_invol]⟩, refl_invol S Y⟩
    have hinj : Function.Injective (refl S) := by
      intro X₁ X₂ heq
      rw [← refl_invol S X₁, ← refl_invol S X₂, heq]
    have hsum_neg : (∑ X ∈ Fsym, score X) = -(∑ X ∈ Fsym, score X) := by
      calc
        (∑ X ∈ Fsym, score X) = ∑ Y ∈ Fsym.image (refl S), score Y := by rw [himg]
        _ = ∑ X ∈ Fsym, score (refl S X) :=
          sum_image (fun X₁ _ X₂ _ heq => hinj heq)
        _ = ∑ X ∈ Fsym, (-score X) := by
          apply sum_congr rfl
          intro X _
          exact refl_score S X
        _ = -(∑ X ∈ Fsym, score X) := by rw [sum_neg_distrib]
    omega
  let good (X : Finset (Fin n)) : Prop :=
    1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card
  have hasym_le : (∑ X ∈ Fasym, score X) ≤
      ∑ X ∈ Fasym, if good X then ((S.card : ℤ) - 2) else 0 := by
    apply sum_le_sum
    intro X hX
    obtain ⟨hXF, hrX⟩ := mem_filter.mp hX
    by_cases hg : good X
    · rw [if_pos hg]
      obtain ⟨hge1, _⟩ := hg
      dsimp [score]
      omega
    · rw [if_neg hg]
      by_cases h0 : (X ∩ S).card = 0
      · exfalso
        have hun : refl S X = X ∪ S := refl_disjoint_eq_union h0
        exact hrX (hun ▸ huc X hXF S hSF)
      · have hge_half : S.card ≤ 2 * (X ∩ S).card := by
          by_contra hlt
          exact hg ⟨by omega, by omega⟩
        dsimp [score]
        omega
  let W := F.filter (fun X =>
    1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)
  have hfilter_eq : Fasym.filter good = W := by
    ext X
    constructor
    · intro h
      obtain ⟨hXa, hg⟩ := mem_filter.mp h
      obtain ⟨hXF, hrX⟩ := mem_filter.mp hXa
      exact mem_filter.mpr ⟨hXF, hg.1, hg.2, hrX⟩
    · intro h
      obtain ⟨hXF, h1, h2, hrX⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hXF, hrX⟩, h1, h2⟩
  have hrhs : (∑ X ∈ Fasym, if good X then ((S.card : ℤ) - 2) else 0) =
      ((S.card : ℤ) - 2) * (W.card : ℤ) := by
    rw [← sum_filter, hfilter_eq, sum_const, nsmul_eq_mul, mul_comm]
  have htot : (S.card : ℤ) ≤ ((S.card : ℤ) - 2) * (W.card : ℤ) := by
    change (S.card : ℤ) ≤ ∑ X ∈ F, score X at hdefect
    linarith
  have hge2 : 2 ≤ S.card := by omega
  have hcast : (((S.card - 2) * W.card : ℕ) : ℤ) = ((S.card : ℤ) - 2) * (W.card : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hge2]
    push_cast
    rfl
  exact_mod_cast (hcast.symm ▸ htot)

lemma prove_h3 : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1.H3 := by
  classical
  intro n F huniv huc hmin3 hsep hstrict
  refine ⟨?_, ?_, ?_, ?_⟩
  · let M (i : Fin n) : Finset (Fin n) := (F.filter (i ∉ ·)).biUnion id
    have havoid (i : Fin n) : i ∉ M i := by
      intro hi
      obtain ⟨X, hX, hiX⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp hX).2 hiX
    have hinside (i : Fin n) (X : Finset (Fin n)) (hX : X ∈ F) (hi : i ∉ X) : X ⊆ M i :=
      fun _ hy => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hX, hi⟩, hy⟩
    intro i j heq
    change M i = M j at heq
    by_contra hij
    obtain ⟨A, hAF, hdiff⟩ := hsep i j hij
    by_cases hiA : i ∈ A
    · have hjA : j ∉ A := fun hj => hdiff (iff_of_true hiA hj)
      exact havoid i (heq.symm ▸ hinside j A hAF hjA hiA)
    · have hjA : j ∈ A := by
        by_contra hj
        exact hdiff (iff_of_false hiA hj)
      exact havoid j (heq ▸ hinside i A hAF hiA hjA)
  · intro i
    let Ai := F.filter (i ∉ ·)
    let M := Ai.biUnion id
    have hpart := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    change (F.filter (i ∈ ·)).card + Ai.card = F.card at hpart
    have hsi := hstrict i
    have havoid : F.card < 2 * Ai.card := by omega
    have hAne : Ai.Nonempty := card_pos.mp (by omega)
    have hMF : M ∈ F := biUnion_mem huc (filter_subset _ _) hAne
    refine ⟨hMF, ?_⟩
    let P1 := M.powersetCard 1
    let P2 := M.powersetCard 2
    have hAsub : Ai ⊆ M.powerset := by
      intro X hX
      apply mem_powerset.mpr
      intro x hx
      exact mem_biUnion.mpr ⟨X, hX, hx⟩
    have hP1sub : P1 ⊆ M.powerset :=
      fun X hX => mem_powerset.mpr (mem_powersetCard.mp hX).1
    have hP2sub : P2 ⊆ M.powerset :=
      fun X hX => mem_powerset.mpr (mem_powersetCard.mp hX).1
    have hdisj1 : Disjoint Ai P1 := by
      rw [disjoint_left]
      intro X hXA hXP
      have hXF : X ∈ F := (mem_filter.mp hXA).1
      have hX1 : X.card = 1 := (mem_powersetCard.mp hXP).2
      have hX3 : 3 ≤ X.card := hmin3 X hXF (card_pos.mp (by omega))
      omega
    have hdisj2 : Disjoint (Ai ∪ P1) P2 := by
      rw [disjoint_left]
      intro X hXAP hXP2
      have hX2 : X.card = 2 := (mem_powersetCard.mp hXP2).2
      rcases mem_union.mp hXAP with hXA | hXP1
      · have hXF : X ∈ F := (mem_filter.mp hXA).1
        have hX3 : 3 ≤ X.card := hmin3 X hXF (card_pos.mp (by omega))
        omega
      · have hX1 : X.card = 1 := (mem_powersetCard.mp hXP1).2
        omega
    have hunion_sub : (Ai ∪ P1) ∪ P2 ⊆ M.powerset :=
      union_subset (union_subset hAsub hP1sub) hP2sub
    have hle : ((Ai ∪ P1) ∪ P2).card ≤ M.powerset.card := card_le_card hunion_sub
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
      card_powerset] at hle
    have hc1 : P1.card = M.card := by
      dsimp [P1]
      rw [card_powersetCard, Nat.choose_one_right]
    have hc2 : P2.card = Nat.choose M.card 2 := by
      dsimp [P2]
      rw [card_powersetCard]
    rw [hc1, hc2] at hle
    have hpow : 2 ^ (M.card + 1) = 2 * 2 ^ M.card := by
      rw [Nat.pow_succ]
      ring
    change F.card + 2 * M.card + 2 * Nat.choose M.card 2 < 2 ^ (M.card + 1)
    omega
  · intro i j _
    let Fi := F.filter (i ∈ ·)
    let Fni := F.filter (i ∉ ·)
    let Fj := F.filter (j ∈ ·)
    have hF := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    have hFi := card_filter_add_card_filter_not (s := Fi) (p := (j ∈ ·))
    have hFni := card_filter_add_card_filter_not (s := Fni) (p := (j ∈ ·))
    have hFj := card_filter_add_card_filter_not (s := Fj) (p := (i ∈ ·))
    have e11 : Fi.filter (j ∈ ·) = F.filter (fun A => i ∈ A ∧ j ∈ A) := by
      ext A; simp [Fi]; tauto
    have e10 : Fi.filter (j ∉ ·) = F.filter (fun A => i ∈ A ∧ j ∉ A) := by
      ext A; simp [Fi]; tauto
    have e01 : Fni.filter (j ∈ ·) = F.filter (fun A => i ∉ A ∧ j ∈ A) := by
      ext A; simp [Fni]; tauto
    have e00 : Fni.filter (j ∉ ·) = F.filter (fun A => i ∉ A ∧ j ∉ A) := by
      ext A; simp [Fni]; tauto
    have ej11 : Fj.filter (i ∈ ·) = F.filter (fun A => i ∈ A ∧ j ∈ A) := by
      ext A; simp [Fj]; tauto
    have ej01 : Fj.filter (i ∉ ·) = F.filter (fun A => i ∉ A ∧ j ∈ A) := by
      ext A; simp [Fj]; tauto
    rw [e11, e10] at hFi
    rw [e01, e00] at hFni
    rw [ej11, ej01] at hFj
    change Fi.card + Fni.card = F.card at hF
    have hsi : 2 * Fi.card < F.card := hstrict i
    have hsj : 2 * Fj.card < F.card := hstrict j
    have hlt_pair : (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card := by omega
    have h11_pos : 1 ≤ (F.filter (fun A => i ∈ A ∧ j ∈ A)).card :=
      card_pos.mpr ⟨univ, mem_filter.mpr ⟨huniv, mem_univ i, mem_univ j⟩⟩
    let G := F.filter (fun A => i ∉ A ∧ j ∉ A)
    have hG2 : 2 ≤ G.card := by
      dsimp [G]
      omega
    have hMF : G.biUnion id ∈ F := biUnion_mem huc (filter_subset _ _) (card_pos.mp (by omega))
    refine ⟨hlt_pair, hMF, ?_⟩
    have hsubG : G ⊆ insert ∅ (G.erase ∅) := by
      intro X hX
      by_cases h0 : X = ∅
      · subst h0
        exact mem_insert_self ∅ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨h0, hX⟩)
    have hleG : G.card ≤ (G.erase ∅).card + 1 :=
      (card_le_card hsubG).trans (card_insert_le ∅ (G.erase ∅))
    obtain ⟨A₀, hA₀⟩ := card_pos.mp (show 0 < (G.erase ∅).card by omega)
    obtain ⟨hA₀ne, hA₀G⟩ := mem_erase.mp hA₀
    have hA₀F : A₀ ∈ F := (mem_filter.mp hA₀G).1
    have h3 : 3 ≤ A₀.card := hmin3 A₀ hA₀F (nonempty_iff_ne_empty.mpr hA₀ne)
    have hsubM : A₀ ⊆ G.biUnion id := fun x hx => mem_biUnion.mpr ⟨A₀, hA₀G, hx⟩
    exact h3.trans (card_le_card hsubM)
  · intro S hSF
    have hinj : (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card := by
      apply card_le_card_of_injOn (fun A => A ∪ S)
      · intro A hA
        obtain ⟨hAF, _⟩ := mem_filter.mp (mem_coe.mp hA)
        exact mem_coe.mpr (mem_filter.mpr ⟨huc A hAF S hSF, subset_union_right⟩)
      · intro A hA B hB heq
        dsimp only at heq
        have hdA : Disjoint A S := (mem_filter.mp (mem_coe.mp hA)).2
        have hdB : Disjoint B S := (mem_filter.mp (mem_coe.mp hB)).2
        ext x
        by_cases hxS : x ∈ S
        · have hnA : x ∉ A := disjoint_right.mp hdA hxS
          have hnB : x ∉ B := disjoint_right.mp hdB hxS
          simp [hnA, hnB]
        · simpa [hxS] using Finset.ext_iff.mp heq x
    refine ⟨hinj, ?_, fun hS3 => reflection_bound F S huc hSF hS3 hstrict⟩
    intro hS3
    have hinc : ∑ A ∈ F, (A ∩ S).card = ∑ k ∈ S, (F.filter (k ∈ ·)).card := by
      calc
        _ = ∑ A ∈ F, ∑ k ∈ S, if k ∈ A then 1 else 0 := by
          apply sum_congr rfl
          intro A _
          have heq : S.filter (· ∈ A) = A ∩ S := by ext x; simp [and_comm]
          rw [← sum_filter, heq]
          simp
        _ = ∑ k ∈ S, ∑ A ∈ F, if k ∈ A then 1 else 0 := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro k _
          rw [← sum_filter]
          simp
    have hsum_strict : ∑ k ∈ S, (2 * (F.filter (k ∈ ·)).card + 1) ≤ ∑ _k ∈ S, F.card :=
      sum_le_sum (fun k _ => hstrict k)
    simp only [sum_add_distrib, ← mul_sum, ← hinc, sum_const, nsmul_eq_mul, mul_one, hS3]
      at hsum_strict
    have h0_iff (A : Finset (Fin n)) : Disjoint A S ↔ (A ∩ S).card = 0 := by
      rw [disjoint_iff_inter_eq_empty, card_eq_zero]
    have h3_iff (A : Finset (Fin n)) : S ⊆ A ↔ (A ∩ S).card = 3 := by
      constructor
      · intro hsub
        rw [inter_eq_right.mpr hsub, hS3]
      · intro hc3
        have heq : A ∩ S = S := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact heq ▸ inter_subset_left
    have hpt1 (A : Finset (Fin n)) :
        1 = (if Disjoint A S then 1 else 0) +
            (if (A ∩ S).card = 1 then 1 else 0) +
            (if (A ∩ S).card = 2 then 1 else 0) +
            (if S ⊆ A then 1 else 0) := by
      have hle : (A ∩ S).card ≤ 3 := hS3 ▸ card_le_card inter_subset_right
      simp only [h0_iff A, h3_iff A]
      split_ifs <;> omega
    have hpt2 (A : Finset (Fin n)) :
        (A ∩ S).card =
          (if (A ∩ S).card = 1 then 1 else 0) +
          2 * (if (A ∩ S).card = 2 then 1 else 0) +
          3 * (if S ⊆ A then 1 else 0) := by
      have hle : (A ∩ S).card ≤ 3 := hS3 ▸ card_le_card inter_subset_right
      simp only [h3_iff A]
      split_ifs <;> omega
    have hcard_split : F.card =
        (F.filter (Disjoint · S)).card +
        (F.filter (fun A => (A ∩ S).card = 1)).card +
        (F.filter (fun A => (A ∩ S).card = 2)).card +
        (F.filter (S ⊆ ·)).card := by
      calc
        F.card = ∑ A ∈ F, 1 := by simp
        _ = ∑ A ∈ F, ((if Disjoint A S then 1 else 0) +
              (if (A ∩ S).card = 1 then 1 else 0) +
              (if (A ∩ S).card = 2 then 1 else 0) +
              (if S ⊆ A then 1 else 0)) := sum_congr rfl (fun A _ => hpt1 A)
        _ = _ := by
          simp only [sum_add_distrib, sum_boole, Nat.cast_id]
    have hinc_split : (∑ A ∈ F, (A ∩ S).card) =
        (F.filter (fun A => (A ∩ S).card = 1)).card +
        2 * (F.filter (fun A => (A ∩ S).card = 2)).card +
        3 * (F.filter (S ⊆ ·)).card := by
      calc
        (∑ A ∈ F, (A ∩ S).card) = ∑ A ∈ F, ((if (A ∩ S).card = 1 then 1 else 0) +
            2 * (if (A ∩ S).card = 2 then 1 else 0) +
            3 * (if S ⊆ A then 1 else 0)) := sum_congr rfl (fun A _ => hpt2 A)
        _ = _ := by
          simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id]
    rw [hcard_split, hinc_split] at hsum_strict
    omega

end OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.P_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H3.prove_h3
