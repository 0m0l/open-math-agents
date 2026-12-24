import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Reduction of Bal6 leaf into lex-bal, F = {c0}, |F| >= 2, and precover. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Finset Function
open scoped Classical

lemma peel_fragile_order (S : Fin 13 → Finset (Fin 5)) (weak : Fin 13 → Fin 5 → Prop) :
    ∃ (F : Finset (Fin 5)) (cols : Fin (5 - F.card) → Fin 5),
      (∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → weak v c) ∧
      (∀ c ∈ F, ∀ v, c ∈ S v → S v ⊆ F) ∧
      Function.Injective cols ∧
      (∀ t, cols t ∉ F) ∧
      (∀ t, (univ.filter fun v => cols t ∈ S v).card = 3 →
        ∃ v : Fin 13, cols t ∈ S v ∧
          (¬ weak v (cols t) ∨ ∃ t' : Fin (5 - F.card), t.1 < t'.1 ∧ cols t' ∈ S v)) := by
  -- Induction on k = R.card for any R ⊆ Frag(S) whose complement already has a good ordering!
  suffices hstep : ∀ (k : ℕ) (R : Finset (Fin 5)), R.card = k →
      (∀ c ∈ R, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → weak v c) →
      (∃ cols : Fin (5 - R.card) → Fin 5,
        Function.Injective cols ∧ (∀ t, cols t ∉ R) ∧
        ∀ t, (univ.filter fun v => cols t ∈ S v).card = 3 →
          ∃ v : Fin 13, cols t ∈ S v ∧
            (¬ weak v (cols t) ∨ ∃ t' : Fin (5 - R.card), t.1 < t'.1 ∧ cols t' ∈ S v)) →
      ∃ (F : Finset (Fin 5)) (cols : Fin (5 - F.card) → Fin 5),
        (∀ c ∈ F, (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → weak v c) ∧
        (∀ c ∈ F, ∀ v, c ∈ S v → S v ⊆ F) ∧
        Function.Injective cols ∧
        (∀ t, cols t ∉ F) ∧
        (∀ t, (univ.filter fun v => cols t ∈ S v).card = 3 →
          ∃ v : Fin 13, cols t ∈ S v ∧
            (¬ weak v (cols t) ∨ ∃ t' : Fin (5 - F.card), t.1 < t'.1 ∧ cols t' ∈ S v)) by
    let R0 : Finset (Fin 5) := univ.filter fun c =>
      (univ.filter fun v => c ∈ S v).card = 3 ∧ ∀ v, c ∈ S v → weak v c
    have hR0_le : R0.card ≤ 5 := (card_filter_le _ _).trans (by simp)
    have hcomp_card : (univ \ R0).card = 5 - R0.card := by
      have h := card_sdiff_add_card_eq_card (subset_univ R0)
      rw [card_univ, Fintype.card_fin] at h; omega
    let e := (univ \ R0).equivFin
    let cols0 : Fin (5 - R0.card) → Fin 5 := fun t => (e.symm (Fin.cast hcomp_card.symm t)).1
    refine hstep R0.card R0 rfl (fun c hc => (mem_filter.mp hc).2) ⟨cols0, ?_, ?_, ?_⟩
    · intro t1 t2 h
      have h1 := e.symm.injective (Subtype.ext h)
      exact Fin.ext (by have := congrArg Fin.val h1; simpa using this)
    · intro t; exact (mem_sdiff.mp (e.symm (Fin.cast hcomp_card.symm t)).2).2
    · intro t h3
      have hnR0 : cols0 t ∉ R0 := (mem_sdiff.mp (e.symm (Fin.cast hcomp_card.symm t)).2).2
      have hnotall : ¬ ∀ v, cols0 t ∈ S v → weak v (cols0 t) := fun hall =>
        hnR0 (mem_filter.mpr ⟨mem_univ _, h3, hall⟩)
      push Not at hnotall
      obtain ⟨v, hvS, hnw⟩ := hnotall
      exact ⟨v, hvS, Or.inl hnw⟩
  intro k
  induction k with
  | zero =>
    intro R hR0 hRfrag ⟨cols, hinj, hnotR, hgood⟩
    refine ⟨R, cols, hRfrag, ?_, hinj, hnotR, hgood⟩
    intro c hc; rw [card_eq_zero.mp hR0] at hc; exact absurd hc (notMem_empty _)
  | succ k ih =>
    intro R hRk hRfrag ⟨cols, hinj, hnotR, hgood⟩
    by_cases hclosed : ∀ c ∈ R, ∀ v, c ∈ S v → S v ⊆ R
    · exact ⟨R, cols, hRfrag, hclosed, hinj, hnotR, hgood⟩
    · push Not at hclosed
      obtain ⟨c0, hc0R, v0, hv0c0, hnsub⟩ := hclosed
      rw [not_subset] at hnsub
      obtain ⟨c1, hc1S, hc1nR⟩ := hnsub
      -- Show c1 = cols t1 for some t1 : Fin (5 - R.card).
      have hR_le5 : R.card ≤ 5 := (card_le_card (subset_univ R)).trans (by simp)
      have himg : univ.image cols = univ \ R := eq_of_subset_of_card_le
        (fun c hc => by
          obtain ⟨t, _, rfl⟩ := mem_image.mp hc
          exact mem_sdiff.mpr ⟨mem_univ _, hnotR t⟩)
        (by
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
          have h := card_sdiff_add_card_eq_card (subset_univ R)
          rw [card_univ, Fintype.card_fin] at h; omega)
      have hc1_img : c1 ∈ univ.image cols := himg.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hc1nR⟩
      obtain ⟨t1, _, ht1eq⟩ := mem_image.mp hc1_img
      let R' := R.erase c0
      have hR'_card : R'.card = k := by rw [card_erase_of_mem hc0R, hRk]; omega
      have hdiff_eq : 5 - R'.card = (5 - R.card) + 1 := by omega
      -- Prepend c0 before cols!
      let cols' : Fin (5 - R'.card) → Fin 5 := fun t =>
        if h0 : t.1 = 0 then c0 else cols ⟨t.1 - 1, by omega⟩
      refine ih R' hR'_card (fun c hc => hRfrag c (mem_of_mem_erase hc)) ⟨cols', ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [cols', dif_pos ha, dif_neg hb] at hab
          exact absurd (hab ▸ hc0R) (hnotR ⟨b.1 - 1, by omega⟩)
        · simp only [cols', dif_neg ha, dif_pos hb] at hab
          exact absurd (hab.symm ▸ hc0R) (hnotR ⟨a.1 - 1, by omega⟩)
        · simp only [cols', dif_neg ha, dif_neg hb] at hab
          have := congrArg Fin.val (hinj hab)
          dsimp only at this
          exact Fin.ext (by omega)
      · intro t
        by_cases h0 : t.1 = 0
        · simp only [cols', dif_pos h0]; exact notMem_erase c0 R
        · simp only [cols', dif_neg h0]
          exact fun h => hnotR ⟨t.1 - 1, by omega⟩ (mem_of_mem_erase h)
      · intro t h3
        by_cases h0 : t.1 = 0
        · simp only [cols', dif_pos h0] at h3 ⊢
          refine ⟨v0, hv0c0, Or.inr ⟨⟨t1.1 + 1, by omega⟩, by dsimp only; omega, ?_⟩⟩
          simp only [cols', show ¬ (t1.1 + 1 = 0) by omega, dite_false]
          have : (⟨t1.1 + 1 - 1, by omega⟩ : Fin (5 - R.card)) = t1 := Fin.ext (by dsimp only; omega)
          rw [this, ht1eq]; exact hc1S
        · simp only [cols', dif_neg h0] at h3 ⊢
          obtain ⟨v, hvS, hvcond⟩ := hgood ⟨t.1 - 1, by omega⟩ h3
          refine ⟨v, hvS, ?_⟩
          rcases hvcond with hnw | ⟨t', htt', hvt'⟩
          · exact Or.inl hnw
          · dsimp only at htt'
            refine Or.inr ⟨⟨t'.1 + 1, by omega⟩, by dsimp only; omega, ?_⟩
            simp only [cols', show ¬ (t'.1 + 1 = 0) by omega, dite_false]
            have : (⟨t'.1 + 1 - 1, by omega⟩ : Fin (5 - R.card)) = t' := Fin.ext (by dsimp only; omega)
            rw [this]; exact hvt'


def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))) v0 (s b : Fin 5 → _) a5 b5,
let E := Finset (Fin 13)
let P := Fin 13 → Finset (Fin 5)
let T := L.filter (3 ≤ #·)
let d v := #(T.filter (v ∈ ·))
let U c := s c ∪ b c
let VS := univ.biUnion fun c => (s c).erase v0
let O := univ.erase v0 \ VS
let W := (univ \ (a5 ∪ b5)).erase v0
let A := univ.filter (d · ≤ 2)
let dis (M : Finset E) := ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y
(∀ e ∈ L, 2 ≤ #e ∧ #e ≤ 3) → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → #(x ∩ y) ≤ 1) →
(∀ i j, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → #T = 12 → (∀ v, d v ≤ 5) →
(∀ c, s c ∈ T ∧ v0 ∈ s c ∧ b c ∈ T ∧ Disjoint (s c) (b c) ∧ b c ≠ a5 ∧ b c ≠ b5) →
a5 ∈ T → b5 ∈ T → Disjoint a5 b5 → v0 ∉ a5 → v0 ∉ b5 → Injective s → Injective b →
∃ (t : E) (M : Finset E) (S : P),
let K := (L.filter (#· = 2)).filter (· ⊆ univ \ (a5 ∪ b5))
let sc (N : Finset E) := let I := N.biUnion id; 1000 * #(W.filter (d · ≤ 1) ∩ I) + 100 * #((A ∩ W) ∩ I) + 10 * #N + if v0 ∈ I then 1 else 0
let V := M.biUnion id
let nd v := if v ∈ A then 6 - 2 * d v - (if v ∈ t then 1 else 0) - (if v ∈ V then 1 else 0) else 0
let wk v c := v ∉ U c ∧ (v ∈ VS → v ∉ t) ∧ (∀ w ∈ (U c).erase v0, w ≠ v → ¬ ∃ e ∈ T, v ∈ e ∧ w ∈ e) ∧ ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (U c)
let ld (S' : P) c := #(univ.filter (c ∈ S' ·))
let ok (S' : P) := ∀ v, #(S' v) = nd v ∧ ∀ c ∈ S' v, v ∉ U c
let En (S' : P) := ∑ c, ld S' c ^ 2
let G (S' : P) := 100 * #(univ.filter fun c => ld S' c = 3 ∧ ∀ v, c ∈ S' v → wk v c) + ∑ c, #(univ.filter fun v => c ∈ S' v ∧ wk v c)
t ⊆ A ∧ O ∩ A ⊆ t ∧ #t = min 2 #A ∧ M ⊆ K ∧ dis M ∧ (∀ N, N ⊆ K → dis N → sc N ≤ sc M) ∧
ok S ∧ (∀ c, ld S c ≤ 3) ∧ ∀ S', ok S' → En S ≤ En S' ∧ (En S' = En S → G S ≤ G S')

def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))) v0 (s b : Fin 5 → _) a5 b5,
let E := Finset (Fin 13)
let P := Fin 13 → Finset (Fin 5)
let T := L.filter (3 ≤ #·)
let d v := #(T.filter (v ∈ ·))
let U c := s c ∪ b c
let VS := univ.biUnion fun c => (s c).erase v0
let O := univ.erase v0 \ VS
let W := (univ \ (a5 ∪ b5)).erase v0
let A := univ.filter (d · ≤ 2)
let dis (M : Finset E) := ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y
(∀ e ∈ L, 2 ≤ #e ∧ #e ≤ 3) → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → #(x ∩ y) ≤ 1) →
(∀ i j, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → #T = 12 → (∀ v, d v ≤ 5) →
(∀ c, s c ∈ T ∧ v0 ∈ s c ∧ b c ∈ T ∧ Disjoint (s c) (b c) ∧ b c ≠ a5 ∧ b c ≠ b5) →
a5 ∈ T → b5 ∈ T → Disjoint a5 b5 → v0 ∉ a5 → v0 ∉ b5 → Injective s → Injective b →
∀ (t : E) (M : Finset E) (S : P) (c0 : Fin 5),
let K := (L.filter (#· = 2)).filter (· ⊆ univ \ (a5 ∪ b5))
let sc (N : Finset E) := let I := N.biUnion id; 1000 * #(W.filter (d · ≤ 1) ∩ I) + 100 * #((A ∩ W) ∩ I) + 10 * #N + if v0 ∈ I then 1 else 0
let V := M.biUnion id
let nd v := if v ∈ A then 6 - 2 * d v - (if v ∈ t then 1 else 0) - (if v ∈ V then 1 else 0) else 0
let wk v c := v ∉ U c ∧ (v ∈ VS → v ∉ t) ∧ (∀ w ∈ (U c).erase v0, w ≠ v → ¬ ∃ e ∈ T, v ∈ e ∧ w ∈ e) ∧ ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (U c)
let ld (S' : P) c := #(univ.filter (c ∈ S' ·))
let ok (S' : P) := ∀ v, #(S' v) = nd v ∧ ∀ c ∈ S' v, v ∉ U c
let En (S' : P) := ∑ c, ld S' c ^ 2
let G (S' : P) := 100 * #(univ.filter fun c => ld S' c = 3 ∧ ∀ v, c ∈ S' v → wk v c) + ∑ c, #(univ.filter fun v => c ∈ S' v ∧ wk v c)
t ⊆ A → O ∩ A ⊆ t → #t = min 2 #A → M ⊆ K → dis M → (∀ N, N ⊆ K → dis N → sc N ≤ sc M) →
ok S → (∀ c, ld S c ≤ 3) → (∀ S', ok S' → En S ≤ En S' ∧ (En S' = En S → G S ≤ G S')) →
ld S c0 = 3 → (∀ v, c0 ∈ S v → wk v c0 ∧ S v = {c0}) →
∃ M0 ⊆ ((L \ M).filter (#· = 2)).filter (Disjoint · (U c0)), dis M0 ∧ ∀ v, c0 ∈ S v → v ∈ M0.biUnion id

def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))) v0 (s b : Fin 5 → _) a5 b5,
let E := Finset (Fin 13)
let P := Fin 13 → Finset (Fin 5)
let T := L.filter (3 ≤ #·)
let d v := #(T.filter (v ∈ ·))
let U c := s c ∪ b c
let VS := univ.biUnion fun c => (s c).erase v0
let O := univ.erase v0 \ VS
let W := (univ \ (a5 ∪ b5)).erase v0
let A := univ.filter (d · ≤ 2)
let dis (M : Finset E) := ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y
(∀ e ∈ L, 2 ≤ #e ∧ #e ≤ 3) → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → #(x ∩ y) ≤ 1) →
(∀ i j, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → #T = 12 → (∀ v, d v ≤ 5) →
(∀ c, s c ∈ T ∧ v0 ∈ s c ∧ b c ∈ T ∧ Disjoint (s c) (b c) ∧ b c ≠ a5 ∧ b c ≠ b5) →
a5 ∈ T → b5 ∈ T → Disjoint a5 b5 → v0 ∉ a5 → v0 ∉ b5 → Injective s → Injective b →
∀ (t : E) (M : Finset E) (S : P) (F : Finset (Fin 5)),
let K := (L.filter (#· = 2)).filter (· ⊆ univ \ (a5 ∪ b5))
let sc (N : Finset E) := let I := N.biUnion id; 1000 * #(W.filter (d · ≤ 1) ∩ I) + 100 * #((A ∩ W) ∩ I) + 10 * #N + if v0 ∈ I then 1 else 0
let V := M.biUnion id
let nd v := if v ∈ A then 6 - 2 * d v - (if v ∈ t then 1 else 0) - (if v ∈ V then 1 else 0) else 0
let wk v c := v ∉ U c ∧ (v ∈ VS → v ∉ t) ∧ (∀ w ∈ (U c).erase v0, w ≠ v → ¬ ∃ e ∈ T, v ∈ e ∧ w ∈ e) ∧ ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (U c)
let ld (S' : P) c := #(univ.filter (c ∈ S' ·))
let ok (S' : P) := ∀ v, #(S' v) = nd v ∧ ∀ c ∈ S' v, v ∉ U c
let En (S' : P) := ∑ c, ld S' c ^ 2
let G (S' : P) := 100 * #(univ.filter fun c => ld S' c = 3 ∧ ∀ v, c ∈ S' v → wk v c) + ∑ c, #(univ.filter fun v => c ∈ S' v ∧ wk v c)
t ⊆ A → O ∩ A ⊆ t → #t = min 2 #A → M ⊆ K → dis M → (∀ N, N ⊆ K → dis N → sc N ≤ sc M) →
ok S → (∀ c, ld S c ≤ 3) → (∀ S', ok S' → En S ≤ En S' ∧ (En S' = En S → G S ≤ G S')) →
2 ≤ #F → (∀ c ∈ F, ld S c = 3 ∧ ∀ v, c ∈ S v → wk v c ∧ S v ⊆ F) →
(∀ c ∈ F, ∀ e ∈ F, c ≠ e → ∃ v, c ∈ S v ∧ e ∈ S v) ∧
∃ c ∈ F, ∃ e ∈ F, c ≠ e ∧ ∃ z, c ∈ S z ∧ e ∈ S z ∧
 ∃ M0 ⊆ ((L \ M).filter (#· = 2)).filter (Disjoint · (U c)),
  dis M0 ∧ (∀ v, c ∈ S v → v ∈ M0.biUnion id) ∧ ∃ x ∈ U e \ U c, {z, x} ∈ M0

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))) v0 (s b : Fin 5 → _) a5 b5,
let E := Finset (Fin 13)
let T := L.filter (3 ≤ #·)
let d v := #(T.filter (v ∈ ·))
let U c := s c ∪ b c
let VS := univ.biUnion fun c => (s c).erase v0
let O := univ.erase v0 \ VS
let A := univ.filter (d · ≤ 2)
let dis (M : Finset E) := ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint x y
(∀ e ∈ L, 2 ≤ #e ∧ #e ≤ 3) → (∀ x ∈ L, ∀ y ∈ L, x ≠ y → #(x ∩ y) ≤ 1) →
(∀ i j, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) → #T = 12 → (∀ v, d v ≤ 5) →
(∀ c, s c ∈ T ∧ v0 ∈ s c ∧ b c ∈ T ∧ Disjoint (s c) (b c) ∧ b c ≠ a5 ∧ b c ≠ b5) →
a5 ∈ T → b5 ∈ T → Disjoint a5 b5 → v0 ∉ a5 → v0 ∉ b5 → Injective s → Injective b →
(∃ M ⊆ L, (∀ e ∈ T, e ∈ M) ∧ (∀ e ∈ M, 13 ≤ #((M.erase e).filter fun f => (e ∩ f).Nonempty)) ∧
 ¬ ∃ (k : ℕ) (c3 : T → Fin k) (N : Fin k → Finset E),
  let R := M.filter (#· = 2) \ univ.biUnion N
  (∀ x y, x ≠ y → (x.1 ∩ y.1).Nonempty → c3 x ≠ c3 y) ∧ (∀ c, dis (N c)) ∧
  (∀ x e, e ∈ N (c3 x) → Disjoint x.1 e) ∧ (∀ v, k + #(R.filter (v ∈ ·)) ≤ 13) ∧
  ∀ B ⊆ univ.filter (fun v => k + #(R.filter (v ∈ ·)) = 13), B.Nonempty →
   ∃ x ∈ B, #(R.filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1) →
∀ (t : E) (M M0 : Finset E) (S : _ → Finset _) (C : Finset (Fin 5)) (g : Fin (5 - #C) → _),
let V := M.biUnion id
let nd v := if v ∈ A then 6 - 2 * d v - (if v ∈ t then 1 else 0) - (if v ∈ V then 1 else 0) else 0
let wk v c := v ∉ U c ∧ (v ∈ VS → v ∉ t) ∧ (∀ w ∈ (U c).erase v0, w ≠ v → ¬ ∃ e ∈ T, v ∈ e ∧ w ∈ e) ∧ ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (U c)
let ld c := #(univ.filter (c ∈ S ·))
O ∩ A ⊆ t → #t ≤ 2 → (∀ e ∈ M, e ∈ L ∧ #e = 2 ∧ Disjoint e (a5 ∪ b5)) → dis M →
#C ≤ 1 → M0 ⊆ (L \ M).filter (#· = 2) → dis M0 → (∀ c ∈ C, ∀ e ∈ M0, Disjoint e (U c)) →
(∀ v, S v ⊆ univ \ C ∧ #(S v) = nd v - (if C ≠ ∅ ∧ v ∈ M0.biUnion id then 1 else 0) ∧ ∀ c ∈ S v, v ∉ U c) →
(∀ c ∉ C, ld c ≤ 3) → Injective g → (∀ i, g i ∉ C) →
(∀ i, ld (g i) = 3 → ∃ v, g i ∈ S v ∧
 (¬ wk v (g i) ∨ (C ≠ ∅ ∧ ∃ e ∈ M0, v ∈ e ∧ ¬ Disjoint e (U (g i))) ∨
  ∃ j, i < j ∧ g j ∈ S v)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hb3 hMcore hL12 hv5 hd5 _hnoK7 _hno3s hcol
  obtain ⟨v0, c3, Sc, hv05, hc3_prop, hc3_sub, hv0_n5, hScard⟩ := hcol
  have hcard3 : ∀ b ∈ L3, b.card = 3 := fun b hb => by
    have h1' := (mem_filter.mp hb).2; have h2' := hb3 b (mem_filter.mp hb).1; omega
  let C : Fin 6 → Finset (Finset (Fin 13)) :=
    fun c => L3.filter fun b => ∃ h : b ∈ L3, c3 ⟨b, h⟩ = c
  have hC_disj : ∀ c : Fin 6, ∀ a ∈ C c, ∀ b ∈ C c, a ≠ b → Disjoint a b := by
    intro c a ha b hb hne
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne_i
    obtain ⟨haL, hca⟩ := (mem_filter.mp ha).2
    obtain ⟨hbL, hcb⟩ := (mem_filter.mp hb).2
    have hneq : (⟨a, haL⟩ : ↑L3) ≠ ⟨b, hbL⟩ := fun h => hne (congrArg Subtype.val h)
    have hcne := hc3_prop ⟨a, haL⟩ ⟨b, hbL⟩ hneq (nonempty_iff_ne_empty.mpr hne_i)
    rw [hca, hcb] at hcne; exact hcne rfl
  have hC_le2 : ∀ c : Fin 6, (C c).card ≤ 2 := fun c => by
    have hsub : (C c).biUnion id ⊆ Sc c := by
      intro x hx
      obtain ⟨a, haC, hxa⟩ := mem_biUnion.mp hx
      obtain ⟨haL, hca⟩ := (mem_filter.mp haC).2
      have h1' := hc3_sub ⟨a, haL⟩ hxa
      rwa [hca] at h1'
    have hpw : ((C c) : Set (Finset (Fin 13))).PairwiseDisjoint id := fun a ha b hb hne =>
      hC_disj c a (mem_coe.mp ha) b (mem_coe.mp hb) hne
    have h3c : ((C c).biUnion id).card = 3 * (C c).card := by
      rw [card_biUnion hpw]
      have h3' : ∀ a ∈ C c, (id a).card = 3 := fun a ha => hcard3 a (mem_filter.mp ha).1
      rw [sum_congr rfl h3', sum_const, smul_eq_mul, mul_comm]
    have hle := (card_le_card hsub).trans (hScard c)
    omega
  have hsumC : ∑ c : Fin 6, (C c).card = 12 := by
    have hbi : L3 = univ.biUnion C := by
      ext b; simp only [mem_biUnion, mem_univ, true_and, C, mem_filter]
      constructor
      · intro hb; exact ⟨c3 ⟨b, hb⟩, hb, hb, rfl⟩
      · rintro ⟨_, hb, _⟩; exact hb
    have hpw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint C := by
      intro c1 _ c2 _ hne
      change Disjoint (C c1) (C c2)
      rw [disjoint_left]
      intro b ha hb
      obtain ⟨_, hc1⟩ := (mem_filter.mp ha).2
      obtain ⟨_, hc2⟩ := (mem_filter.mp hb).2
      exact hne (hc1.symm.trans hc2)
    have hcard_bi : L3.card = ∑ c : Fin 6, (C c).card := by rw [hbi, card_biUnion hpw]
    exact hcard_bi.symm.trans hL12
  have hC_eq2 : ∀ c : Fin 6, (C c).card = 2 := fun c => by
    by_contra hne
    have hlt : (C c).card ≤ 1 := by have := hC_le2 c; omega
    have hrest : ∑ c' ∈ univ.erase c, (C c').card ≤ ∑ _c' ∈ univ.erase c, 2 :=
      sum_le_sum fun c' _ => hC_le2 c'
    rw [sum_const, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin, smul_eq_mul] at hrest
    have hsp := add_sum_erase univ (fun x => (C x).card) (mem_univ c)
    omega
  let Star := L3.filter fun b => v0 ∈ b
  have hstar_col_lt5 : ∀ b ∈ Star, ∃ c : Fin 5, ∃ h : b ∈ L3, c3 ⟨b, h⟩ = c.castSucc := by
    intro b hb
    have hbL : b ∈ L3 := (mem_filter.mp hb).1
    have hv0b : v0 ∈ b := (mem_filter.mp hb).2
    have hne5 : c3 ⟨b, hbL⟩ ≠ 5 := fun h5 => hv0_n5 (h5 ▸ hc3_sub ⟨b, hbL⟩ hv0b)
    have hlt5 : (c3 ⟨b, hbL⟩).1 < 5 := by
      have h6 := (c3 ⟨b, hbL⟩).2; by_contra hge; exact hne5 (Fin.ext (by omega))
    exact ⟨⟨(c3 ⟨b, hbL⟩).1, hlt5⟩, hbL, Fin.ext rfl⟩
  let colStar : Finset (Fin 13) → Fin 5 := fun b =>
    if h : b ∈ Star then (hstar_col_lt5 b h).choose else 0
  have hcolStar_inj : Set.InjOn colStar Star := by
    intro a ha b hb heq
    have ha' : a ∈ Star := mem_coe.mp ha
    have hb' : b ∈ Star := mem_coe.mp hb
    dsimp only [colStar] at heq; rw [dif_pos ha', dif_pos hb'] at heq
    obtain ⟨haL, hca⟩ := (hstar_col_lt5 a ha').choose_spec
    obtain ⟨hbL, hcb⟩ := (hstar_col_lt5 b hb').choose_spec
    by_contra hne
    have hneq : (⟨a, haL⟩ : ↑L3) ≠ ⟨b, hbL⟩ := fun h => hne (congrArg Subtype.val h)
    have hcne := hc3_prop ⟨a, haL⟩ ⟨b, hbL⟩ hneq
      ⟨v0, mem_inter.mpr ⟨(mem_filter.mp ha').2, (mem_filter.mp hb').2⟩⟩
    rw [hca, hcb, heq] at hcne; exact hcne rfl
  have hcolStar_surj : Star.image colStar = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hcolStar_inj, hv05, Fintype.card_fin])
  have hex_sOf : ∀ c : Fin 5, ∃ b ∈ L3, v0 ∈ b ∧ ∃ h : b ∈ L3, c3 ⟨b, h⟩ = c.castSucc := fun c => by
    obtain ⟨b, hbS, hcb⟩ := mem_image.mp (hcolStar_surj.symm ▸ mem_univ c)
    dsimp only [colStar] at hcb; rw [dif_pos hbS] at hcb
    obtain ⟨hbL, hc3b⟩ := (hstar_col_lt5 b hbS).choose_spec
    exact ⟨b, hbL, (mem_filter.mp hbS).2, hbL, hc3b.trans (congrArg Fin.castSucc hcb)⟩
  let sOf : Fin 5 → Finset (Fin 13) := fun c => (hex_sOf c).choose
  have hsOf_mem : ∀ c : Fin 5, sOf c ∈ L3 := fun c => (hex_sOf c).choose_spec.1
  have hsOf_v0 : ∀ c : Fin 5, v0 ∈ sOf c := fun c => (hex_sOf c).choose_spec.2.1
  have hsOf_col : ∀ c : Fin 5, c3 ⟨sOf c, hsOf_mem c⟩ = c.castSucc := fun c =>
    (hex_sOf c).choose_spec.2.2.choose_spec
  have hsOf_inj : Injective sOf := fun c1 c2 h => by
    have h1' := hsOf_col c1; have h2' := hsOf_col c2
    have heq : (⟨sOf c1, hsOf_mem c1⟩ : ↑L3) = ⟨sOf c2, hsOf_mem c2⟩ := Subtype.ext h
    rw [heq] at h1'
    exact Fin.castSucc_injective 5 (h1'.symm.trans h2')
  have hex_bOf : ∀ c : Fin 5, ∃ b ∈ C c.castSucc, b ≠ sOf c := fun c => by
    have hsC : sOf c ∈ C c.castSucc := mem_filter.mpr ⟨hsOf_mem c, hsOf_mem c, hsOf_col c⟩
    have h1' : ((C c.castSucc).erase (sOf c)).card = 1 := by
      rw [card_erase_of_mem hsC, hC_eq2 c.castSucc]
    obtain ⟨b, hbeq⟩ := card_eq_one.mp h1'
    have hbin : b ∈ (C c.castSucc).erase (sOf c) := hbeq ▸ mem_singleton_self b
    exact ⟨b, (mem_erase.mp hbin).2, (mem_erase.mp hbin).1⟩
  let bOf : Fin 5 → Finset (Fin 13) := fun c => (hex_bOf c).choose
  have hbOf_C : ∀ c : Fin 5, bOf c ∈ C c.castSucc := fun c => (hex_bOf c).choose_spec.1
  have hbOf_ne : ∀ c : Fin 5, bOf c ≠ sOf c := fun c => (hex_bOf c).choose_spec.2
  have hbOf_mem : ∀ c : Fin 5, bOf c ∈ L3 := fun c => (mem_filter.mp (hbOf_C c)).1
  have hbOf_col : ∀ c : Fin 5, c3 ⟨bOf c, hbOf_mem c⟩ = c.castSucc := fun c =>
    (mem_filter.mp (hbOf_C c)).2.choose_spec
  have hbOf_inj : Injective bOf := fun c1 c2 h => by
    have h1' := hbOf_col c1; have h2' := hbOf_col c2
    have heq : (⟨bOf c1, hbOf_mem c1⟩ : ↑L3) = ⟨bOf c2, hbOf_mem c2⟩ := Subtype.ext h
    rw [heq] at h1'
    exact Fin.castSucc_injective 5 (h1'.symm.trans h2')
  have hdisj_sb : ∀ c : Fin 5, Disjoint (sOf c) (bOf c) := fun c =>
    hC_disj c.castSucc (sOf c) (mem_filter.mpr ⟨hsOf_mem c, hsOf_mem c, hsOf_col c⟩)
      (bOf c) (hbOf_C c) (hbOf_ne c).symm
  obtain ⟨b5a, b5b, hb5_ne, hC5_eq⟩ := card_eq_two.mp (hC_eq2 5)
  have hb5a_C : b5a ∈ C 5 := hC5_eq ▸ mem_insert_self _ _
  have hb5b_C : b5b ∈ C 5 := hC5_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hb5a_mem : b5a ∈ L3 := (mem_filter.mp hb5a_C).1
  have hb5b_mem : b5b ∈ L3 := (mem_filter.mp hb5b_C).1
  have hb5a_col : c3 ⟨b5a, hb5a_mem⟩ = 5 := (mem_filter.mp hb5a_C).2.choose_spec
  have hb5b_col : c3 ⟨b5b, hb5b_mem⟩ = 5 := (mem_filter.mp hb5b_C).2.choose_spec
  have hb5a_nv0 : v0 ∉ b5a := fun h => hv0_n5 (hb5a_col ▸ hc3_sub ⟨b5a, hb5a_mem⟩ h)
  have hb5b_nv0 : v0 ∉ b5b := fun h => hv0_n5 (hb5b_col ▸ hc3_sub ⟨b5b, hb5b_mem⟩ h)
  have hb5_disj : Disjoint b5a b5b := hC_disj 5 b5a hb5a_C b5b hb5b_C hb5_ne
  have hbOf_ne5 : ∀ c : Fin 5, bOf c ≠ b5a ∧ bOf c ≠ b5b := fun c =>
    ⟨fun h => by
      have heq : (⟨bOf c, hbOf_mem c⟩ : ↑L3) = ⟨b5a, hb5a_mem⟩ := Subtype.ext h
      have hval := congrArg Fin.val ((hbOf_col c).symm.trans ((congrArg c3 heq).trans hb5a_col))
      simp at hval; omega,
     fun h => by
      have heq : (⟨bOf c, hbOf_mem c⟩ : ↑L3) = ⟨b5b, hb5b_mem⟩ := Subtype.ext h
      have hval := congrArg Fin.val ((hbOf_col c).symm.trans ((congrArg c3 heq).trans hb5b_col))
      simp at hval; omega⟩
  have hbal_sz : ∀ e ∈ L, 2 ≤ #e ∧ #e ≤ 3 := fun e he => ⟨hsize e he, hb3 e he⟩
  have hbal_sb : ∀ c : Fin 5, sOf c ∈ L3 ∧ v0 ∈ sOf c ∧ bOf c ∈ L3 ∧
      Disjoint (sOf c) (bOf c) ∧ bOf c ≠ b5a ∧ bOf c ≠ b5b := fun c =>
    ⟨hsOf_mem c, hsOf_v0 c, hbOf_mem c, hdisj_sb c, (hbOf_ne5 c).1, (hbOf_ne5 c).2⟩
  -- Step 1: Call `h1` to obtain optimal `(t, M, S)`.
  obtain ⟨t, M, S, htA, hOA, ht_card, hMK, hMdis, hMmax, hSok, hSld, hSlex⟩ :=
    h1 L v0 sOf bOf b5a b5b hbal_sz hlin hcov hL12 hd5 hbal_sb hb5a_mem hb5b_mem hb5_disj
      hb5a_nv0 hb5b_nv0 hsOf_inj hbOf_inj
  -- Convert hMcore to the compact form expected by `h4`.
  have hMcore' : ∃ M0 ⊆ L, (∀ e ∈ L3, e ∈ M0) ∧
      (∀ e ∈ M0, 13 ≤ #((M0.erase e).filter fun f => (e ∩ f).Nonempty)) ∧
      ¬ ∃ (k : ℕ) (c3' : L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        let R := M0.filter (#· = 2) \ univ.biUnion N
        (∀ x y, x ≠ y → (x.1 ∩ y.1).Nonempty → c3' x ≠ c3' y) ∧
        (∀ c, ∀ x ∈ N c, ∀ y ∈ N c, x ≠ y → Disjoint x y) ∧
        (∀ x e, e ∈ N (c3' x) → Disjoint x.1 e) ∧
        (∀ v, k + #(R.filter (v ∈ ·)) ≤ 13) ∧
        ∀ B ⊆ univ.filter (fun v => k + #(R.filter (v ∈ ·)) = 13), B.Nonempty →
          ∃ x ∈ B, #(R.filter fun e => x ∈ e ∧ e ⊆ B) ≤ 1 := by
    obtain ⟨M0, hM0L, hL3M0, hdeg, hno⟩ := hMcore
    refine ⟨M0, hM0L, hL3M0, hdeg, fun ⟨k, c3', N, h1', h2', h3', h4', h5'⟩ => hno ⟨k, c3', N, h1', h2', h3', ?_, ?_⟩⟩
    · intro v
      have heq : (M0.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N =
          ((M0.filter (#· = 2)) \ univ.biUnion N).filter (v ∈ ·) := by
        ext e; simp [mem_sdiff, mem_filter]; tauto
      rw [heq]; exact h4' v
    · intro B hB hBne
      have heq : ∀ v, (M0.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N =
          ((M0.filter (#· = 2)) \ univ.biUnion N).filter (v ∈ ·) := fun v => by
        ext e; simp [mem_sdiff, mem_filter]; tauto
      have hB' : B ⊆ univ.filter (fun v => k + #((M0.filter (#· = 2) \ univ.biUnion N).filter (v ∈ ·)) = 13) :=
        fun v hv => mem_filter.mpr ⟨mem_univ _, by rw [← heq v]; exact (mem_filter.mp (hB hv)).2⟩
      exact h5' B hB' hBne
  let U := fun c : Fin 5 => sOf c ∪ bOf c
  let wk : Fin 13 → Fin 5 → Prop := fun v c =>
    v ∉ U c ∧ (v ∈ univ.biUnion (fun c : Fin 5 => (sOf c).erase v0) → v ∉ t) ∧
    (∀ w ∈ (U c).erase v0, w ≠ v → ¬ ∃ e ∈ L3, v ∈ e ∧ w ∈ e) ∧
    ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (U c)
  have ht_le2 : #t ≤ 2 := by rw [ht_card]; exact min_le_left _ _
  have hM_sub_K' : ∀ e ∈ M, e ∈ L ∧ #e = 2 ∧ Disjoint e (b5a ∪ b5b) := fun e he => by
    have hm1 := mem_filter.mp (hMK he)
    have hm2 := mem_filter.mp hm1.1
    exact ⟨hm2.1, hm2.2, disjoint_left.mpr fun v hve hv5 => (mem_sdiff.mp (hm1.2 hve)).2 hv5⟩
  -- Step 2: Run `peel_fragile_order` on `S` and `wk`.
  obtain ⟨F, cols_out, hFfrag, hFclosed, hco_inj, hco_nF, hco_good⟩ := peel_fragile_order S wk
  have hco_img_eq : univ.image cols_out = univ \ F := by
    have hFle : #F ≤ 5 := (card_le_card (subset_univ F)).trans (by simp)
    have hsp := card_sdiff_add_card_eq_card (subset_univ F)
    rw [card_univ, Fintype.card_fin] at hsp
    exact eq_of_subset_of_card_le
      (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_sdiff.mpr ⟨mem_univ _, hco_nF i⟩)
      (by rw [card_image_of_injective _ hco_inj, card_univ, Fintype.card_fin]; omega)
  by_cases hF0 : #F = 0
  · have hFe : F = ∅ := card_eq_zero.mp hF0
    subst hFe
    exact h4 L v0 sOf bOf b5a b5b hbal_sz hlin hcov hL12 hd5 hbal_sb hb5a_mem hb5b_mem hb5_disj
      hb5a_nv0 hb5b_nv0 hsOf_inj hbOf_inj hMcore' t M ∅ S ∅ cols_out
      hOA ht_le2 hM_sub_K' hMdis (by simp) (empty_subset _) (fun _ h => absurd h (notMem_empty _))
      (fun _ h => absurd h (notMem_empty _))
      (fun v => ⟨fun c _ => mem_sdiff.mpr ⟨mem_univ _, notMem_empty _⟩,
        by simp [(hSok v).1], (hSok v).2⟩)
      (fun c _ => hSld c) hco_inj (fun _ => notMem_empty _)
      (fun i hi => by
        obtain ⟨v, hvc, hor⟩ := hco_good i hi
        exact ⟨v, hvc, hor.elim Or.inl (fun ⟨j, hlt, hvj⟩ => Or.inr (Or.inr ⟨j, Fin.lt_def.mpr hlt, hvj⟩))⟩)
  by_cases hF1 : #F = 1
  · obtain ⟨c0, hFeq⟩ := card_eq_one.mp hF1
    have hc0F : c0 ∈ F := hFeq.symm ▸ mem_singleton_self c0
    have hc0_3 : #(univ.filter (c0 ∈ S ·)) = 3 := (hFfrag c0 hc0F).1
    have hc0_all : ∀ v, c0 ∈ S v → wk v c0 ∧ S v = {c0} := fun v hvc =>
      ⟨(hFfrag c0 hc0F).2 v hvc,
       eq_of_subset_of_card_le (hFeq ▸ hFclosed c0 hc0F v hvc)
         (by rw [card_singleton]; exact card_pos.mpr ⟨c0, hvc⟩)⟩
    obtain ⟨M0, hM0sub, hM0dis, hM0cov⟩ :=
      h2 L v0 sOf bOf b5a b5b hbal_sz hlin hcov hL12 hd5 hbal_sb hb5a_mem hb5b_mem hb5_disj
        hb5a_nv0 hb5b_nv0 hsOf_inj hbOf_inj t M S c0 htA hOA ht_card hMK hMdis hMmax hSok hSld hSlex
        hc0_3 hc0_all
    let minOut : Fin 13 → Fin 5 := fun v =>
      if h : (univ.filter fun i : Fin (5 - #F) => cols_out i ∈ S v).Nonempty then
        cols_out (Classical.choose (exists_min_image _ (fun i : Fin (5 - #F) => i.1) h))
      else c0
    let dropC : Fin 13 → Fin 5 := fun v => if c0 ∈ S v then c0 else minOut v
    let S' : Fin 13 → Finset (Fin 5) := fun v => if v ∈ M0.biUnion id then (S v).erase (dropC v) else S v
    have hS'_sub_S : ∀ v, S' v ⊆ S v := fun v => by dsimp only [S']; split_ifs; exact erase_subset _ _; exact Subset.rfl
    have hdrop_mem : ∀ v, (S v).Nonempty → v ∈ M0.biUnion id → dropC v ∈ S v := by
      intro v hne_v _
      dsimp only [dropC]; split_ifs with h1'
      · exact h1'
      · have hT_ne : (univ.filter fun i : Fin (5 - #F) => cols_out i ∈ S v).Nonempty := by
          obtain ⟨d, hd⟩ := hne_v
          have hdnF : d ∉ F := by rw [hFeq]; intro h; exact h1' (mem_singleton.mp h ▸ hd)
          obtain ⟨i, _, rfl⟩ := mem_image.mp (hco_img_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hdnF⟩)
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
        dsimp only [minOut]; rw [dif_pos hT_ne]
        exact (mem_filter.mp (Classical.choose_spec (exists_min_image _ (fun i : Fin (5 - #F) => i.1) hT_ne)).1).2
    exact h4 L v0 sOf bOf b5a b5b hbal_sz hlin hcov hL12 hd5 hbal_sb hb5a_mem hb5b_mem hb5_disj
      hb5a_nv0 hb5b_nv0 hsOf_inj hbOf_inj hMcore' t M M0 S' F cols_out
      hOA ht_le2 hM_sub_K' hMdis (by omega) (hM0sub.trans (filter_subset _ _)) hM0dis
      (fun c hc e he => (mem_singleton.mp (hFeq ▸ hc)) ▸ (mem_filter.mp (hM0sub he)).2)
      (fun v => ⟨fun c hc => mem_sdiff.mpr ⟨mem_univ _, fun hcF => by
          have hcc0 : c = c0 := mem_singleton.mp (hFeq ▸ hcF)
          rw [hcc0] at hc
          have hvc0 : c0 ∈ S v := hS'_sub_S v hc
          have hvM : v ∈ M0.biUnion id := hM0cov v hvc0
          dsimp only [S'] at hc; rw [if_pos hvM] at hc
          have hdc : dropC v = c0 := by dsimp only [dropC]; rw [if_pos hvc0]
          rw [hdc] at hc; exact (mem_erase.mp hc).1 rfl⟩,
        by
          have hFne : F ≠ ∅ := nonempty_iff_ne_empty.mp ⟨c0, hc0F⟩
          by_cases hvM : v ∈ M0.biUnion id
          · rw [if_pos ⟨hFne, hvM⟩, ← (hSok v).1]; dsimp only [S']; rw [if_pos hvM]
            by_cases hne_v : (S v).Nonempty
            · exact card_erase_of_mem (hdrop_mem v hne_v hvM)
            · rw [not_nonempty_iff_eq_empty] at hne_v; simp [hne_v]
          · rw [if_neg (fun h => hvM h.2), Nat.sub_zero, ← (hSok v).1]; dsimp only [S']; rw [if_neg hvM],
        fun c hc => (hSok v).2 c (hS'_sub_S v hc)⟩)
      (fun c _ => (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, hS'_sub_S v (mem_filter.mp hv).2⟩).trans (hSld c))
      hco_inj hco_nF
      (fun i hi => by
        have hA'_eq : univ.filter (cols_out i ∈ S' ·) = univ.filter (cols_out i ∈ S ·) :=
          eq_of_subset_of_card_le (fun v hv => mem_filter.mpr ⟨mem_univ _, hS'_sub_S v (mem_filter.mp hv).2⟩)
            (by dsimp only at hi; rw [hi]; exact hSld (cols_out i))
        obtain ⟨v, hvc, hor⟩ := hco_good i (by dsimp only at hi; rw [← hA'_eq]; exact hi)
        have hvc_f : v ∈ univ.filter (cols_out i ∈ S' ·) := hA'_eq.symm ▸ mem_filter.mpr ⟨mem_univ v, hvc⟩
        have hvc' : cols_out i ∈ S' v := (mem_filter.mp hvc_f).2
        refine ⟨v, hvc', hor.elim Or.inl fun ⟨j, hlt, hvj⟩ => Or.inr (Or.inr ⟨j, Fin.lt_def.mpr hlt, ?_⟩)⟩
        dsimp only [S']; split_ifs with hvM
        · refine mem_erase.mpr ⟨?_, hvj⟩
          have hvnc0 : c0 ∉ S v := fun h => hco_nF i (hFclosed c0 hc0F v h hvc)
          dsimp only [dropC]; rw [if_neg hvnc0]
          have hT_ne : (univ.filter fun u : Fin (5 - #F) => cols_out u ∈ S v).Nonempty :=
            ⟨i, mem_filter.mpr ⟨mem_univ _, hvc⟩⟩
          dsimp only [minOut]; rw [dif_pos hT_ne]
          intro hEq
          have hj_eq := hco_inj hEq
          have hmin := (Classical.choose_spec (exists_min_image _ (fun u : Fin (5 - #F) => u.1) hT_ne)).2
            i (mem_filter.mpr ⟨mem_univ _, hvc⟩)
          rw [← hj_eq] at hmin; omega
        · exact hvj)
  · -- 2 ≤ #F! Call `h3` to get clique + breaker, then close via `h4`!
    have hFge2 : 2 ≤ #F := by omega
    obtain ⟨hF_clq, ca, hca, na, hna, hne, za, hza_ca, hza_na, M0, hM0sub, hM0dis, hM0cov, x_brk, hx_brk, hzx_M0⟩ :=
      h3 L v0 sOf bOf b5a b5b hbal_sz hlin hcov hL12 hd5 hbal_sb hb5a_mem hb5b_mem hb5_disj
        hb5a_nv0 hb5b_nv0 hsOf_inj hbOf_inj t M S F htA hOA ht_card hMK hMdis hMmax hSok hSld hSlex
        hFge2 (fun c hc => ⟨(hFfrag c hc).1, fun v hvc => ⟨(hFfrag c hc).2 v hvc, hFclosed c hc v hvc⟩⟩)
    let C_pre : Finset (Fin 5) := {ca}
    let minOut : Fin 13 → Fin 5 := fun v =>
      if h : (univ.filter fun i : Fin (5 - #F) => cols_out i ∈ S v).Nonempty then
        cols_out (Classical.choose (exists_min_image _ (fun i : Fin (5 - #F) => i.1) h))
      else ca
    let dropC : Fin 13 → Fin 5 := fun v =>
      if ca ∈ S v then ca
      else if h1' : ((S v).erase na).Nonempty ∧ S v ⊆ F then Classical.choose h1'.1
      else if S v ⊆ F then na
      else minOut v
    let S' : Fin 13 → Finset (Fin 5) := fun v => if v ∈ M0.biUnion id then (S v).erase (dropC v) else S v
    have hS'_sub_S : ∀ v, S' v ⊆ S v := fun v => by dsimp only [S']; split_ifs; exact erase_subset _ _; exact Subset.rfl
    have hdrop_mem : ∀ v, (S v).Nonempty → v ∈ M0.biUnion id → dropC v ∈ S v := by
      intro v hne_v _
      dsimp only [dropC]; split_ifs with h1' h2' h3'
      · exact h1'
      · exact (mem_erase.mp (Classical.choose_spec h2'.1)).2
      · obtain ⟨d, hd⟩ := hne_v
        by_contra hna_in; exact h2' ⟨⟨d, mem_erase.mpr ⟨fun h => hna_in (h ▸ hd), hd⟩⟩, h3'⟩
      · have hT_ne : (univ.filter fun i : Fin (5 - #F) => cols_out i ∈ S v).Nonempty := by
          rw [Finset.not_subset] at h3'
          obtain ⟨d, hdS, hdnF⟩ := h3'
          obtain ⟨i, _, rfl⟩ := mem_image.mp (hco_img_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ _, hdnF⟩)
          exact ⟨i, mem_filter.mpr ⟨mem_univ _, hdS⟩⟩
        dsimp only [minOut]; rw [dif_pos hT_ne]
        exact (mem_filter.mp (Classical.choose_spec (exists_min_image _ (fun i : Fin (5 - #F) => i.1) hT_ne)).1).2
    have hC_card : #C_pre = 1 := card_singleton ca
    let F_rem := (F.erase ca).erase na
    have hFrem_card : #F_rem = #F - 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hna⟩), card_erase_of_mem hca]; omega
    let e_rem : Fin #F_rem ≃ F_rem := (Fintype.equivFinOfCardEq (by simp)).symm
    have hF_le5 : #F ≤ 5 := (card_le_card (subset_univ F)).trans (by simp)
    let cols : Fin (5 - #C_pre) → Fin 5 := fun i =>
      if h1' : i.1 < #F_rem then (e_rem ⟨i.1, h1'⟩).1
      else if h2' : i.1 = #F_rem then na
      else cols_out ⟨i.1 - (#F_rem + 1), by have hi := i.2; omega⟩
    have hcols_nC : ∀ i, cols i ∉ C_pre := fun i hi => by
      have hteq : cols i = ca := mem_singleton.mp hi
      dsimp only [cols] at hteq
      split_ifs at hteq with h1' h2'
      · exact (mem_erase.mp (mem_erase.mp (e_rem ⟨i.1, h1'⟩).2).2).1 hteq
      · exact hne.symm hteq
      · exact hco_nF _ (hteq.symm ▸ hca)
    have hcols_inj : Injective cols := by
      intro t1 t2 hEq
      dsimp only [cols] at hEq
      by_cases h1' : t1.1 < #F_rem
      · rw [dif_pos h1'] at hEq
        by_cases h2' : t2.1 < #F_rem
        · rw [dif_pos h2'] at hEq
          exact Fin.ext (by simpa using congr_arg Fin.val (e_rem.injective (Subtype.ext hEq)))
        · rw [dif_neg h2'] at hEq
          by_cases h2e : t2.1 = #F_rem
          · rw [dif_pos h2e] at hEq; exact absurd hEq (mem_erase.mp (e_rem ⟨t1.1, h1'⟩).2).1
          · rw [dif_neg h2e] at hEq
            exact absurd (hEq ▸ (mem_erase.mp (mem_erase.mp (e_rem ⟨t1.1, h1'⟩).2).2).2) (hco_nF _)
      · rw [dif_neg h1'] at hEq
        by_cases h1e : t1.1 = #F_rem
        · rw [dif_pos h1e] at hEq
          by_cases h2' : t2.1 < #F_rem
          · rw [dif_pos h2'] at hEq; exact absurd hEq.symm (mem_erase.mp (e_rem ⟨t2.1, h2'⟩).2).1
          · rw [dif_neg h2'] at hEq
            by_cases h2e : t2.1 = #F_rem
            · exact Fin.ext (by omega)
            · rw [dif_neg h2e] at hEq; exact absurd (hEq ▸ hna) (hco_nF _)
        · rw [dif_neg h1e] at hEq
          by_cases h2' : t2.1 < #F_rem
          · rw [dif_pos h2'] at hEq
            exact absurd (hEq.symm ▸ (mem_erase.mp (mem_erase.mp (e_rem ⟨t2.1, h2'⟩).2).2).2) (hco_nF _)
          · rw [dif_neg h2'] at hEq
            by_cases h2e : t2.1 = #F_rem
            · rw [dif_pos h2e] at hEq; exact absurd (hEq.symm ▸ hna) (hco_nF _)
            · rw [dif_neg h2e] at hEq
              have hv := congr_arg Fin.val (hco_inj hEq); dsimp only at hv; exact Fin.ext (by omega)
    exact h4 L v0 sOf bOf b5a b5b hbal_sz hlin hcov hL12 hd5 hbal_sb hb5a_mem hb5b_mem hb5_disj
      hb5a_nv0 hb5b_nv0 hsOf_inj hbOf_inj hMcore' t M M0 S' C_pre cols
      hOA ht_le2 hM_sub_K' hMdis (by rw [hC_card]) (hM0sub.trans (filter_subset _ _)) hM0dis
      (fun c hc e he => (mem_singleton.mp hc) ▸ (mem_filter.mp (hM0sub he)).2)
      (fun v => ⟨fun c hc => mem_sdiff.mpr ⟨mem_univ _, fun hcC => by
          have hcca : c = ca := mem_singleton.mp hcC
          rw [hcca] at hc
          have hvca : ca ∈ S v := hS'_sub_S v hc
          have hvM : v ∈ M0.biUnion id := hM0cov v hvca
          dsimp only [S'] at hc; rw [if_pos hvM] at hc
          have hdc : dropC v = ca := by dsimp only [dropC]; rw [if_pos hvca]
          rw [hdc] at hc; exact (mem_erase.mp hc).1 rfl⟩,
        by
          have hCne : C_pre ≠ ∅ := nonempty_iff_ne_empty.mp ⟨ca, mem_singleton_self _⟩
          by_cases hvM : v ∈ M0.biUnion id
          · rw [if_pos ⟨hCne, hvM⟩, ← (hSok v).1]; dsimp only [S']; rw [if_pos hvM]
            by_cases hne_v : (S v).Nonempty
            · exact card_erase_of_mem (hdrop_mem v hne_v hvM)
            · rw [not_nonempty_iff_eq_empty] at hne_v; simp [hne_v]
          · rw [if_neg (fun h => hvM h.2), Nat.sub_zero, ← (hSok v).1]; dsimp only [S']; rw [if_neg hvM],
        fun c hc => (hSok v).2 c (hS'_sub_S v hc)⟩)
      (fun c _ => (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, hS'_sub_S v (mem_filter.mp hv).2⟩).trans (hSld c))
      hcols_inj hcols_nC
      (fun i hi => by
        have hA'_eq : univ.filter (cols i ∈ S' ·) = univ.filter (cols i ∈ S ·) :=
          eq_of_subset_of_card_le (fun v hv => mem_filter.mpr ⟨mem_univ _, hS'_sub_S v (mem_filter.mp hv).2⟩)
            (by dsimp only at hi; rw [hi]; exact hSld (cols i))
        have hA_3 : #(univ.filter (cols i ∈ S ·)) = 3 := by dsimp only at hi; rw [← hA'_eq]; exact hi
        dsimp only [cols] at hA'_eq hA_3 ⊢
        split_ifs at hA'_eq hA_3 ⊢ with h1' h2'
        · set c := (e_rem ⟨i.1, h1'⟩).1
          have hc_Frem : c ∈ F_rem := (e_rem ⟨i.1, h1'⟩).2
          have hc_ne_na : c ≠ na := (mem_erase.mp hc_Frem).1
          have hc_F : c ∈ F := (mem_erase.mp (mem_erase.mp hc_Frem).2).2
          obtain ⟨v, hvc, hvna⟩ := hF_clq c hc_F na hna hc_ne_na
          have hvc_f : v ∈ univ.filter (c ∈ S' ·) := hA'_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, hvc⟩
          have hvc' : c ∈ S' v := (mem_filter.mp hvc_f).2
          have hvna' : na ∈ S' v := by
            dsimp only [S']; split_ifs with hvM
            · refine mem_erase.mpr ⟨?_, hvna⟩
              dsimp only [dropC]; split_ifs with hca_v hsubF hsubF2
              · exact hne.symm
              · exact (mem_erase.mp (Classical.choose_spec hsubF.1)).1.symm
              · exfalso; exact hsubF ⟨⟨c, mem_erase.mpr ⟨hc_ne_na, hvc⟩⟩, hFclosed c hc_F v hvc⟩
              · exfalso; exact hsubF2 (hFclosed c hc_F v hvc)
            · exact hvna
          let t_na : Fin (5 - #C_pre) := ⟨#F_rem, by omega⟩
          have ht_na_eq : cols t_na = na := by dsimp only [cols, t_na]; rw [dif_neg (Nat.lt_irrefl _), dif_pos rfl]
          exact ⟨v, hvc', Or.inr (Or.inr ⟨t_na, Fin.lt_def.mpr h1', by change cols t_na ∈ S' v; rw [ht_na_eq]; exact hvna'⟩)⟩
        · have hza_f : za ∈ univ.filter (na ∈ S' ·) := hA'_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, hza_na⟩
          exact ⟨za, (mem_filter.mp hza_f).2, Or.inr (Or.inl ⟨nonempty_iff_ne_empty.mp ⟨ca, mem_singleton_self _⟩, {za, x_brk}, hzx_M0,
            mem_insert_self _ _, Finset.not_disjoint_iff.mpr ⟨x_brk, mem_insert_of_mem (mem_singleton_self _),
              (mem_sdiff.mp hx_brk).1⟩⟩)⟩
        · let t0 : Fin (5 - #F) := ⟨i.1 - (#F_rem + 1), by omega⟩
          change #(univ.filter (cols_out t0 ∈ S ·)) = 3 at hA_3
          obtain ⟨v, hvc, hor⟩ := hco_good t0 hA_3
          have hvc_f : v ∈ univ.filter (cols_out t0 ∈ S' ·) := hA'_eq.symm ▸ mem_filter.mpr ⟨mem_univ _, hvc⟩
          have hvc' : cols_out t0 ∈ S' v := (mem_filter.mp hvc_f).2
          rcases hor with hnw | ⟨t0', hlt0, hvt0'⟩
          · exact ⟨v, hvc', Or.inl hnw⟩
          · have hvt0'_S' : cols_out t0' ∈ S' v := by
              dsimp only [S']; split_ifs with hvM
              · refine mem_erase.mpr ⟨?_, hvt0'⟩
                have hvnca : ca ∉ S v := fun h => hco_nF t0 (hFclosed ca hca v h hvc)
                have hnF : ¬ S v ⊆ F := fun h => hco_nF t0 (h hvc)
                dsimp only [dropC]; rw [if_neg hvnca, dif_neg (fun h => hnF h.2), if_neg hnF]
                have hT_ne : (univ.filter fun u : Fin (5 - #F) => cols_out u ∈ S v).Nonempty :=
                  ⟨t0, mem_filter.mpr ⟨mem_univ _, hvc⟩⟩
                dsimp only [minOut]; rw [dif_pos hT_ne]
                intro hEq
                have ht_eq := hco_inj hEq
                have hmin := (Classical.choose_spec (exists_min_image _ (fun u : Fin (5 - #F) => u.1) hT_ne)).2
                  t0 (mem_filter.mpr ⟨mem_univ _, hvc⟩)
                rw [← ht_eq] at hmin; omega
              · exact hvt0'
            let j : Fin (5 - #C_pre) := ⟨t0'.1 + #F_rem + 1, by omega⟩
            have hj_eq : cols j = cols_out t0' := by
              dsimp only [cols, j]; rw [dif_neg (by omega), dif_neg (by omega)]
              congr 1; exact Fin.ext (by dsimp only; omega)
            exact ⟨v, hvc', Or.inr (Or.inr ⟨j, Fin.lt_def.mpr (by dsimp only [j, t0] at hlt0 ⊢; omega),
              by change cols j ∈ S' v; rw [hj_eq]; exact hvt0'_S'⟩)⟩)

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
