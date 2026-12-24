import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Split of Bal6 |F| >= 2 into q = 5, q <= 2, R1+clique, and breaker existence. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1

open Finset Function
open scoped Classical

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
2 ≤ #F → (∀ c ∈ F, ld S c = 3 ∧ ∀ v, c ∈ S v → wk v c ∧ S v ⊆ F) → (∀ c, ld S c = 3) → False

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
2 ≤ #F → (∀ c ∈ F, ld S c = 3 ∧ ∀ v, c ∈ S v → wk v c ∧ S v ⊆ F) → #(univ.filter (ld S · = 3)) ≤ 2 → False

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
∀ (t : E) (M : Finset E) (S : P) (F : Finset (Fin 5)) (cl : Fin 5),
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
2 ≤ #F → (∀ c ∈ F, ld S c = 3 ∧ ∀ v, c ∈ S v → wk v c ∧ S v ⊆ F) → ld S cl ≤ 2 →
(∀ c ∈ F, ∀ v, c ∈ S v → v ∈ U cl ∨ wk v cl) ∧ ∀ c ∈ F, ∀ e ∈ F, c ≠ e → ∃ v, c ∈ S v ∧ e ∈ S v

def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))) v0 (s b : Fin 5 → _) a5 b5,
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
∀ (t : E) (M : Finset E) (S : P) (F : Finset (Fin 5)) (cl : Fin 5),
let K := (L.filter (#· = 2)).filter (· ⊆ univ \ (a5 ∪ b5))
let sc (N : Finset E) := let I := N.biUnion id; 1000 * #(W.filter (d · ≤ 1) ∩ I) + 100 * #((A ∩ W) ∩ I) + 10 * #N + if v0 ∈ I then 1 else 0
let V := M.biUnion id
let nd v := if v ∈ A then 6 - 2 * d v - (if v ∈ t then 1 else 0) - (if v ∈ V then 1 else 0) else 0
let wk v c := v ∉ U c ∧ (v ∈ VS → v ∉ t) ∧ (∀ w ∈ (U c).erase v0, w ≠ v → ¬ ∃ e ∈ T, v ∈ e ∧ w ∈ e) ∧ ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (U c)
O ∩ A ⊆ t → M ⊆ K → dis M → (∀ N, N ⊆ K → dis N → sc N ≤ sc M) → (∀ v, #(S v) = nd v) →
2 ≤ #F → cl ∉ F → (∀ c ∈ F, #(univ.filter (c ∈ S ·)) = 3 ∧ ∀ v, c ∈ S v → wk v c ∧ S v ⊆ F ∧ (v ∈ U cl ∨ wk v cl)) →
(∀ c ∈ F, ∀ e ∈ F, c ≠ e → ∃ v, c ∈ S v ∧ e ∈ S v) →
∃ ca ∈ F, ∃ na ∈ F, ca ≠ na ∧ ∃ z, ca ∈ S z ∧ na ∈ S z ∧
 ∃ M0 ⊆ ((L \ M).filter (#· = 2)).filter (Disjoint · (U ca)),
  dis M0 ∧ (∀ v, ca ∈ S v → v ∈ M0.biUnion id) ∧ ∃ x ∈ U na \ U ca, {z, x} ∈ M0

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F _K _sc _V _nd _wk _ld _ok _En _G
    htA hOA ht_card hMK hMdis hMmax hSok hSld hSlex hFge2 hFprop
  let Q := univ.filter fun c : Fin 5 => #(univ.filter (c ∈ S ·)) = 3
  by_cases hQ5 : #Q = 5
  · have hQ_u : Q = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, hQ5])
    exact False.elim (h1 L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
      t M S F htA hOA ht_card hMK hMdis hMmax hSok hSld hSlex hFge2 hFprop
      (fun c => by have hcQ : c ∈ Q := hQ_u.symm ▸ mem_univ c; exact (mem_filter.mp hcQ).2))
  by_cases hQ2 : #Q ≤ 2
  · exact False.elim (h2 L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
      t M S F htA hOA ht_card hMK hMdis hMmax hSok hSld hSlex hFge2 hFprop hQ2)
  have hQ_lt5 : #Q < 5 := by
    have := (card_le_card (subset_univ Q)).trans (by simp : #(univ : Finset (Fin 5)) ≤ 5); omega
  have hcomp_pos : 0 < #(univ \ Q) := by
    have hsp := card_sdiff_add_card_eq_card (subset_univ Q)
    rw [card_univ, Fintype.card_fin] at hsp; omega
  obtain ⟨cl, hcl_mem⟩ := card_pos.mp hcomp_pos
  have hcl_nQ : cl ∉ Q := (mem_sdiff.mp hcl_mem).2
  have hcl_nF : cl ∉ F := fun h => hcl_nQ (mem_filter.mpr ⟨mem_univ _, (hFprop cl h).1⟩)
  have hcl_le2 : #(univ.filter (cl ∈ S ·)) ≤ 2 := by
    have hle : #(univ.filter (cl ∈ S ·)) ≤ 3 := hSld cl
    have hne : #(univ.filter (cl ∈ S ·)) ≠ 3 := fun h => hcl_nQ (mem_filter.mpr ⟨mem_univ _, h⟩)
    omega
  obtain ⟨hR1, hclq⟩ := h3 L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F cl htA hOA ht_card hMK hMdis hMmax hSok hSld hSlex hFge2 hFprop hcl_le2
  refine ⟨hclq, h4 L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F cl hOA hMK hMdis hMmax (fun v => (hSok v).1) hFge2 hcl_nF
    (fun c hc => ⟨(hFprop c hc).1, fun v hvc => ⟨((hFprop c hc).2 v hvc).1, ((hFprop c hc).2 v hvc).2, hR1 c hc v hvc⟩⟩)
    hclq⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
