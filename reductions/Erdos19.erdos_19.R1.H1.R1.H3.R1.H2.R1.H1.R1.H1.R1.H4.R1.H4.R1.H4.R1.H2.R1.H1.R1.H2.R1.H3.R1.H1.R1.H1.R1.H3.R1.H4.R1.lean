import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Split of Bal6 breaker existence into break-or-P3, |F| = 2, and |F| >= 3. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1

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
O ∩ A ⊆ t → M ⊆ K → dis M → (∀ N, N ⊆ K → dis N → sc N ≤ sc M) → (∀ v, #(S v) = nd v) →
(∀ c ∈ F, #(univ.filter (c ∈ S ·)) = 3 ∧ ∀ v, c ∈ S v → wk v c) →
∀ ca ∈ F, ∀ na ∈ F, ca ≠ na → ∀ z, ca ∈ S z → na ∈ S z →
(∃ M0 ⊆ ((L \ M).filter (#· = 2)).filter (Disjoint · (U ca)),
  dis M0 ∧ (∀ v, ca ∈ S v → v ∈ M0.biUnion id) ∧ ∃ x ∈ U na \ U ca, {z, x} ∈ M0) ∨
(∃ p q, z ≠ p ∧ z ≠ q ∧ p ≠ q ∧ univ.filter (ca ∈ S ·) = {z, p, q} ∧
 let F0 := ((L \ M).filter (#· = 2)).filter (Disjoint · (U ca))
 let X := U na \ U ca
 {p, q} ∉ F0 ∧ p ∉ X ∧ q ∉ X ∧ #X = 2 ∧
 ∀ y, y ≠ z → y ∉ X → {p, y} ∉ F0 ∧ {q, y} ∉ F0)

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
∀ (t : E) (M : Finset E) (S : P) (F : Finset (Fin 5)) (cl : Fin 5),
let K := (L.filter (#· = 2)).filter (· ⊆ univ \ (a5 ∪ b5))
let sc (N : Finset E) := let I := N.biUnion id; 1000 * #(W.filter (d · ≤ 1) ∩ I) + 100 * #((A ∩ W) ∩ I) + 10 * #N + if v0 ∈ I then 1 else 0
let V := M.biUnion id
let nd v := if v ∈ A then 6 - 2 * d v - (if v ∈ t then 1 else 0) - (if v ∈ V then 1 else 0) else 0
let wk v c := v ∉ U c ∧ (v ∈ VS → v ∉ t) ∧ (∀ w ∈ (U c).erase v0, w ≠ v → ¬ ∃ e ∈ T, v ∈ e ∧ w ∈ e) ∧ ¬ ∃ e ∈ M, v ∈ e ∧ ¬ Disjoint e (U c)
O ∩ A ⊆ t → M ⊆ K → dis M → (∀ N, N ⊆ K → dis N → sc N ≤ sc M) → (∀ v, #(S v) = nd v) →
#F = 2 → cl ∉ F → (∀ c ∈ F, #(univ.filter (c ∈ S ·)) = 3 ∧ ∀ v, c ∈ S v → wk v c ∧ S v ⊆ F ∧ (v ∈ U cl ∨ wk v cl)) →
(∀ c ∈ F, ∀ e ∈ F, c ≠ e → ∃ z, c ∈ S z ∧ e ∈ S z ∧ ∃ p q, z ≠ p ∧ z ≠ q ∧ p ≠ q ∧ univ.filter (c ∈ S ·) = {z, p, q} ∧
 let F0 := ((L \ M).filter (#· = 2)).filter (Disjoint · (U c))
 let X := U e \ U c
 {p, q} ∉ F0 ∧ p ∉ X ∧ q ∉ X ∧ #X = 2 ∧
 ∀ y, y ≠ z → y ∉ X → {p, y} ∉ F0 ∧ {q, y} ∉ F0) → False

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
O ∩ A ⊆ t → M ⊆ K → dis M → (∀ N, N ⊆ K → dis N → sc N ≤ sc M) → (∀ v, #(S v) = nd v) →
3 ≤ #F → cl ∉ F → (∀ c ∈ F, #(univ.filter (c ∈ S ·)) = 3 ∧ ∀ v, c ∈ S v → wk v c ∧ S v ⊆ F ∧ (v ∈ U cl ∨ wk v cl)) →
(∀ c ∈ F, ∀ e ∈ F, c ≠ e → ∃ z, c ∈ S z ∧ e ∈ S z ∧ ∃ p q, z ≠ p ∧ z ≠ q ∧ p ≠ q ∧ univ.filter (c ∈ S ·) = {z, p, q} ∧
 let F0 := ((L \ M).filter (#· = 2)).filter (Disjoint · (U c))
 let X := U e \ U c
 {p, q} ∉ F0 ∧ p ∉ X ∧ q ∉ X ∧ #X = 2 ∧
 ∀ y, y ≠ z → y ∉ X → {p, y} ∉ F0 ∧ {q, y} ∉ F0) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 h3 L v0 s b a5 b5 _E _P _T _d _U _VS _O _W _A _dis
    hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
    t M S F cl _K _sc _V _nd _wk
    hOA hMK hMdis hMmax hScard hFge2 hcl_nF hFprop hFclq
  by_contra hno
  have hP3 : ∀ c ∈ F, ∀ e ∈ F, c ≠ e →
      ∃ z, c ∈ S z ∧ e ∈ S z ∧ ∃ p q, z ≠ p ∧ z ≠ q ∧ p ≠ q ∧ univ.filter (c ∈ S ·) = {z, p, q} ∧
        let E := ((L \ M).filter (#· = 2)).filter (Disjoint · (s c ∪ b c))
        let X := (s e ∪ b e) \ (s c ∪ b c)
        {p, q} ∉ E ∧ p ∉ X ∧ q ∉ X ∧ #X = 2 ∧
        ∀ y, y ≠ z → y ∉ X → {p, y} ∉ E ∧ {q, y} ∉ E := by
    intro c hc e he hce
    obtain ⟨z, hzc, hze⟩ := hFclq c hc e he hce
    rcases h1 L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
      t M S F hOA hMK hMdis hMmax hScard (fun x hx => ⟨(hFprop x hx).1, fun v hv => ((hFprop x hx).2 v hv).1⟩)
      c hc e he hce z hzc hze with hbrk | hP3z
    · exact False.elim (hno ⟨c, hc, e, he, hce, z, hzc, hze, hbrk⟩)
    · exact ⟨z, hzc, hze, hP3z⟩
  by_cases hF2 : #F = 2
  · exact h2 L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
      t M S F cl hOA hMK hMdis hMmax hScard hF2 hcl_nF hFprop hP3
  · exact h3 L v0 s b a5 b5 hsz hlin hcov hL12 hd5 hsb ha5 hb5 hd5ab hva5 hvb5 hsj hbj
      t M S F cl hOA hMK hMdis hMmax hScard (by omega) hcl_nF hFprop hP3

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
