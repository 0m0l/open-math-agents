import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H4.R1` (`n = 13`, `n_4 = 2`, `Δ = 6`, `|L_3| = 13`, `¬C2`, `OptA`)

Reduces the `OptA` leaf (`|T| = 7`, `¬C2`, `n_4 = 2`) via the `D6Star` engine,
lexicographically optimal `Fin 6` schedule, and `k = 7` dynamic-future precover
to three abstract `Fin 6` back-peeling subgoals:
- `H1`: `|U| ∈ {1, 2, 5, 6}`;
- `H2`: `|U| = 4`;
- `H3`: `|U| = 3`.
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1

open Finset BigOperators
open scoped Classical

/-- `H1`: Abstract `OptA` back-peeling on `Fin 6` for `|U| ∈ {1, 2, 5, 6}`. -/
def H1 : Prop := ∀ (P O : Finset (Fin 13)) (s : Fin 13) (d q : Fin 13 → ℕ) (b : Fin 6 → ℕ)
  (F S : Fin 13 → Finset (Fin 6)) (h : Fin 13 → Fin 6 → ℕ) (co : Fin 13 → Fin 6) (cb : Fin 13 → Option (Fin 6)),
  let A c := P.filter (c ∈ S ·); let L c := #(A c) + b c; let sd := ∑ v ∈ P, d v; let sq := ∑ v ∈ P, q v
  s ∈ P → O ⊆ P.erase s → #O ≤ 2 → (#P ≤ 5 → #O ≤ 1) → #(P \ O) ≤ 4 → #P ≤ 6 →
  (#P = 4 → 1 ≤ sd) → (#P = 5 → 3 ≤ sd ∧ 7 ≤ 2*sd + sq) → (#P = 6 → 5 ≤ sd ∧ 1 ≤ sq ∧ 12 ≤ 2*sd + sq) →
  (∀ v ∈ P, d v ≤ 1 ∧ q v ≤ d v ∧ 4 - 2*d v - q v ≤ 4 - 2*d s - q s ∧ F v = (cb v).elim {co v} ({co v, ·}) ∧ 2*d v + q v ≤ #(univ.filter (h v · = 1))) →
  (∀ v ∈ O, d v = 1) → #(O.filter (q · = 0)) ≤ 1 →
  (∀ v, #(S v) = (if v ∈ P then if v ∈ O then 3 - q v else 4 - 2*d v - q v - if v = s then 1 else 0 else 0) ∧ Disjoint (S v) (F v)) →
  (∀ c, (b c = 5 ∨ b c = 6) ∧ L c ≤ 8 ∧ #(P.filter (co · = c)) ≤ 2 ∧ #(P.filter (cb · = some c)) ≤ b c - 2) →
  #(univ.filter (b · = 6)) = 2 → #(P.filter fun v => d v = 1 ∧ cb v = none) ≤ 1 →
  (∀ v ∈ P, d v = 1 → cb v = none → v ∈ O ∧ q v = 0) →
  (∀ v ∈ P, ∀ c, cb v = some c → d v = 1 ∧ c ≠ co v ∧ (q v = 1 ↔ b c = 6)) →
  (∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ c, cb u = some c → cb v = some c → co u ≠ co v) →
  (∀ v c, h v c ≤ 1 ∧ (h v c = 1 → d v = 1 ∧ c ∉ F v)) →
  (∀ v ∈ P, ∀ x ∈ S v, ∀ y, y ∉ S v → y ∉ F v → L x ≤ L y + 1) →
  (∀ v ∈ P, v ≠ s → ∀ x ∈ S v, h v x = 0 → ∀ y, y ∉ S v → h v y = 1 → L x ≤ L y ∧ (y ∈ S s → x ∈ S s ∨ x ∈ F s)) →
  (∀ u ∈ O, ∀ v ∈ O, u ≠ v → ∀ x ∈ S u, x ∈ S v → ∀ y, y ∉ S u → y ∉ S v → y ∉ F u → h u x ≤ h u y → L x ≤ L y ∧ (y ∈ S s → x ∈ S s ∨ x ∈ F s)) →
  (∀ u ∈ O, ∀ w ∈ P \ O, ∀ x ∈ S u, h u x = 0 → ∀ y ∈ S w, y ∉ S u → h u y = 1 → x ∈ S w ∨ x ∈ F w) →
  ∀ U : Finset (Fin 6), (#U = 1 ∨ #U = 2 ∨ #U = 5 ∨ #U = 6) → (∀ c ∈ U, ∃ k, #((A c).filter fun v => 10 - 2*d v - q v - b c + h v c - min #((U.erase c).filter (· ∉ F v)) (#(S v ∩ U) - 1) ≤ k) > k) → False

/-- `H2`: Abstract `OptA` back-peeling on `Fin 6` for `|U| = 4`. -/
def H2 : Prop := ∀ (P O : Finset (Fin 13)) (s : Fin 13) (d q : Fin 13 → ℕ) (b : Fin 6 → ℕ)
  (F S : Fin 13 → Finset (Fin 6)) (h : Fin 13 → Fin 6 → ℕ) (co : Fin 13 → Fin 6) (cb : Fin 13 → Option (Fin 6)),
  let A c := P.filter (c ∈ S ·); let L c := #(A c) + b c; let sd := ∑ v ∈ P, d v; let sq := ∑ v ∈ P, q v
  s ∈ P → O ⊆ P.erase s → #O ≤ 2 → (#P ≤ 5 → #O ≤ 1) → #(P \ O) ≤ 4 → #P ≤ 6 →
  (#P = 4 → 1 ≤ sd) → (#P = 5 → 3 ≤ sd ∧ 7 ≤ 2*sd + sq) → (#P = 6 → 5 ≤ sd ∧ 1 ≤ sq ∧ 12 ≤ 2*sd + sq) →
  (∀ v ∈ P, d v ≤ 1 ∧ q v ≤ d v ∧ 4 - 2*d v - q v ≤ 4 - 2*d s - q s ∧ F v = (cb v).elim {co v} ({co v, ·}) ∧ 2*d v + q v ≤ #(univ.filter (h v · = 1))) →
  (∀ v ∈ O, d v = 1) → #(O.filter (q · = 0)) ≤ 1 →
  (∀ v, #(S v) = (if v ∈ P then if v ∈ O then 3 - q v else 4 - 2*d v - q v - if v = s then 1 else 0 else 0) ∧ Disjoint (S v) (F v)) →
  (∀ c, (b c = 5 ∨ b c = 6) ∧ L c ≤ 8 ∧ #(P.filter (co · = c)) ≤ 2 ∧ #(P.filter (cb · = some c)) ≤ b c - 2) →
  #(univ.filter (b · = 6)) = 2 → #(P.filter fun v => d v = 1 ∧ cb v = none) ≤ 1 →
  (∀ v ∈ P, d v = 1 → cb v = none → v ∈ O ∧ q v = 0) →
  (∀ v ∈ P, ∀ c, cb v = some c → d v = 1 ∧ c ≠ co v ∧ (q v = 1 ↔ b c = 6)) →
  (∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ c, cb u = some c → cb v = some c → co u ≠ co v) →
  (∀ v c, h v c ≤ 1 ∧ (h v c = 1 → d v = 1 ∧ c ∉ F v)) →
  (∀ v ∈ P, ∀ x ∈ S v, ∀ y, y ∉ S v → y ∉ F v → L x ≤ L y + 1) →
  (∀ v ∈ P, v ≠ s → ∀ x ∈ S v, h v x = 0 → ∀ y, y ∉ S v → h v y = 1 → L x ≤ L y ∧ (y ∈ S s → x ∈ S s ∨ x ∈ F s)) →
  (∀ u ∈ O, ∀ v ∈ O, u ≠ v → ∀ x ∈ S u, x ∈ S v → ∀ y, y ∉ S u → y ∉ S v → y ∉ F u → h u x ≤ h u y → L x ≤ L y ∧ (y ∈ S s → x ∈ S s ∨ x ∈ F s)) →
  (∀ u ∈ O, ∀ w ∈ P \ O, ∀ x ∈ S u, h u x = 0 → ∀ y ∈ S w, y ∉ S u → h u y = 1 → x ∈ S w ∨ x ∈ F w) →
  ∀ U : Finset (Fin 6), #U = 4 → (∀ c ∈ U, ∃ k, #((A c).filter fun v => 10 - 2*d v - q v - b c + h v c - min #((U.erase c).filter (· ∉ F v)) (#(S v ∩ U) - 1) ≤ k) > k) → False

/-- `H3`: Abstract `OptA` back-peeling on `Fin 6` for `|U| = 3`. -/
def H3 : Prop := ∀ (P O : Finset (Fin 13)) (s : Fin 13) (d q : Fin 13 → ℕ) (b : Fin 6 → ℕ)
  (F S : Fin 13 → Finset (Fin 6)) (h : Fin 13 → Fin 6 → ℕ) (co : Fin 13 → Fin 6) (cb : Fin 13 → Option (Fin 6)),
  let A c := P.filter (c ∈ S ·); let L c := #(A c) + b c; let sd := ∑ v ∈ P, d v; let sq := ∑ v ∈ P, q v
  s ∈ P → O ⊆ P.erase s → #O ≤ 2 → (#P ≤ 5 → #O ≤ 1) → #(P \ O) ≤ 4 → #P ≤ 6 →
  (#P = 4 → 1 ≤ sd) → (#P = 5 → 3 ≤ sd ∧ 7 ≤ 2*sd + sq) → (#P = 6 → 5 ≤ sd ∧ 1 ≤ sq ∧ 12 ≤ 2*sd + sq) →
  (∀ v ∈ P, d v ≤ 1 ∧ q v ≤ d v ∧ 4 - 2*d v - q v ≤ 4 - 2*d s - q s ∧ F v = (cb v).elim {co v} ({co v, ·}) ∧ 2*d v + q v ≤ #(univ.filter (h v · = 1))) →
  (∀ v ∈ O, d v = 1) → #(O.filter (q · = 0)) ≤ 1 →
  (∀ v, #(S v) = (if v ∈ P then if v ∈ O then 3 - q v else 4 - 2*d v - q v - if v = s then 1 else 0 else 0) ∧ Disjoint (S v) (F v)) →
  (∀ c, (b c = 5 ∨ b c = 6) ∧ L c ≤ 8 ∧ #(P.filter (co · = c)) ≤ 2 ∧ #(P.filter (cb · = some c)) ≤ b c - 2) →
  #(univ.filter (b · = 6)) = 2 → #(P.filter fun v => d v = 1 ∧ cb v = none) ≤ 1 →
  (∀ v ∈ P, d v = 1 → cb v = none → v ∈ O ∧ q v = 0) →
  (∀ v ∈ P, ∀ c, cb v = some c → d v = 1 ∧ c ≠ co v ∧ (q v = 1 ↔ b c = 6)) →
  (∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ c, cb u = some c → cb v = some c → co u ≠ co v) →
  (∀ v c, h v c ≤ 1 ∧ (h v c = 1 → d v = 1 ∧ c ∉ F v)) →
  (∀ v ∈ P, ∀ x ∈ S v, ∀ y, y ∉ S v → y ∉ F v → L x ≤ L y + 1) →
  (∀ v ∈ P, v ≠ s → ∀ x ∈ S v, h v x = 0 → ∀ y, y ∉ S v → h v y = 1 → L x ≤ L y ∧ (y ∈ S s → x ∈ S s ∨ x ∈ F s)) →
  (∀ u ∈ O, ∀ v ∈ O, u ≠ v → ∀ x ∈ S u, x ∈ S v → ∀ y, y ∉ S u → y ∉ S v → y ∉ F u → h u x ≤ h u y → L x ≤ L y ∧ (y ∈ S s → x ∈ S s ∨ x ∈ F s)) →
  (∀ u ∈ O, ∀ w ∈ P \ O, ∀ x ∈ S u, h u x = 0 → ∀ y ∈ S w, y ∉ S u → h u y = 1 → x ∈ S w ∨ x ∈ F w) →
  ∀ U : Finset (Fin 6), #U = 3 → (∀ c ∈ U, ∃ k, #((A c).filter fun v => 10 - 2*d v - q v - b c + h v c - min #((U.erase c).filter (· ∉ F v)) (#(S v ∩ U) - 1) ≤ k) > k) → False


/-
# Shared Engine for `n = 13`, `Δ_{L_3} = 6`, `n_4 ∈ {1, 2}`
-/

namespace E19D6N4Engine

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- General pair-degree upper bound: `d_2(v) + 2 d_{L_3}(v) ≤ 12` for any linear space on `Fin 13`. -/
private lemma deg_le_12_any (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : 2 * B3.card ≤ ∑ b ∈ B3, (b.erase v).card := by
    calc 2 * B3.card = ∑ _b ∈ B3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ B3, (b.erase v).card := sum_le_sum fun b hb => by
            have h3 := (mem_filter.mp (mem_filter.mp hb).1).2
            rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
  change B2.card + 2 * B3.card ≤ 12; omega

/-- Exact pair-degree identity when all blocks have size at most 4:
`d_2(v) + 2 d_{L_3}(v) + d_4(v) = 12`. -/
private lemma deg_eq_12_le4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  let B4 := (L.filter fun b => b.card = 4).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + B4.card := by
    have hstep : ∑ b ∈ B3, (b.erase v).card = ∑ b ∈ B3, (2 + if b.card = 4 then 1 else 0) :=
      sum_congr rfl fun b hb => by
        have hge := (mem_filter.mp (mem_filter.mp hb).1).2
        have hle := hb4 b (mem_filter.mp (mem_filter.mp hb).1).1
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        split_ifs <;> omega
    rw [hstep, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext b; simp only [B3, B4, mem_filter]
    constructor
    · rintro ⟨⟨⟨hbL, _⟩, hvb⟩, hc4⟩; exact ⟨⟨hbL, hc4⟩, hvb⟩
    · rintro ⟨⟨hbL, hc4⟩, hvb⟩; exact ⟨⟨⟨hbL, by omega⟩, hvb⟩, hc4⟩
  change B2.card + 2 * B3.card + B4.card = 12; omega

/-- Star structure for `Δ_{L_3} = 6` (works for any `n_4`; all 6 star blocks must be triples!). -/
private structure D6Star (L : Finset Block13) where
  v0 : Fin 13
  starTri : Fin 6 → Block13
  colOf : Fin 13 → Fin 6
  hstar_mem : ∀ c : Fin 6, starTri c ∈ L.filter fun b => 3 ≤ b.card
  hstar_card : ∀ c : Fin 6, (starTri c).card = 3
  hstar_v0 : ∀ c : Fin 6, v0 ∈ starTri c
  hstar_inj : Function.Injective starTri
  hstar_all : ∀ b ∈ L.filter fun b => 3 ≤ b.card, v0 ∈ b → ∃ c : Fin 6, starTri c = b
  hcol_mem : ∀ v : Fin 13, v ≠ v0 → v ∈ starTri (colOf v)
  hcol_unique : ∀ v : Fin 13, v ≠ v0 → ∀ c : Fin 6, v ∈ starTri c → colOf v = c

private lemma build_D6Star (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (v0 : Fin 13)
    (hv0 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v0 ∈ b).card = 6) :
    ∃ H : D6Star L, H.v0 = v0 := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Star := L3.filter fun b => v0 ∈ b
  have hStar6 : Star.card = 6 := hv0
  let eqv : Fin 6 ≃ ↑Star := (Fintype.equivFinOfCardEq ((Fintype.card_coe Star).trans hStar6)).symm
  let starTri : Fin 6 → Block13 := fun c => (eqv c).1
  have hpw : (Star : Set Block13).PairwiseDisjoint (fun b => b.erase v0) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v0, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
      b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hsub_u : Star.biUnion (fun b => b.erase v0) ⊆ univ.erase v0 := fun x hx => by
    obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
  have hsum_le : ∑ b ∈ Star, (b.erase v0).card ≤ 12 := by
    have hc := card_le_card hsub_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin] at hc
    exact hc
  have hge2 : ∀ b ∈ Star, 2 ≤ (b.erase v0).card := fun b hb => by
    have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
    rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
  have heq2 : ∀ b ∈ Star, (b.erase v0).card = 2 := by
    intro b hb
    by_contra hne
    have hgt : 3 ≤ (b.erase v0).card := by have := hge2 b hb; omega
    have hsum_ge : 13 ≤ ∑ x ∈ Star, (x.erase v0).card := by
      rw [← add_sum_erase Star (fun x => (x.erase v0).card) hb]
      have hrest : 2 * (Star.erase b).card ≤ ∑ x ∈ Star.erase b, (x.erase v0).card := by
        calc 2 * (Star.erase b).card = ∑ _x ∈ Star.erase b, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ Star.erase b, (x.erase v0).card := sum_le_sum fun x hx => hge2 x (mem_of_mem_erase hx)
      rw [card_erase_of_mem hb, hStar6] at hrest; omega
    omega
  have hcard3 : ∀ b ∈ Star, b.card = 3 := fun b hb => by
    have h1 := heq2 b hb
    rw [card_erase_of_mem (mem_filter.mp hb).2] at h1
    have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  have hbi_eq : Star.biUnion (fun b => b.erase v0) = univ.erase v0 := by
    refine eq_of_subset_of_card_le hsub_u ?_
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin]
    have hsum12 : ∑ b ∈ Star, (b.erase v0).card = 12 := by
      calc _ = ∑ _b ∈ Star, 2 := sum_congr rfl fun b hb => heq2 b hb
        _ = 12 := by rw [sum_const, smul_eq_mul, hStar6]
    omega
  have hcov_v : ∀ v : Fin 13, v ≠ v0 → ∃ c : Fin 6, v ∈ starTri c := by
    intro v hne
    have hvmem : v ∈ Star.biUnion (fun b => b.erase v0) := hbi_eq.symm ▸ mem_erase.mpr ⟨hne, mem_univ v⟩
    obtain ⟨b, hbS, hvb⟩ := mem_biUnion.mp hvmem
    exact ⟨eqv.symm ⟨b, hbS⟩, by dsimp only [starTri]; rw [eqv.apply_symm_apply]; exact (mem_erase.mp hvb).2⟩
  let colOf : Fin 13 → Fin 6 := fun v => if h : v ≠ v0 then (hcov_v v h).choose else 0
  refine ⟨⟨v0, starTri, colOf,
    fun c => (mem_filter.mp (eqv c).2).1,
    fun c => hcard3 _ (eqv c).2,
    fun c => (mem_filter.mp (eqv c).2).2,
    fun c1 c2 h => eqv.injective (Subtype.ext h),
    fun b hbL3 hvb => ⟨eqv.symm ⟨b, mem_filter.mpr ⟨hbL3, hvb⟩⟩, by dsimp only [starTri]; rw [eqv.apply_symm_apply]⟩,
    fun v hv => by dsimp only [colOf]; rw [dif_pos hv]; exact (hcov_v v hv).choose_spec,
    fun v hv c hvc => by
      dsimp only [colOf]; rw [dif_pos hv]
      set c1 := (hcov_v v hv).choose
      have hvc1 : v ∈ starTri c1 := (hcov_v v hv).choose_spec
      by_contra hne
      have hst_ne : starTri c1 ≠ starTri c := fun h => hne (eqv.injective (Subtype.ext h))
      have hsub : ({v0, v} : Block13) ⊆ starTri c1 ∩ starTri c :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (eqv c1).2).2, (mem_filter.mp (eqv c).2).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvc1, hvc⟩))
      have hle := (card_le_card hsub).trans (hlin (starTri c1) (mem_filter.mp (mem_filter.mp (eqv c1).2).1).1
        (starTri c) (mem_filter.mp (mem_filter.mp (eqv c).2).1).1 hst_ne)
      rw [card_pair hv.symm] at hle; omega⟩, rfl⟩

/-- Set of star colors hit by a block `t ∉ Star`. -/
private def D6Star.hit {L : Finset Block13} (H : D6Star L) (t : Block13) : Finset (Fin 6) :=
  t.image H.colOf

/-- Set of star colors available (disjoint) for a block `t ∉ Star`. -/
private def D6Star.avail {L : Finset Block13} (H : D6Star L) (t : Block13) : Finset (Fin 6) :=
  Finset.univ \ H.hit t

private lemma D6Star.hit_mem_iff {L : Finset Block13} (H : D6Star L)
    (t : Block13) (hv0t : H.v0 ∉ t) (c : Fin 6) :
    c ∈ H.hit t ↔ (t ∩ H.starTri c).Nonempty := by
  constructor
  · intro hc
    obtain ⟨x, hxt, rfl⟩ := mem_image.mp hc
    exact ⟨x, mem_inter.mpr ⟨hxt, H.hcol_mem x (fun h => hv0t (h ▸ hxt))⟩⟩
  · rintro ⟨x, hx⟩
    have hxt := (mem_inter.mp hx).1
    have hxs := (mem_inter.mp hx).2
    have hne : x ≠ H.v0 := fun h => hv0t (h ▸ hxt)
    exact mem_image.mpr ⟨x, hxt, H.hcol_unique x hne c hxs⟩

private lemma D6Star.avail_iff_disjoint {L : Finset Block13} (H : D6Star L)
    (t : Block13) (hv0t : H.v0 ∉ t) (c : Fin 6) :
    c ∈ H.avail t ↔ Disjoint t (H.starTri c) := by
  simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, H.hit_mem_iff t hv0t c,
    not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]

private lemma D6Star.hit_card_eq {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (t : Block13) (htT : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.hit t).card = t.card := by
  have htL : t ∈ L := (mem_filter.mp (mem_filter.mp htT).1).1
  have hv0t : H.v0 ∉ t := (mem_filter.mp htT).2
  refine card_image_of_injOn fun x hx y hy hxy => ?_
  by_contra hne
  have hxne : x ≠ H.v0 := fun h => hv0t (h ▸ mem_coe.mp hx)
  have hyne : y ≠ H.v0 := fun h => hv0t (h ▸ mem_coe.mp hy)
  let c := H.colOf x
  have hxs : x ∈ H.starTri c := H.hcol_mem x hxne
  have hys : y ∈ H.starTri c := by
    have h1 := H.hcol_mem y hyne; rwa [← hxy] at h1
  have hts : t ≠ H.starTri c := fun h => hv0t (h ▸ H.hstar_v0 c)
  have hsub : ({x, y} : Block13) ⊆ t ∩ H.starTri c :=
    insert_subset (mem_inter.mpr ⟨mem_coe.mp hx, hxs⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_coe.mp hy, hys⟩))
  have hle := (card_le_card hsub).trans (hlin t htL (H.starTri c) (mem_filter.mp (H.hstar_mem c)).1 hts)
  rw [card_pair hne] at hle; omega

private lemma D6Star.avail_card_eq {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (t : Block13) (htT : t ∈ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    (H.avail t).card = 6 - t.card := by
  rw [D6Star.avail, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    H.hit_card_eq hlin t htT]

/-- At most 4 blocks of `T` can hit any two distinct star colors `c₁ ≠ c₂`. -/
private lemma D6Star.card_hit_two_le_four {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (c₁ c₂ : Fin 6) (hne : c₁ ≠ c₂) :
    (((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
      fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t).card ≤ 4 := by
  let F := ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
    fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t
  let P1 := (H.starTri c₁).erase H.v0
  let P2 := (H.starTri c₂).erase H.v0
  have hP1 : P1.card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c₁), H.hstar_card c₁]
  have hP2 : P2.card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c₂), H.hstar_card c₂]
  have hpair : ∀ t ∈ F, ∃ p ∈ P1 ×ˢ P2, p.1 ∈ t ∧ p.2 ∈ t := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hv0not : H.v0 ∉ t := (mem_filter.mp htT).2
    obtain ⟨x1, hx1t, hx1c⟩ := mem_image.mp (mem_filter.mp ht).2.1
    obtain ⟨x2, hx2t, hx2c⟩ := mem_image.mp (mem_filter.mp ht).2.2
    have hx1ne : x1 ≠ H.v0 := fun h => hv0not (h ▸ hx1t)
    have hx2ne : x2 ≠ H.v0 := fun h => hv0not (h ▸ hx2t)
    exact ⟨(x1, x2), mem_product.mpr ⟨mem_erase.mpr ⟨hx1ne, hx1c ▸ H.hcol_mem x1 hx1ne⟩,
      mem_erase.mpr ⟨hx2ne, hx2c ▸ H.hcol_mem x2 hx2ne⟩⟩, hx1t, hx2t⟩
  have hle : F.card ≤ (P1 ×ˢ P2).card := by
    refine card_le_card_of_injOn (fun t => if h : t ∈ F then (hpair t h).choose else (H.v0, H.v0))
      (fun t ht => by
        have ht' : t ∈ F := mem_coe.mp ht
        dsimp only; rw [dif_pos ht']; exact mem_coe.mpr (hpair t ht').choose_spec.1)
      (fun t1 h1 t2 h2 heq => by
        have h1' : t1 ∈ F := mem_coe.mp h1
        have h2' : t2 ∈ F := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        by_contra htne
        let p := (hpair t1 h1').choose
        have hp1 : p ∈ P1 ×ˢ P2 := (hpair t1 h1').choose_spec.1
        have hp_in1 : p.1 ∈ t1 ∧ p.2 ∈ t1 := (hpair t1 h1').choose_spec.2
        have hp_in2 : p.1 ∈ t2 ∧ p.2 ∈ t2 := by
          have h := (hpair t2 h2').choose_spec.2; rwa [← heq] at h
        have hp_ne : p.1 ≠ p.2 := by
          intro hpeq
          have h1c := H.hcol_unique p.1 (mem_erase.mp (mem_product.mp hp1).1).1 c₁ (mem_erase.mp (mem_product.mp hp1).1).2
          have h2c := H.hcol_unique p.2 (mem_erase.mp (mem_product.mp hp1).2).1 c₂ (mem_erase.mp (mem_product.mp hp1).2).2
          exact hne (h1c.symm.trans (hpeq ▸ h2c))
        have hsub : ({p.1, p.2} : Block13) ⊆ t1 ∩ t2 :=
          insert_subset (mem_inter.mpr ⟨hp_in1.1, hp_in2.1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp_in1.2, hp_in2.2⟩))
        have hc := (card_le_card hsub).trans (hlin t1 (mem_filter.mp (mem_filter.mp (mem_filter.mp h1').1).1).1
          t2 (mem_filter.mp (mem_filter.mp (mem_filter.mp h2').1).1).1 htne)
        rw [card_pair hp_ne] at hc; omega)
  rw [card_product, hP1, hP2] at hle; exact hle

/-- Lower bound on `L2`-edges at `v ≠ v0` disjoint from `Sc`, using `(Sc.erase v0).card`. -/
private lemma D6Star.avail_lb_v0 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (Sc : Block13) (v : Fin 13) (hvne : v ≠ H.v0) (hvnotSc : v ∉ Sc) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (Sc.erase H.v0).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc.erase H.v0, e = {v, w} := by
    intro e he
    have heEv := (mem_filter.mp he).1
    obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
    have he_eq : e = {v, w} := (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
      (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
    have hwne_v0 : w ≠ H.v0 := by
      intro hw0
      let s := H.starTri (H.colOf v)
      have hsL : s ∈ L := (mem_filter.mp (H.hstar_mem (H.colOf v))).1
      have hs3 : 3 ≤ s.card := (mem_filter.mp (H.hstar_mem (H.colOf v))).2
      have hene : e ≠ s := fun h => by have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ s :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, H.hcol_mem v hvne⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hw0.symm ▸ H.hstar_v0 (H.colOf v)⟩))
      have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 s hsL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    exact ⟨w, mem_erase.mpr ⟨hwne_v0, hwSc⟩, he_eq⟩
  have hbad_le : Ebad.card ≤ (Sc.erase H.v0).card :=
    card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else H.v0)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  change Ev.card - (Sc.erase H.v0).card ≤ (Ev.filter fun e => Disjoint e Sc).card
  omega

/-- Improved `+1` lower bound when some `L3`-block `B` through `v` hits `Sc.erase v0`. -/
private lemma D6Star.avail_lb_v0_hit {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (Sc : Block13) (v : Fin 13) (hvne : v ≠ H.v0) (hvnotSc : v ∉ Sc)
    (B : Block13) (hBL3 : B ∈ L.filter fun b => 3 ≤ b.card) (hvB : v ∈ B)
    (w0 : Fin 13) (hw0B : w0 ∈ B) (hw0Sc : w0 ∈ Sc.erase H.v0) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 - (Sc.erase H.v0).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hmap : ∀ e ∈ Ebad, ∃ w ∈ (Sc.erase H.v0).erase w0, e = {v, w} := by
    intro e he
    have heEv := (mem_filter.mp he).1
    obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
    have he_eq : e = {v, w} := (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
      (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm
    have hwne_v0 : w ≠ H.v0 := by
      intro hw0
      let s := H.starTri (H.colOf v)
      have hsL : s ∈ L := (mem_filter.mp (H.hstar_mem (H.colOf v))).1
      have hs3 : 3 ≤ s.card := (mem_filter.mp (H.hstar_mem (H.colOf v))).2
      have hene : e ≠ s := fun h => by have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ s :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, H.hcol_mem v hvne⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hw0.symm ▸ H.hstar_v0 (H.colOf v)⟩))
      have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 s hsL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    have hwne_w0 : w ≠ w0 := by
      intro hww0
      have hBL : B ∈ L := (mem_filter.mp hBL3).1
      have hB3 : 3 ≤ B.card := (mem_filter.mp hBL3).2
      have hene : e ≠ B := fun h => by have := (mem_filter.mp heEv).2.1; rw [h] at this; omega
      have hsub : ({v, w} : Block13) ⊆ e ∩ B :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp heEv).2.2, hvB⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwe, hww0.symm ▸ hw0B⟩))
      have hle := (card_le_card hsub).trans (hlin e (mem_filter.mp heEv).1 B hBL hene)
      rw [card_pair hwne_v.symm] at hle; omega
    exact ⟨w, mem_erase.mpr ⟨hwne_w0, mem_erase.mpr ⟨hwne_v0, hwSc⟩⟩, he_eq⟩
  have hbad_le : Ebad.card ≤ ((Sc.erase H.v0).erase w0).card :=
    card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else H.v0)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  rw [card_erase_of_mem hw0Sc] at hbad_le
  have hpos : 1 ≤ (Sc.erase H.v0).card := card_pos.mpr ⟨w0, hw0Sc⟩
  change Ev.card + 1 - (Sc.erase H.v0).card ≤ (Ev.filter fun e => Disjoint e Sc).card
  omega

/-- Staircase matching theorem. -/
private lemma staircase_matching (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2) :
    ∀ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f →
      (∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r → Fin 13 := fun i => f ⟨i.1, by omega⟩
    have hf'inj : Function.Injective f' := fun i j hij => Fin.ext (Fin.mk.inj (hfinj hij))
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj fun i => hdeg ⟨i.1, by omega⟩
    let A' : Block13 := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset Block13 := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mem_filter.mpr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      let badPart (e : Block13) : Block13 := if e ⊆ A' then e else e \ A'
      let BAD : Block13 := M'.biUnion badPart
      have hbad_le : BAD.card ≤ r := by
        have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr (mem_filter.mp he).2
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set Block13).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      let Ev := E.filter fun e => v ∈ e
      let Nv : Block13 := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set Block13).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 := hE2 e₁ (mem_filter.mp h1).1
            have he2 := hE2 e₂ (mem_filter.mp h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := card_le_card (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mem_filter.mp hevw_Ev).1
      have hv_evw : v ∈ evw := (mem_filter.mp hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne, hE2 evw hevw_E])).symm
      have hvw_E : ({v, w} : Block13) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset Block13 := insert ({v, w} : Block13) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : Block13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · let u := f' ⟨i.1, hi⟩
          have huA' : u ∈ A' := mem_image_of_mem f' (mem_univ _)
          by_cases huw : u = w
          · exact ⟨{v, w}, mem_insert_self _ _, by change u ∈ {v, w}; rw [huw]; simp⟩
          · obtain ⟨e, heM', hue⟩ := hM'cov u huA'
            have hene0 : e ≠ e0 := fun heq => by
              subst heq
              have hpair : ({u, w} : Block13) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset Block13 := insert ({v, w} : Block13) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : Block13) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e, heM', hfe⟩ := hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e, mem_insert_of_mem heM', hfe⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩

/-- Dynamic sequential precover with `future_in_A` slack and `staircase_matching`. -/
private lemma build_precover_dynamic_future (L : Finset Block13)
    {k m : ℕ} (S : Fin k → Block13)
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Block13)
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset Block13,
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset Block13,
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset Block13 := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩; dsimp only [N0] at hc; split_ifs at hc with hex
        · exact ⟨hex.choose, hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i, hi⟩; exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (notMem_empty _)
    · intro c e he; dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne; dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun heq => hne (h1.choose_spec.symm.trans (heq ▸ h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v; rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t ht; have := (mem_filter.mp ht).2.1; omega
      have hc := hcov v; rw [h0, Nat.sub_zero] at hc; exact hc
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by
      ext t'; simp
    rw [hfilt]
    have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := ih (Nat.le_of_succ_le hsm)
    let t : Fin m := ⟨s, hsm⟩
    let usedE : Finset Block13 := Finset.univ.biUnion M
    let mdegPrev (v : Fin 13) : ℕ := ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset Block13 := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨i, hi⟩
      let g : Block13 → Fin m := fun e =>
        if h : e ∈ Ev then ⟨(hex_col e h).choose.1, by omega⟩ else t
      have hg_maps : ∀ e ∈ Ev, g e ∈ Tv := fun e he => by
        simp only [g, dif_pos he, Tv, mem_filter, mem_univ, true_and]
        refine ⟨(hex_col e he).choose.2, fun hvS => ?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec) (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev := fun e₁ h1 e₂ h2 hge => by
        dsimp only [g] at hge; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose = (hex_col e₂ (mem_coe.mp h2)).choose := Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj := hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂ (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2 (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    obtain ⟨r, f, hfinj, hAf, hfdeg⟩ := hstair t
    let Iact : Finset (Fin r) := Finset.univ.filter fun i : Fin r => mdegPrev (f i) + fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r := Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card → Fin 13 := fun j => f (emb j)
    have hfAct_inj : Function.Injective fAct := hfinj.comp emb.injective
    have hfAct_deg : ∀ j : Fin Iact.card, j.1 + 1 ≤ (Eavail.filter fun e => fAct j ∈ e).card := by
      intro j
      have hj_le : j.1 ≤ (emb j).1 := by
        have hmono : ∀ n : ℕ, ∀ (a : Fin Iact.card), a.1 = n → a.1 ≤ (emb a).1 := by
          intro n
          induction n with
          | zero => intro a ha; omega
          | succ n ihn =>
            intro a ha
            let a' : Fin Iact.card := ⟨n, by omega⟩
            have h1 := ihn a' rfl
            have h2 : emb a' < emb a := emb.strictMono (by change n < a.1; omega)
            change n ≤ (emb a').1 at h1; change (emb a').1 < (emb a).1 at h2; omega
        exact hmono j.1 j rfl
      have hmemI : emb j ∈ Iact := orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j)) + fut (f (emb j)) < need (f (emb j)) := (mem_filter.mp hmemI).2
      have hle_pf := hmdeg_le_pf (f (emb j))
      have hdeg_all := hfdeg (emb j)
      let v := f (emb j)
      let AllAvail := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨he2v, hdj⟩ := mem_filter.mp heA
        obtain ⟨heL, hec2, hve⟩ := mem_filter.mp he2v
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2⟩, fun hu => henotU (mem_inter.mpr ⟨he2v, hu⟩)⟩, hdj⟩, hve⟩
      have hc1 : AllAvail.card ≤ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card + mdegPrev v := by
        have hsu : AllAvail ⊆ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)) ∪
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) := fun e he => by
          by_cases h : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card ≤
          (Eavail.filter fun e => fAct j ∈ e).card := by
        convert card_le_card hsub_av using 2
      change (emb j).1 + 1 + min _ (need v - 1 - fut v) ≤ AllAvail.card at hdeg_all
      change mdegPrev v + fut v < need v at hact
      change mdegPrev v ≤ _ at hle_pf
      omega
    obtain ⟨Mnew, hMnewE, hMnew_match, hMnew_cov⟩ := staircase_matching Eavail hEavail2 Iact.card fAct hfAct_inj hfAct_deg
    let M' : Fin (s + 1) → Finset Block13 := fun i =>
      if h : i.1 < s then M ⟨i.1, h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M' = usedE ∪ Mnew := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, usedE]
      constructor
      · rintro ⟨i, hi⟩; dsimp only [M'] at hi; split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1, h⟩, hi⟩
        · exact Or.inr hi
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨⟨i.1, by omega⟩, by simp [M', i.2, hi]⟩
        · exact ⟨⟨s, by omega⟩, by simp [M', hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE := disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [M']; split_ifs with h
      · exact hsub ⟨i.1, h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i; dsimp only [M']; split_ifs with h
      · exact hmatch ⟨i.1, h⟩
      · exact hMnew_match
    · intro i e he; dsimp only [M'] at he; split_ifs at he with h
      · exact hdisjS ⟨i.1, h⟩ e he
      · have hti : (⟨i.1, lt_of_lt_of_le i.2 hsm⟩ : Fin m) = t := Fin.ext (by have := i.2; change i.1 = s; omega)
        rw [hti]; exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij; dsimp only [M']; split_ifs with hi hj hj
      · exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card =
          (if v ∈ A t then 1 else 0) + fut v := by
        have hdisj_f : Disjoint (if v ∈ A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2 => ?_
            rw [mem_singleton.mp h1] at h2; have := (mem_filter.mp h2).2.1; omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
            (if v ∈ A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_union]
          by_cases ht' : t' = t
          · subst ht'; split_ifs with hv <;> simp [t, hv]
          · have hne : t'.1 ≠ s := fun h => ht' (Fin.ext h)
            split_ifs <;> simp [t, ht'] <;> omega
        rw [hun, card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev := hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A t').card = fut v := rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v ∈ A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v + fut v < need v
        · obtain ⟨i, _, rfl⟩ := mem_image.mp (hAf ▸ hvA)
          have hiI : i ∈ Iact := mem_filter.mpr ⟨mem_univ i, hact⟩
          have hex_j : ∃ j : Fin Iact.card, emb j = i := by
            have := Finset.range_orderEmbOfFin Iact rfl
            have hm : i ∈ Set.range emb := by rw [this]; exact hiI
            exact hm
          obtain ⟨j, hj⟩ := hex_j
          obtain ⟨e, heMnew, hve⟩ := hMnew_cov j
          dsimp only [fAct] at hve; rw [hj] at hve
          have heL2v : e ∈ L.filter fun e => e.card = 2 ∧ f i ∈ e := by
            have heL2 := (mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩
          have he_not_prev : e ∉ (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE := fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE) ⊆
              (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v, mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc := card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i) + 1 ≤ _ at hinc
          change need (f i) - fut (f i) ≤ _
          change need (f i) - (1 + fut (f i)) ≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0 + fut v) ≤ mdegPrev v at hcov_prev
        omega

private lemma acyclic_of_card_le_two (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Block13) (hT : T.card ≤ 2) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT
  refine ⟨x, hxB, ?_⟩
  by_contra hgt
  obtain ⟨e1, he1, e2, he2, h12⟩ := one_lt_card.mp (by omega : 1 < (E.filter fun e => x ∈ e ∧ e ⊆ B).card)
  have h1 := mem_filter.mp he1; have h2 := mem_filter.mp he2
  have he1_eq : e1 = B := eq_of_subset_of_card_le h1.2.2 (by rw [hE2 e1 h1.1]; exact hB2)
  have he2_eq : e2 = B := eq_of_subset_of_card_le h2.2.2 (by rw [hE2 e2 h2.1]; exact hB2)
  exact h12 (he1_eq.trans he2_eq.symm)

private lemma star_acyclic (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Block13) (s : Fin 13)
    (hstar : ∀ e ∈ E, e ⊆ T → s ∈ e) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨y, hyB⟩
  by_cases hex : ∃ x ∈ B, x ≠ s
  · obtain ⟨x, hxB, hxs⟩ := hex
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs, hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y, hyB, ?_⟩
    have hB1 : B.card ≤ 1 := (card_le_card (show B ⊆ {s} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have := (card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this; omega
    omega

private lemma close_of_k6_precover (L : Finset Block13)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N : Fin 6 → Finset Block13)
    (hN_match : ∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N (c3 A), Disjoint A.1 e)
    (s₁ s₂ : Fin 13)
    (hrem7 : ∀ v : Fin 13, ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 7)
    (hrem6 : ∀ v : Fin 13, v ≠ s₁ → v ≠ s₂ →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 6) :
    False := by
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨6, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem7 v; omega
  · have hT_sub : (Finset.univ.filter fun v : Fin 13 =>
        6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) ⊆ {s₁, s₂} := by
      intro v hv
      have h13 := (mem_filter.mp hv).2
      by_contra hnot
      have h1 : v ≠ s₁ := fun h => hnot (h ▸ mem_insert_self v {s₂})
      have h2 : v ≠ s₂ := fun h => hnot (h ▸ mem_insert_of_mem (mem_singleton_self v))
      have := hM_le v; have := hrem6 v h1 h2; omega
    exact acyclic_of_card_le_two _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) _
      ((card_le_card hT_sub).trans (card_insert_le _ _))

/-- Close `hMcore` from a `k = 7` precover on `P = {v | d_{L3}(v) ≤ 2}` leaving at most 1 tight vertex `s`.
Works for ANY linear space on `Fin 13` (any `n_4`)! -/
private lemma close_of_k7_precover_any (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (N0 : Fin 7 → Finset Block13)
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ≠ s →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let rem (N : Fin 7 → Finset Block13) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card
  let Valid (N : Fin 7 → Finset Block13) : Prop :=
    (∀ c, N c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ N (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N c₁) (N c₂)) ∧
    (∀ v : Fin 13, d3 v ≤ 2 → rem N v ≤ rem N0 v)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl⟩
  let Q : ℕ → Prop := fun m => ∃ N, Valid N ∧ (Finset.univ.biUnion N).card = m
  have hQ_ex : ∃ m, Q m := ⟨_, N0, hV0, rfl⟩
  have hQ_bd : ∀ m, Q m → m ≤ L2.card := by
    rintro m ⟨N, ⟨hsub, _, _, _, _⟩, rfl⟩
    exact card_le_card (biUnion_subset.mpr fun c _ => hsub c)
  have hmax_ex : ∃ N, Valid N ∧ ∀ N', Valid N' →
      (Finset.univ.biUnion N').card ≤ (Finset.univ.biUnion N).card := by
    let S := (Finset.range (L2.card + 1)).filter fun m => Q m
    have hSne : S.Nonempty := by
      obtain ⟨m, hm⟩ := hQ_ex
      exact ⟨m, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd m hm)), hm⟩⟩
    obtain ⟨mmax, hmmaxS, hmmax_ge⟩ := Finset.exists_max_image S id hSne
    obtain ⟨N, hVN, hNcard⟩ := (mem_filter.mp hmmaxS).2
    refine ⟨N, hVN, fun N' hVN' => ?_⟩
    have hm' : (Finset.univ.biUnion N').card ∈ S :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hQ_bd _ ⟨N', hVN', rfl⟩)), N', hVN', rfl⟩
    have := hmmax_ge _ hm'; dsimp only [id] at this; omega
  obtain ⟨N, ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P⟩, hNmax⟩ := hmax_ex
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hv : d3 v ≤ 2
    · exact (hN_P v hv).trans (hP6 v hv)
    · have h12 := deg_le_12_any L hsize hlin hcov v
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N ⊆
          L.filter fun e => e.card = 2 ∧ v ∈ e := sdiff_subset
      have := card_le_card hsub
      change rem N v ≤ _ at this; change _ + 2 * d3 v ≤ 12 at h12; omega
  have hfree_card : ∀ v : Fin 13,
      (Finset.univ.filter fun c : Fin 7 =>
        (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)).card +
      d3 v + ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card = 7 := by
    intro v
    let C3 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
    let C2 : Finset (Fin 7) := Finset.univ.filter fun c => ∃ e ∈ N c, v ∈ e
    let CF : Finset (Fin 7) := Finset.univ.filter fun c =>
      (∀ A : ↑L3, c3 A = c → v ∉ A.1) ∧ (∀ e ∈ N c, v ∉ e)
    have hdisj32 : Disjoint C3 C2 := disjoint_left.mpr fun c h3 h2 => by
      obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2
      obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2
      exact disjoint_left.mp (hN_disjB A e heN) hvA hve
    have hdisjF : Disjoint CF (C3 ∪ C2) := disjoint_left.mpr fun c hF h32 => by
      obtain ⟨hnoA, hnoE⟩ := (mem_filter.mp hF).2
      rcases mem_union.mp h32 with h3 | h2
      · obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp h3).2; exact hnoA A rfl hvA
      · obtain ⟨e, heN, hve⟩ := (mem_filter.mp h2).2; exact hnoE e heN hve
    have hunion : CF ∪ (C3 ∪ C2) = Finset.univ := by
      ext c; simp only [CF, C3, C2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases hA : ∃ A : ↑L3, c3 A = c ∧ v ∈ A.1
      · exact Or.inr (Or.inl hA)
      · by_cases hE : ∃ e ∈ N c, v ∈ e
        · exact Or.inr (Or.inr hE)
        · push Not at hA hE; exact Or.inl ⟨hA, hE⟩
    have hsum7 : CF.card + C3.card + C2.card = 7 := by
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint hdisjF, card_union_of_disjoint hdisj32, card_univ, Fintype.card_fin] at hc
      omega
    have hC3_eq : C3.card = d3 v := by
      symm
      refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
        (fun b hb => mem_filter.mpr ⟨mem_univ _, ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
        (fun b1 h1 b2 h2 heq => by
          by_contra hne
          exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩
            (fun h => hne (congrArg Subtype.val h))
            ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
        (fun c hc => by
          obtain ⟨A, rfl, hvA⟩ := (mem_filter.mp hc).2
          exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
    have hC2_eq : C2.card = ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N).card := by
      let EvN := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N
      have hex_c : ∀ e ∈ EvN, ∃ c : Fin 7, e ∈ N c := fun e he => by
        obtain ⟨c, _, hc⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨c, hc⟩
      symm
      refine card_bij (fun e he => (hex_c e he).choose)
        (fun e he => mem_filter.mpr ⟨mem_univ _, e, (hex_c e he).choose_spec, (mem_filter.mp (mem_inter.mp he).1).2.2⟩)
        (fun e1 h1 e2 h2 heq => by
          by_contra hne
          exact disjoint_left.mp (hN_match _ e1 (hex_c e1 h1).choose_spec e2 (heq ▸ (hex_c e2 h2).choose_spec) hne)
            (mem_filter.mp (mem_inter.mp h1).1).2.2 (mem_filter.mp (mem_inter.mp h2).1).2.2)
        (fun c hc => by
          obtain ⟨e, heN, hve⟩ := (mem_filter.mp hc).2
          have heL2 := hN_sub c heN
          have heEvN : e ∈ EvN := mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩,
            mem_biUnion.mpr ⟨c, mem_univ _, heN⟩⟩
          refine ⟨e, heEvN, ?_⟩
          by_contra hne
          exact disjoint_left.mp (hN_pdisj _ c hne) (hex_c e heEvN).choose_spec heN)
    rw [← hC3_eq, ← hC2_eq]; exact hsum7
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v => rem N v = 6) → s ∈ e := by
    intro e he heT
    by_contra hsnot
    have heL2 := (mem_sdiff.mp he).1
    have henotN := (mem_sdiff.mp he).2
    have he2 : e.card = 2 := (mem_filter.mp heL2).2
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp he2
    have huT : rem N u = 6 := (mem_filter.mp (heT (mem_insert_self u {w}))).2
    have hwT : rem N w = 6 := (mem_filter.mp (heT (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    have hdu3 : 3 ≤ d3 u := by
      by_contra hlt; have hdu2 : d3 u ≤ 2 := by omega
      have := (hN_P u hdu2).trans (hP5 u hdu2 hus); omega
    have hdw3 : 3 ≤ d3 w := by
      by_contra hlt; have hdw2 : d3 w ≤ 2 := by omega
      have := (hN_P w hdw2).trans (hP5 w hdw2 hws); omega
    let Fu := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → u ∉ A.1) ∧ (∀ e' ∈ N c, u ∉ e')
    let Fw := Finset.univ.filter fun c : Fin 7 => (∀ A : ↑L3, c3 A = c → w ∉ A.1) ∧ (∀ e' ∈ N c, w ∉ e')
    have hfu : 4 ≤ Fu.card := by
      have hfc := hfree_card u
      have h12 := deg_le_12_any L hsize hlin hcov u
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ u ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ u ∈ e).card + 2 * d3 u ≤ 12 at h12
      change _ + rem N u = _ at hsp
      change Fu.card + d3 u + _ = 7 at hfc; omega
    have hfw : 4 ≤ Fw.card := by
      have hfc := hfree_card w
      have h12 := deg_le_12_any L hsize hlin hcov w
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ w ∈ e) (Finset.univ.biUnion N)
      change (L.filter fun e => e.card = 2 ∧ w ∈ e).card + 2 * d3 w ≤ 12 at h12
      change _ + rem N w = _ at hsp
      change Fw.card + d3 w + _ = 7 at hfc; omega
    have hinter_pos : (Fu ∩ Fw).Nonempty := by
      have hu_add := card_union_add_card_inter Fu Fw
      have hle7 : (Fu ∪ Fw).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      exact card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := hinter_pos
    obtain ⟨hcu, hcw⟩ := mem_inter.mp hc0
    obtain ⟨huA, huE⟩ := (mem_filter.mp hcu).2
    obtain ⟨hwA, hwE⟩ := (mem_filter.mp hcw).2
    let N' : Fin 7 → Finset Block13 := fun c => if c = c0 then insert ({u, w} : Block13) (N c0) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : Block13) (Finset.univ.biUnion N) := by
      ext e'; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'; exact Or.inl rfl; exact Or.inr ⟨c0, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨c0, by simp⟩
        · by_cases h : c = c0
          · subst h; exact ⟨c, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h; exact insert_subset heL2 (hN_sub c0); exact hN_sub c
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₂ h2' hxe; exact hwE e₂ h2' hxe
          · exact disjoint_right.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huE e₁ h1' hxe; exact hwE e₁ h1' hxe
          · exact hN_match c0 e₁ h1' e₂ h2' hne
        · exact hN_match c e₁ h1 e₂ h2 hne
      · intro A e' he'; dsimp only [N'] at he'; split_ifs at he' with h
        · rcases mem_insert.mp he' with rfl | he''
          · exact disjoint_right.mpr fun x hx hxA => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl; exact huA A h hxA; exact hwA A h hxA
          · exact hN_disjB A e' (h ▸ he'')
        · exact hN_disjB A e' he'
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; exact disjoint_insert_left.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · subst h3; exact disjoint_insert_right.mpr ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ c₂ hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v hv
        have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
            (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
          rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
        exact (card_le_card hsub).trans (hN_P v hv)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle; omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mem_filter.mp hv).2; have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)

private lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e i) ≤ f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨e', he'⟩ := exists_monotone_perm k (fun i => f (cmin.succAbove i))
    let toFun : Fin (k + 1) → Fin (k + 1) := Fin.cases cmin (fun i => cmin.succAbove (e' i))
    have hinj : Function.Injective toFun := fun a b hab => by
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero => simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab; exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j => simp only [toFun, Fin.cases_succ] at hab; exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    refine ⟨Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj), fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_zero]; exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' => simp only [Equiv.ofBijective_apply, toFun, Fin.cases_succ]; exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

private lemma exists_staircase_enum (At : Block13) (score : Fin 13 → ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, i.1 + 1 ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij => perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    exact ⟨fun hv => ⟨perm.symm (e0.symm ⟨v, hv⟩), by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e0 (perm i)).2⟩
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) ≤ i.1 := by omega
  let sub : Block13 := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v ≤ i.1 := by
    intro v hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨(e0 (perm j)).2, (hmono j i (mem_filter.mp hj).2).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    refine (card_bij (fun j hj => (⟨j.1, by have := (mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1)))
      (fun _ _ => mem_univ _)
      (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
      (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
        mem_filter.mpr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
      (by rw [card_univ, Fintype.card_fin])
  have := (card_le_card hsub_le).trans (hcnt i.1); omega

/-- Weighted shortest-augmenting-path cut lemma for `(E_1, E_2)` lexicographic minimization. -/
private lemma weighted_shift_along_path {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ) (weight : Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (step : Fin k → Fin k → Prop)
    (hstep_def : ∀ c1 c2, step c1 c2 ↔ ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i)
    (hmin : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 ≤
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2)
    (c_hi c_lo : Fin k)
    (hgap : ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
      (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) :
    ¬ Relation.ReflTransGen step c_hi c_lo := by
  intro hreach
  let load (c : Fin k) : ℕ := (Finset.univ.filter fun i => c ∈ S i).card + weight c
  let HasPath (len : ℕ) : Prop :=
    ∃ (p : Fin (len + 1) → Fin k),
      p 0 = c_hi ∧ load (p ⟨len, Nat.lt_succ_self len⟩) + 2 ≤ load c_hi ∧
      ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
  have hex_path : ∃ len, HasPath len := by
    have hgen : ∀ c, Relation.ReflTransGen step c_hi c →
        ∃ (len : ℕ) (p : Fin (len + 1) → Fin k),
          p 0 = c_hi ∧ p ⟨len, Nat.lt_succ_self len⟩ = c ∧
          ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, fun _ => c_hi, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail b d _ hbd ih =>
        obtain ⟨len, p, hp0, hpb, hpstep⟩ := ih
        refine ⟨len + 1, fun j => if h : j.1 ≤ len then p ⟨j.1, Nat.lt_succ_of_le h⟩ else d,
          by simp [hp0], by simp, fun t => ?_⟩
        by_cases ht : t.1 < len
        · have h1 : t.1 ≤ len := Nat.le_of_lt ht
          have h2 : t.1 + 1 ≤ len := ht
          simp only [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, ht⟩
        · have hteq : t.1 = len := by have := t.2; omega
          simp only [dif_pos (by omega : t.1 ≤ len), dif_neg (by omega : ¬ (t.1 + 1 ≤ len))]
          have hpeq : p ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = b := by rw [← hpb]; congr 1; exact Fin.ext hteq
          rw [hpeq]; exact hbd
    obtain ⟨len, p, hp0, hplo, hpstep⟩ := hgen c_lo hreach
    exact ⟨len, p, hp0, hplo ▸ hgap, hpstep⟩
  let len := Nat.find hex_path
  obtain ⟨p, hp0, hpend, hpstep⟩ := Nat.find_spec hex_path
  have hmin_len : ∀ len', HasPath len' → len ≤ len' := fun len' h => Nat.find_min' hex_path h
  have hlen_pos : 0 < len := by
    by_contra h0
    have hpeq : p ⟨len, Nat.lt_succ_self len⟩ = c_hi := (congrArg p (Fin.ext (by omega))).trans hp0
    rw [hpeq] at hpend; omega
  have hv_ex : ∀ t : Fin len, ∃ i : Fin m,
      p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∈ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ forbid i :=
    fun t => (hstep_def _ _).mp (hpstep t)
  choose v hv_in hv_notin hv_notf using hv_ex
  have hv_no_lt : ∀ a b : Fin len, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    have hshort_step : step (p ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (p ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩) := by
      rw [hstep_def]; exact ⟨v a, hv_in a, hab ▸ hv_notin b, hab ▸ hv_notf b⟩
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']; rw [dif_neg (by have := b.2; dsimp only [len']; omega)]
        have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
            ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
        rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · have h1 : t.1 ≤ a.1 := Nat.le_of_lt ht1
          have h2 : t.1 + 1 ≤ a.1 := ht1
          rw [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have h1 : (⟨t.1, by have := a.2; omega⟩ : Fin (len + 1)) = ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := Fin.ext hteq
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hshort_step
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hv_no_lt a b hlt hab
    · exact hv_no_lt b a hlt hab.symm
  have hp_no_lt : ∀ a b : Fin (len + 1), a.1 < b.1 → p a ≠ p b := by
    intro a b hlt hab
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']
        by_cases hle : len' ≤ a.1
        · have hbe : b.1 = len := by have := b.2; dsimp only [len'] at hle; omega
          rw [dif_pos hle]
          have hle_eq : len' = a.1 := by dsimp only [len'] at hle ⊢; omega
          have hpeq : p ⟨len', by have := a.2; omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
            (congrArg p (Fin.ext hle_eq)).trans (hab.trans (congrArg p (Fin.ext hbe)))
          rw [hpeq]; exact hpend
        · rw [dif_neg hle]
          have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
              ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
          rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · rw [dif_pos (Nat.le_of_lt ht1), dif_pos (Nat.succ_le_of_lt ht1)]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hblt : b.1 < len := by have := t.2; have := b.2; omega
            have h1 : p ⟨t.1, by have := a.2; omega⟩ = p ⟨b.1, Nat.lt_succ_of_lt hblt⟩ :=
              (congrArg p (Fin.ext hteq)).trans (hab.trans (congrArg p (Fin.ext rfl)))
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ hblt⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hpstep ⟨b.1, hblt⟩
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hp_inj : Function.Injective p := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hp_no_lt a b hlt hab
    · exact hp_no_lt b a hlt hab.symm
  let S' : Fin m → Finset (Fin k) := fun i =>
    if h : ∃ t : Fin len, v t = i then
      let t := h.choose
      insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ((S i).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
    else S i
  have hS'_spec : ∀ t : Fin len,
      S' (v t) = insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
        ((S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) := fun t => by
    have hex : ∃ t' : Fin len, v t' = v t := ⟨t, rfl⟩
    dsimp only [S']; rw [dif_pos hex, hv_inj hex.choose_spec]
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      have hnot : p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ (S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        fun hm => hv_notin t (mem_of_mem_erase hm)
      rw [card_insert_of_notMem hnot, card_erase_of_mem (hv_in t), hSc (v t)]
      have hpos : 0 < (S (v t)).card := card_pos.mpr ⟨_, hv_in t⟩
      rw [hSc (v t)] at hpos; omega
    · dsimp only [S']; rw [dif_neg h]; exact hSc i
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      exact disjoint_insert_left.mpr ⟨hv_notf t, (hSd (v t)).mono_left (erase_subset _ _)⟩
    · dsimp only [S']; rw [dif_neg h]; exact hSd i
  let c_end : Fin k := p ⟨len, Nat.lt_succ_self len⟩
  have hne_end : c_hi ≠ c_end := fun heq => by
    have := hp_inj (hp0.trans heq); have hval := congrArg Fin.val this; change 0 = len at hval; omega
  have hload_a' : ∀ c : Fin k,
      (Finset.univ.filter fun i => c ∈ S' i).card =
        if c = c_hi then (Finset.univ.filter fun i => c ∈ S i).card - 1
        else if c = c_end then (Finset.univ.filter fun i => c ∈ S i).card + 1
        else (Finset.univ.filter fun i => c ∈ S i).card := by
    intro c
    by_cases hc : ∃ j : Fin (len + 1), p j = c
    · obtain ⟨j, rfl⟩ := hc
      by_cases hj0 : j.1 = 0
      · have hjeq : p j = c_hi := (congrArg p (Fin.ext hj0)).trans hp0
        rw [if_pos hjeq]
        let t0 : Fin len := ⟨0, hlen_pos⟩
        have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
            (Finset.univ.filter fun i => p j ∈ S i).erase (v t0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h : ∃ t : Fin len, v t = i
          · obtain ⟨t, rfl⟩ := h
            rw [hS'_spec t, mem_insert, mem_erase]
            constructor
            · rintro (h1 | ⟨h2, h3⟩)
              · have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval; omega
              · exact ⟨fun heq => h2 (by rw [hv_inj heq]; exact congrArg p (Fin.ext hj0)), h3⟩
            · rintro ⟨hne, hmem⟩
              refine Or.inr ⟨fun heq => hne (congrArg v ?_), hmem⟩
              have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval
              exact Fin.ext (by dsimp only [t0]; omega)
          · dsimp only [S']; rw [dif_neg h]
            exact ⟨fun hi => ⟨fun heq => h ⟨t0, heq.symm⟩, hi⟩, fun hi => hi.2⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by convert hv_in t0 using 2; exact Fin.ext hj0⟩)]
      · by_cases hjl : j.1 = len
        · have hjend : p j = c_end := congrArg p (Fin.ext hjl)
          rw [if_neg (hjend ▸ hne_end.symm), if_pos hjend]
          let tL : Fin len := ⟨len - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v tL) (Finset.univ.filter fun i => p j ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨_, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [tL]; omega))
                · exact Or.inr h3
              · rintro (h1 | h3)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [tL]; omega))
                · right; refine ⟨fun heq => ?_, h3⟩
                  have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; have := t.2; omega
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr hi, fun hi => hi.elim (fun heq => absurd ⟨tL, heq.symm⟩ h) id⟩
          have hnotmem : v tL ∉ Finset.univ.filter fun i => p j ∈ S i := by
            intro hm; have := (mem_filter.mp hm).2
            have hpeq : p j = p ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ := congrArg p (Fin.ext (by dsimp only [tL]; omega))
            exact hv_notin tL (hpeq ▸ this)
          rw [hfilt, card_insert_of_notMem hnotmem]
        · have hne0 : p j ≠ c_hi := fun heq => hj0 (congrArg Fin.val (hp_inj (heq.trans hp0.symm)))
          have hnel : p j ≠ c_end := fun heq => hjl (congrArg Fin.val (hp_inj heq))
          rw [if_neg hne0, if_neg hnel]
          let t_in : Fin len := ⟨j.1 - 1, by have := j.2; omega⟩
          let t_out : Fin len := ⟨j.1, by have := j.2; omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v t_in) ((Finset.univ.filter fun i => p j ∈ S i).erase (v t_out)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨h2, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (by rw [hv_inj heq]), h3⟩
              · rintro (h1 | ⟨h2, h3⟩)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (congrArg v (Fin.ext (by have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; dsimp only [t_out]; omega))), h3⟩
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr ⟨fun heq => h ⟨t_out, heq.symm⟩, hi⟩,
                fun hi => hi.elim (fun heq => absurd ⟨t_in, heq.symm⟩ h) fun h2 => h2.2⟩
          have hmem_out : v t_out ∈ Finset.univ.filter fun i => p j ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm; have hmem := (mem_filter.mp (mem_erase.mp hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ := congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, card_insert_of_notMem hnotmem_in, card_erase_of_mem hmem_out]
          have hpos : 0 < (Finset.univ.filter fun i => p j ∈ S i).card := card_pos.mpr ⟨v t_out, hmem_out⟩
          omega
    · push Not at hc
      have hne0 : c ≠ c_hi := fun heq => hc 0 (hp0.trans heq.symm)
      have hnel : c ≠ c_end := fun heq => hc ⟨len, Nat.lt_succ_self len⟩ heq.symm
      rw [if_neg hne0, if_neg hnel]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      by_cases h : ∃ t : Fin len, v t = i
      · obtain ⟨t, rfl⟩ := h
        rw [hS'_spec t, mem_insert, mem_erase]
        exact ⟨fun h1 => h1.elim (fun heq => absurd heq.symm (hc _)) fun h2 => h2.2,
          fun h1 => Or.inr ⟨fun heq => hc _ heq.symm, h1⟩⟩
      · dsimp only [S']; rw [dif_neg h]
  have hpos_a_hi : 1 ≤ (Finset.univ.filter fun i => c_hi ∈ S i).card := by
    let t0 : Fin len := ⟨0, hlen_pos⟩
    exact card_pos.mpr ⟨v t0, mem_filter.mpr ⟨mem_univ _, hp0 ▸ hv_in t0⟩⟩
  let f := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let f' := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (mem_erase.mp hc).1
      have hne1 : c ≠ c_hi := (mem_erase.mp (mem_erase.mp hc).2).1
      simp only [f, f', hload_a' c, if_neg hne1, if_neg hne2]
  have hf'hi : f' c_hi = (load c_hi - 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_hi, if_pos rfl]; congr 1; omega
  have hf'end : f' c_end = (load c_end + 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_end, if_neg hne_end.symm, if_pos rfl]; congr 1; omega
  have hle := hmin S' hS'c hS'd
  change ∑ c : Fin k, f c ≤ ∑ c : Fin k, f' c at hle
  rw [h1, h2, hrest, hf'hi, hf'end] at hle
  have hpos_hi : 1 ≤ load c_hi := by dsimp only [load]; omega
  have hsq : (load c_hi - 1) ^ 2 + (load c_end + 1) ^ 2 < load c_hi ^ 2 + load c_end ^ 2 := by
    zify [hpos_hi]; nlinarith
  have hfhi : f c_hi = load c_hi ^ 2 := rfl
  have hfend : f c_end = load c_end ^ 2 := rfl
  rw [hfhi, hfend] at hle; omega

/-- Lexicographically minimized weighted schedule: minimizes primary energy `∑ (a(c) + weight c)^2`,
and among primary minimizers minimizes secondary penalty `∑ i, ∑ c ∈ S i, pen i c`. -/
private lemma exists_weighted_lex_schedule {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (pen : Fin m → Fin k → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ S : Fin m → Finset (Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ c_hi c_lo : Fin k,
        ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
          (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
        ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
          (∀ c ∈ R, ((Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
            (Finset.univ.filter fun i => c ∈ S i).card + weight c) ∧
          (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i)) ∧
      (∀ S' : Fin m → Finset (Fin k),
        (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
          ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
        ∑ i : Fin m, ∑ c ∈ S i, pen i c ≤ ∑ i : Fin m, ∑ c ∈ S' i, pen i c) := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let E1 := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let E2 := fun S : Fin m → Finset (Fin k) =>
    ∑ i : Fin m, ∑ c ∈ S i, pen i c
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := fun i => by
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P1 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e
  have hP1 : ∃ e, P1 e := by obtain ⟨S, hS⟩ := hex0; exact ⟨E1 S, S, hS, rfl⟩
  let e1min := Nat.find hP1
  have he1_le : ∀ S', Valid S' → e1min ≤ E1 S' := fun S' hS' => Nat.find_min' hP1 ⟨S', hS', rfl⟩
  let P2 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e1min ∧ E2 S = e
  have hP2 : ∃ e, P2 e := by
    obtain ⟨S, hS, hE1⟩ := Nat.find_spec hP1
    exact ⟨E2 S, S, hS, hE1, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hE1S, hE2S⟩ := Nat.find_spec hP2
  have hmin1 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S ≤ E1 S' := fun S' h1 h2 => by rw [hE1S]; exact he1_le S' ⟨h1, h2⟩
  have hmin2 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S = E1 S' → E2 S ≤ E2 S' := fun S' h1 h2 heq => by
    rw [hE2S]; exact Nat.find_min' hP2 ⟨S', ⟨h1, h2⟩, heq.symm.trans hE1S, rfl⟩
  refine ⟨S, hSc, hSd, fun c_hi c_lo hgap => ?_, hmin2⟩
  let step : Fin k → Fin k → Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i
  let R : Finset (Fin k) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
  refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c_lo hgap
      (mem_filter.mp hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : ((Finset.univ.filter fun i => c ∈ S i).card + weight c) + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi := by omega
    exact weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c hgap'
      (mem_filter.mp hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    exact hc'notR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨i, hci, hboth.1, hboth.2⟩⟩)

end E19D6N4Engine


/-
# Coloring Lemmas for `n = 13`, `Δ_{L_3} = 6`, `n_4 ∈ {1, 2}`
1. `exists_k6_l1`: `|T| ≤ 6 ∧ ¬C2 ∧ ¬C3 ∧ n_4 ≤ 2 →` 1-to-1 matching `T → Fin 6` avoiding `hit`.
2. `exists_k7_1_1`: `|T| ≤ 7 ∧ ¬C2 ∧ n_4 ≤ 2 →` 1-to-1 matching `T → Fin 7` avoiding `hit` on `< 6`.
3. `exists_k7_1_2_of_C2`: `|T| = 7 ∧ C2 ∧ n_4 ≤ 2 →` disjoint `t₁, t₂ ∈ T` + 1-to-1 matching of `T \ {t₁, t₂}` into `Fin 6 \ {c0}`.
-/

namespace E19D6N4Color

open Finset E19D6N4Engine
open scoped Classical

/-- Hall-6 matching for `|T| ≤ 6`, `n_4 ≤ 2`, `¬C2`, `¬C3`. -/
private lemma exists_k6_l1 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT_le6 : T.card ≤ 6)
    (hn4 : (T.filter fun b => b.card = 4).card ≤ 2)
    (hnoC2 : T.card = 6 → ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t)
    (hnoC3 : ∀ S3 : Finset (Fin 6), S3.card = 3 → (T.filter fun t => S3 ⊆ H.hit t).card ≤ 3) :
    ∃ f : ↑T → Fin 6, Function.Injective f ∧ ∀ t : ↑T, f t ∈ H.avail t.1 := by
  have hhall : ∀ A : Finset ↑T, A.card ≤ (A.biUnion fun t => H.avail t.1).card := by
    intro A
    by_cases hA0 : A.card = 0
    · omega
    obtain ⟨t0, ht0A⟩ := card_pos.mp (by omega : 0 < A.card)
    let U : Finset (Fin 6) := A.biUnion fun t => H.avail t.1
    have hU_ge2 : 2 ≤ U.card := by
      have hsub : H.avail t0.1 ⊆ U := subset_biUnion_of_mem (fun t : ↑T => H.avail t.1) ht0A
      have hav := H.avail_card_eq hlin t0.1 (hT_sub t0.2)
      have ht04 := hb4 t0.1 (mem_filter.mp (mem_filter.mp (hT_sub t0.2)).1).1
      have := card_le_card hsub; omega
    have hA_leT : A.card ≤ T.card := (card_le_card (subset_univ A)).trans (by rw [card_univ, Fintype.card_coe])
    by_contra hlt
    have hU_lt : U.card < A.card := by change ¬ (A.card ≤ U.card) at hlt; omega
    have hU_cases : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 := by omega
    rcases hU_cases with hU2 | hU3 | hU4 | hU5
    · -- |U| = 2, |A| >= 3 => every t in A has |avail t| <= 2 => t.card = 4 => >=3 four-blocks!
      have hsub4 : A.image Subtype.val ⊆ T.filter fun b => b.card = 4 := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, ?_⟩
        have hav := H.avail_card_eq hlin t'.1 (hT_sub t'.2)
        have hleU := card_le_card (subset_biUnion_of_mem (fun x : ↑T => H.avail x.1) ht'A)
        have h4 := hb4 t'.1 (mem_filter.mp (mem_filter.mp (hT_sub t'.2)).1).1
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub t'.2)).1).2
        change (H.avail t'.1).card ≤ U.card at hleU; omega
      have hc := (card_le_card hsub4).trans hn4
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 3, |A| >= 4 => S3 = univ \ U has card 3 and S3 ⊆ hit t for all t in A => C3!
      let S3 : Finset (Fin 6) := Finset.univ \ U
      have hS3 : S3.card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU3]
      have hsub : A.image Subtype.val ⊆ T.filter fun t => S3 ⊆ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        refine mem_filter.mpr ⟨t'.2, fun c hc => ?_⟩
        have hcnotU := (mem_sdiff.mp hc).2
        have hcnotav : c ∉ H.avail t'.1 := fun h => hcnotU (mem_biUnion.mpr ⟨t', ht'A, h⟩)
        simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav
        exact hcnotav
      have hc := (card_le_card hsub).trans (hnoC3 S3 hS3)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 4, |A| >= 5 => univ \ U = {c1, c2} => >=5 blocks hit c1 and c2!
      have hcomp2 : (Finset.univ \ U).card = 2 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4]
      obtain ⟨c₁, c₂, hcne, hcomp_eq⟩ := card_eq_two.mp hcomp2
      have hsub : A.image Subtype.val ⊆
          ((L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b).filter
            fun t => c₁ ∈ H.hit t ∧ c₂ ∈ H.hit t := by
        intro t ht
        obtain ⟨t', ht'A, rfl⟩ := mem_image.mp ht
        have hnotU : ∀ c ∈ Finset.univ \ U, c ∈ H.hit t'.1 := fun c hc => by
          have hcnotav : c ∉ H.avail t'.1 := fun h => (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨t', ht'A, h⟩)
          simp only [D6Star.avail, mem_sdiff, mem_univ, true_and, not_not] at hcnotav; exact hcnotav
        exact mem_filter.mpr ⟨hT_sub t'.2,
          hnotU c₁ (hcomp_eq ▸ mem_insert_self c₁ {c₂}),
          hnotU c₂ (hcomp_eq ▸ mem_insert_of_mem (mem_singleton_self c₂))⟩
      have hc := (card_le_card hsub).trans (H.card_hit_two_le_four hlin c₁ c₂ hcne)
      rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
    · -- |U| = 5, |A| = 6 => T.card = 6, A = univ, univ \ U = {c0} => C2!
      have hT6 : T.card = 6 := by omega
      have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A)
        (by rw [card_univ, Fintype.card_coe]; omega)
      have hcomp1 : (Finset.univ \ U).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU5]
      obtain ⟨c0, hc0_eq⟩ := card_eq_one.mp hcomp1
      obtain ⟨t, htT, hc0av⟩ := hnoC2 hT6 c0
      have hc0U : c0 ∈ U := mem_biUnion.mpr ⟨⟨t, htT⟩, hAuniv ▸ mem_univ _, hc0av⟩
      have hc0notU : c0 ∉ U := (mem_sdiff.mp (hc0_eq ▸ mem_singleton_self c0)).2
      exact hc0notU hc0U
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective (fun t : ↑T => H.avail t.1)).mp hhall

end E19D6N4Color


namespace E19D6N4K6

open Finset E19D6N4Engine E19D6N4Color
open scoped Classical

/-- Quadratic double-counting on any subfamily `F ⊆ T`: `∑_{v ≠ v0} d_F(v) * (d_F(v) - 1) ≤ |F| * (|F| - 1)`. -/
private lemma sum_deg_mul_pred_le {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (F : Finset Block13)
    (hF_sub : F ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    ∑ v ∈ univ.erase H.v0,
      (F.filter fun b => v ∈ b).card * ((F.filter fun b => v ∈ b).card - 1) ≤
    F.card * (F.card - 1) := by
  have h1 : ∀ v ∈ univ.erase H.v0,
      (F.filter fun b => v ∈ b).card * ((F.filter fun b => v ∈ b).card - 1) =
      ∑ p ∈ F.offDiag, if v ∈ p.1 ∩ p.2 then 1 else 0 := fun v _ => by
    rw [← card_filter]
    have heq : (F.offDiag.filter fun p => v ∈ p.1 ∩ p.2) = (F.filter fun b => v ∈ b).offDiag := by
      ext p; simp only [mem_filter, mem_offDiag, mem_inter]; tauto
    rw [heq, offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc ∑ v ∈ univ.erase H.v0,
        (F.filter fun b => v ∈ b).card * ((F.filter fun b => v ∈ b).card - 1)
      = ∑ v ∈ univ.erase H.v0, ∑ p ∈ F.offDiag, if v ∈ p.1 ∩ p.2 then 1 else 0 := sum_congr rfl h1
    _ = ∑ p ∈ F.offDiag, ∑ v ∈ univ.erase H.v0, if v ∈ p.1 ∩ p.2 then 1 else 0 := sum_comm
    _ ≤ ∑ _p ∈ F.offDiag, 1 := sum_le_sum fun p hp => by
        rw [← card_filter]
        have hsub : ((univ.erase H.v0).filter fun v => v ∈ p.1 ∩ p.2) ⊆ p.1 ∩ p.2 := fun v hv => (mem_filter.mp hv).2
        obtain ⟨h1F, h2F, hne⟩ := mem_offDiag.mp hp
        exact (card_le_card hsub).trans (hlin p.1 (mem_filter.mp (mem_filter.mp (hF_sub h1F)).1).1
          p.2 (mem_filter.mp (mem_filter.mp (hF_sub h2F)).1).1 hne)
    _ = F.offDiag.card := by simp
    _ = F.card * (F.card - 1) := by rw [offDiag_card, Nat.mul_sub_left_distrib, mul_one]

/-- Linearity bound for 4-blocks: `∑_{v ≠ v0} q_4(v) * d_T(v) ≤ n_4 * (|T| + 3)`. -/
private lemma sum_q4_mul_deg_le {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    ∑ v ∈ univ.erase H.v0,
      ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card * (T.filter fun b => v ∈ b).card ≤
    (T.filter fun b => b.card = 4).card * (T.card + 3) := by
  let T4 := T.filter fun b => b.card = 4
  have h1 : ∀ v ∈ univ.erase H.v0,
      (T4.filter fun b => v ∈ b).card * (T.filter fun b => v ∈ b).card =
      ∑ b ∈ T4, if v ∈ b then (T.filter fun t => v ∈ t).card else 0 := fun v _ => by
    rw [← sum_filter, sum_const, smul_eq_mul]
  have h2 : ∀ b ∈ T4, ∑ v ∈ univ.erase H.v0, (if v ∈ b then (T.filter fun t => v ∈ t).card else 0) ≤ T.card + 3 := by
    intro b hb
    have hbT : b ∈ T := (mem_filter.mp hb).1
    have hb4 : b.card = 4 := (mem_filter.mp hb).2
    have hb_sub : b ⊆ univ.erase H.v0 := fun v hv => mem_erase.mpr ⟨fun h => (mem_filter.mp (hT_sub hbT)).2 (h ▸ hv), mem_univ v⟩
    rw [← sum_filter, show (univ.erase H.v0).filter (fun v => v ∈ b) = b from by
      ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hb_sub hv]
    have hsplit : ∀ v ∈ b, (T.filter fun t => v ∈ t).card = 1 + ((T.erase b).filter fun t => v ∈ t).card := fun v hv => by
      have heq : T.filter (fun t => v ∈ t) = insert b ((T.erase b).filter fun t => v ∈ t) := by
        ext t; simp only [mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨htT, hvt⟩; by_cases htb : t = b; exact Or.inl htb; exact Or.inr ⟨⟨htb, htT⟩, hvt⟩
        · rintro (rfl | ⟨⟨_, htT⟩, hvt⟩); exact ⟨hbT, hv⟩; exact ⟨htT, hvt⟩
      have hnot : b ∉ (T.erase b).filter fun t => v ∈ t := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      rw [heq, card_insert_of_notMem hnot]; omega
    calc ∑ v ∈ b, (T.filter fun t => v ∈ t).card
        = ∑ v ∈ b, (1 + ((T.erase b).filter fun t => v ∈ t).card) := sum_congr rfl hsplit
      _ = b.card + ∑ v ∈ b, ((T.erase b).filter fun t => v ∈ t).card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = 4 + ∑ v ∈ b, ∑ t ∈ T.erase b, if v ∈ t then 1 else 0 := by
          rw [hb4]; congr 1; exact sum_congr rfl fun v _ => by rw [card_filter]
      _ = 4 + ∑ t ∈ T.erase b, ∑ v ∈ b, if v ∈ t then 1 else 0 := by rw [sum_comm]
      _ ≤ 4 + ∑ _t ∈ T.erase b, 1 := by
          gcongr with t ht
          rw [← card_filter]
          have hsub : b.filter (fun v => v ∈ t) ⊆ b ∩ t := fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
          exact (card_le_card hsub).trans (hlin b (mem_filter.mp (mem_filter.mp (hT_sub hbT)).1).1
            t (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase ht))).1).1 (mem_erase.mp ht).1.symm)
      _ = 4 + (T.erase b).card := by simp
      _ = T.card + 3 := by rw [card_erase_of_mem hbT]; have := card_pos.mpr ⟨b, hbT⟩; omega
  calc ∑ v ∈ univ.erase H.v0, (T4.filter fun b => v ∈ b).card * (T.filter fun b => v ∈ b).card
      = ∑ v ∈ univ.erase H.v0, ∑ b ∈ T4, if v ∈ b then (T.filter fun t => v ∈ t).card else 0 := sum_congr rfl h1
    _ = ∑ b ∈ T4, ∑ v ∈ univ.erase H.v0, if v ∈ b then (T.filter fun t => v ∈ t).card else 0 := sum_comm
    _ ≤ ∑ _b ∈ T4, (T.card + 3) := sum_le_sum h2
    _ = T4.card * (T.card + 3) := by rw [sum_const, smul_eq_mul]

/-- Exact sum of degrees on `V' = univ.erase v0` for any subfamily `F ⊆ T`. -/
private lemma sum_deg_eq_cards {L : Finset Block13} (H : D6Star L)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (F : Finset Block13)
    (hF_sub : F ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b) :
    ∑ v ∈ univ.erase H.v0, (F.filter fun b => v ∈ b).card =
      3 * F.card + (F.filter fun b => b.card = 4).card := by
  calc ∑ v ∈ univ.erase H.v0, (F.filter fun b => v ∈ b).card
      = ∑ v ∈ univ.erase H.v0, ∑ b ∈ F, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
    _ = ∑ b ∈ F, ∑ v ∈ univ.erase H.v0, if v ∈ b then 1 else 0 := sum_comm
    _ = ∑ b ∈ F, b.card := sum_congr rfl fun b hb => by
        rw [← card_filter]
        have heq : (univ.erase H.v0).filter (fun v => v ∈ b) = b := by
          ext v; simp only [mem_filter, mem_erase, mem_univ, and_true]
          exact ⟨fun h => h.2, fun h => ⟨fun heq => (mem_filter.mp (hF_sub hb)).2 (heq ▸ h), h⟩⟩
        rw [heq]
    _ = ∑ b ∈ F, (3 + if b.card = 4 then 1 else 0) := sum_congr rfl fun b hb => by
        have h3 := (mem_filter.mp (mem_filter.mp (hF_sub hb)).1).2
        have h4 := hb4 b (mem_filter.mp (mem_filter.mp (hF_sub hb)).1).1
        split_ifs with h <;> omega
    _ = 3 * F.card + (F.filter fun b => b.card = 4).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]

/-- Degree identity for `D6Star` when all blocks have size `≤ 4`:
`d_2(v) + 2 d_T(v) + q_4(v) = 10` for every `v ≠ H.v0`. -/
private lemma deg2_formula_D6 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (v : Fin 13) (hv : v ∈ univ.erase H.v0) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * (T.filter fun b => v ∈ b).card +
      ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 10 := by
  have hvne : v ≠ H.v0 := (mem_erase.mp hv).1
  have hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [hT_def]
  have h12 := deg_eq_12_le4 L hsize hlin hcov hb4 v
  have hL3_eq : (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b) =
      insert (H.starTri (H.colOf v)) (T.filter fun b => v ∈ b) := by
    ext b; simp only [mem_filter, mem_insert, hT_def]
    constructor
    · rintro ⟨⟨hbL, hb3⟩, hvb⟩
      by_cases hv0b : H.v0 ∈ b
      · obtain ⟨c, rfl⟩ := H.hstar_all b (mem_filter.mpr ⟨hbL, hb3⟩) hv0b
        exact Or.inl (congrArg H.starTri (H.hcol_unique v hvne c hvb).symm)
      · exact Or.inr ⟨⟨⟨hbL, hb3⟩, hv0b⟩, hvb⟩
    · rintro (rfl | ⟨⟨⟨hbL, hb3⟩, _⟩, hvb⟩)
      · exact ⟨mem_filter.mp (H.hstar_mem _), H.hcol_mem v hvne⟩
      · exact ⟨⟨hbL, hb3⟩, hvb⟩
  have hnot : H.starTri (H.colOf v) ∉ T.filter fun b => v ∈ b := fun h =>
    (mem_filter.mp (hT_sub (mem_filter.mp h).1)).2 (H.hstar_v0 _)
  have hL3_card : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card =
      1 + (T.filter fun b => v ∈ b).card := by
    rw [hL3_eq, card_insert_of_notMem hnot]; omega
  have hL4_eq : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b) =
      (T.filter fun b => b.card = 4).filter fun b => v ∈ b := by
    ext b; simp only [mem_filter, hT_def]
    constructor
    · rintro ⟨⟨hbL, hb4v⟩, hvb⟩
      refine ⟨⟨⟨⟨hbL, by omega⟩, fun hv0b => ?_⟩, hb4v⟩, hvb⟩
      obtain ⟨c, hc⟩ := H.hstar_all b (mem_filter.mpr ⟨hbL, by omega⟩) hv0b
      have := H.hstar_card c; rw [hc] at this; omega
    · rintro ⟨⟨⟨⟨hbL, _⟩, _⟩, hb4v⟩, hvb⟩; exact ⟨⟨hbL, hb4v⟩, hvb⟩
  rw [hL3_card, hL4_eq] at h12; omega

private lemma pt_q0_b (W dT q4 sIn : ℕ) (hd5 : dT ≤ 5) (hq2 : q4 ≤ 2) (hq : q4 ≤ dT) (hs : sIn ≤ 1)
    (hs1 : sIn = 1 → dT ≤ 1)
    (hW : W = 1 + dT ∨ (dT ≤ 1 ∧ W = 1 + dT + (4 - 2 * dT - q4 - sIn))) :
    3 * W + 3 * dT + 3 * q4 + 3 * sIn ≤ 15 + dT * (dT - 1) + q4 * dT := by
  have : dT = 0 ∨ dT = 1 ∨ dT = 2 ∨ dT = 3 ∨ dT = 4 ∨ dT = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_q1_hi (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (_hd5 : dT ≤ 5) (hfbR : sR + dR ≤ 5) (hfbRc : sRc + dRc ≤ 1)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hs0 : sIn = 1 → dT = 0)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 1 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    4 * W + 4 * dT + 4 * sIn ≤ 16 + dR * (dR - 1) + dT * (dT - 1) := by
  subst hd
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 ∨ dR = 5 := by omega
  have h2 : dRc = 0 ∨ dRc = 1 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_q1_lo (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (_hd5 : dT ≤ 5) (hfbR : sR + dR ≤ 5) (hfbRc : sRc + dRc ≤ 1)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hd0 : dT = 0 → sIn = 1)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 1 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    8 * W ≤ 22 + 2 * dT + dR * (dR - 1) + 2 * (if dT = 0 then 1 else 0) := by
  subst hd
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 ∨ dR = 5 := by omega
  have h2 : dRc = 0 ∨ dRc = 1 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases hW with hW | ⟨_, hW⟩ <;> (try have := hd0 rfl) <;>
    simp only [Nat.add_zero, Nat.zero_add, reduceCtorEq, ↓reduceIte] at * <;> omega

private lemma pt_q2_hi (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 4) (hfbRc : sRc + dRc ≤ 2)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hs0 : sIn = 1 → dT = 0)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 2 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    2 * W + 2 * sIn ≤ 4 + dR * (dR - 1) + 2 * (if dT = 0 then 1 else 0) := by
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> split_ifs <;> omega

private lemma pt_q2_lo (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 4) (hfbRc : sRc + dRc ≤ 2)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hd0 : dT = 0 → sIn = 1)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 2 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    12 * W ≤ 24 + 6 * dR + dR * (dR - 1) := by
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_q3_hi (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 3) (hfbRc : sRc + dRc ≤ 3)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hs0 : sIn = 1 → dT = 0)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 3 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    4 * W + 4 * sIn ≤ 4 + 2 * sR + 2 * dR + dR * (dR - 1) + 4 * (if dT = 0 then 1 else 0) := by
  have h1 : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 := by omega
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases hW with hW | ⟨_, hW⟩ <;> split_ifs <;> omega

private lemma pt_q3_lo (W sR sRc dR dRc dT q4 sIn : ℕ)
    (hs1 : sR + sRc = 1) (hd : dR + dRc = dT) (hfbR : sR + dR ≤ 3) (_hfbRc : sRc + dRc ≤ 3)
    (hq : q4 ≤ dT) (hs : sIn ≤ 1) (hd0 : dT = 0 → sIn = 1)
    (hW : W = sR + dR ∨ (dT ≤ 1 ∧ W + 3 = sR + dR + sRc + dRc + (4 - 2 * dT - q4 - sIn))) :
    3 * W ≤ 3 + 2 * sR + 2 * dR := by
  rcases hW with hW | ⟨_, hW⟩ <;> omega

private lemma pt_sum46 (dT q4 sIn : ℕ) (hd5 : dT ≤ 5) (hq2 : q4 ≤ 2) (hq : q4 ≤ dT) (hs : sIn ≤ 1)
    (hs1 : sIn = 1 → dT ≤ 1) :
    3 * (1 + dT + ((if dT ≤ 1 then 4 - 2 * dT - q4 else 0) - sIn)) + 3 * dT + 3 * q4 + 3 * sIn ≤
      15 + dT * (dT - 1) + q4 * dT := by
  have : dT = 0 ∨ dT = 1 ∨ dT = 2 ∨ dT = 3 ∨ dT = 4 ∨ dT = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- Helper: pick two distinct tight vertices `s₁, s₂` preferring `P_1`, then `P_{2,0}`, then `P_{2,1}`. -/
private lemma exists_two_tight (V' : Finset (Fin 13)) (hV' : 2 ≤ V'.card)
    (need0 : Fin 13 → ℕ) :
    ∃ s₁ s₂ : Fin 13, s₁ ∈ V' ∧ s₂ ∈ V' ∧ s₁ ≠ s₂ ∧
      (∀ v ∈ V', v ≠ s₁ → v ≠ s₂ → need0 v ≤ need0 s₁ ∧ need0 v ≤ need0 s₂) := by
  obtain ⟨s₁, hs₁V', hs₁max⟩ := exists_max_image V' need0 (card_pos.mp (by omega))
  have her_pos : 0 < (V'.erase s₁).card := by rw [card_erase_of_mem hs₁V']; omega
  obtain ⟨s₂, hs₂er, hs₂max⟩ := exists_max_image (V'.erase s₁) need0 (card_pos.mp her_pos)
  refine ⟨s₁, s₂, hs₁V', mem_of_mem_erase hs₂er, (mem_erase.mp hs₂er).1.symm, fun v hv h1 h2 => ?_⟩
  exact ⟨hs₁max v hv, hs₂max v (mem_erase.mpr ⟨h1, hv⟩)⟩

set_option maxHeartbeats 400000 in
/-- Helper: for a proper 6-coloring extending `H.starTri` with `|T| ≤ 6`, `n_4 ∈ {1, 2}`,
a `(E_1, E_2)`-minimal schedule on `Fin 6` for `need(v) = d_2(v) - (7 if v ∈ {s₁, s₂} else 6)`
satisfies `a(c) + b(c) ≤ 8` for every `c : Fin 6`. -/

private lemma exists_peel_order {m : ℕ} (CanLast : Finset (Fin m) → Fin m → Prop)
    (hpeel : ∀ U : Finset (Fin m), U.Nonempty → ∃ c ∈ U, CanLast U c) :
    ∃ ord : Fin m ≃ Fin m,
      ∀ t : Fin m, CanLast (univ.filter fun c => (ord.symm c).1 ≤ t.1) (ord t) := by
  suffices h : ∀ (r : ℕ) (U : Finset (Fin m)), U.card = r →
      ∃ f : Fin r → Fin m, Function.Injective f ∧ univ.image f = U ∧
        ∀ i : Fin r, CanLast (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f j = c) (f i) by
    obtain ⟨f, hfinj, hfimg, hfcan⟩ := h m univ (by simp)
    have hbij : Function.Bijective f :=
      ⟨hfinj, fun y => by
        have hy : y ∈ univ.image f := hfimg.symm ▸ mem_univ y
        obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact ⟨x, rfl⟩⟩
    let ord : Fin m ≃ Fin m := Equiv.ofBijective f hbij
    refine ⟨ord, fun t => ?_⟩
    have heq : (univ.filter fun c => (ord.symm c).1 ≤ t.1) =
        (univ.filter fun c => ∃ j : Fin m, j.1 ≤ t.1 ∧ f j = c) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hle; exact ⟨ord.symm c, hle, ord.apply_symm_apply c⟩
      · rintro ⟨j, hle, rfl⟩
        have : ord.symm (f j) = j := ord.symm_apply_apply j
        rw [this]; exact hle
    rw [heq]; exact hfcan t
  intro r
  induction r with
  | zero =>
    intro U hU
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [card_eq_zero.mp hU]; simp, fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro U hU
    obtain ⟨c_last, hcU, hcan⟩ := hpeel U (card_pos.mp (by omega))
    obtain ⟨f0, hf0inj, hf0img, hf0can⟩ := ih (U.erase c_last) (by rw [card_erase_of_mem hcU, hU]; omega)
    let f : Fin (r + 1) → Fin m := fun i => if h : i.1 < r then f0 ⟨i.1, h⟩ else c_last
    have hf0_ne : ∀ j : Fin r, f0 j ≠ c_last := fun j heq => by
      have hm : f0 j ∈ U.erase c_last := hf0img ▸ mem_image_of_mem f0 (mem_univ j)
      exact (mem_erase.mp hm).1 heq
    have hfinj : Function.Injective f := fun i j hij => by
      dsimp only [f] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (hf0inj hij))
      · exact absurd hij (hf0_ne ⟨i.1, hi⟩)
      · exact absurd hij.symm (hf0_ne ⟨j.1, hj⟩)
      · exact Fin.ext (by omega)
    have hfimg : univ.image f = U := by
      ext x; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; dsimp only [f]; split_ifs with hi
        · exact mem_of_mem_erase (hf0img ▸ mem_image_of_mem f0 (mem_univ (⟨i.1, hi⟩ : Fin r)))
        · exact hcU
      · intro hxU
        by_cases hxc : x = c_last
        · exact ⟨⟨r, Nat.lt_succ_self r⟩, by dsimp only [f]; rw [dif_neg (Nat.lt_irrefl r)]; exact hxc.symm⟩
        · have hx' : x ∈ univ.image f0 := hf0img.symm ▸ mem_erase.mpr ⟨hxc, hxU⟩
          obtain ⟨j, _, rfl⟩ := mem_image.mp hx'
          exact ⟨(⟨j.1, by omega⟩ : Fin (r + 1)), by dsimp only [f]; rw [dif_pos j.2]⟩
    refine ⟨f, hfinj, hfimg, fun i => ?_⟩
    by_cases hi : i.1 < r
    · have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) =
          (univ.filter fun c => ∃ j : Fin r, j.1 ≤ i.1 ∧ f0 j = c) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hle, rfl⟩
          have hjr : j.1 < r := by omega
          exact ⟨⟨j.1, hjr⟩, hle, by dsimp only [f]; rw [dif_pos hjr]⟩
        · rintro ⟨j, hle, rfl⟩
          exact ⟨⟨j.1, by omega⟩, hle, by dsimp only [f]; rw [dif_pos j.2]⟩
      rw [heq]; dsimp only [f]; rw [dif_pos hi]; exact hf0can ⟨i.1, hi⟩
    · have hir : i.1 = r := by omega
      have heq : (univ.filter fun c => ∃ j : Fin (r + 1), j.1 ≤ i.1 ∧ f j = c) = U := by
        rw [← hfimg]; ext c; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, by omega, h⟩⟩
      rw [heq]; dsimp only [f]; rw [dif_neg hi]; exact hcan

end E19D6N4K6

namespace E19D6N4K7

open Finset E19D6N4Engine E19D6N4Color E19D6N4K6
open scoped Classical


/-- Available 2-edges at `v ∉ B` disjoint from `B` (no `v0` assumption needed). -/
private lemma avail_lb_no_v0 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (B : Block13) (v : Fin 13) (hvB : v ∉ B) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e B).card + B.card := by
  let E2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  have hsp : (E2.filter fun e => Disjoint e B).card + (E2.filter fun e => ¬ Disjoint e B).card = E2.card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), filter_union_filter_not_eq]
  suffices hle : (E2.filter fun e => ¬ Disjoint e B).card ≤ B.card by dsimp only [E2] at hsp hle; omega
  have hex : ∀ e ∈ E2.filter (fun e => ¬ Disjoint e B), ∃ w ∈ B, w ∈ e := fun e he => by
    obtain ⟨w, hwe, hwB⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    exact ⟨w, hwB, hwe⟩
  refine card_le_card_of_injOn (fun e => if h : ∃ w ∈ B, w ∈ e then h.choose else v)
    (fun e he => by
      have h := hex e (mem_coe.mp he)
      dsimp only; rw [dif_pos h]; exact mem_coe.mpr h.choose_spec.1)
    (fun e₁ he₁ e₂ he₂ heq => by
      have h1 := hex e₁ (mem_coe.mp he₁); have h2 := hex e₂ (mem_coe.mp he₂)
      dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
      set w := h1.choose
      have hwB : w ∈ B := h1.choose_spec.1
      have hwe1 : w ∈ e₁ := h1.choose_spec.2
      have hwe2 : w ∈ e₂ := heq ▸ h2.choose_spec.2
      have hne : v ≠ w := fun h => hvB (h ▸ hwB)
      have hv1 := (mem_filter.mp (mem_filter.mp (mem_coe.mp he₁)).1).2.2
      have hv2 := (mem_filter.mp (mem_filter.mp (mem_coe.mp he₂)).1).2.2
      by_contra hne_e
      have hsub : ({v, w} : Finset (Fin 13)) ⊆ e₁ ∩ e₂ := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxw
        · exact mem_inter.mpr ⟨hv1, hv2⟩
        · rw [mem_singleton.mp hxw]; exact mem_inter.mpr ⟨hwe1, hwe2⟩
      have h2c : 2 ≤ (e₁ ∩ e₂).card := by
        have := card_le_card hsub; rwa [card_pair hne] at this
      have := hlin e₁ (mem_filter.mp (mem_filter.mp (mem_coe.mp he₁)).1).1
        e₂ (mem_filter.mp (mem_filter.mp (mem_coe.mp he₂)).1).1 hne_e
      omega)

end E19D6N4K7


/-
# `OptA` (`|T| = 7`, `¬C2`, `n_4 = 2`) for `n = 13`, `Δ_{L_3} = 6`

Structure:
- Part 1: Pair-counting bounds on `P = {v ∈ V' | d_T(v) ≤ 1}` (`1 ≤ |P| ≤ 6`, `∑_P need7 ≤ 17`, etc.).
- Part 2: `exists_good_triple_t0` — picks a 3-block `t_0 ∈ T` (`s ∉ t_0`, `|t_0 ∩ P| ≤ 1`) with an
  injective Hall-6 matching `f : ↑(T \ {t_0}) → Fin 6`.
- Part 3: Choice of `Out ⊆ P \ {s}` (`|Out| ≤ 2`, `|P \ Out| ≤ 4`, `sum out_q0 ≤ 1`, `sum need6 ≤ 14`)
  and `max_load ≤ 8` on `Fin 6` via 4 pointwise LP inequalities.
- Part 4: Pure back-peeling on `Fin 6` (`exists_peel_order`) + `c = 6` (`t_0`) last at `t = 6`.
-/

namespace E19D6N4OptA

open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6
open scoped Classical

/- ### Part 1: Pair-counting bounds on `P` for `|T| = 7`, `n_4 = 2` -/

private lemma opta_pair_count_bounds {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hn4_2 : (T.filter fun b => b.card = 4).card = 2) :
    let V' := univ.erase H.v0
    let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
    let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let P := V'.filter fun v => dT v ≤ 1
    1 ≤ P.card ∧ P.card ≤ 6 ∧
    (P.card = 4 → 1 ≤ ∑ v ∈ P, dT v) ∧
    (P.card = 5 → 3 ≤ ∑ v ∈ P, dT v ∧ 7 ≤ 2 * (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v) ∧
    (P.card = 6 → 5 ≤ ∑ v ∈ P, dT v ∧ 1 ≤ ∑ v ∈ P, q4 v ∧ 12 ≤ 2 * (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v) := by
  intro V' dT q4 P
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let Q := V' \ P
  have hP_sub : P ⊆ V' := filter_subset _ _
  have hPQ_card : P.card + Q.card = 12 := by
    have h := card_sdiff_add_card_eq_card hP_sub
    change Q.card + P.card = V'.card at h; omega
  let T4 := T.filter fun b => b.card = 4
  let T3 := T.filter fun b => b.card = 3
  have hT_part : T = T3 ∪ T4 := by
    ext b; simp only [T3, T4, mem_union, mem_filter]
    constructor
    · intro hb
      have h3 := (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).2
      have h4 := hb4 b (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).1
      by_cases h : b.card = 4
      · exact Or.inr ⟨hb, h⟩
      · exact Or.inl ⟨hb, by omega⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hdj_34 : Disjoint T3 T4 := disjoint_filter.mpr fun _ _ h3 h4 => by omega
  have hT3_5 : T3.card = 5 := by
    have := card_union_of_disjoint hdj_34
    rw [← hT_part, hT7, hn4_2] at this; omega
  have hT4_2 : T4.card = 2 := hn4_2
  have hsum_dT_V' : ∑ v ∈ V', dT v = 23 := by
    have h1 := sum_deg_eq_cards H hb4 T hT_sub
    change ∑ v ∈ V', dT v = 3 * T.card + T4.card at h1; omega
  have hsum_q4_V' : ∑ v ∈ V', q4 v = 8 := by
    have h1 := sum_deg_eq_cards H hb4 T4 ((filter_subset _ _).trans hT_sub)
    have h44 : T4.filter (fun b => b.card = 4) = T4 := filter_true_of_mem fun b hb => (mem_filter.mp hb).2
    rw [h44] at h1; change ∑ v ∈ V', q4 v = 3 * T4.card + T4.card at h1; omega
  have hsum_dT_PQ : ∑ v ∈ P, dT v + ∑ v ∈ Q, dT v = 23 := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hP_sub, hsum_dT_V']
  have hsum_q4_PQ : ∑ v ∈ P, q4 v + ∑ v ∈ Q, q4 v = 8 := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hP_sub, hsum_q4_V']
  have hP_ge1 : 1 ≤ P.card := by
    have hQ2 : 2 * Q.card ≤ ∑ v ∈ Q, dT v := by
      calc 2 * Q.card = ∑ _v ∈ Q, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Q, dT v := sum_le_sum fun v hv => by
            have hnotP := (mem_sdiff.mp hv).2
            have hvV' := (mem_sdiff.mp hv).1
            by_contra hlt; exact hnotP (mem_filter.mpr ⟨hvV', by omega⟩)
    omega
  let SQ : Finset (Fin 6) := univ.filter fun c => (H.starTri c).erase H.v0 ⊆ Q
  have hmQ_lb : Q.card ≤ 6 + SQ.card := by
    have hpart : ∑ c : Fin 6, ((H.starTri c).erase H.v0 ∩ Q).card = Q.card := by
      have hpw : ((univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0 ∩ Q) := by
        intro c1 _ c2 _ hne
        refine disjoint_left.mpr fun x h1 h2 => hne ?_
        have hx1 := mem_erase.mp (mem_inter.mp h1).1
        have hx2 := mem_erase.mp (mem_inter.mp h2).1
        exact (H.hcol_unique x hx1.1 c1 hx1.2).symm.trans (H.hcol_unique x hx1.1 c2 hx2.2)
      rw [← card_biUnion hpw]
      congr 1; ext x; simp only [mem_biUnion, mem_univ, true_and, mem_inter, mem_erase]
      constructor
      · rintro ⟨_, _, hxQ⟩; exact hxQ
      · intro hxQ
        have hxne : x ≠ H.v0 := (mem_erase.mp (mem_sdiff.mp hxQ).1).1
        exact ⟨H.colOf x, ⟨hxne, H.hcol_mem x hxne⟩, hxQ⟩
    rw [← hpart]
    calc ∑ c : Fin 6, ((H.starTri c).erase H.v0 ∩ Q).card
        ≤ ∑ c : Fin 6, (1 + if c ∈ SQ then 1 else 0) := sum_le_sum fun c _ => by
          have hle2 : ((H.starTri c).erase H.v0 ∩ Q).card ≤ 2 := by
            have := card_le_card (inter_subset_left (s₁ := (H.starTri c).erase H.v0) (s₂ := Q))
            rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c] at this; omega
          by_cases hc : c ∈ SQ
          · rw [if_pos hc]; omega
          · rw [if_neg hc]
            have hlt : ((H.starTri c).erase H.v0 ∩ Q).card < 2 := by
              by_contra hge
              have heq2 : ((H.starTri c).erase H.v0 ∩ Q).card = ((H.starTri c).erase H.v0).card := by
                rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]; omega
              have heq := eq_of_subset_of_card_le inter_subset_left (le_of_eq heq2.symm)
              exact hc (mem_filter.mpr ⟨mem_univ _, heq ▸ inter_subset_right⟩)
            omega
      _ = 6 + SQ.card := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
  let StarQ := SQ.image H.starTri
  let AllQ := StarQ ∪ T
  have hdj_ST : Disjoint StarQ T := disjoint_left.mpr fun b hb1 hb2 => by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hb1
    exact (mem_filter.mp (hT_sub hb2)).2 (H.hstar_v0 c)
  have hAllQ_sub : AllQ ⊆ L := union_subset
    (fun b hb => by obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact (mem_filter.mp (H.hstar_mem c)).1)
    (fun b hb => (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).1)
  have hpair_ub : ∑ b ∈ AllQ, (b ∩ Q).card * ((b ∩ Q).card - 1) ≤ Q.card * (Q.card - 1) := by
    let pairs (s : Finset (Fin 13)) : Finset (Fin 13 × Fin 13) := (s ×ˢ s).filter fun p => p.1 ≠ p.2
    have hpairs_card : ∀ s : Finset (Fin 13), (pairs s).card = s.card * (s.card - 1) := fun s => by
      have hdiag : (s ×ˢ s).filter (fun p => p.1 = p.2) = s.image (fun x => (x, x)) := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ha, _⟩, e⟩ => ⟨a, ha, rfl, e⟩, fun ⟨x, hx, e1, e2⟩ => ⟨⟨e1 ▸ hx, e2 ▸ hx⟩, e1.symm.trans e2⟩⟩
      have hdj_p : Disjoint (pairs s) ((s ×ˢ s).filter fun p => p.1 = p.2) :=
        disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hun_p : pairs s ∪ (s ×ˢ s).filter (fun p => p.1 = p.2) = s ×ˢ s := by
        ext p; simp only [pairs, mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hp => by by_cases h : p.1 = p.2; exact Or.inr ⟨hp, h⟩; exact Or.inl ⟨hp, h⟩⟩
      have hc := card_union_of_disjoint hdj_p
      rw [hun_p, card_product, hdiag, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)] at hc
      cases hs : s.card with
      | zero => rw [hs] at hc; omega
      | succ k => rw [hs] at hc; simp only [Nat.add_sub_cancel]; nlinarith
    have hpw : (AllQ : Set Block13).PairwiseDisjoint (fun b => pairs (b ∩ Q)) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun p hpa hpb => ?_
      have h1 := mem_filter.mp hpa; have h2 := mem_filter.mp hpb
      have hp1 : p.1 ∈ a ∩ b := mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp h1.1).1).1, (mem_inter.mp (mem_product.mp h2.1).1).1⟩
      have hp2 : p.2 ∈ a ∩ b := mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp h1.1).2).1, (mem_inter.mp (mem_product.mp h2.1).2).1⟩
      have hle := (card_le_card (insert_subset hp1 (singleton_subset_iff.mpr hp2))).trans
        (hlin a (hAllQ_sub ha) b (hAllQ_sub hb) hne)
      rw [card_pair h1.2] at hle; omega
    have hsub : AllQ.biUnion (fun b => pairs (b ∩ Q)) ⊆ pairs Q := fun p hp => by
      obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
      have h1 := mem_filter.mp hpb
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp h1.1).1).2,
        (mem_inter.mp (mem_product.mp h1.1).2).2⟩, h1.2⟩
    have hle := card_le_card hsub
    rw [card_biUnion hpw, hpairs_card Q] at hle
    exact (sum_congr rfl fun b _ => (hpairs_card (b ∩ Q)).symm) ▸ hle
  have hStarQ_sum : ∑ b ∈ StarQ, (b ∩ Q).card * ((b ∩ Q).card - 1) = 2 * SQ.card := by
    rw [sum_image (fun c1 _ c2 _ h => H.hstar_inj h)]
    calc ∑ c ∈ SQ, (H.starTri c ∩ Q).card * ((H.starTri c ∩ Q).card - 1)
        = ∑ _c ∈ SQ, 2 := sum_congr rfl fun c hc => by
          have hsubQ : (H.starTri c).erase H.v0 ⊆ Q := (mem_filter.mp hc).2
          have heq : H.starTri c ∩ Q = (H.starTri c).erase H.v0 := by
            ext x; simp only [mem_inter, mem_erase]
            exact ⟨fun ⟨hx1, hx2⟩ => ⟨(mem_erase.mp (mem_sdiff.mp hx2).1).1, hx1⟩,
              fun hx => ⟨hx.2, hsubQ (mem_erase.mpr hx)⟩⟩
          rw [heq, card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
      _ = 2 * SQ.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [sum_union hdj_ST, hStarQ_sum] at hpair_ub
  have hsum_bQ_T : ∑ b ∈ T, (b ∩ Q).card = ∑ v ∈ Q, dT v := by
    have h1 : ∀ b ∈ T, (b ∩ Q).card = (Q.filter fun v => v ∈ b).card := fun b _ => by
      congr 1; ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    rw [sum_congr rfl h1]; simp_rw [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun v _ => by dsimp only [dT]; rw [card_filter]
  have hsum_bQ_T4 : ∑ b ∈ T4, (b ∩ Q).card = ∑ v ∈ Q, q4 v := by
    have h1 : ∀ b ∈ T4, (b ∩ Q).card = (Q.filter fun v => v ∈ b).card := fun b _ => by
      congr 1; ext v; simp only [mem_inter, mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
    rw [sum_congr rfl h1]; simp_rw [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun v _ => by dsimp only [q4]; rw [card_filter]
  have hineqA : 50 + 2 * SQ.card ≤ Q.card * (Q.card - 1) + 4 * ∑ v ∈ P, dT v := by
    have hpt : ∀ b ∈ T, 4 * (b ∩ Q).card ≤ (b ∩ Q).card * ((b ∩ Q).card - 1) + 6 := fun b hb => by
      have hle4 : (b ∩ Q).card ≤ 4 := (card_le_card inter_subset_left).trans
        (hb4 b (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).1)
      interval_cases (b ∩ Q).card <;> omega
    have hsum := sum_le_sum hpt
    rw [← mul_sum, hsum_bQ_T, sum_add_distrib, sum_const, hT7, smul_eq_mul] at hsum
    omega
  have hineqB : 54 + 2 * SQ.card ≤ Q.card * (Q.card - 1) + 4 * ∑ v ∈ P, dT v + 2 * ∑ v ∈ P, q4 v := by
    have hpt3 : ∀ b ∈ T3, 4 * (b ∩ Q).card ≤ (b ∩ Q).card * ((b ∩ Q).card - 1) + 6 := fun b hb => by
      have hle3 : (b ∩ Q).card ≤ 3 := (card_le_card inter_subset_left).trans (le_of_eq (mem_filter.mp hb).2)
      interval_cases (b ∩ Q).card <;> omega
    have hpt4 : ∀ b ∈ T4, 6 * (b ∩ Q).card ≤ (b ∩ Q).card * ((b ∩ Q).card - 1) + 12 := fun b hb => by
      have hle4 : (b ∩ Q).card ≤ 4 := (card_le_card inter_subset_left).trans (le_of_eq (mem_filter.mp hb).2)
      interval_cases (b ∩ Q).card <;> omega
    have hs3 := sum_le_sum hpt3
    have hs4 := sum_le_sum hpt4
    rw [← mul_sum, sum_add_distrib, sum_const, hT3_5, smul_eq_mul] at hs3
    rw [← mul_sum, sum_add_distrib, sum_const, hn4_2, smul_eq_mul] at hs4
    have hT_split_Q : ∑ b ∈ T, (b ∩ Q).card = ∑ b ∈ T3, (b ∩ Q).card + ∑ b ∈ T4, (b ∩ Q).card := by
      rw [hT_part, sum_union hdj_34]
    have hT_split_p : ∑ b ∈ T, (b ∩ Q).card * ((b ∩ Q).card - 1) =
        ∑ b ∈ T3, (b ∩ Q).card * ((b ∩ Q).card - 1) + ∑ b ∈ T4, (b ∩ Q).card * ((b ∩ Q).card - 1) := by
      rw [hT_part, sum_union hdj_34]
    omega
  have hsum_dT_P_le : ∑ v ∈ P, dT v ≤ P.card := by
    calc ∑ v ∈ P, dT v ≤ ∑ _v ∈ P, 1 := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ = P.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hP_le6 : P.card ≤ 6 := by
    by_contra hgt
    have hQ_le5 : Q.card ≤ 5 := by omega
    interval_cases hQ : Q.card <;> omega
  have hP6_q4 : P.card = 6 → 1 ≤ ∑ v ∈ P, q4 v := by
    intro hP6
    have hQ6 : Q.card = 6 := by omega
    obtain ⟨b₁, b₂, hb12, hT4_eq⟩ := card_eq_two.mp hT4_2
    have hb₁4 : b₁ ∈ T4 := hT4_eq ▸ mem_insert_self b₁ {b₂}
    have hb₂4 : b₂ ∈ T4 := hT4_eq ▸ mem_insert_of_mem (mem_singleton_self b₂)
    have hsum_b : (b₁ ∩ Q).card + (b₂ ∩ Q).card = ∑ v ∈ Q, q4 v := by
      rw [← hsum_bQ_T4, hT4_eq, sum_pair hb12]
    have hinter : ((b₁ ∩ Q) ∩ (b₂ ∩ Q)).card ≤ 1 := by
      have hsub : (b₁ ∩ Q) ∩ (b₂ ∩ Q) ⊆ b₁ ∩ b₂ := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
      exact (card_le_card hsub).trans (hlin b₁ (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hb₁4).1)).1).1
        b₂ (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp hb₂4).1)).1).1 hb12)
    have hun : ((b₁ ∩ Q) ∪ (b₂ ∩ Q)).card ≤ 6 :=
      (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (le_of_eq hQ6)
    have hcu := card_union_add_card_inter (b₁ ∩ Q) (b₂ ∩ Q)
    omega
  refine ⟨hP_ge1, hP_le6, ?_, ?_, ?_⟩
  · intro hP4; have hQ8 : Q.card = 8 := by omega
    rw [hQ8] at hineqB hmQ_lb
    have hq_le_d : ∑ v ∈ P, q4 v ≤ ∑ v ∈ P, dT v := sum_le_sum fun v _ =>
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    omega
  · intro hP5; have hQ7 : Q.card = 7 := by omega
    rw [hQ7] at hineqA hineqB hmQ_lb; omega
  · intro hP6; have hQ6 : Q.card = 6 := by omega
    have hq1 := hP6_q4 hP6
    rw [hQ6] at hineqA hineqB; omega

/- ### Part 2: `exists_good_triple_t0` — pick 3-block `t_0` with `s ∉ t_0`, `|t_0 ∩ P| ≤ 1`, and Hall-6 matching on `T \ {t_0}` -/

private lemma exists_good_triple_t0 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hn4_2 : (T.filter fun b => b.card = 4).card = 2)
    (hnoC2 : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t)
    (P : Finset (Fin 13))
    (hP_def : P = (univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)
    (hP_le6 : P.card ≤ 6)
    (s : Fin 13) (hsP : s ∈ P) :
    ∃ t0 ∈ T, t0.card = 3 ∧ s ∉ t0 ∧ (t0 ∩ P).card ≤ 1 ∧
      ∃ f : ↑(T.erase t0) → Fin 6, Function.Injective f ∧ ∀ t : ↑(T.erase t0), f t ∈ H.avail t.1 := by
  let T3 := T.filter fun b => b.card = 3
  let T4 := T.filter fun b => b.card = 4
  have hT_part : T = T3 ∪ T4 := by
    ext b; simp only [T3, T4, mem_union, mem_filter]
    constructor
    · intro hb
      have h3 := (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).2
      have h4 := hb4 b (mem_filter.mp (mem_filter.mp (hT_sub hb)).1).1
      by_cases h : b.card = 4
      · exact Or.inr ⟨hb, h⟩
      · exact Or.inl ⟨hb, by omega⟩
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
  have hT3_5 : T3.card = 5 := by
    have hdj : Disjoint T3 T4 := disjoint_filter.mpr fun _ _ h3 h4 => by omega
    have := card_union_of_disjoint hdj; rw [← hT_part, hT7, hn4_2] at this; omega
  have hhit2_le4 : ∀ c1 c2 : Fin 6, c1 ≠ c2 →
      (T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t).card ≤ 4 := fun c1 c2 hne =>
    (card_le_card (filter_subset_filter _ hT_sub)).trans (H.card_hit_two_le_four hlin c1 c2 hne)
  by_cases hC3 : ∃ S3 : Finset (Fin 6), S3.card = 3 ∧ 4 ≤ (T.filter fun t => S3 ⊆ H.hit t).card
  · -- Case C3: Pasch 4-family P4 lies in Vp (disjoint from P!), contains ≥ 2 triples; pick any triple t0 ∈ P4!
    obtain ⟨S3, hS3, hP4_ge4⟩ := hC3
    let P4 := T.filter fun t => S3 ⊆ H.hit t
    let Vp := S3.biUnion fun c => (H.starTri c).erase H.v0
    have hVp6 : Vp.card = 6 := by
      have hpw : (S3 : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0) := fun c1 _ c2 _ hne =>
        disjoint_left.mpr fun x h1 h2 => hne ((H.hcol_unique x (mem_erase.mp h1).1 c1 (mem_erase.mp h1).2).symm.trans
          (H.hcol_unique x (mem_erase.mp h2).1 c2 (mem_erase.mp h2).2))
      rw [card_biUnion hpw]
      calc _ = ∑ _c ∈ S3, 2 := sum_congr rfl fun c _ => by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
        _ = 6 := by rw [sum_const, smul_eq_mul, hS3]
    have hP4_inter3 : ∀ t ∈ P4, (t ∩ Vp).card = 3 := fun t ht => by
      have htT := (mem_filter.mp ht).1
      have hS3h := (mem_filter.mp ht).2
      have hnv0 := (mem_filter.mp (hT_sub htT)).2
      have h1 : ∀ c ∈ S3, ((H.starTri c).erase H.v0 ∩ t).card = 1 := fun c hc => by
        have hne := (H.hit_mem_iff t hnv0 c).mp (hS3h hc)
        obtain ⟨x, hx⟩ := hne
        have hxt := (mem_inter.mp hx).1; have hxc := (mem_inter.mp hx).2
        have hxne : x ≠ H.v0 := fun e => hnv0 (e ▸ hxt)
        have hge1 : 1 ≤ ((H.starTri c).erase H.v0 ∩ t).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hxne, hxc⟩, hxt⟩⟩
        have hle1 : ((H.starTri c).erase H.v0 ∩ t).card ≤ 1 := by
          have hsub : (H.starTri c).erase H.v0 ∩ t ⊆ H.starTri c ∩ t := inter_subset_inter_right (erase_subset _ _)
          exact (card_le_card hsub).trans (hlin (H.starTri c) (mem_filter.mp (H.hstar_mem c)).1
            t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1 (fun e => hnv0 (e ▸ H.hstar_v0 c)))
        omega
      have heq : t ∩ Vp = S3.biUnion fun c => (H.starTri c).erase H.v0 ∩ t := by
        ext x; simp only [Vp, mem_inter, mem_biUnion]; exact ⟨fun ⟨a, c, hc, b⟩ => ⟨c, hc, b, a⟩, fun ⟨c, hc, b, a⟩ => ⟨a, c, hc, b⟩⟩
      have hpw : (S3 : Set (Fin 6)).PairwiseDisjoint (fun c => (H.starTri c).erase H.v0 ∩ t) := fun c1 _ c2 _ hne =>
        disjoint_left.mpr fun x h1 h2 => hne ((H.hcol_unique x (mem_erase.mp (mem_inter.mp h1).1).1 c1 (mem_erase.mp (mem_inter.mp h1).1).2).symm.trans
          (H.hcol_unique x (mem_erase.mp (mem_inter.mp h2).1).1 c2 (mem_erase.mp (mem_inter.mp h2).1).2))
      rw [heq, card_biUnion hpw]
      calc _ = ∑ _c ∈ S3, 1 := sum_congr rfl h1
        _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, hS3]
    obtain ⟨ca, hca, S3_rest, hrest_card, _⟩ : ∃ ca ∈ S3, ∃ cb ∈ S3, ca ≠ cb := by
      obtain ⟨ca, hca⟩ := card_pos.mp (by omega : 0 < S3.card)
      obtain ⟨cb, hcb⟩ := card_pos.mp (by rw [card_erase_of_mem hca]; omega : 0 < (S3.erase ca).card)
      exact ⟨ca, hca, cb, mem_of_mem_erase hcb, (mem_erase.mp hcb).1.symm⟩
    have hP4_le4 : P4.card ≤ 4 :=
      (card_le_card fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2 hca, (mem_filter.mp ht).2 hrest_card⟩).trans
        (hhit2_le4 ca S3_rest ‹ca ≠ S3_rest›)
    have hP4_4 : P4.card = 4 := by change 4 ≤ P4.card at hP4_ge4; omega
    have hVp_deg2 : ∀ v ∈ Vp, 2 ≤ (P4.filter fun t => v ∈ t).card := fun v hv => by
      obtain ⟨c, hcS3, hvc⟩ := mem_biUnion.mp hv
      obtain ⟨c', hc'S3, hcc'⟩ : ∃ c' ∈ S3, c' ≠ c := by
        obtain ⟨c', hc'⟩ := card_pos.mp (by rw [card_erase_of_mem hcS3]; omega : 0 < (S3.erase c).card)
        exact ⟨c', mem_of_mem_erase hc', (mem_erase.mp hc').1⟩
      have hcard_c : ((H.starTri c).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
      obtain ⟨u, hu_mem⟩ := card_pos.mp (by rw [card_erase_of_mem hvc, hcard_c]; omega : 0 < (((H.starTri c).erase H.v0).erase v).card)
      have huv : u ≠ v := (mem_erase.mp hu_mem).1
      have huc : u ∈ (H.starTri c).erase H.v0 := mem_of_mem_erase hu_mem
      have hpair_eq : (H.starTri c).erase H.v0 = {v, u} := (eq_of_subset_of_card_le
        (insert_subset hvc (singleton_subset_iff.mpr huc)) (by rw [card_pair huv.symm, hcard_c])).symm
      have hu_le2 : (P4.filter fun t => u ∈ t).card ≤ 2 := by
        have hcard_c' : ((H.starTri c').erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c'), H.hstar_card c']
        rw [← hcard_c']
        have hpick : ∀ t ∈ P4.filter (fun t => u ∈ t), ∃ y ∈ (H.starTri c').erase H.v0, y ∈ t := fun t ht => by
          have htP4 := (mem_filter.mp ht).1
          have htT := (mem_filter.mp htP4).1
          have hnv0 := (mem_filter.mp (hT_sub htT)).2
          obtain ⟨y, hy⟩ := (H.hit_mem_iff t hnv0 c').mp ((mem_filter.mp htP4).2 hc'S3)
          exact ⟨y, mem_erase.mpr ⟨fun e => hnv0 (e ▸ (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩, (mem_inter.mp hy).1⟩
        refine card_le_card_of_injOn (fun t => if h : t ∈ P4.filter (fun t => u ∈ t) then (hpick t h).choose else H.v0)
          (fun t ht => by
            have htm := mem_coe.mp ht; dsimp only; rw [dif_pos htm]; exact mem_coe.mpr (hpick t htm).choose_spec.1)
          (fun t1 ht1 t2 ht2 heq => by
            have h1 := mem_coe.mp ht1; have h2 := mem_coe.mp ht2
            dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
            set y := (hpick t1 h1).choose
            have hy1 : y ∈ t1 := (hpick t1 h1).choose_spec.2
            have hy2 : y ∈ t2 := heq ▸ (hpick t2 h2).choose_spec.2
            have hy_c' : y ∈ (H.starTri c').erase H.v0 := (hpick t1 h1).choose_spec.1
            have huy : u ≠ y := fun e => hcc' ((H.hcol_unique y (mem_erase.mp hy_c').1 c' (mem_erase.mp hy_c').2).symm.trans
              (e ▸ H.hcol_unique u (mem_erase.mp huc).1 c (mem_erase.mp huc).2))
            by_contra hne
            have hsub : ({u, y} : Block13) ⊆ t1 ∩ t2 := insert_subset
              (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, hy2⟩))
            have hle := (card_le_card hsub).trans (hlin t1
              (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp (mem_filter.mp h1).1).1)).1).1
              t2 (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp (mem_filter.mp h2).1).1)).1).1 hne)
            rw [card_pair huy] at hle; omega)
      have hcov_P4 : P4 ⊆ (P4.filter fun t => v ∈ t) ∪ (P4.filter fun t => u ∈ t) := fun t ht => by
        have htT := (mem_filter.mp ht).1
        have hnv0 := (mem_filter.mp (hT_sub htT)).2
        obtain ⟨x, hx⟩ := (H.hit_mem_iff t hnv0 c).mp ((mem_filter.mp ht).2 hcS3)
        have hxc : x ∈ (H.starTri c).erase H.v0 := mem_erase.mpr ⟨fun e => hnv0 (e ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
        rw [hpair_eq, mem_insert, mem_singleton] at hxc
        rcases hxc with rfl | rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨ht, (mem_inter.mp hx).1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ht, (mem_inter.mp hx).1⟩)
      have hle := (card_le_card hcov_P4).trans (card_union_le _ _)
      omega
    have hVp_disj_P : Disjoint Vp P := disjoint_left.mpr fun v hvV hvP => by
      have h2 := hVp_deg2 v hvV
      rw [hP_def] at hvP
      have h1 := (mem_filter.mp hvP).2
      have hle := card_le_card (filter_subset_filter (fun t => v ∈ t) (filter_subset (fun t => S3 ⊆ H.hit t) T))
      change (P4.filter fun t => v ∈ t).card ≤ (T.filter fun b => v ∈ b).card at hle
      omega
    have hP4_3_pos : 0 < (P4.filter fun t => t.card = 3).card := by
      have hsub : P4 \ (P4.filter fun t => t.card = 3) ⊆ T4 := fun t ht => by
        obtain ⟨htP4, hnt3⟩ := mem_sdiff.mp ht
        have htT := (mem_filter.mp htP4).1
        have h3 := (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).2
        have h4 := hb4 t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
        have hne3 : t.card ≠ 3 := fun e => hnt3 (mem_filter.mpr ⟨htP4, e⟩)
        exact mem_filter.mpr ⟨htT, by omega⟩
      have hle := card_le_card hsub
      have hT4_2 : T4.card = 2 := hn4_2
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun t => t.card = 3) P4)
      omega
    obtain ⟨t0, ht0_mem⟩ := card_pos.mp hP4_3_pos
    have ht0_P4 : t0 ∈ P4 := (mem_filter.mp ht0_mem).1
    have ht0_T : t0 ∈ T := (mem_filter.mp ht0_P4).1
    have ht0_3 : t0.card = 3 := (mem_filter.mp ht0_mem).2
    have ht0_sub_Vp : t0 ⊆ Vp := by
      have heq : t0 ∩ Vp = t0 := eq_of_subset_of_card_le inter_subset_left (by rw [hP4_inter3 t0 ht0_P4, ht0_3])
      exact heq ▸ inter_subset_right
    have ht0_disj_P : t0 ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left ht0_sub_Vp hVp_disj_P)
    have hs_nt0 : s ∉ t0 := fun h => by
      have : s ∈ t0 ∩ P := mem_inter.mpr ⟨h, hsP⟩
      rw [ht0_disj_P] at this; exact notMem_empty s this
    let T' := T.erase t0
    have hT'_sub : T' ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := (erase_subset _ _).trans hT_sub
    have hT'6 : T'.card = 6 := by rw [card_erase_of_mem ht0_T, hT7]
    have hn4_T' : (T'.filter fun b => b.card = 4).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (le_of_eq hn4_2)
    have hnoC2' : T'.card = 6 → ∀ c : Fin 6, ∃ t ∈ T', c ∈ H.avail t := by
      intro _ c0
      by_contra hall; push Not at hall
      have hhit_all : ∀ t ∈ T', c0 ∈ H.hit t := fun t ht => by
        by_contra hnh; exact hall t ht (mem_sdiff.mpr ⟨mem_univ c0, hnh⟩)
      obtain ⟨t_av, ht_avT, hc0_av⟩ := hnoC2 c0
      have ht_av_eq : t_av = t0 := by
        by_contra hne
        exact (mem_sdiff.mp hc0_av).2 (hhit_all t_av (mem_erase.mpr ⟨hne, ht_avT⟩))
      have hc0_notS3 : c0 ∉ S3 := fun hcS3 =>
        (mem_sdiff.mp hc0_av).2 (ht_av_eq ▸ (mem_filter.mp ht0_P4).2 hcS3)
      have hsub4 : P4.erase t0 ⊆ T4 := fun t ht => by
        have htP4 := mem_of_mem_erase ht
        have htT' : t ∈ T' := mem_erase.mpr ⟨(mem_erase.mp ht).1, (mem_filter.mp htP4).1⟩
        have hsub_hit : insert c0 S3 ⊆ H.hit t := insert_subset (hhit_all t htT') (mem_filter.mp htP4).2
        have hc4 := card_le_card hsub_hit
        rw [card_insert_of_notMem hc0_notS3, hS3, H.hit_card_eq hlin t (hT_sub (mem_filter.mp htP4).1)] at hc4
        have hle4 := hb4 t (mem_filter.mp (mem_filter.mp (hT_sub (mem_filter.mp htP4).1)).1).1
        exact mem_filter.mpr ⟨(mem_filter.mp htP4).1, by omega⟩
      have hle := card_le_card hsub4
      rw [card_erase_of_mem ht0_P4, hP4_4, hn4_2] at hle; omega
    have hnoC3' : ∀ S3' : Finset (Fin 6), S3'.card = 3 → (T'.filter fun t => S3' ⊆ H.hit t).card ≤ 3 := by
      intro S3' hS3'
      by_contra hgt
      let P4' := T'.filter fun t => S3' ⊆ H.hit t
      have hP4'_ge4 : 4 ≤ P4'.card := by change ¬ (P4'.card ≤ 3) at hgt; omega
      have ht0_notP4' : t0 ∉ P4' := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hS3_ne : S3' ≠ S3 := fun e => by
        have hsub : P4' ⊆ P4.erase t0 := fun t ht => mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp ht).1).1,
          mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp ht).1, e ▸ (mem_filter.mp ht).2⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem ht0_P4, hP4_4] at hle; omega
      have hinter_le2 : (S3 ∩ S3').card ≤ 2 := by
        by_contra hge
        have heq1 : S3 ∩ S3' = S3 := eq_of_subset_of_card_le inter_subset_left (by omega)
        have heq2 : S3 ∩ S3' = S3' := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hS3_ne (heq2.symm.trans heq1)
      by_cases hi2 : (S3 ∩ S3').card = 2
      · obtain ⟨c1, c2, hc12, hi_eq⟩ := card_eq_two.mp hi2
        have hc1 : c1 ∈ S3 ∧ c1 ∈ S3' := mem_inter.mp (hi_eq ▸ mem_insert_self c1 {c2})
        have hc2 : c2 ∈ S3 ∧ c2 ∈ S3' := mem_inter.mp (hi_eq ▸ mem_insert_of_mem (mem_singleton_self c2))
        have hsub5 : insert t0 P4' ⊆ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := by
          intro t ht
          rcases mem_insert.mp ht with rfl | ht'
          · exact mem_filter.mpr ⟨ht0_T, (mem_filter.mp ht0_P4).2 hc1.1, (mem_filter.mp ht0_P4).2 hc2.1⟩
          · exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp ht').1,
              (mem_filter.mp ht').2 hc1.2, (mem_filter.mp ht').2 hc2.2⟩
        have hle := (card_le_card hsub5).trans (hhit2_le4 c1 c2 hc12)
        rw [card_insert_of_notMem ht0_notP4'] at hle; omega
      · -- |S3 ∩ S3'| ≤ 1 => |S3 ∪ S3'| ≥ 5, but P4 ∩ P4' is nonempty (4 + 4 > 7)!
        have hun_ge5 : 5 ≤ (S3 ∪ S3').card := by
          have := card_union_add_card_inter S3 S3'; omega
        have hP4_inter_pos : 0 < (P4 ∩ P4').card := by
          have hsub_T : P4 ∪ P4' ⊆ T := union_subset (filter_subset _ _)
            ((filter_subset _ _).trans (erase_subset _ _))
          have hle := (card_le_card hsub_T).trans (le_of_eq hT7)
          have := card_union_add_card_inter P4 P4'; omega
        obtain ⟨t, ht⟩ := card_pos.mp hP4_inter_pos
        have hsub_hit : S3 ∪ S3' ⊆ H.hit t := union_subset (mem_filter.mp (mem_inter.mp ht).1).2
          (mem_filter.mp (mem_inter.mp ht).2).2
        have hle := card_le_card hsub_hit
        have htT : t ∈ T := (mem_filter.mp (mem_inter.mp ht).1).1
        rw [H.hit_card_eq hlin t (hT_sub htT)] at hle
        have h4 := hb4 t (mem_filter.mp (mem_filter.mp (hT_sub htT)).1).1
        omega
    obtain ⟨f, hfinj, hfav⟩ := exists_k6_l1 H hlin hb4 T' hT'_sub (le_of_eq hT'6) hn4_T' hnoC2' hnoC3'
    exact ⟨t0, ht0_T, ht0_3, hs_nt0, by rw [ht0_disj_P, card_empty]; omega, f, hfinj, hfav⟩
  · -- Case ¬C3(T): at most 1 color is a 6-hitter, and ≥ 2 triples in T3 have s ∉ t ∧ |t ∩ P| ≤ 1!
    push Not at hC3
    let Bad := T3.filter fun t => s ∈ t ∨ 2 ≤ (t ∩ P).card
    have hpw_P : (Bad : Set Block13).PairwiseDisjoint (fun t => t ∩ P) := fun t1 ht1 t2 ht2 hne =>
      disjoint_left.mpr fun v hv1 hv2 => by
        have hvP : v ∈ P := (mem_inter.mp hv1).2
        rw [hP_def] at hvP
        have hle1 := (mem_filter.mp hvP).2
        have hsub : ({t1, t2} : Finset Block13) ⊆ T.filter fun b => v ∈ b :=
          insert_subset (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht1).1).1, (mem_inter.mp hv1).1⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht2).1).1, (mem_inter.mp hv2).1⟩))
        have hc2 := card_le_card hsub; rw [card_pair hne] at hc2; omega
    have hBad_le3 : Bad.card ≤ 3 := by
      have hbi_sub : Bad.biUnion (fun t => t ∩ P) ⊆ P := biUnion_subset.mpr fun _ _ => inter_subset_right
      have hsum_le6 : ∑ t ∈ Bad, (t ∩ P).card ≤ 6 := by
        rw [← card_biUnion hpw_P]; exact (card_le_card hbi_sub).trans hP_le6
      by_cases hex_s : ∃ ts ∈ Bad, s ∈ ts
      · obtain ⟨ts, htsB, hsts⟩ := hex_s
        have hts_ge1 : 1 ≤ (ts ∩ P).card := card_pos.mpr ⟨s, mem_inter.mpr ⟨hsts, hsP⟩⟩
        have hrest_ge2 : 2 * (Bad.erase ts).card ≤ ∑ t ∈ Bad.erase ts, (t ∩ P).card := by
          calc 2 * (Bad.erase ts).card = ∑ _t ∈ Bad.erase ts, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ t ∈ Bad.erase ts, (t ∩ P).card := sum_le_sum fun t ht => by
                have htB := mem_of_mem_erase ht
                have hne_ts := (mem_erase.mp ht).1
                rcases (mem_filter.mp htB).2 with hst | hge2
                · exfalso
                  exact disjoint_left.mp (hpw_P htB htsB hne_ts) (mem_inter.mpr ⟨hst, hsP⟩) (mem_inter.mpr ⟨hsts, hsP⟩)
                · exact hge2
        rw [← add_sum_erase Bad (fun t => (t ∩ P).card) htsB] at hsum_le6
        rw [card_erase_of_mem htsB] at hrest_ge2; omega
      · push Not at hex_s
        have hge2 : 2 * Bad.card ≤ ∑ t ∈ Bad, (t ∩ P).card := by
          calc 2 * Bad.card = ∑ _t ∈ Bad, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ t ∈ Bad, (t ∩ P).card := sum_le_sum fun t ht =>
                (mem_filter.mp ht).2.elim (fun h => absurd h (hex_s t ht)) id
        omega
    let Good := T3 \ Bad
    have hGood_ge2 : 2 ≤ Good.card := by
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun t => s ∈ t ∨ 2 ≤ (t ∩ P).card) T3)
      change Good.card + Bad.card = T3.card at hsd
      omega
    let BadC2 := Good.filter fun t0 => ∃ c : Fin 6, ∀ t ∈ T.erase t0, c ∈ H.hit t
    have hBadC2_le1 : BadC2.card ≤ 1 := by
      by_contra hgt
      obtain ⟨t1, ht1, t2, ht2, ht12⟩ := one_lt_card.mp (by omega : 1 < BadC2.card)
      obtain ⟨c1, hc1⟩ := (mem_filter.mp ht1).2
      obtain ⟨c2, hc2⟩ := (mem_filter.mp ht2).2
      have hc12 : c1 ≠ c2 := fun e => by
        obtain ⟨t_av, ht_avT, hc1_av⟩ := hnoC2 c1
        have hnot1 : t_av ∉ T.erase t1 := fun hm => (mem_sdiff.mp hc1_av).2 (hc1 t_av hm)
        have hnot2 : t_av ∉ T.erase t2 := fun hm => (mem_sdiff.mp hc1_av).2 (e ▸ hc2 t_av hm)
        have e1 : t_av = t1 := by by_contra hne; exact hnot1 (mem_erase.mpr ⟨hne, ht_avT⟩)
        have e2 : t_av = t2 := by by_contra hne; exact hnot2 (mem_erase.mpr ⟨hne, ht_avT⟩)
        exact ht12 (e1.symm.trans e2)
      have hsub5 : (T.erase t1).erase t2 ⊆ T.filter fun t => c1 ∈ H.hit t ∧ c2 ∈ H.hit t := fun t ht => by
        have hne2 := (mem_erase.mp ht).1
        have ht1' := mem_of_mem_erase ht
        exact mem_filter.mpr ⟨mem_of_mem_erase ht1', hc1 t ht1', hc2 t (mem_erase.mpr ⟨hne2, mem_of_mem_erase ht1'⟩)⟩
      have ht1T : t1 ∈ T := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ht1).1).1).1
      have ht2T : t2 ∈ T := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ht2).1).1).1
      have hle := (card_le_card hsub5).trans (hhit2_le4 c1 c2 hc12)
      rw [card_erase_of_mem (mem_erase.mpr ⟨ht12.symm, ht2T⟩), card_erase_of_mem ht1T, hT7] at hle; omega
    have hrem_pos : 0 < (Good \ BadC2).card := by
      have hsd := card_sdiff_add_card_eq_card (filter_subset (fun t0 => ∃ c : Fin 6, ∀ t ∈ T.erase t0, c ∈ H.hit t) Good)
      change (Good \ BadC2).card + BadC2.card = Good.card at hsd
      omega
    obtain ⟨t0, ht0_mem⟩ := card_pos.mp hrem_pos
    have ht0_Good := (mem_sdiff.mp ht0_mem).1
    have ht0_notC2 := (mem_sdiff.mp ht0_mem).2
    have ht0_T3 := (mem_sdiff.mp ht0_Good).1
    have ht0_notBad := (mem_sdiff.mp ht0_Good).2
    have ht0_T : t0 ∈ T := (mem_filter.mp ht0_T3).1
    have ht0_3 : t0.card = 3 := (mem_filter.mp ht0_T3).2
    have hnot_or : ¬ (s ∈ t0 ∨ 2 ≤ (t0 ∩ P).card) := fun h => ht0_notBad (mem_filter.mpr ⟨ht0_T3, h⟩)
    let T' := T.erase t0
    have hT'_sub : T' ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := (erase_subset _ _).trans hT_sub
    have hT'6 : T'.card = 6 := by rw [card_erase_of_mem ht0_T, hT7]
    have hn4_T' : (T'.filter fun b => b.card = 4).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (le_of_eq hn4_2)
    have hnoC2' : T'.card = 6 → ∀ c : Fin 6, ∃ t ∈ T', c ∈ H.avail t := by
      intro _ c
      by_contra hall; push Not at hall
      exact ht0_notC2 (mem_filter.mpr ⟨ht0_Good, c, fun t ht => by
        by_contra hnh; exact hall t ht (mem_sdiff.mpr ⟨mem_univ c, hnh⟩)⟩)
    have hnoC3' : ∀ S3 : Finset (Fin 6), S3.card = 3 → (T'.filter fun t => S3 ⊆ H.hit t).card ≤ 3 := fun S3 hS3 => by
      have hle := card_le_card (filter_subset_filter (fun t => S3 ⊆ H.hit t) (erase_subset t0 T))
      change (T'.filter fun t => S3 ⊆ H.hit t).card ≤ (T.filter fun t => S3 ⊆ H.hit t).card at hle
      have hlt := hC3 S3 hS3; omega
    obtain ⟨f, hfinj, hfav⟩ := exists_k6_l1 H hlin hb4 T' hT'_sub (le_of_eq hT'6) hn4_T' hnoC2' hnoC3'
    exact ⟨t0, ht0_T, ht0_3, fun h => hnot_or (Or.inl h), by omega, f, hfinj, hfav⟩

/- ### Part 3: Choice of `Out`, 4 pointwise LP inequalities, and `max_load ≤ 8` on `Fin 6` -/

private lemma opta_weighted_shift_along_path {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ) (weight : Fin k → ℕ)
    (S : Fin m → Finset (Fin k))
    (hSc : ∀ i, (S i).card = need i)
    (hSd : ∀ i, Disjoint (S i) (forbid i))
    (step : Fin k → Fin k → Prop)
    (hstep_def : ∀ c1 c2, step c1 c2 ↔ ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i)
    (hmin : ∀ S' : Fin m → Finset (Fin k),
      (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 ≤
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2)
    (c_hi c_lo : Fin k)
    (hgap : ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
      (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) :
    ¬ Relation.ReflTransGen step c_hi c_lo := by
  intro hreach
  let load (c : Fin k) : ℕ := (Finset.univ.filter fun i => c ∈ S i).card + weight c
  let HasPath (len : ℕ) : Prop :=
    ∃ (p : Fin (len + 1) → Fin k),
      p 0 = c_hi ∧ load (p ⟨len, Nat.lt_succ_self len⟩) + 2 ≤ load c_hi ∧
      ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
  have hex_path : ∃ len, HasPath len := by
    have hgen : ∀ c, Relation.ReflTransGen step c_hi c →
        ∃ (len : ℕ) (p : Fin (len + 1) → Fin k),
          p 0 = c_hi ∧ p ⟨len, Nat.lt_succ_self len⟩ = c ∧
          ∀ t : Fin len, step (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) := by
      intro c hc
      induction hc with
      | refl => exact ⟨0, fun _ => c_hi, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail b d _ hbd ih =>
        obtain ⟨len, p, hp0, hpb, hpstep⟩ := ih
        refine ⟨len + 1, fun j => if h : j.1 ≤ len then p ⟨j.1, Nat.lt_succ_of_le h⟩ else d,
          by simp [hp0], by simp, fun t => ?_⟩
        by_cases ht : t.1 < len
        · have h1 : t.1 ≤ len := Nat.le_of_lt ht
          have h2 : t.1 + 1 ≤ len := ht
          simp only [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, ht⟩
        · have hteq : t.1 = len := by have := t.2; omega
          simp only [dif_pos (by omega : t.1 ≤ len), dif_neg (by omega : ¬ (t.1 + 1 ≤ len))]
          have hpeq : p ⟨t.1, Nat.lt_succ_of_le (by omega)⟩ = b := by rw [← hpb]; congr 1; exact Fin.ext hteq
          rw [hpeq]; exact hbd
    obtain ⟨len, p, hp0, hplo, hpstep⟩ := hgen c_lo hreach
    exact ⟨len, p, hp0, hplo ▸ hgap, hpstep⟩
  let len := Nat.find hex_path
  obtain ⟨p, hp0, hpend, hpstep⟩ := Nat.find_spec hex_path
  have hmin_len : ∀ len', HasPath len' → len ≤ len' := fun len' h => Nat.find_min' hex_path h
  have hlen_pos : 0 < len := by
    by_contra h0
    have hpeq : p ⟨len, Nat.lt_succ_self len⟩ = c_hi := (congrArg p (Fin.ext (by omega))).trans hp0
    rw [hpeq] at hpend; omega
  have hv_ex : ∀ t : Fin len, ∃ i : Fin m,
      p ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∈ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ S i ∧
      p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ forbid i :=
    fun t => (hstep_def _ _).mp (hpstep t)
  choose v hv_in hv_notin hv_notf using hv_ex
  have hv_no_lt : ∀ a b : Fin len, a.1 < b.1 → v a ≠ v b := by
    intro a b hlt hab
    have hshort_step : step (p ⟨a.1, Nat.lt_succ_of_lt a.2⟩) (p ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩) := by
      rw [hstep_def]; exact ⟨v a, hv_in a, hab ▸ hv_notin b, hab ▸ hv_notf b⟩
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']; rw [dif_neg (by have := b.2; dsimp only [len']; omega)]
        have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
            ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
        rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · have h1 : t.1 ≤ a.1 := Nat.le_of_lt ht1
          have h2 : t.1 + 1 ≤ a.1 := ht1
          rw [dif_pos h1, dif_pos h2]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have h1 : (⟨t.1, by have := a.2; omega⟩ : Fin (len + 1)) = ⟨a.1, Nat.lt_succ_of_lt a.2⟩ := Fin.ext hteq
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ b.2⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hshort_step
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hv_inj : Function.Injective v := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hv_no_lt a b hlt hab
    · exact hv_no_lt b a hlt hab.symm
  have hp_no_lt : ∀ a b : Fin (len + 1), a.1 < b.1 → p a ≠ p b := by
    intro a b hlt hab
    let len' := len - (b.1 - a.1)
    have hlen'_lt : len' < len := by have := b.2; omega
    let p' : Fin (len' + 1) → Fin k := fun j =>
      if h : j.1 ≤ a.1 then p ⟨j.1, by have := a.2; omega⟩
      else p ⟨j.1 + (b.1 - a.1), by have := j.2; have := b.2; omega⟩
    have hp' : HasPath len' := by
      refine ⟨p', by simp [p', hp0], ?_, fun t => ?_⟩
      · dsimp only [p']
        by_cases hle : len' ≤ a.1
        · have hbe : b.1 = len := by have := b.2; dsimp only [len'] at hle; omega
          rw [dif_pos hle]
          have hle_eq : len' = a.1 := by dsimp only [len'] at hle ⊢; omega
          have hpeq : p ⟨len', by have := a.2; omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
            (congrArg p (Fin.ext hle_eq)).trans (hab.trans (congrArg p (Fin.ext hbe)))
          rw [hpeq]; exact hpend
        · rw [dif_neg hle]
          have hidx : (⟨len' + (b.1 - a.1), by have := b.2; dsimp only [len']; omega⟩ : Fin (len + 1)) =
              ⟨len, Nat.lt_succ_self len⟩ := Fin.ext (by dsimp only [len']; omega)
          rw [hidx]; exact hpend
      · dsimp only [p']
        by_cases ht1 : t.1 < a.1
        · rw [dif_pos (Nat.le_of_lt ht1), dif_pos (Nat.succ_le_of_lt ht1)]; exact hpstep ⟨t.1, by have := a.2; omega⟩
        · by_cases hteq : t.1 = a.1
          · rw [dif_pos (by omega : t.1 ≤ a.1), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hblt : b.1 < len := by have := t.2; have := b.2; omega
            have h1 : p ⟨t.1, by have := a.2; omega⟩ = p ⟨b.1, Nat.lt_succ_of_lt hblt⟩ :=
              (congrArg p (Fin.ext hteq)).trans (hab.trans (congrArg p (Fin.ext rfl)))
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨b.1 + 1, Nat.succ_lt_succ hblt⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]; exact hpstep ⟨b.1, hblt⟩
          · rw [dif_neg (by omega : ¬ (t.1 ≤ a.1)), dif_neg (by omega : ¬ (t.1 + 1 ≤ a.1))]
            have hidx : t.1 + (b.1 - a.1) < len := by have := t.2; have := b.2; omega
            have h2 : (⟨t.1 + 1 + (b.1 - a.1), by have := t.2; have := b.2; omega⟩ : Fin (len + 1)) =
                ⟨t.1 + (b.1 - a.1) + 1, Nat.succ_lt_succ hidx⟩ := Fin.ext (by dsimp only; omega)
            rw [h2]; exact hpstep ⟨t.1 + (b.1 - a.1), hidx⟩
    have := hmin_len len' hp'; omega
  have hp_inj : Function.Injective p := fun a b hab => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hp_no_lt a b hlt hab
    · exact hp_no_lt b a hlt hab.symm
  let S' : Fin m → Finset (Fin k) := fun i =>
    if h : ∃ t : Fin len, v t = i then
      let t := h.choose
      insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) ((S i).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩))
    else S i
  have hS'_spec : ∀ t : Fin len,
      S' (v t) = insert (p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)
        ((S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) := fun t => by
    have hex : ∃ t' : Fin len, v t' = v t := ⟨t, rfl⟩
    dsimp only [S']; rw [dif_pos hex, hv_inj hex.choose_spec]
  have hS'c : ∀ i, (S' i).card = need i := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      have hnot : p ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ∉ (S (v t)).erase (p ⟨t.1, Nat.lt_succ_of_lt t.2⟩) :=
        fun hm => hv_notin t (mem_of_mem_erase hm)
      rw [card_insert_of_notMem hnot, card_erase_of_mem (hv_in t), hSc (v t)]
      have hpos : 0 < (S (v t)).card := card_pos.mpr ⟨_, hv_in t⟩
      rw [hSc (v t)] at hpos; omega
    · dsimp only [S']; rw [dif_neg h]; exact hSc i
  have hS'd : ∀ i, Disjoint (S' i) (forbid i) := fun i => by
    by_cases h : ∃ t : Fin len, v t = i
    · obtain ⟨t, rfl⟩ := h; rw [hS'_spec t]
      exact disjoint_insert_left.mpr ⟨hv_notf t, (hSd (v t)).mono_left (erase_subset _ _)⟩
    · dsimp only [S']; rw [dif_neg h]; exact hSd i
  let c_end : Fin k := p ⟨len, Nat.lt_succ_self len⟩
  have hne_end : c_hi ≠ c_end := fun heq => by
    have := hp_inj (hp0.trans heq); have hval := congrArg Fin.val this; change 0 = len at hval; omega
  have hload_a' : ∀ c : Fin k,
      (Finset.univ.filter fun i => c ∈ S' i).card =
        if c = c_hi then (Finset.univ.filter fun i => c ∈ S i).card - 1
        else if c = c_end then (Finset.univ.filter fun i => c ∈ S i).card + 1
        else (Finset.univ.filter fun i => c ∈ S i).card := by
    intro c
    by_cases hc : ∃ j : Fin (len + 1), p j = c
    · obtain ⟨j, rfl⟩ := hc
      by_cases hj0 : j.1 = 0
      · have hjeq : p j = c_hi := (congrArg p (Fin.ext hj0)).trans hp0
        rw [if_pos hjeq]
        let t0 : Fin len := ⟨0, hlen_pos⟩
        have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
            (Finset.univ.filter fun i => p j ∈ S i).erase (v t0) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
          by_cases h : ∃ t : Fin len, v t = i
          · obtain ⟨t, rfl⟩ := h
            rw [hS'_spec t, mem_insert, mem_erase]
            constructor
            · rintro (h1 | ⟨h2, h3⟩)
              · have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval; omega
              · exact ⟨fun heq => h2 (by rw [hv_inj heq]; exact congrArg p (Fin.ext hj0)), h3⟩
            · rintro ⟨hne, hmem⟩
              refine Or.inr ⟨fun heq => hne (congrArg v ?_), hmem⟩
              have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval
              exact Fin.ext (by dsimp only [t0]; omega)
          · dsimp only [S']; rw [dif_neg h]
            exact ⟨fun hi => ⟨fun heq => h ⟨t0, heq.symm⟩, hi⟩, fun hi => hi.2⟩
        rw [hfilt, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by convert hv_in t0 using 2; exact Fin.ext hj0⟩)]
      · by_cases hjl : j.1 = len
        · have hjend : p j = c_end := congrArg p (Fin.ext hjl)
          rw [if_neg (hjend ▸ hne_end.symm), if_pos hjend]
          let tL : Fin len := ⟨len - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v tL) (Finset.univ.filter fun i => p j ∈ S i) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨_, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [tL]; omega))
                · exact Or.inr h3
              · rintro (h1 | h3)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [tL]; omega))
                · right; refine ⟨fun heq => ?_, h3⟩
                  have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; have := t.2; omega
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr hi, fun hi => hi.elim (fun heq => absurd ⟨tL, heq.symm⟩ h) id⟩
          have hnotmem : v tL ∉ Finset.univ.filter fun i => p j ∈ S i := by
            intro hm; have := (mem_filter.mp hm).2
            have hpeq : p j = p ⟨tL.1 + 1, Nat.succ_lt_succ tL.2⟩ := congrArg p (Fin.ext (by dsimp only [tL]; omega))
            exact hv_notin tL (hpeq ▸ this)
          rw [hfilt, card_insert_of_notMem hnotmem]
        · have hne0 : p j ≠ c_hi := fun heq => hj0 (congrArg Fin.val (hp_inj (heq.trans hp0.symm)))
          have hnel : p j ≠ c_end := fun heq => hjl (congrArg Fin.val (hp_inj heq))
          rw [if_neg hne0, if_neg hnel]
          let t_in : Fin len := ⟨j.1 - 1, by have := j.2; omega⟩
          let t_out : Fin len := ⟨j.1, by have := j.2; omega⟩
          have hfilt : (Finset.univ.filter fun i => p j ∈ S' i) =
              insert (v t_in) ((Finset.univ.filter fun i => p j ∈ S i).erase (v t_out)) := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
            by_cases h : ∃ t : Fin len, v t = i
            · obtain ⟨t, rfl⟩ := h
              rw [hS'_spec t, mem_insert, mem_erase]
              constructor
              · rintro (h1 | ⟨h2, h3⟩)
                · left; have hval := congrArg Fin.val (hp_inj h1); change j.1 = t.1 + 1 at hval
                  exact congrArg v (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (by rw [hv_inj heq]), h3⟩
              · rintro (h1 | ⟨h2, h3⟩)
                · left; rw [hv_inj h1]; exact congrArg p (Fin.ext (by dsimp only [t_in]; omega))
                · right; exact ⟨fun heq => h2 (congrArg v (Fin.ext (by have hval := congrArg Fin.val (hp_inj heq); change j.1 = t.1 at hval; dsimp only [t_out]; omega))), h3⟩
            · dsimp only [S']; rw [dif_neg h]
              exact ⟨fun hi => Or.inr ⟨fun heq => h ⟨t_out, heq.symm⟩, hi⟩,
                fun hi => hi.elim (fun heq => absurd ⟨t_in, heq.symm⟩ h) fun h2 => h2.2⟩
          have hmem_out : v t_out ∈ Finset.univ.filter fun i => p j ∈ S i :=
            mem_filter.mpr ⟨mem_univ _, by convert hv_in t_out using 2⟩
          have hnotmem_in : v t_in ∉ (Finset.univ.filter fun i => p j ∈ S i).erase (v t_out) := by
            intro hm; have hmem := (mem_filter.mp (mem_erase.mp hm).2).2
            have hpeq : p j = p ⟨t_in.1 + 1, Nat.succ_lt_succ t_in.2⟩ := congrArg p (Fin.ext (by dsimp only [t_in]; omega))
            exact hv_notin t_in (hpeq ▸ hmem)
          rw [hfilt, card_insert_of_notMem hnotmem_in, card_erase_of_mem hmem_out]
          have hpos : 0 < (Finset.univ.filter fun i => p j ∈ S i).card := card_pos.mpr ⟨v t_out, hmem_out⟩
          omega
    · push Not at hc
      have hne0 : c ≠ c_hi := fun heq => hc 0 (hp0.trans heq.symm)
      have hnel : c ≠ c_end := fun heq => hc ⟨len, Nat.lt_succ_self len⟩ heq.symm
      rw [if_neg hne0, if_neg hnel]
      congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
      by_cases h : ∃ t : Fin len, v t = i
      · obtain ⟨t, rfl⟩ := h
        rw [hS'_spec t, mem_insert, mem_erase]
        exact ⟨fun h1 => h1.elim (fun heq => absurd heq.symm (hc _)) fun h2 => h2.2,
          fun h1 => Or.inr ⟨fun heq => hc _ heq.symm, h1⟩⟩
      · dsimp only [S']; rw [dif_neg h]
  have hpos_a_hi : 1 ≤ (Finset.univ.filter fun i => c_hi ∈ S i).card := by
    let t0 : Fin len := ⟨0, hlen_pos⟩
    exact card_pos.mpr ⟨v t0, mem_filter.mpr ⟨mem_univ _, hp0 ▸ hv_in t0⟩⟩
  let f := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  let f' := fun c : Fin k => ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2
  have h1 : ∑ c : Fin k, f c = f c_hi + f c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c := by
    rw [← add_sum_erase Finset.univ f (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have h2 : ∑ c : Fin k, f' c = f' c_hi + f' c_end + ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c := by
    rw [← add_sum_erase Finset.univ f' (mem_univ c_hi)]
    rw [← add_sum_erase (Finset.univ.erase c_hi) f' (mem_erase.mpr ⟨hne_end.symm, mem_univ c_end⟩)]; ring
  have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f' c =
      ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, f c :=
    sum_congr rfl fun c hc => by
      have hne2 : c ≠ c_end := (mem_erase.mp hc).1
      have hne1 : c ≠ c_hi := (mem_erase.mp (mem_erase.mp hc).2).1
      simp only [f, f', hload_a' c, if_neg hne1, if_neg hne2]
  have hf'hi : f' c_hi = (load c_hi - 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_hi, if_pos rfl]; congr 1; omega
  have hf'end : f' c_end = (load c_end + 1) ^ 2 := by
    dsimp only [f', load]; rw [hload_a' c_end, if_neg hne_end.symm, if_pos rfl]; congr 1; omega
  have hle := hmin S' hS'c hS'd
  change ∑ c : Fin k, f c ≤ ∑ c : Fin k, f' c at hle
  rw [h1, h2, hrest, hf'hi, hf'end] at hle
  have hpos_hi : 1 ≤ load c_hi := by dsimp only [load]; omega
  have hsq : (load c_hi - 1) ^ 2 + (load c_end + 1) ^ 2 < load c_hi ^ 2 + load c_end ^ 2 := by
    zify [hpos_hi]; nlinarith
  have hfhi : f c_hi = load c_hi ^ 2 := rfl
  have hfend : f c_end = load c_end ^ 2 := rfl
  rw [hfhi, hfend] at hle; omega

/-- General lexicographic schedule minimizer with arbitrary secondary energy `E2`. -/
private lemma exists_weighted_lex_schedule_E2 {k m : ℕ}
    (forbid : Fin m → Finset (Fin k)) (need : Fin m → ℕ)
    (weight : Fin k → ℕ) (E2 : (Fin m → Finset (Fin k)) → ℕ)
    (hfeas : ∀ i : Fin m, need i + (forbid i).card ≤ k) :
    ∃ S : Fin m → Finset (Fin k),
      (∀ i, (S i).card = need i) ∧
      (∀ i, Disjoint (S i) (forbid i)) ∧
      (∀ c_hi c_lo : Fin k,
        ((Finset.univ.filter fun i => c_lo ∈ S i).card + weight c_lo) + 2 ≤
          (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi →
        ∃ R : Finset (Fin k), c_hi ∈ R ∧ c_lo ∉ R ∧
          (∀ c ∈ R, ((Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi) - 1 ≤
            (Finset.univ.filter fun i => c ∈ S i).card + weight c) ∧
          (∀ c ∈ R, ∀ i : Fin m, c ∈ S i → ∀ c' ∉ R, c' ∈ S i ∨ c' ∈ forbid i)) ∧
      (∀ S' : Fin m → Finset (Fin k),
        (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
        ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2 =
          ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S' i).card + weight c) ^ 2 →
        E2 S ≤ E2 S') := by
  let Valid := fun S : Fin m → Finset (Fin k) =>
    (∀ i, (S i).card = need i) ∧ (∀ i, Disjoint (S i) (forbid i))
  let E1 := fun S : Fin m → Finset (Fin k) =>
    ∑ c : Fin k, ((Finset.univ.filter fun i => c ∈ S i).card + weight c) ^ 2
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ i : Fin m, ∃ Si : Finset (Fin k), Si.card = need i ∧ Disjoint Si (forbid i) := fun i => by
      have hcard : need i ≤ (Finset.univ \ forbid i).card := by
        have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (forbid i)
        rw [univ_inter, card_univ, Fintype.card_fin] at hsd
        have := hfeas i; omega
      obtain ⟨Si, hsub, hsc⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨Si, hsc, Finset.disjoint_left.mpr fun c hc hcf => (mem_sdiff.mp (hsub hc)).2 hcf⟩
    choose S hSc hSd using h1
    exact ⟨S, hSc, hSd⟩
  let P1 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e
  have hP1 : ∃ e, P1 e := by obtain ⟨S, hS⟩ := hex0; exact ⟨E1 S, S, hS, rfl⟩
  let e1min := Nat.find hP1
  have he1_le : ∀ S', Valid S' → e1min ≤ E1 S' := fun S' hS' => Nat.find_min' hP1 ⟨S', hS', rfl⟩
  let P2 : ℕ → Prop := fun e => ∃ S, Valid S ∧ E1 S = e1min ∧ E2 S = e
  have hP2 : ∃ e, P2 e := by
    obtain ⟨S, hS, hE1⟩ := Nat.find_spec hP1
    exact ⟨E2 S, S, hS, hE1, rfl⟩
  obtain ⟨S, ⟨hSc, hSd⟩, hE1S, hE2S⟩ := Nat.find_spec hP2
  have hmin1 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S ≤ E1 S' := fun S' h1 h2 => by rw [hE1S]; exact he1_le S' ⟨h1, h2⟩
  have hmin2 : ∀ S', (∀ i, (S' i).card = need i) → (∀ i, Disjoint (S' i) (forbid i)) →
      E1 S = E1 S' → E2 S ≤ E2 S' := fun S' h1 h2 heq => by
    rw [hE2S]; exact Nat.find_min' hP2 ⟨S', ⟨h1, h2⟩, heq.symm.trans hE1S, rfl⟩
  refine ⟨S, hSc, hSd, fun c_hi c_lo hgap => ?_, hmin2⟩
  let step : Fin k → Fin k → Prop := fun c1 c2 => ∃ i : Fin m, c1 ∈ S i ∧ c2 ∉ S i ∧ c2 ∉ forbid i
  let R : Finset (Fin k) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
  refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
  · intro hmem
    exact opta_weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c_lo hgap
      (mem_filter.mp hmem).2
  · intro c hcR
    by_contra hlt
    have hgap' : ((Finset.univ.filter fun i => c ∈ S i).card + weight c) + 2 ≤
        (Finset.univ.filter fun i => c_hi ∈ S i).card + weight c_hi := by omega
    exact opta_weighted_shift_along_path forbid need weight S hSc hSd step (fun _ _ => Iff.rfl) hmin1 c_hi c hgap'
      (mem_filter.mp hcR).2
  · intro c hcR i hci c' hc'notR
    by_contra hboth; push Not at hboth
    exact hc'notR (mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨i, hci, hboth.1, hboth.2⟩⟩)

/-- Pointwise LP bounds for `OptA` on `Fin 6` (`r = 1, 2, 3, 4, 5`). -/
private lemma opta_pt_r1 (sR dR dRc d0 q4 sIn outIn Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hsIn : sIn ≤ 1) (_hout : outIn ≤ 1)
    (hq4 : q4 ≤ dR + dRc) (hdT_out : outIn = 1 → dR + dRc + d0 = 1)
    (hd0_out : outIn = 0 → dR + dRc + d0 ≤ 1 → d0 = 0)
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧
      Wa + (if outIn = 1 ∧ d0 = 1 then 2 + sR else if outIn = 1 then sR + 2 * dR + dRc + q4 else 1 + sR + 2 * dR + dRc + q4 + sIn) = 1)) :
    Wa = 0 := by
  rcases hWa_def with h | ⟨h1, h2⟩
  · exact h
  · split_ifs at h2 <;> omega

private lemma opta_pt_r2 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hsIn : sIn ≤ 1) (hout : outIn ≤ 1)
    (hq4 : q4 ≤ dR + dRc) (hsIn_out : sIn = 1 → outIn = 0)
    (hsIn_d0 : sIn = 1 → d0 = 0) (hdT_out : outIn = 1 → dR + dRc + d0 = 1)
    (hd0_out : outIn = 0 → dR + dRc + d0 ≤ 1 → d0 = 0)
    (hneed : dR + dRc + d0 ≤ 1 → need6 = if outIn = 1 then 3 - q4 else 4 - 2 * (dR + dRc + d0) - q4 - sIn)
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧
      Wa + (if outIn = 1 ∧ d0 = 1 then 2 + sR else if outIn = 1 then sR + 2 * dR + dRc + q4 else 1 + sR + 2 * dR + dRc + q4 + sIn) = 2 ∧
      Wa ≤ need6 ∧ Wa + sR + dR ≤ 2)) :
    4 * Wa ≤ outIn * (1 - q4) + need6 := by
  rcases hWa_def with rfl | ⟨hdT1, hcut, hwn, hwr⟩
  · omega
  · have hn := hneed hdT1
    rcases (by omega : outIn = 0 ∨ outIn = 1) with ho | ho <;> subst ho
    · have := hd0_out rfl hdT1; subst this
      simp only [zero_mul, zero_add, zero_ne_one, false_and, ↓reduceIte] at hcut hn ⊢; omega
    · have hd1 := hdT_out rfl
      rcases (by omega : d0 = 0 ∨ d0 = 1) with h0 | h0 <;> subst h0
      · simp only [one_mul, zero_ne_one, and_false, ↓reduceIte] at hcut hn ⊢; omega
      · simp only [one_mul, and_self, ↓reduceIte] at hcut hn ⊢; omega

private lemma opta_pt_r3 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hsIn : sIn ≤ 1) (hout : outIn ≤ 1)
    (hq4 : q4 ≤ dR + dRc) (hsIn_out : sIn = 1 → outIn = 0)
    (hsIn_d0 : sIn = 1 → d0 = 0) (hdT_out : outIn = 1 → dR + dRc + d0 = 1)
    (hd0_out : outIn = 0 → dR + dRc + d0 ≤ 1 → d0 = 0)
    (hneed : dR + dRc + d0 ≤ 1 → need6 = if outIn = 1 then 3 - q4 else 4 - 2 * (dR + dRc + d0) - q4 - sIn)
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧
      Wa + (if outIn = 1 ∧ d0 = 1 then 2 + sR else if outIn = 1 then sR + 2 * dR + dRc + q4 else 1 + sR + 2 * dR + dRc + q4 + sIn) = 3 ∧
      Wa ≤ need6 ∧ Wa + sR + dR ≤ 3)) :
    8 * Wa + 8 * sR + 8 * dR ≤ 12 + 2 * (dR * (dR - 1)) + 4 * (sR * dR) + outIn * (1 - q4) + need6 := by
  rcases hWa_def with rfl | ⟨hdT1, hcut, hwn, hwr⟩
  · rcases (by omega : sR = 0 ∨ sR = 1) with hs | hs <;> subst hs <;>
    rcases dR with _ | _ | _ | k <;> try omega
    all_goals simp only [Nat.add_sub_cancel]; nlinarith
  · have hn := hneed hdT1
    rcases (by omega : sR = 0 ∨ sR = 1) with hs | hs <;> subst hs <;>
    rcases (by omega : dR = 0 ∨ dR = 1) with hd | hd <;> subst hd <;>
    rcases (by omega : outIn = 0 ∨ outIn = 1) with ho | ho <;> subst ho <;>
    rcases (by omega : d0 = 0 ∨ d0 = 1) with h0 | h0 <;> subst h0 <;>
    simp only [zero_mul, one_mul, mul_zero, mul_one, Nat.sub_self, Nat.zero_sub,
      true_and, false_and, zero_ne_one, ↓reduceIte] at hcut hn ⊢ <;>
    omega

private lemma opta_pt_r4 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hsIn : sIn ≤ 1) (hout : outIn ≤ 1)
    (hq4 : q4 ≤ dR + dRc) (hsIn_out : sIn = 1 → outIn = 0)
    (hsIn_d0 : sIn = 1 → d0 = 0) (hdT_out : outIn = 1 → dR + dRc + d0 = 1)
    (hd0_out : outIn = 0 → dR + dRc + d0 ≤ 1 → d0 = 0)
    (hneed : dR + dRc + d0 ≤ 1 → need6 = if outIn = 1 then 3 - q4 else 4 - 2 * (dR + dRc + d0) - q4 - sIn)
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧
      Wa + (if outIn = 1 ∧ d0 = 1 then 2 + sR else if outIn = 1 then sR + 2 * dR + dRc + q4 else 1 + sR + 2 * dR + dRc + q4 + sIn) = 4 ∧
      Wa ≤ need6 ∧ Wa + sR + dR ≤ 4)) :
    8 * Wa + 8 * sR + 8 * dR ≤ 12 + 2 * (dR * (dR - 1)) + 4 * (sR * dR) + 3 * (outIn * (1 - q4)) + 3 * need6 := by
  rcases hWa_def with rfl | ⟨hdT1, hcut, hwn, hwr⟩
  · rcases (by omega : sR = 0 ∨ sR = 1) with hs | hs <;> subst hs <;>
    rcases dR with _ | _ | _ | k <;> try omega
    all_goals simp only [Nat.add_sub_cancel]; nlinarith
  · have hn := hneed hdT1
    rcases (by omega : sR = 0 ∨ sR = 1) with hs | hs <;> subst hs <;>
    rcases (by omega : dR = 0 ∨ dR = 1) with hd | hd <;> subst hd <;>
    rcases (by omega : outIn = 0 ∨ outIn = 1) with ho | ho <;> subst ho <;>
    rcases (by omega : d0 = 0 ∨ d0 = 1) with h0 | h0 <;> subst h0 <;>
    simp only [zero_mul, one_mul, mul_zero, mul_one, Nat.sub_self, Nat.zero_sub,
      true_and, false_and, zero_ne_one, ↓reduceIte] at hcut hn ⊢ <;>
    omega

private lemma opta_pt_r5 (sR dR dRc d0 q4 sIn outIn need6 Wa : ℕ)
    (hsR : sR ≤ 1) (hd0 : d0 ≤ 1) (hsIn : sIn ≤ 1) (hout : outIn ≤ 1)
    (hq4 : q4 ≤ dR + dRc) (hsIn_dT : sIn = 1 → dR + dRc + d0 ≤ 1)
    (hsIn_out : sIn = 1 → outIn = 0)
    (hsIn_d0 : sIn = 1 → d0 = 0) (hdT_out : outIn = 1 → dR + dRc + d0 = 1)
    (hd0_out : outIn = 0 → dR + dRc + d0 ≤ 1 → d0 = 0)
    (hneed : dR + dRc + d0 ≤ 1 → need6 = if outIn = 1 then 3 - q4 else 4 - 2 * (dR + dRc + d0) - q4 - sIn)
    (hWa_def : Wa = 0 ∨ (dR + dRc + d0 ≤ 1 ∧
      Wa + (if outIn = 1 ∧ d0 = 1 then 2 + sR else if outIn = 1 then sR + 2 * dR + dRc + q4 else 1 + sR + 2 * dR + dRc + q4 + sIn) = 5 ∧
      Wa ≤ need6 ∧ Wa + sR + dR ≤ 5)) :
    8 * Wa + 8 * sR + 8 * dR + 4 * sIn ≤ 20 + 2 * (dR * (dR - 1)) + 3 * (outIn * (1 - q4)) + 3 * need6 := by
  rcases hWa_def with rfl | ⟨hdT1, hcut, hwn, hwr⟩
  · by_cases hsi : sIn = 1
    · have := hsIn_dT hsi; omega
    · have hsi0 : sIn = 0 := by omega
      subst hsi0
      rcases dR with _ | _ | _ | _ | k <;> try omega
      simp only [Nat.add_sub_cancel]; nlinarith
  · have hn := hneed hdT1
    rcases (by omega : sR = 0 ∨ sR = 1) with hs | hs <;> subst hs <;>
    rcases (by omega : dR = 0 ∨ dR = 1) with hd | hd <;> subst hd <;>
    rcases (by omega : outIn = 0 ∨ outIn = 1) with ho | ho <;> subst ho <;>
    rcases (by omega : d0 = 0 ∨ d0 = 1) with h0 | h0 <;> subst h0 <;>
    simp only [zero_mul, one_mul, mul_zero, mul_one, Nat.sub_self, Nat.zero_sub,
      true_and, false_and, zero_ne_one, ↓reduceIte] at hcut hn ⊢ <;>
    omega

/-- Choose `Out ⊆ P.erase s` with `|Out| ≤ 2`, `|P \ Out| ≤ 4`, `t0 ∩ P ⊆ Out`,
`∀ v ∈ Out, dT v = 1`, `(Out.filter fun v => q4 v = 0).card ≤ 1`, and `∑_{v ∈ V'} need6 v ≤ 14`. -/
private lemma opta_choose_Out {L : Finset Block13} (H : D6Star L)
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hn4_2 : (T.filter fun b => b.card = 4).card = 2)
    (s : Fin 13)
    (hsP : s ∈ (univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)
    (hs_max : ∀ v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1),
      4 - 2 * (T.filter fun b => v ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card ≤
      4 - 2 * (T.filter fun b => s ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => s ∈ b).card)
    (t0 : Block13) (ht0T : t0 ∈ T) (ht0_3 : t0.card = 3) (hs_nt0 : s ∉ t0)
    (ht0_P_le1 : (t0 ∩ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)).card ≤ 1) :
    let V' := univ.erase H.v0
    let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
    let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let P := V'.filter fun v => dT v ≤ 1
    ∃ Out : Finset (Fin 13),
      Out ⊆ P.erase s ∧ Out.card ≤ 2 ∧ (P.card ≤ 5 → Out.card ≤ 1) ∧ (P \ Out).card ≤ 4 ∧ t0 ∩ P ⊆ Out ∧
      (∀ v ∈ Out, dT v = 1) ∧ (Out.filter fun v => q4 v = 0).card ≤ 1 ∧
      ∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) else 0) ≤ 14 := by
  intro V' dT q4 P
  have hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := by rw [hT_def]
  obtain ⟨hP_ge1, hP_le6, hP4_d, hP5_dq, hP6_dq⟩ := opta_pair_count_bounds H hlin hb4 T hT_sub hT7 hn4_2
  change 1 ≤ P.card at hP_ge1
  change P.card ≤ 6 at hP_le6
  change P.card = 4 → 1 ≤ ∑ v ∈ P, dT v at hP4_d
  change P.card = 5 → 3 ≤ ∑ v ∈ P, dT v ∧ 7 ≤ 2 * (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v at hP5_dq
  change P.card = 6 → 5 ≤ ∑ v ∈ P, dT v ∧ 1 ≤ ∑ v ∈ P, q4 v ∧ 12 ≤ 2 * (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v at hP6_dq
  have ht0_P_le1' : (t0 ∩ P).card ≤ 1 := ht0_P_le1
  have hq4_le_dT : ∀ v : Fin 13, q4 v ≤ dT v := fun v =>
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have ht0P_sub : t0 ∩ P ⊆ P.erase s := fun v hv =>
    mem_erase.mpr ⟨fun e => hs_nt0 (e ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have ht0P_d1 : ∀ v ∈ t0 ∩ P, dT v = 1 := fun v hv => by
    have hge1 : 1 ≤ dT v := card_pos.mpr ⟨t0, mem_filter.mpr ⟨ht0T, (mem_inter.mp hv).1⟩⟩
    have hle1 : dT v ≤ 1 := (mem_filter.mp (mem_inter.mp hv).2).2
    omega
  have ht0P_q0 : ∀ v ∈ t0 ∩ P, q4 v = 0 := fun v hv => by
    have hle1 := (mem_filter.mp (mem_inter.mp hv).2).2
    by_contra hne
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < q4 v)
    have hbT := (mem_filter.mp (mem_filter.mp hb).1).1
    have hb4' := (mem_filter.mp (mem_filter.mp hb).1).2
    have hvb := (mem_filter.mp hb).2
    have hne_t0 : b ≠ t0 := fun e => by rw [e, ht0_3] at hb4'; omega
    have hsub2 : ({b, t0} : Finset Block13) ⊆ T.filter fun x => v ∈ x :=
      insert_subset (mem_filter.mpr ⟨hbT, hvb⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht0T, (mem_inter.mp hv).1⟩))
    have hc2 := card_le_card hsub2; rw [card_pair hne_t0] at hc2
    change 2 ≤ dT v at hc2; omega
  have hsum_need6 : ∀ Out : Finset (Fin 13), Out ⊆ P.erase s → (∀ v ∈ Out, dT v = 1) →
      ∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) else 0) +
        (2 * ∑ v ∈ P, dT v + ∑ v ∈ P, q4 v + 1) = 4 * P.card + Out.card := by
    intro Out hOut_sub hOut_d1
    have hP_sub : P ⊆ V' := filter_subset _ _
    have hfilt : ∑ v ∈ V', (if v ∈ P then (if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) else 0) =
        ∑ v ∈ P, (if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hP_sub]
    rw [hfilt]
    have hpt : ∀ v ∈ P,
        (if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) +
          (2 * dT v + q4 v + if v = s then 1 else 0) = 4 + if v ∈ Out then 1 else 0 := fun v hv => by
      have hd1 := (mem_filter.mp hv).2; have hq := hq4_le_dT v
      by_cases ho : v ∈ Out
      · have hnes : v ≠ s := (mem_erase.mp (hOut_sub ho)).1
        have hd_eq := hOut_d1 v ho
        rw [if_pos ho, if_pos ho, if_neg hnes]; omega
      · rw [if_neg ho, if_neg ho]
        split_ifs <;> omega
    have hsum := sum_congr rfl hpt
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
      sum_const, smul_eq_mul, mul_comm P.card 4] at hsum
    have hs1 : ∑ v ∈ P, (if v = s then 1 else 0) = 1 := by
      rw [sum_ite_eq' P s (fun _ => 1), if_pos hsP]
    have ho_eq : ∑ v ∈ P, (if v ∈ Out then 1 else 0) = Out.card := by
      rw [← card_filter]
      have : P.filter (fun v => v ∈ Out) = Out := by
        ext v; simp only [mem_filter]
        exact ⟨And.right, fun hv => ⟨mem_of_mem_erase (hOut_sub hv), hv⟩⟩
      rw [this]
    rw [hs1, ho_eq] at hsum; exact hsum
  by_cases hP4 : P.card ≤ 4
  · refine ⟨t0 ∩ P, ht0P_sub, by omega, fun _ => ht0_P_le1', (card_le_card sdiff_subset).trans hP4, Subset.rfl, ht0P_d1,
      (card_le_card (filter_subset _ _)).trans ht0_P_le1', ?_⟩
    have hsum := hsum_need6 (t0 ∩ P) ht0P_sub ht0P_d1
    by_cases h4 : P.card = 4
    · have := hP4_d h4; omega
    · omega
  · by_cases hP5 : P.card = 5
    · obtain ⟨hd3, hdq7⟩ := hP5_dq hP5
      by_cases hne : (t0 ∩ P).Nonempty
      · have hc1 : (t0 ∩ P).card = 1 := by have := card_pos.mpr hne; omega
        have hsd := card_sdiff_add_card_eq_card (ht0P_sub.trans (erase_subset s P))
        refine ⟨t0 ∩ P, ht0P_sub, by omega, fun _ => ht0_P_le1', by omega, Subset.rfl, ht0P_d1,
          (card_le_card (filter_subset _ _)).trans ht0_P_le1', ?_⟩
        have hsum := hsum_need6 (t0 ∩ P) ht0P_sub ht0P_d1; omega
      · have hemp : t0 ∩ P = ∅ := not_nonempty_iff_eq_empty.mp hne
        have hex : ∃ v ∈ P.erase s, dT v = 1 := by
          by_contra hall; push Not at hall
          have hsum_le1 : ∑ v ∈ P, dT v ≤ 1 := by
            rw [← add_sum_erase P dT hsP]
            have h0 : ∑ v ∈ P.erase s, dT v = 0 := sum_eq_zero fun v hv => by
              have h1 : dT v ≤ 1 := (mem_filter.mp (mem_of_mem_erase hv)).2; have hne1 := hall v hv; omega
            have hs1 : dT s ≤ 1 := (mem_filter.mp hsP).2; omega
          omega
        obtain ⟨vx, hvxP, hvxd1⟩ := hex
        have hOut_sub : ({vx} : Finset (Fin 13)) ⊆ P.erase s := singleton_subset_iff.mpr hvxP
        have hsd := card_sdiff_add_card_eq_card (hOut_sub.trans (erase_subset s P))
        have hsum := hsum_need6 {vx} hOut_sub (fun v hv => (mem_singleton.mp hv) ▸ hvxd1)
        refine ⟨{vx}, hOut_sub, by simp, fun _ => by simp, by rw [card_singleton] at hsd; omega, by rw [hemp]; exact empty_subset _,
          fun v hv => (mem_singleton.mp hv) ▸ hvxd1,
          (card_le_card (filter_subset _ _)).trans (by simp), by rw [card_singleton] at hsum; omega⟩
    · have hP6 : P.card = 6 := by omega
      obtain ⟨hd5, hq1, hdq12⟩ := hP6_dq hP6
      have hex_q : ∃ vq ∈ P.erase s, q4 vq = 1 := by
        have hex_any : ∃ u ∈ P, q4 u = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∑ v ∈ P, q4 v = 0 := sum_eq_zero fun v hv => by
            have h1 := (hq4_le_dT v).trans (mem_filter.mp hv).2; have hne1 := hall v hv; omega
          omega
        obtain ⟨u, huP, huq1⟩ := hex_any
        by_cases hus : u = s
        · subst hus
          have hsd1 : dT u = 1 := by have := hq4_le_dT u; have : dT u ≤ 1 := (mem_filter.mp huP).2; omega
          obtain ⟨vq, hvq⟩ := card_pos.mp (by rw [card_erase_of_mem hsP, hP6]; omega : 0 < (P.erase u).card)
          have hle : 4 - 2 * dT vq - q4 vq ≤ 4 - 2 * dT u - q4 u := hs_max vq (mem_of_mem_erase hvq)
          have hvq_d1 : dT vq ≤ 1 := (mem_filter.mp (mem_of_mem_erase hvq)).2
          have hvq_q := hq4_le_dT vq
          exact ⟨vq, hvq, by omega⟩
        · exact ⟨u, mem_erase.mpr ⟨hus, huP⟩, huq1⟩
      obtain ⟨vq, hvq_es, hvq_q1⟩ := hex_q
      have hvq_d1 : dT vq = 1 := by have := hq4_le_dT vq; have : dT vq ≤ 1 := (mem_filter.mp (mem_of_mem_erase hvq_es)).2; omega
      by_cases hne : (t0 ∩ P).Nonempty
      · have hc1 : (t0 ∩ P).card = 1 := by have := card_pos.mpr hne; omega
        obtain ⟨vx, hvx_eq⟩ := card_eq_one.mp hc1
        have hvx_mem : vx ∈ t0 ∩ P := hvx_eq ▸ mem_singleton_self vx
        have hvx_q0 : q4 vx = 0 := ht0P_q0 vx hvx_mem
        have hvx_d1 : dT vx = 1 := ht0P_d1 vx hvx_mem
        have hne_xq : vx ≠ vq := fun e => by rw [e, hvq_q1] at hvx_q0; omega
        let Out : Finset (Fin 13) := {vx, vq}
        have hOut_sub : Out ⊆ P.erase s := insert_subset (ht0P_sub hvx_mem) (singleton_subset_iff.mpr hvq_es)
        have hOut2 : Out.card = 2 := card_pair hne_xq
        have hsd := card_sdiff_add_card_eq_card (hOut_sub.trans (erase_subset s P))
        have hOut_d1 : ∀ v ∈ Out, dT v = 1 := fun v hv => by
          rcases mem_insert.mp hv with rfl | hv2
          · exact hvx_d1
          · rw [mem_singleton.mp hv2]; exact hvq_d1
        have hq0_le1 : (Out.filter fun v => q4 v = 0).card ≤ 1 := by
          have hsub : Out.filter (fun v => q4 v = 0) ⊆ {vx} := fun v hv => by
            have hvm := (mem_filter.mp hv).1; have hvq0 := (mem_filter.mp hv).2
            rcases mem_insert.mp hvm with rfl | hv2
            · exact mem_singleton_self _
            · rw [mem_singleton.mp hv2] at hvq0; omega
          exact (card_le_card hsub).trans (by simp)
        have hsum := hsum_need6 Out hOut_sub hOut_d1
        refine ⟨Out, hOut_sub, by omega, fun h => by omega, by omega, by rw [hvx_eq]; exact singleton_subset_iff.mpr (mem_insert_self _ _),
          hOut_d1, hq0_le1, by omega⟩
      · have hemp : t0 ∩ P = ∅ := not_nonempty_iff_eq_empty.mp hne
        have hex_y : ∃ vy ∈ (P.erase s).erase vq, dT vy = 1 := by
          by_contra hall; push Not at hall
          have hsum_le2 : ∑ v ∈ P, dT v ≤ 2 := by
            rw [← add_sum_erase P dT hsP, ← add_sum_erase (P.erase s) dT hvq_es]
            have h0 : ∑ v ∈ (P.erase s).erase vq, dT v = 0 := sum_eq_zero fun v hv => by
              have h1 : dT v ≤ 1 := (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2; have hne1 := hall v hv; omega
            have hs1 : dT s ≤ 1 := (mem_filter.mp hsP).2; omega
          omega
        obtain ⟨vy, hvy_mem, hvy_d1⟩ := hex_y
        have hne_yq : vy ≠ vq := (mem_erase.mp hvy_mem).1
        let Out : Finset (Fin 13) := {vy, vq}
        have hOut_sub : Out ⊆ P.erase s := insert_subset (mem_of_mem_erase hvy_mem) (singleton_subset_iff.mpr hvq_es)
        have hOut2 : Out.card = 2 := card_pair hne_yq
        have hsd := card_sdiff_add_card_eq_card (hOut_sub.trans (erase_subset s P))
        have hOut_d1 : ∀ v ∈ Out, dT v = 1 := fun v hv => by
          rcases mem_insert.mp hv with rfl | hv2
          · exact hvy_d1
          · rw [mem_singleton.mp hv2]; exact hvq_d1
        have hq0_le1 : (Out.filter fun v => q4 v = 0).card ≤ 1 := by
          have hsub : Out.filter (fun v => q4 v = 0) ⊆ {vy} := fun v hv => by
            have hvm := (mem_filter.mp hv).1; have hvq0 := (mem_filter.mp hv).2
            rcases mem_insert.mp hvm with rfl | hv2
            · exact mem_singleton_self _
            · rw [mem_singleton.mp hv2] at hvq0; omega
          exact (card_le_card hsub).trans (by simp)
        have hsum := hsum_need6 Out hOut_sub hOut_d1
        refine ⟨Out, hOut_sub, by omega, fun h => by omega, by omega, by rw [hemp]; exact empty_subset _,
          hOut_d1, hq0_le1, by omega⟩

/-- `max_load ≤ 8` on `Fin 6` for any `E1`-optimal schedule `Sch` of `OptA` using the 4 pointwise LP inequalities. -/
private lemma opta_max_load_le_8 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7) (hn4_2 : (T.filter fun b => b.card = 4).card = 2)
    (t0 : Block13) (ht0T : t0 ∈ T) (ht0_3 : t0.card = 3)
    (blk : Fin 6 → Block13)
    (hblk_mem : ∀ c, blk c ∈ T.erase t0)
    (hblk_inj : Function.Injective blk)
    (hblk_disj : ∀ c, Disjoint (H.starTri c) (blk c))
    (s : Fin 13)
    (hsP : s ∈ (univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)
    (hs_nt0 : s ∉ t0)
    (Out : Finset (Fin 13))
    (hOut_sub : Out ⊆ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).erase s)
    (ht0_sub_Out : t0 ∩ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1) ⊆ Out)
    (hOut_d1 : ∀ v ∈ Out, (T.filter fun b => v ∈ b).card = 1)
    (hOut_q0 : (Out.filter fun v => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0).card ≤ 1)
    (need6 : Fin 13 → ℕ)
    (hneed6_def : ∀ v, need6 v =
      if v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1) then
        if v ∈ Out then 3 - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
        else 4 - 2 * (T.filter fun b => v ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card - if v = s then 1 else 0
      else 0)
    (hsum_need6 : ∑ v ∈ univ.erase H.v0, need6 v ≤ 14)
    (Sc : Fin 6 → Block13)
    (hSc_def : ∀ c, Sc c = (H.starTri c).erase H.v0 ∪ blk c)
    (forb6 : Fin 13 → Finset (Fin 6))
    (hforb6_def : ∀ v, forb6 v = univ.filter fun c : Fin 6 => v ∈ Sc c)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_card : ∀ v, (Sch v).card = need6 v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forb6 v))
    (hcut : ∀ c_hi c_lo : Fin 6,
      ((univ.filter fun v => c_lo ∈ Sch v).card + (Sc c_lo).card) + 2 ≤
        (univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, ((univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card) - 1 ≤
          (univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forb6 v)) :
    ∀ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + (Sc c).card ≤ 8 := by
  let V' := univ.erase H.v0
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let P := V'.filter fun v => dT v ≤ 1
  let load (c : Fin 6) : ℕ := (univ.filter fun v => c ∈ Sch v).card + (Sc c).card
  have hV'12 : V'.card = 12 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hT6_card : (T.erase t0).card = 6 := by rw [card_erase_of_mem ht0T, hT7]
  have him_blk : (univ : Finset (Fin 6)).image blk = T.erase t0 := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun c _ => hblk_mem c)
    (by rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_fin, hT6_card])
  have hSc_card : ∀ c : Fin 6, (Sc c).card = 5 + if (blk c).card = 4 then 1 else 0 := fun c => by
    rw [hSc_def c, card_union_of_disjoint (disjoint_of_subset_left (erase_subset _ _) (hblk_disj c)),
      card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
    have hbT := mem_of_mem_erase (hblk_mem c)
    have h3 := (mem_filter.mp (mem_filter.mp (hT_sub hbT)).1).2
    have h4 := hb4 (blk c) (mem_filter.mp (mem_filter.mp (hT_sub hbT)).1).1
    split_ifs <;> omega
  have hT6_n4 : ((T.erase t0).filter fun b => b.card = 4).card = 2 := by
    have heq : (T.erase t0).filter (fun b => b.card = 4) = T.filter (fun b => b.card = 4) := by
      ext b; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun e => by rw [e, ht0_3] at h2; omega, h1⟩, h2⟩⟩
    rw [heq, hn4_2]
  have hsum_Sc_all : ∑ c : Fin 6, (Sc c).card = 32 := by
    rw [sum_congr rfl fun c _ => hSc_card c, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← card_filter]
    have h2 : (univ.filter fun c : Fin 6 => (blk c).card = 4).card = 2 := by
      rw [← hT6_n4]
      exact card_bij (fun c _ => blk c)
        (fun c hc => mem_filter.mpr ⟨hblk_mem c, (mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h => hblk_inj h)
        (fun b hb => by
          have hbm : b ∈ (univ : Finset (Fin 6)).image blk := him_blk.symm ▸ (mem_filter.mp hb).1
          obtain ⟨c, _, rfl⟩ := mem_image.mp hbm
          exact ⟨c, mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hb).2⟩, rfl⟩)
    omega
  have hSch_v0 : Sch H.v0 = ∅ := card_eq_zero.mp (by
    rw [hSch_card, hneed6_def, if_neg (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)])
  have hsum_load : ∑ c : Fin 6, load c ≤ 46 := by
    have h1 : ∑ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card = ∑ v ∈ V', need6 v := by
      simp_rw [card_filter]; rw [sum_comm]; simp_rw [← card_filter]
      rw [← add_sum_erase univ (fun v => (univ.filter fun c => c ∈ Sch v).card) (mem_univ H.v0)]
      have hv0_0 : (univ.filter fun c => c ∈ Sch H.v0).card = 0 := by rw [hSch_v0]; simp
      rw [hv0_0, zero_add]
      refine sum_congr rfl fun v _ => ?_
      rw [filter_mem_eq_inter, univ_inter, hSch_card v]
    have h2 : ∑ c : Fin 6, load c = ∑ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + ∑ c : Fin 6, (Sc c).card :=
      sum_add_distrib
    change ∑ v ∈ V', need6 v ≤ 14 at hsum_need6
    rw [h2, h1, hsum_Sc_all]; omega
  intro c_hi
  by_contra hgt
  have hhi9 : 9 ≤ load c_hi := by change ¬ (load c_hi ≤ 8) at hgt; omega
  have hex_lo : ∃ c_lo : Fin 6, load c_lo ≤ 7 := by
    by_contra hall; push Not at hall
    have h8 : 48 ≤ ∑ c : Fin 6, load c := by
      calc 48 = ∑ _c : Fin 6, 8 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ c : Fin 6, load c := sum_le_sum fun c _ => by have := hall c; omega
    omega
  obtain ⟨c_lo, hlo7⟩ := hex_lo
  obtain ⟨R, hc_hiR, hc_lo_nR, hR_ge8, hR_closed⟩ := hcut c_hi c_lo (by dsimp only [load] at hlo7 hhi9; omega)
  have hr_pos : 1 ≤ R.card := card_pos.mpr ⟨c_hi, hc_hiR⟩
  have hr_le5 : R.card ≤ 5 := by
    have hsub : R ⊆ univ.erase c_lo := fun c hc => mem_erase.mpr ⟨fun e => hc_lo_nR (e ▸ hc), mem_univ c⟩
    have := card_le_card hsub; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this; omega
  have hsum_R_lb : 8 * R.card + 1 ≤ ∑ c ∈ R, load c := by
    rw [← add_sum_erase R load hc_hiR]
    have hrest : 8 * (R.erase c_hi).card ≤ ∑ c ∈ R.erase c_hi, load c := by
      calc 8 * (R.erase c_hi).card = ∑ _c ∈ R.erase c_hi, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ R.erase c_hi, load c := sum_le_sum fun c hc => by
            have := hR_ge8 c (mem_of_mem_erase hc); dsimp only [load] at hhi9 ⊢; omega
    rw [card_erase_of_mem hc_hiR] at hrest; omega
  let k4 := (R.filter fun c => (blk c).card = 4).card
  have hk4_le_r : k4 ≤ R.card := card_le_card (filter_subset _ _)
  have hk4_le2 : k4 ≤ 2 := by
    have hsub : (R.filter fun c => (blk c).card = 4).image blk ⊆ T.filter fun b => b.card = 4 := by
      intro b hb; obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
      exact mem_filter.mpr ⟨mem_of_mem_erase (hblk_mem c), (mem_filter.mp hc).2⟩
    have := (card_le_card hsub).trans (le_of_eq hn4_2)
    rwa [card_image_of_injective _ hblk_inj] at this
  have hk4_lb : R.card ≤ 4 + k4 := by
    have hsub : ((univ \ R).filter fun c => (blk c).card = 4) ⊆ univ \ R := filter_subset _ _
    have htot : k4 + ((univ \ R).filter fun c => (blk c).card = 4).card = 2 := by
      have hdj : Disjoint (R.filter fun c => (blk c).card = 4) ((univ \ R).filter fun c => (blk c).card = 4) :=
        disjoint_filter_filter disjoint_sdiff_self_right
      have hun : (R.filter fun c => (blk c).card = 4) ∪ ((univ \ R).filter fun c => (blk c).card = 4) =
          univ.filter fun c => (blk c).card = 4 := by
        ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        exact ⟨fun h => h.elim And.right And.right, fun h => by by_cases hc : c ∈ R; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, h⟩⟩
      have h2 : (univ.filter fun c : Fin 6 => (blk c).card = 4).card = 2 := by
        rw [← hT6_n4]
        exact card_bij (fun c _ => blk c)
          (fun c hc => mem_filter.mpr ⟨hblk_mem c, (mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h => hblk_inj h)
          (fun b hb => by
            have hbm : b ∈ (univ : Finset (Fin 6)).image blk := him_blk.symm ▸ (mem_filter.mp hb).1
            obtain ⟨c, _, rfl⟩ := mem_image.mp hbm
            exact ⟨c, mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hb).2⟩, rfl⟩)
      rw [← card_union_of_disjoint hdj, hun, h2]
    have hle := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin] at hle; omega
  have hW_eq : ∑ c ∈ R, (Sc c).card = 5 * R.card + k4 := by
    rw [sum_congr rfl fun c _ => hSc_card c, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← card_filter]
  let sR (v : Fin 13) : ℕ := if H.colOf v ∈ R then 1 else 0
  let dR (v : Fin 13) : ℕ := (R.filter fun c => v ∈ blk c).card
  let dRc (v : Fin 13) : ℕ := ((univ \ R).filter fun c => v ∈ blk c).card
  let d0 (v : Fin 13) : ℕ := if v ∈ t0 then 1 else 0
  let sIn (v : Fin 13) : ℕ := if v = s then 1 else 0
  let outIn (v : Fin 13) : ℕ := if v ∈ Out then 1 else 0
  let Wa (v : Fin 13) : ℕ := (Sch v ∩ R).card
  have hsum_Wa_eq : ∑ c ∈ R, (univ.filter fun v => c ∈ Sch v).card = ∑ v ∈ V', Wa v := by
    simp_rw [card_filter]; rw [sum_comm]
    rw [← add_sum_erase univ (fun v => ∑ c ∈ R, if c ∈ Sch v then 1 else 0) (mem_univ H.v0)]
    have hv0_0 : ∑ c ∈ R, (if c ∈ Sch H.v0 then 1 else 0) = 0 := sum_eq_zero fun c _ => by rw [hSch_v0]; simp
    rw [hv0_0, zero_add]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter]
    congr 1; ext c; simp only [mem_filter, mem_inter]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  have hsum_R_split : ∑ c ∈ R, load c = (5 * R.card + k4) + ∑ v ∈ V', Wa v := by
    have : ∑ c ∈ R, load c = ∑ c ∈ R, (univ.filter fun v => c ∈ Sch v).card + ∑ c ∈ R, (Sc c).card := sum_add_distrib
    rw [this, hsum_Wa_eq, hW_eq]; omega
  have hsum_sR : ∑ v ∈ V', sR v = 2 * R.card := by
    have h1 : ∀ v ∈ V', sR v = ∑ c ∈ R, if v ∈ (H.starTri c).erase H.v0 then 1 else 0 := fun v hv => by
      have hvne := (mem_erase.mp hv).1
      dsimp only [sR]
      have heq : (R.filter fun c => v ∈ (H.starTri c).erase H.v0) = if H.colOf v ∈ R then {H.colOf v} else ∅ := by
        split_ifs with hmem
        · exact eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨hmem, mem_erase.mpr ⟨hvne, H.hcol_mem v hvne⟩⟩,
            fun c hc => (H.hcol_unique v hvne c (mem_erase.mp (mem_filter.mp hc).2).2).symm⟩
        · exact filter_eq_empty_iff.mpr fun c hc hvc => hmem ((H.hcol_unique v hvne c (mem_erase.mp hvc).2) ▸ hc)
      rw [← card_filter, heq]; split_ifs <;> simp
    rw [sum_congr rfl h1, sum_comm]
    calc ∑ c ∈ R, ∑ v ∈ V', (if v ∈ (H.starTri c).erase H.v0 then 1 else 0)
        = ∑ _c ∈ R, 2 := sum_congr rfl fun c _ => by
          rw [← card_filter]
          have heq : V'.filter (fun v => v ∈ (H.starTri c).erase H.v0) = (H.starTri c).erase H.v0 := by
            ext v; simp only [mem_filter, mem_erase, V', mem_univ, and_true]
            exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
          rw [heq, card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
      _ = 2 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  let FR := R.image blk
  have hFR_sub : FR ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := fun b hb => by
    obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact hT_sub (mem_of_mem_erase (hblk_mem c))
  have hFR_card : FR.card = R.card := card_image_of_injective R hblk_inj
  have hdR_eq_FR : ∀ v, dR v = (FR.filter fun b => v ∈ b).card := fun v =>
    card_bij (fun c _ => blk c)
      (fun c hc => mem_filter.mpr ⟨mem_image_of_mem blk (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h => hblk_inj h)
      (fun b hb => by
        obtain ⟨c, hcR, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
        exact ⟨c, mem_filter.mpr ⟨hcR, (mem_filter.mp hb).2⟩, rfl⟩)
  have hsum_dR : ∑ v ∈ V', dR v = 3 * R.card + k4 := by
    rw [sum_congr rfl fun v _ => hdR_eq_FR v, sum_deg_eq_cards H hb4 FR hFR_sub, hFR_card]
    congr 1; symm
    exact card_bij (fun c _ => blk c)
      (fun c hc => mem_filter.mpr ⟨mem_image_of_mem blk (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩)
      (fun _ _ _ _ h => hblk_inj h)
      (fun b hb => by
        obtain ⟨c, hcR, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
        exact ⟨c, mem_filter.mpr ⟨hcR, (mem_filter.mp hb).2⟩, rfl⟩)
  have hsum_dR2 : ∑ v ∈ V', dR v * (dR v - 1) ≤ R.card * (R.card - 1) := by
    rw [sum_congr rfl fun v _ => by rw [hdR_eq_FR v], ← hFR_card]
    exact sum_deg_mul_pred_le H hlin FR hFR_sub
  have hsum_sRdR : ∑ v ∈ V', sR v * dR v ≤ (R.card - k4) * min 3 (R.card - 1) + k4 * min 4 (R.card - 1) := by
    have h1 : ∑ v ∈ V', sR v * dR v = ∑ c ∈ R, ((blk c).filter fun v => H.colOf v ∈ R).card := by
      have hpt : ∀ v ∈ V', sR v * dR v = ∑ c ∈ R, if H.colOf v ∈ R ∧ v ∈ blk c then 1 else 0 := fun v _ => by
        dsimp only [sR, dR]
        by_cases h : H.colOf v ∈ R
        · rw [if_pos h, one_mul, card_filter]; refine sum_congr rfl fun c _ => by simp [h]
        · rw [if_neg h, zero_mul]; exact (sum_eq_zero fun c _ => by simp [h]).symm
      rw [sum_congr rfl hpt, sum_comm]
      refine sum_congr rfl fun c hc => ?_
      rw [← card_filter]
      congr 1; ext v; simp only [mem_filter, V', mem_erase, mem_univ, and_true]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨fun e => (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).2 (e ▸ h2), h1, h2⟩⟩
    rw [h1]
    have hpt_c : ∀ c ∈ R, ((blk c).filter fun v => H.colOf v ∈ R).card ≤
        min (blk c).card (R.card - 1) := fun c hc => by
      refine le_min (card_le_card (filter_subset _ _)) ?_
      rw [← card_erase_of_mem hc]
      refine card_le_card_of_injOn H.colOf
        (fun v hv => by
          have hvm := mem_coe.mp hv
          have hvbc := (mem_filter.mp hvm).1; have hcolR := (mem_filter.mp hvm).2
          have hvne : v ≠ H.v0 := fun e => (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).2 (e ▸ hvbc)
          have hnec : H.colOf v ≠ c := fun e =>
            disjoint_left.mp (hblk_disj c) (e ▸ H.hcol_mem v hvne) hvbc
          exact mem_coe.mpr (mem_erase.mpr ⟨hnec, hcolR⟩))
        (fun v1 hv1 v2 hv2 heq => by
          by_contra hne
          have h1b := (mem_filter.mp (mem_coe.mp hv1)).1
          have h2b := (mem_filter.mp (mem_coe.mp hv2)).1
          have hv1ne : v1 ≠ H.v0 := fun e => (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).2 (e ▸ h1b)
          have hv2ne : v2 ≠ H.v0 := fun e => (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).2 (e ▸ h2b)
          have hsub : ({v1, v2} : Block13) ⊆ H.starTri (H.colOf v1) ∩ blk c :=
            insert_subset (mem_inter.mpr ⟨H.hcol_mem v1 hv1ne, h1b⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ H.hcol_mem v2 hv2ne, h2b⟩))
          have hle := (card_le_card hsub).trans (hlin (H.starTri (H.colOf v1)) (mem_filter.mp (H.hstar_mem _)).1
            (blk c) (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).1).1
            (fun e => (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).2 (e ▸ H.hstar_v0 _)))
          rw [card_pair hne] at hle; omega)
    calc ∑ c ∈ R, ((blk c).filter fun v => H.colOf v ∈ R).card
        ≤ ∑ c ∈ R, (if (blk c).card = 4 then min 4 (R.card - 1) else min 3 (R.card - 1)) := sum_le_sum fun c hc => by
          have hbT := mem_of_mem_erase (hblk_mem c)
          have h3 := (mem_filter.mp (mem_filter.mp (hT_sub hbT)).1).2
          have h4 := hb4 (blk c) (mem_filter.mp (mem_filter.mp (hT_sub hbT)).1).1
          have hle := hpt_c c hc
          split_ifs with h
          · rw [h] at hle; exact hle
          · have h3e : (blk c).card = 3 := by omega
            rw [h3e] at hle; exact hle
      _ = (R.card - k4) * min 3 (R.card - 1) + k4 * min 4 (R.card - 1) := by
          rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
          have hsd : (R.filter fun c => ¬(blk c).card = 4).card + k4 = R.card := by
            have hdj : Disjoint (R.filter fun c => ¬(blk c).card = 4) (R.filter fun c => (blk c).card = 4) :=
            disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
            have hun : (R.filter fun c => ¬(blk c).card = 4) ∪ (R.filter fun c => (blk c).card = 4) = R := by
              ext c; simp only [mem_union, mem_filter]
              exact ⟨fun h => h.elim And.left And.left, fun hc => by by_cases h : (blk c).card = 4; exact Or.inr ⟨hc, h⟩; exact Or.inl ⟨hc, h⟩⟩
            rw [← card_union_of_disjoint hdj, hun]
          have hsub_eq : (R.filter fun c => ¬(blk c).card = 4).card = R.card - k4 := by omega
          rw [hsub_eq]; ring
  have hsum_sIn : ∑ v ∈ V', sIn v = 1 := by
    dsimp only [sIn]; rw [sum_ite_eq' V' s (fun _ => 1), if_pos (mem_filter.mp hsP).1]
  have hsum_outq0 : ∑ v ∈ V', outIn v * (1 - q4 v) ≤ 1 := by
    have h1 : ∀ v ∈ V', outIn v * (1 - q4 v) = if v ∈ Out ∧ q4 v = 0 then 1 else 0 := fun v _ => by
      dsimp only [outIn]; by_cases ho : v ∈ Out
      · rw [if_pos ho, one_mul]
        by_cases hq : q4 v = 0
        · rw [hq, if_pos ⟨ho, rfl⟩]
        · rw [if_neg (fun h => hq h.2)]; omega
      · rw [if_neg ho, zero_mul, if_neg (fun h => ho h.1)]
    rw [sum_congr rfl h1, ← card_filter]
    have hsub : V'.filter (fun v => v ∈ Out ∧ q4 v = 0) ⊆ Out.filter fun v => q4 v = 0 := fun v hv =>
      mem_filter.mpr (mem_filter.mp hv).2
    exact (card_le_card hsub).trans hOut_q0
  have hv_props : ∀ v ∈ V',
      sR v ≤ 1 ∧ d0 v ≤ 1 ∧ sIn v ≤ 1 ∧ outIn v ≤ 1 ∧
      dR v + dRc v + d0 v = dT v ∧
      q4 v ≤ dR v + dRc v ∧
      (sIn v = 1 → dR v + dRc v + d0 v ≤ 1) ∧
      (sIn v = 1 → outIn v = 0) ∧
      (sIn v = 1 → d0 v = 0) ∧
      (outIn v = 1 → dR v + dRc v + d0 v = 1) ∧
      (outIn v = 0 → dR v + dRc v + d0 v ≤ 1 → d0 v = 0) ∧
      (dR v + dRc v + d0 v ≤ 1 → need6 v = if outIn v = 1 then 3 - q4 v else 4 - 2 * (dR v + dRc v + d0 v) - q4 v - sIn v) ∧
      (Wa v = 0 ∨ (dR v + dRc v + d0 v ≤ 1 ∧
        Wa v + (if outIn v = 1 ∧ d0 v = 1 then 2 + sR v
                else if outIn v = 1 then sR v + 2 * dR v + dRc v + q4 v
                else 1 + sR v + 2 * dR v + dRc v + q4 v + sIn v) = R.card ∧
        Wa v ≤ need6 v ∧ Wa v + sR v + dR v ≤ R.card)) := fun v hvV' => by
    have hvne := (mem_erase.mp hvV').1
    have hdT_split : dR v + dRc v + d0 v = dT v := by
      have hdR_Rc : dR v + dRc v = ((T.erase t0).filter fun b => v ∈ b).card := by
        have hdj : Disjoint (R.filter fun c => v ∈ blk c) ((univ \ R).filter fun c => v ∈ blk c) :=
          disjoint_filter_filter disjoint_sdiff_self_right
        have hun : (R.filter fun c => v ∈ blk c) ∪ ((univ \ R).filter fun c => v ∈ blk c) =
            univ.filter fun c => v ∈ blk c := by
          ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.right And.right, fun h => by by_cases hc : c ∈ R; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, h⟩⟩
        rw [← card_union_of_disjoint hdj, hun]
        exact card_bij (fun c _ => blk c)
          (fun c hc => mem_filter.mpr ⟨hblk_mem c, (mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h => hblk_inj h)
          (fun b hb => by
            have hbm : b ∈ (univ : Finset (Fin 6)).image blk := him_blk.symm ▸ (mem_filter.mp hb).1
            obtain ⟨c, _, rfl⟩ := mem_image.mp hbm
            exact ⟨c, mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hb).2⟩, rfl⟩)
      rw [hdR_Rc]; dsimp only [d0, dT]
      by_cases hvt0 : v ∈ t0
      · rw [if_pos hvt0]
        have heq : (T.erase t0).filter (fun b => v ∈ b) = (T.filter fun b => v ∈ b).erase t0 := by
          ext b; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨ht0T, hvt0⟩)]
        have hpos : 1 ≤ (T.filter fun b => v ∈ b).card := card_pos.mpr ⟨t0, mem_filter.mpr ⟨ht0T, hvt0⟩⟩
        omega
      · rw [if_neg hvt0, add_zero]
        congr 1; ext b; simp only [mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hb⟩, hv⟩ => ⟨hb, hv⟩, fun ⟨hb, hv⟩ => ⟨⟨fun e => hvt0 (e ▸ hv), hb⟩, hv⟩⟩
    have hq4_le : q4 v ≤ dR v + dRc v := by
      have hsub : (T.filter fun b => b.card = 4).filter (fun b => v ∈ b) ⊆ (T.erase t0).filter fun b => v ∈ b := fun b hb => by
        have hb4' := (mem_filter.mp (mem_filter.mp hb).1).2
        have hbT := (mem_filter.mp (mem_filter.mp hb).1).1
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => by rw [e, ht0_3] at hb4'; omega, hbT⟩, (mem_filter.mp hb).2⟩
      have hle := card_le_card hsub
      have hdR_Rc : dR v + dRc v = ((T.erase t0).filter fun b => v ∈ b).card := by
        have hdj : Disjoint (R.filter fun c => v ∈ blk c) ((univ \ R).filter fun c => v ∈ blk c) :=
          disjoint_filter_filter disjoint_sdiff_self_right
        have hun : (R.filter fun c => v ∈ blk c) ∪ ((univ \ R).filter fun c => v ∈ blk c) =
            univ.filter fun c => v ∈ blk c := by
          ext c; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.right And.right, fun h => by by_cases hc : c ∈ R; exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, h⟩⟩
        rw [← card_union_of_disjoint hdj, hun]
        exact card_bij (fun c _ => blk c)
          (fun c hc => mem_filter.mpr ⟨hblk_mem c, (mem_filter.mp hc).2⟩)
          (fun _ _ _ _ h => hblk_inj h)
          (fun b hb => by
            have hbm : b ∈ (univ : Finset (Fin 6)).image blk := him_blk.symm ▸ (mem_filter.mp hb).1
            obtain ⟨c, _, rfl⟩ := mem_image.mp hbm
            exact ⟨c, mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hb).2⟩, rfl⟩)
      change q4 v ≤ ((T.erase t0).filter fun b => v ∈ b).card at hle; omega
    have hsIn_dT : sIn v = 1 → dR v + dRc v + d0 v ≤ 1 := fun h => by
      have hvs : v = s := by dsimp only [sIn] at h; by_cases e : v = s; exact e; rw [if_neg e] at h; omega
      rw [hdT_split, hvs]; exact (mem_filter.mp hsP).2
    have hsIn_out : sIn v = 1 → outIn v = 0 := fun h => by
      have hvs : v = s := by dsimp only [sIn] at h; by_cases e : v = s; exact e; rw [if_neg e] at h; omega
      dsimp only [outIn]; rw [if_neg (fun hm => (mem_erase.mp (hOut_sub hm)).1 hvs)]
    have hsIn_d0 : sIn v = 1 → d0 v = 0 := fun h => by
      have hvs : v = s := by dsimp only [sIn] at h; by_cases e : v = s; exact e; rw [if_neg e] at h; omega
      dsimp only [d0]; rw [if_neg (hvs ▸ hs_nt0)]
    have hout_d1 : outIn v = 1 → dR v + dRc v + d0 v = 1 := fun h => by
      have hvo : v ∈ Out := by dsimp only [outIn] at h; by_cases e : v ∈ Out; exact e; rw [if_neg e] at h; omega
      rw [hdT_split]; exact hOut_d1 v hvo
    have hd0_out : outIn v = 0 → dR v + dRc v + d0 v ≤ 1 → d0 v = 0 := fun ho hd1 => by
      have hvno : v ∉ Out := by dsimp only [outIn] at ho; by_cases e : v ∈ Out; rw [if_pos e] at ho; omega; exact e
      have hvP : v ∈ P := mem_filter.mpr ⟨hvV', hdT_split ▸ hd1⟩
      dsimp only [d0]; rw [if_neg (fun hvt0 => hvno (ht0_sub_Out (mem_inter.mpr ⟨hvt0, hvP⟩)))]
    have hneed_eq : dR v + dRc v + d0 v ≤ 1 →
        need6 v = if outIn v = 1 then 3 - q4 v else 4 - 2 * (dR v + dRc v + d0 v) - q4 v - sIn v := fun hd1 => by
      have hvP : v ∈ P := mem_filter.mpr ⟨hvV', hdT_split ▸ hd1⟩
      rw [hneed6_def v, if_pos hvP]
      change (if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) = _
      rw [← hdT_split]
      dsimp only [outIn, sIn]
      by_cases ho : v ∈ Out
      · simp only [ho, ↓reduceIte]
      · simp only [ho, ↓reduceIte, zero_ne_one]
    have hWa_prop : Wa v = 0 ∨ (dR v + dRc v + d0 v ≤ 1 ∧
        Wa v + (if outIn v = 1 ∧ d0 v = 1 then 2 + sR v
                else if outIn v = 1 then sR v + 2 * dR v + dRc v + q4 v
                else 1 + sR v + 2 * dR v + dRc v + q4 v + sIn v) = R.card ∧
        Wa v ≤ need6 v ∧ Wa v + sR v + dR v ≤ R.card) := by
      by_cases h0 : Wa v = 0
      · exact Or.inl h0
      · right
        obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < Wa v)
        have hc0S : c0 ∈ Sch v := (mem_inter.mp hc0).1
        have hc0R : c0 ∈ R := (mem_inter.mp hc0).2
        have hvP : v ∈ P := by
          by_contra hnP
          have hc := hSch_card v; rw [hneed6_def v, if_neg hnP] at hc
          rw [card_eq_zero.mp hc] at hc0S; exact notMem_empty _ hc0S
        have hd1 : dR v + dRc v + d0 v ≤ 1 := hdT_split.symm ▸ (mem_filter.mp hvP).2
        have hforb_R : (forb6 v ∩ R).card = sR v + dR v := by
          have heq : forb6 v ∩ R = (R.filter fun c => H.colOf v = c) ∪ (R.filter fun c => v ∈ blk c) := by
            ext c; simp only [hforb6_def v, hSc_def c, mem_inter, mem_filter, mem_univ, true_and, mem_union, mem_erase]
            constructor
            · rintro ⟨h1 | h2, hcR⟩
              · exact Or.inl ⟨hcR, H.hcol_unique v hvne c h1.2⟩
              · exact Or.inr ⟨hcR, h2⟩
            · rintro (⟨hcR, hcol⟩ | ⟨hcR, hb⟩)
              · exact ⟨Or.inl ⟨hvne, hcol ▸ H.hcol_mem v hvne⟩, hcR⟩
              · exact ⟨Or.inr hb, hcR⟩
          have hdj : Disjoint (R.filter fun c => H.colOf v = c) (R.filter fun c => v ∈ blk c) :=
            disjoint_filter.mpr fun c _ hcol hb =>
              disjoint_left.mp (hblk_disj c) (hcol ▸ H.hcol_mem v hvne) hb
          have h1 : (R.filter fun c => H.colOf v = c).card = sR v := by
            dsimp only [sR]; by_cases h : H.colOf v ∈ R
            · rw [if_pos h]
              have : R.filter (fun c => H.colOf v = c) = {H.colOf v} :=
                eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨h, rfl⟩, fun c hc => (mem_filter.mp hc).2.symm⟩
              rw [this, card_singleton]
            · rw [if_neg h]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c hc e => h (e ▸ hc))
          rw [heq, card_union_of_disjoint hdj, h1]
        have hforb_Rc : (forb6 v \ R).card = (1 - sR v) + dRc v := by
          have heq : forb6 v \ R = ((univ \ R).filter fun c => H.colOf v = c) ∪ ((univ \ R).filter fun c => v ∈ blk c) := by
            ext c; simp only [hforb6_def v, hSc_def c, mem_sdiff, mem_filter, mem_univ, true_and, mem_union, mem_erase]
            constructor
            · rintro ⟨h1 | h2, hcnR⟩
              · exact Or.inl ⟨hcnR, H.hcol_unique v hvne c h1.2⟩
              · exact Or.inr ⟨hcnR, h2⟩
            · rintro (⟨hcnR, hcol⟩ | ⟨hcnR, hb⟩)
              · exact ⟨Or.inl ⟨hvne, hcol ▸ H.hcol_mem v hvne⟩, hcnR⟩
              · exact ⟨Or.inr hb, hcnR⟩
          have hdj : Disjoint ((univ \ R).filter fun c => H.colOf v = c) ((univ \ R).filter fun c => v ∈ blk c) :=
            disjoint_filter.mpr fun c _ hcol hb =>
              disjoint_left.mp (hblk_disj c) (hcol ▸ H.hcol_mem v hvne) hb
          have h1 : ((univ \ R).filter fun c => H.colOf v = c).card = 1 - sR v := by
            dsimp only [sR]; by_cases h : H.colOf v ∈ R
            · rw [if_pos h]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c hc e => (mem_sdiff.mp hc).2 (e ▸ h))
            · rw [if_neg h]
              have : (univ \ R).filter (fun c => H.colOf v = c) = {H.colOf v} :=
                eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, h⟩, rfl⟩,
                  fun c hc => (mem_filter.mp hc).2.symm⟩
              rw [this, card_singleton]
          rw [heq, card_union_of_disjoint hdj, h1]
        have hRc_eq : (Sch v \ R) ∪ (forb6 v \ R) = univ \ R := by
          ext c; simp only [mem_union, mem_sdiff, mem_univ, true_and]
          exact ⟨fun h => h.elim And.right And.right, fun hcnR =>
            (hR_closed c0 hc0R v hc0S c hcnR).elim (fun h => Or.inl ⟨h, hcnR⟩) (fun h => Or.inr ⟨h, hcnR⟩)⟩
        have hdj_Rc : Disjoint (Sch v \ R) (forb6 v \ R) :=
          (hSch_disj v).mono sdiff_subset sdiff_subset
        have hRc_card := card_union_of_disjoint hdj_Rc
        rw [hRc_eq, card_sdiff_of_subset (subset_univ R), card_univ, Fintype.card_fin, hforb_Rc] at hRc_card
        have hSch_sd := card_sdiff_add_card_inter (Sch v) R
        rw [hSch_card v] at hSch_sd
        have hWa_le_n6 : Wa v ≤ need6 v := by change (Sch v ∩ R).card ≤ need6 v; omega
        have hWa_forb_R : Wa v + sR v + dR v ≤ R.card := by
          have hdj_R : Disjoint (Sch v ∩ R) (forb6 v ∩ R) :=
            (hSch_disj v).mono inter_subset_left inter_subset_left
          have hun_R : (Sch v ∩ R) ∪ (forb6 v ∩ R) ⊆ R := union_subset inter_subset_right inter_subset_right
          have hle := card_le_card hun_R
          rw [card_union_of_disjoint hdj_R, hforb_R] at hle
          change Wa v + (sR v + dR v) ≤ R.card at hle; omega
        have hn := hneed_eq hd1
        have hcut_eq : Wa v + (if outIn v = 1 ∧ d0 v = 1 then 2 + sR v
                else if outIn v = 1 then sR v + 2 * dR v + dRc v + q4 v
                else 1 + sR v + 2 * dR v + dRc v + q4 v + sIn v) = R.card := by
          have hsR1 : sR v ≤ 1 := by dsimp only [sR]; split_ifs <;> omega
          have hd01 : d0 v ≤ 1 := by dsimp only [d0]; split_ifs <;> omega
          have hout1 : outIn v ≤ 1 := by dsimp only [outIn]; split_ifs <;> omega
          have hsIn1 : sIn v ≤ 1 := by dsimp only [sIn]; split_ifs <;> omega
          change 6 - R.card = (Sch v \ R).card + (1 - sR v + dRc v) at hRc_card
          change (Sch v \ R).card + Wa v = need6 v at hSch_sd
          rcases (by omega : outIn v = 0 ∨ outIn v = 1) with ho | ho
          · have h0 := hd0_out ho hd1
            rw [ho, h0] at hn ⊢; rw [h0] at hd1
            simp only [zero_ne_one, false_and, ↓reduceIte] at hn ⊢; omega
          · have hd_1 := hout_d1 ho
            rcases (by omega : d0 v = 0 ∨ d0 v = 1) with h0 | h0
            · rw [ho] at hn ⊢; rw [h0] at hd_1 ⊢
              simp only [zero_ne_one, and_false, ↓reduceIte] at hn ⊢; omega
            · rw [ho] at hn ⊢; rw [h0] at hd_1 ⊢
              simp only [and_self, ↓reduceIte] at hn ⊢; omega
        exact ⟨hd1, hcut_eq, hWa_le_n6, hWa_forb_R⟩
    exact ⟨by dsimp only [sR]; split_ifs <;> omega, by dsimp only [d0]; split_ifs <;> omega,
      by dsimp only [sIn]; split_ifs <;> omega, by dsimp only [outIn]; split_ifs <;> omega,
      hdT_split, hq4_le, hsIn_dT, hsIn_out, hsIn_d0, hout_d1, hd0_out, hneed_eq, hWa_prop⟩
  change ∑ v ∈ V', need6 v ≤ 14 at hsum_need6
  interval_cases hr : R.card
  · have hWa0 : ∑ v ∈ V', Wa v = 0 := sum_eq_zero fun v hv => by
      obtain ⟨h1, h2, h3, h4, _, h6, _, _, _, h10, h11, _, h13⟩ := hv_props v hv
      exact opta_pt_r1 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (Wa v)
        h1 h2 h3 h4 h6 h10 h11 (h13.imp id fun h => ⟨h.1, h.2.1⟩)
    omega
  · have hsum_pt : ∑ v ∈ V', 4 * Wa v ≤ ∑ v ∈ V', (outIn v * (1 - q4 v) + need6 v) := sum_le_sum fun v hv => by
      obtain ⟨h1, h2, h3, h4, _, h6, _, h8, h9, h10, h11, h12, h13⟩ := hv_props v hv
      exact opta_pt_r2 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
        h1 h2 h3 h4 h6 h8 h9 h10 h11 h12 h13
    rw [← mul_sum, sum_add_distrib] at hsum_pt
    omega
  · have hsum_pt : ∑ v ∈ V', (8 * Wa v + 8 * sR v + 8 * dR v) ≤
        ∑ v ∈ V', (12 + 2 * (dR v * (dR v - 1)) + 4 * (sR v * dR v) + outIn v * (1 - q4 v) + need6 v) :=
      sum_le_sum fun v hv => by
        obtain ⟨h1, h2, h3, h4, _, h6, _, h8, h9, h10, h11, h12, h13⟩ := hv_props v hv
        exact opta_pt_r3 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
          h1 h2 h3 h4 h6 h8 h9 h10 h11 h12 h13
    simp only [sum_add_distrib, ← mul_sum, sum_const, hV'12, smul_eq_mul] at hsum_pt
    norm_num at hsum_sRdR
    omega
  · have hsum_pt : ∑ v ∈ V', (8 * Wa v + 8 * sR v + 8 * dR v) ≤
        ∑ v ∈ V', (12 + 2 * (dR v * (dR v - 1)) + 4 * (sR v * dR v) + 3 * (outIn v * (1 - q4 v)) + 3 * need6 v) :=
      sum_le_sum fun v hv => by
        obtain ⟨h1, h2, h3, h4, _, h6, _, h8, h9, h10, h11, h12, h13⟩ := hv_props v hv
        exact opta_pt_r4 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
          h1 h2 h3 h4 h6 h8 h9 h10 h11 h12 h13
    simp only [sum_add_distrib, ← mul_sum, sum_const, hV'12, smul_eq_mul] at hsum_pt
    norm_num at hsum_sRdR
    omega
  · have hsum_pt : ∑ v ∈ V', (8 * Wa v + 8 * sR v + 8 * dR v + 4 * sIn v) ≤
        ∑ v ∈ V', (20 + 2 * (dR v * (dR v - 1)) + 3 * (outIn v * (1 - q4 v)) + 3 * need6 v) :=
      sum_le_sum fun v hv => by
        obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hv_props v hv
        exact opta_pt_r5 (sR v) (dR v) (dRc v) (d0 v) (q4 v) (sIn v) (outIn v) (need6 v) (Wa v)
          h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h12 h13
    simp only [sum_add_distrib, ← mul_sum, sum_const, hV'12, smul_eq_mul] at hsum_pt
    omega

end E19D6N4OptA


/-
# `OptA` Part 4: Peeling on `Fin 6` + `close_k7_T7_notC2_n4_2` (`|T| = 7`, `¬C2`, `n_4 = 2`)
-/

namespace E19D6N4OptA

open Finset BigOperators E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7
open scoped Classical

/-- 1-swap load bound directly from `hcut`. -/
private lemma opta_swap1_load {forb6 : Fin 13 → Finset (Fin 6)} {Sc : Fin 6 → Block13}
    {Sch : Fin 13 → Finset (Fin 6)}
    (hcut : ∀ c_hi c_lo : Fin 6,
      ((univ.filter fun v => c_lo ∈ Sch v).card + (Sc c_lo).card) + 2 ≤
        (univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, ((univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card) - 1 ≤
          (univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forb6 v))
    (v : Fin 13) (c1 c2 : Fin 6) (h1 : c1 ∈ Sch v) (h2 : c2 ∉ Sch v) (hf : c2 ∉ forb6 v) :
    (univ.filter fun u => c1 ∈ Sch u).card + (Sc c1).card ≤
      (univ.filter fun u => c2 ∈ Sch u).card + (Sc c2).card + 1 := by
  by_contra hgt
  obtain ⟨R, hc1R, hc2nR, _, hcl⟩ := hcut c1 c2 (by omega)
  rcases hcl c1 hc1R v h1 c2 hc2nR with h | h
  · exact h2 h
  · exact hf h

/-- 1-swap `E2` bound when `load c1 = load c2 + 1`. -/
private lemma opta_swap1_E2 {forb6 : Fin 13 → Finset (Fin 6)} {need6 : Fin 13 → ℕ}
    {Sc : Fin 6 → Block13} {E2 : (Fin 13 → Finset (Fin 6)) → ℕ}
    {Sch : Fin 13 → Finset (Fin 6)}
    (hSch_card : ∀ v, (Sch v).card = need6 v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forb6 v))
    (hE2_min : ∀ S' : Fin 13 → Finset (Fin 6),
      (∀ v, (S' v).card = need6 v) → (∀ v, Disjoint (S' v) (forb6 v)) →
      ∑ c : Fin 6, ((univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ^ 2 =
        ∑ c : Fin 6, ((univ.filter fun v => c ∈ S' v).card + (Sc c).card) ^ 2 →
      E2 Sch ≤ E2 S')
    (v : Fin 13) (c1 c2 : Fin 6) (h1 : c1 ∈ Sch v) (h2 : c2 ∉ Sch v) (hf : c2 ∉ forb6 v)
    (heq_load : (univ.filter fun u => c1 ∈ Sch u).card + (Sc c1).card =
      (univ.filter fun u => c2 ∈ Sch u).card + (Sc c2).card + 1) :
    E2 Sch ≤ E2 (fun u => if u = v then insert c2 ((Sch v).erase c1) else Sch u) := by
  have hne : c1 ≠ c2 := fun e => h2 (e ▸ h1)
  let S' : Fin 13 → Finset (Fin 6) := fun u => if u = v then insert c2 ((Sch v).erase c1) else Sch u
  have hS'c : ∀ u, (S' u).card = need6 u := fun u => by
    dsimp only [S']; split_ifs with e
    · subst e
      have hnm : c2 ∉ (Sch u).erase c1 := fun hm => h2 (mem_of_mem_erase hm)
      rw [card_insert_of_notMem hnm, card_erase_of_mem h1, hSch_card u]
      have hpos : 1 ≤ need6 u := by rw [← hSch_card u]; exact card_pos.mpr ⟨c1, h1⟩
      omega
    · exact hSch_card u
  have hS'd : ∀ u, Disjoint (S' u) (forb6 u) := fun u => by
    dsimp only [S']; split_ifs with e
    · subst e
      exact disjoint_insert_left.mpr ⟨hf, (hSch_disj u).mono_left (erase_subset _ _)⟩
    · exact hSch_disj u
  have hload_S' : ∀ c : Fin 6, (univ.filter fun u => c ∈ S' u).card =
      if c = c1 then (univ.filter fun u => c ∈ Sch u).card - 1
      else if c = c2 then (univ.filter fun u => c ∈ Sch u).card + 1
      else (univ.filter fun u => c ∈ Sch u).card := fun c => by
    by_cases e1 : c = c1
    · subst e1; rw [if_pos rfl]
      have hfeq : (univ.filter fun u => c ∈ S' u) = (univ.filter fun u => c ∈ Sch u).erase v := by
        ext u; simp only [S', mem_filter, mem_univ, true_and, mem_erase]
        by_cases e : u = v
        · subst e; rw [if_pos rfl, mem_insert, mem_erase]; exact ⟨fun h => h.elim (fun he => absurd he hne) (fun h' => absurd rfl h'.1), fun h => absurd rfl h.1⟩
        · rw [if_neg e]; exact ⟨fun h => ⟨e, h⟩, And.right⟩
      have hm : v ∈ univ.filter (fun u : Fin 13 => c ∈ Sch u) := mem_filter.mpr ⟨mem_univ _, h1⟩
      rw [hfeq, card_erase_of_mem hm]
    · rw [if_neg e1]
      by_cases e2 : c = c2
      · subst e2; rw [if_pos rfl]
        have hfeq : (univ.filter fun u => c ∈ S' u) = insert v (univ.filter fun u => c ∈ Sch u) := by
          ext u; simp only [S', mem_filter, mem_univ, true_and, mem_insert]
          by_cases e : u = v
          · subst e; rw [if_pos rfl, mem_insert]; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
          · rw [if_neg e]; exact ⟨Or.inr, fun h => h.elim (fun he => absurd he e) id⟩
        have hnm : v ∉ univ.filter (fun u : Fin 13 => c ∈ Sch u) := fun hm => h2 (mem_filter.mp hm).2
        rw [hfeq, card_insert_of_notMem hnm]
      · rw [if_neg e2]; congr 1; ext u; simp only [S', mem_filter, mem_univ, true_and]
        by_cases e : u = v
        · subst e; rw [if_pos rfl, mem_insert, mem_erase]; exact ⟨fun h => h.elim (fun he => absurd he e2) And.right, fun h => Or.inr ⟨e1, h⟩⟩
        · rw [if_neg e]
  have hE1_eq : ∑ c : Fin 6, ((univ.filter fun u => c ∈ Sch u).card + (Sc c).card) ^ 2 =
      ∑ c : Fin 6, ((univ.filter fun u => c ∈ S' u).card + (Sc c).card) ^ 2 := by
    let f1 (c : Fin 6) := ((univ.filter fun u => c ∈ Sch u).card + (Sc c).card) ^ 2
    let f2 (c : Fin 6) := ((univ.filter fun u => c ∈ S' u).card + (Sc c).card) ^ 2
    have hsp1 : ∑ c : Fin 6, f1 c = f1 c1 + f1 c2 + ∑ c ∈ (univ.erase c1).erase c2, f1 c := by
      rw [← add_sum_erase univ f1 (mem_univ c1), ← add_sum_erase (univ.erase c1) f1 (mem_erase.mpr ⟨hne.symm, mem_univ c2⟩)]; ring
    have hsp2 : ∑ c : Fin 6, f2 c = f2 c1 + f2 c2 + ∑ c ∈ (univ.erase c1).erase c2, f2 c := by
      rw [← add_sum_erase univ f2 (mem_univ c1), ← add_sum_erase (univ.erase c1) f2 (mem_erase.mpr ⟨hne.symm, mem_univ c2⟩)]; ring
    have hrest : ∑ c ∈ (univ.erase c1).erase c2, f1 c = ∑ c ∈ (univ.erase c1).erase c2, f2 c :=
      sum_congr rfl fun c hc => by
        have hne2 := (mem_erase.mp hc).1; have hne1 := (mem_erase.mp (mem_erase.mp hc).2).1
        dsimp only [f1, f2]; rw [hload_S' c, if_neg hne1, if_neg hne2]
    have ha1_pos : 1 ≤ (univ.filter fun u => c1 ∈ Sch u).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
    have hf2_1 : f2 c1 = ((univ.filter fun u => c2 ∈ Sch u).card + (Sc c2).card) ^ 2 := by
      dsimp only [f2]; rw [hload_S' c1, if_pos rfl]; congr 1; omega
    have hf2_2 : f2 c2 = ((univ.filter fun u => c1 ∈ Sch u).card + (Sc c1).card) ^ 2 := by
      dsimp only [f2]; rw [hload_S' c2, if_neg hne.symm, if_pos rfl]; congr 1; omega
    change ∑ c : Fin 6, f1 c = ∑ c : Fin 6, f2 c
    rw [hsp1, hsp2, hrest, hf2_1, hf2_2]; dsimp only [f1]; ring
  exact hE2_min S' hS'c hS'd hE1_eq

/-- 2-swap `E2` bound (every color load is unchanged). -/
private lemma opta_swap2_E2 {forb6 : Fin 13 → Finset (Fin 6)} {need6 : Fin 13 → ℕ}
    {Sc : Fin 6 → Block13} {E2 : (Fin 13 → Finset (Fin 6)) → ℕ}
    {Sch : Fin 13 → Finset (Fin 6)}
    (hSch_card : ∀ v, (Sch v).card = need6 v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forb6 v))
    (hE2_min : ∀ S' : Fin 13 → Finset (Fin 6),
      (∀ v, (S' v).card = need6 v) → (∀ v, Disjoint (S' v) (forb6 v)) →
      ∑ c : Fin 6, ((univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ^ 2 =
        ∑ c : Fin 6, ((univ.filter fun v => c ∈ S' v).card + (Sc c).card) ^ 2 →
      E2 Sch ≤ E2 S')
    (v1 v2 : Fin 13) (hv12 : v1 ≠ v2) (c1 c2 : Fin 6)
    (h11 : c1 ∈ Sch v1) (h12 : c2 ∉ Sch v1) (hf12 : c2 ∉ forb6 v1)
    (h22 : c2 ∈ Sch v2) (h21 : c1 ∉ Sch v2) (hf21 : c1 ∉ forb6 v2) :
    E2 Sch ≤ E2 (fun u =>
      if u = v1 then insert c2 ((Sch v1).erase c1)
      else if u = v2 then insert c1 ((Sch v2).erase c2)
      else Sch u) := by
  have hne : c1 ≠ c2 := fun e => h12 (e ▸ h11)
  let S' : Fin 13 → Finset (Fin 6) := fun u =>
    if u = v1 then insert c2 ((Sch v1).erase c1)
    else if u = v2 then insert c1 ((Sch v2).erase c2)
    else Sch u
  have hS'c : ∀ u, (S' u).card = need6 u := fun u => by
    dsimp only [S']; split_ifs with e1 e2
    · subst e1
      rw [card_insert_of_notMem (fun hm => h12 (mem_of_mem_erase hm)), card_erase_of_mem h11, hSch_card u]
      have hpos : 1 ≤ need6 u := by rw [← hSch_card u]; exact card_pos.mpr ⟨c1, h11⟩
      omega
    · subst e2
      rw [card_insert_of_notMem (fun hm => h21 (mem_of_mem_erase hm)), card_erase_of_mem h22, hSch_card u]
      have hpos : 1 ≤ need6 u := by rw [← hSch_card u]; exact card_pos.mpr ⟨c2, h22⟩
      omega
    · exact hSch_card u
  have hS'd : ∀ u, Disjoint (S' u) (forb6 u) := fun u => by
    dsimp only [S']; split_ifs with e1 e2
    · subst e1; exact disjoint_insert_left.mpr ⟨hf12, (hSch_disj u).mono_left (erase_subset _ _)⟩
    · subst e2; exact disjoint_insert_left.mpr ⟨hf21, (hSch_disj u).mono_left (erase_subset _ _)⟩
    · exact hSch_disj u
  have hload_eq : ∀ c : Fin 6, (univ.filter fun u => c ∈ S' u).card = (univ.filter fun u => c ∈ Sch u).card := fun c => by
    by_cases e1 : c = c1
    · subst e1
      have hfeq : (univ.filter fun u => c ∈ S' u) = insert v2 ((univ.filter fun u => c ∈ Sch u).erase v1) := by
        ext u; simp only [S', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
        by_cases u1 : u = v1
        · subst u1; rw [if_pos rfl, mem_insert, mem_erase]
          exact ⟨fun h => h.elim (fun e => absurd e hne) (fun h' => absurd rfl h'.1),
            fun h => h.elim (fun e => absurd e hv12) (fun h' => absurd rfl h'.1)⟩
        · rw [if_neg u1]
          by_cases u2 : u = v2
          · subst u2; rw [if_pos rfl, mem_insert]; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
          · rw [if_neg u2]; exact ⟨fun h => Or.inr ⟨u1, h⟩, fun h => h.elim (fun e => absurd e u2) And.right⟩
      have hnm : v2 ∉ (univ.filter (fun u : Fin 13 => c ∈ Sch u)).erase v1 :=
        fun hm => h21 (mem_filter.mp (mem_of_mem_erase hm)).2
      have hm : v1 ∈ univ.filter (fun u : Fin 13 => c ∈ Sch u) := mem_filter.mpr ⟨mem_univ _, h11⟩
      rw [hfeq, card_insert_of_notMem hnm, card_erase_of_mem hm]
      have hpos : 1 ≤ (univ.filter fun u => c ∈ Sch u).card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨mem_univ _, h11⟩⟩
      omega
    · by_cases e2 : c = c2
      · subst e2
        have hfeq : (univ.filter fun u => c ∈ S' u) = insert v1 ((univ.filter fun u => c ∈ Sch u).erase v2) := by
          ext u; simp only [S', mem_filter, mem_univ, true_and, mem_insert, mem_erase]
          by_cases u1 : u = v1
          · subst u1; rw [if_pos rfl, mem_insert]; exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
          · rw [if_neg u1]
            by_cases u2 : u = v2
            · subst u2; rw [if_pos rfl, mem_insert, mem_erase]
              exact ⟨fun h => h.elim (fun e => absurd e.symm hne) (fun h' => absurd rfl h'.1),
                fun h => h.elim (fun e => absurd e u1) (fun h' => absurd rfl h'.1)⟩
            · rw [if_neg u2]; exact ⟨fun h => Or.inr ⟨u2, h⟩, fun h => h.elim (fun e => absurd e u1) And.right⟩
        have hnm : v1 ∉ (univ.filter (fun u : Fin 13 => c ∈ Sch u)).erase v2 :=
          fun hm => h12 (mem_filter.mp (mem_of_mem_erase hm)).2
        have hm : v2 ∈ univ.filter (fun u : Fin 13 => c ∈ Sch u) := mem_filter.mpr ⟨mem_univ _, h22⟩
        rw [hfeq, card_insert_of_notMem hnm, card_erase_of_mem hm]
        have hpos : 1 ≤ (univ.filter fun u => c ∈ Sch u).card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨mem_univ _, h22⟩⟩
        omega
      · congr 1; ext u; simp only [S', mem_filter, mem_univ, true_and]
        by_cases u1 : u = v1
        · subst u1; rw [if_pos rfl, mem_insert, mem_erase]
          exact ⟨fun h => h.elim (fun e => absurd e e2) And.right, fun h => Or.inr ⟨e1, h⟩⟩
        · rw [if_neg u1]
          by_cases u2 : u = v2
          · subst u2; rw [if_pos rfl, mem_insert, mem_erase]
            exact ⟨fun h => h.elim (fun e => absurd e e1) And.right, fun h => Or.inr ⟨e2, h⟩⟩
          · rw [if_neg u2]
  exact hE2_min S' hS'c hS'd (sum_congr rfl fun c _ => by rw [hload_eq c])

/-- Every `v ∈ P` has at least `2 * dT v + q4 v` colors `c : Fin 6` with `hit6 v c = 1`. -/
private lemma opta_hit_card_lb {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (t0 : Block13) (_ht0T : t0 ∈ T)
    (blk : Fin 6 → Block13) (hblk_mem : ∀ c, blk c ∈ T.erase t0)
    (hblk_disj : ∀ c, Disjoint (H.starTri c) (blk c))
    (Sc : Fin 6 → Block13) (hSc_def : ∀ c, Sc c = (H.starTri c).erase H.v0 ∪ blk c)
    (forb6 : Fin 13 → Finset (Fin 6)) (hforb6_def : ∀ v, forb6 v = univ.filter fun c : Fin 6 => v ∈ Sc c)
    (hit6 : Fin 13 → Fin 6 → ℕ)
    (hhit6_def : ∀ v c, hit6 v c = if c ∉ forb6 v ∧ ∃ B ∈ T, v ∈ B ∧ (B ∩ Sc c).Nonempty then 1 else 0)
    (v : Fin 13) (hvV' : v ∈ univ.erase H.v0) (hdT1 : (T.filter fun b => v ∈ b).card ≤ 1) :
    2 * (T.filter fun b => v ∈ b).card + ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card ≤
      (univ.filter fun c : Fin 6 => hit6 v c = 1).card := by
  by_cases hd0 : (T.filter fun b => v ∈ b).card = 0
  · have hq0 : ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0 := by
      have hle := card_le_card (filter_subset_filter (fun b => v ∈ b) (filter_subset (fun b => b.card = 4) T)); omega
    omega
  · have hd1 : (T.filter fun b => v ∈ b).card = 1 := by omega
    obtain ⟨B, hB_eq⟩ := card_eq_one.mp hd1
    have hBm : B ∈ T.filter fun b => v ∈ b := hB_eq ▸ mem_singleton_self B
    have hBT : B ∈ T := (mem_filter.mp hBm).1
    have hvB : v ∈ B := (mem_filter.mp hBm).2
    have hB3 : 3 ≤ B.card := (mem_filter.mp (mem_filter.mp (hT_sub hBT)).1).2
    have hB4 : B.card ≤ 4 := hb4 B (mem_filter.mp (mem_filter.mp (hT_sub hBT)).1).1
    have hq_eq : ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = if B.card = 4 then 1 else 0 := by
      have hsub : (T.filter fun b => b.card = 4).filter (fun b => v ∈ b) = if B.card = 4 then {B} else ∅ := by
        split_ifs with h4
        · exact eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hBT, h4⟩, hvB⟩,
            fun b hb => mem_singleton.mp (hB_eq ▸ mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩)⟩
        · exact filter_eq_empty_iff.mpr fun b hb hvb => by
            have heq : b = B := mem_singleton.mp (hB_eq ▸ mem_filter.mpr ⟨(mem_filter.mp hb).1, hvb⟩)
            exact h4 (heq ▸ (mem_filter.mp hb).2)
      rw [hsub]; split_ifs <;> simp
    have her_card : (B.erase v).card = 2 + if B.card = 4 then 1 else 0 := by
      rw [card_erase_of_mem hvB]; split_ifs <;> omega
    have hvne : v ≠ H.v0 := (mem_erase.mp hvV').1
    rw [hd1, hq_eq]
    have hgoal : (B.erase v).card ≤ (univ.filter fun c : Fin 6 => hit6 v c = 1).card := by
      refine card_le_card_of_injOn H.colOf
        (fun u hu => by
          have hum := mem_coe.mp hu
          have huv : u ≠ v := (mem_erase.mp hum).1
          have huB : u ∈ B := mem_of_mem_erase hum
          have hune : u ≠ H.v0 := fun e => (mem_filter.mp (hT_sub hBT)).2 (e ▸ huB)
          set c := H.colOf u
          have hc_nf : c ∉ forb6 v := by
            rw [hforb6_def v, mem_filter]; rintro ⟨_, hvSc⟩
            rw [hSc_def c] at hvSc
            rcases mem_union.mp hvSc with hst | hbk
            · have hsub : ({u, v} : Block13) ⊆ B ∩ H.starTri c :=
                insert_subset (mem_inter.mpr ⟨huB, H.hcol_mem u hune⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvB, (mem_erase.mp hst).2⟩))
              have hle := (card_le_card hsub).trans (hlin B (mem_filter.mp (mem_filter.mp (hT_sub hBT)).1).1
                (H.starTri c) (mem_filter.mp (H.hstar_mem c)).1 (fun e => (mem_filter.mp (hT_sub hBT)).2 (e ▸ H.hstar_v0 c)))
              rw [card_pair huv] at hle; omega
            · have heqB : blk c = B := mem_singleton.mp (hB_eq ▸ mem_filter.mpr ⟨mem_of_mem_erase (hblk_mem c), hbk⟩)
              exact disjoint_left.mp (hblk_disj c) (H.hcol_mem u hune) (heqB.symm ▸ huB)
          have hhit1 : hit6 v c = 1 := by
            rw [hhit6_def v c, if_pos ⟨hc_nf, B, hBT, hvB, u, mem_inter.mpr ⟨huB, by rw [hSc_def c]; exact mem_union_left _ (mem_erase.mpr ⟨hune, H.hcol_mem u hune⟩)⟩⟩]
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hhit1⟩))
        (fun u1 hu1 u2 hu2 heq => by
          by_contra hne
          have h1B := mem_of_mem_erase (mem_coe.mp hu1); have h2B := mem_of_mem_erase (mem_coe.mp hu2)
          have h1ne : u1 ≠ H.v0 := fun e => (mem_filter.mp (hT_sub hBT)).2 (e ▸ h1B)
          have h2ne : u2 ≠ H.v0 := fun e => (mem_filter.mp (hT_sub hBT)).2 (e ▸ h2B)
          have hsub : ({u1, u2} : Block13) ⊆ B ∩ H.starTri (H.colOf u1) :=
            insert_subset (mem_inter.mpr ⟨h1B, H.hcol_mem u1 h1ne⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2B, heq ▸ H.hcol_mem u2 h2ne⟩))
          have hle := (card_le_card hsub).trans (hlin B (mem_filter.mp (mem_filter.mp (hT_sub hBT)).1).1
            (H.starTri (H.colOf u1)) (mem_filter.mp (H.hstar_mem _)).1 (fun e => (mem_filter.mp (hT_sub hBT)).2 (e ▸ H.hstar_v0 _)))
          rw [card_pair hne] at hle; omega)
    omega

private lemma opta_ov_le12 (Out : Finset (Fin 13)) (hOut_le2 : Out.card ≤ 2)
    (S : Fin 13 → Finset (Fin 6)) :
    ∑ p ∈ Out.offDiag, (S p.1 ∩ S p.2).card ≤ 12 := by
  calc ∑ p ∈ Out.offDiag, (S p.1 ∩ S p.2).card
      ≤ ∑ _p ∈ Out.offDiag, 6 := sum_le_sum fun p _ => (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    _ = Out.offDiag.card * 6 := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * 6 := by
        have hco : Out.offDiag.card ≤ 2 := by
          rw [offDiag_card]
          have hc : Out.card = 0 ∨ Out.card = 1 ∨ Out.card = 2 := by omega
          rcases hc with h | h | h <;> simp [h]
        omega

private lemma opta_pen_swap1 (pen : Fin 13 → Fin 6 → ℕ) (Sch : Fin 13 → Finset (Fin 6))
    (v : Fin 13) (c1 c2 : Fin 6) (h1 : c1 ∈ Sch v) (h2 : c2 ∉ Sch v) :
    (∑ u : Fin 13, ∑ c ∈ (if u = v then insert c2 ((Sch v).erase c1) else Sch u), pen u c) + pen v c1 =
      (∑ u : Fin 13, ∑ c ∈ Sch u, pen u c) + pen v c2 := by
  let S' : Fin 13 → Finset (Fin 6) := fun u => if u = v then insert c2 ((Sch v).erase c1) else Sch u
  have hsp1 := add_sum_erase univ (fun u => ∑ c ∈ S' u, pen u c) (mem_univ v)
  have hsp2 := add_sum_erase univ (fun u => ∑ c ∈ Sch u, pen u c) (mem_univ v)
  have hrest : ∑ u ∈ univ.erase v, ∑ c ∈ S' u, pen u c = ∑ u ∈ univ.erase v, ∑ c ∈ Sch u, pen u c :=
    sum_congr rfl fun u hu => by dsimp only [S']; rw [if_neg (mem_erase.mp hu).1]
  have hv_eq : (∑ c ∈ S' v, pen v c) + pen v c1 = (∑ c ∈ Sch v, pen v c) + pen v c2 := by
    dsimp only [S']; rw [if_pos rfl, sum_insert (fun hm => h2 (mem_of_mem_erase hm))]
    have := add_sum_erase (Sch v) (pen v) h1; linarith
  change (∑ u : Fin 13, ∑ c ∈ S' u, pen u c) + pen v c1 = (∑ u : Fin 13, ∑ c ∈ Sch u, pen u c) + pen v c2
  linarith

private lemma opta_pen_swap2 (pen : Fin 13 → Fin 6 → ℕ) (Sch : Fin 13 → Finset (Fin 6))
    (v1 v2 : Fin 13) (hv12 : v1 ≠ v2) (c1 c2 : Fin 6)
    (h11 : c1 ∈ Sch v1) (h12 : c2 ∉ Sch v1) (h22 : c2 ∈ Sch v2) (h21 : c1 ∉ Sch v2) :
    (∑ u : Fin 13, ∑ c ∈ (if u = v1 then insert c2 ((Sch v1).erase c1)
        else if u = v2 then insert c1 ((Sch v2).erase c2) else Sch u), pen u c) + pen v1 c1 + pen v2 c2 =
      (∑ u : Fin 13, ∑ c ∈ Sch u, pen u c) + pen v1 c2 + pen v2 c1 := by
  let S' : Fin 13 → Finset (Fin 6) := fun u =>
    if u = v1 then insert c2 ((Sch v1).erase c1)
    else if u = v2 then insert c1 ((Sch v2).erase c2) else Sch u
  have hsp1 : ∑ u : Fin 13, ∑ c ∈ S' u, pen u c =
      (∑ c ∈ S' v1, pen v1 c) + (∑ c ∈ S' v2, pen v2 c) + ∑ u ∈ (univ.erase v1).erase v2, ∑ c ∈ S' u, pen u c := by
    rw [← add_sum_erase univ _ (mem_univ v1), ← add_sum_erase (univ.erase v1) _ (mem_erase.mpr ⟨hv12.symm, mem_univ v2⟩)]; ring
  have hsp2 : ∑ u : Fin 13, ∑ c ∈ Sch u, pen u c =
      (∑ c ∈ Sch v1, pen v1 c) + (∑ c ∈ Sch v2, pen v2 c) + ∑ u ∈ (univ.erase v1).erase v2, ∑ c ∈ Sch u, pen u c := by
    rw [← add_sum_erase univ _ (mem_univ v1), ← add_sum_erase (univ.erase v1) _ (mem_erase.mpr ⟨hv12.symm, mem_univ v2⟩)]; ring
  have hrest : ∑ u ∈ (univ.erase v1).erase v2, ∑ c ∈ S' u, pen u c =
      ∑ u ∈ (univ.erase v1).erase v2, ∑ c ∈ Sch u, pen u c :=
    sum_congr rfl fun u hu => by
      dsimp only [S']; rw [if_neg (mem_erase.mp (mem_erase.mp hu).2).1, if_neg (mem_erase.mp hu).1]
  have hv1_eq : (∑ c ∈ S' v1, pen v1 c) + pen v1 c1 = (∑ c ∈ Sch v1, pen v1 c) + pen v1 c2 := by
    dsimp only [S']; rw [if_pos rfl, sum_insert (fun hm => h12 (mem_of_mem_erase hm))]
    have := add_sum_erase (Sch v1) (pen v1) h11; linarith
  have hv2_eq : (∑ c ∈ S' v2, pen v2 c) + pen v2 c2 = (∑ c ∈ Sch v2, pen v2 c) + pen v2 c1 := by
    dsimp only [S']; rw [if_neg hv12.symm, if_pos rfl, sum_insert (fun hm => h21 (mem_of_mem_erase hm))]
    have := add_sum_erase (Sch v2) (pen v2) h22; linarith
  change (∑ u : Fin 13, ∑ c ∈ S' u, pen u c) + pen v1 c1 + pen v2 c2 =
    (∑ u : Fin 13, ∑ c ∈ Sch u, pen u c) + pen v1 c2 + pen v2 c1
  linarith

private lemma opta_ov_Out2 (Out : Finset (Fin 13)) (hOut_le2 : Out.card ≤ 2)
    (v1 v2 : Fin 13) (hv1O : v1 ∈ Out) (hv2O : v2 ∈ Out) (hv12 : v1 ≠ v2)
    (S : Fin 13 → Finset (Fin 6)) :
    ∑ p ∈ Out.offDiag, (S p.1 ∩ S p.2).card = 2 * (S v1 ∩ S v2).card := by
  have hOeq : Out = {v1, v2} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv2O))
    (by rw [card_pair hv12]; exact hOut_le2)).symm
  have hoff : Out.offDiag = {(v1, v2), (v2, v1)} := by
    ext ⟨a, b⟩; simp only [mem_offDiag, hOeq, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl, rfl | rfl, hne⟩ <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact ⟨Or.inl rfl, Or.inr rfl, hv12⟩; exact ⟨Or.inr rfl, Or.inl rfl, hv12.symm⟩
  rw [hoff, sum_pair (fun e => hv12 (Prod.mk.inj e).1), inter_comm (S v2) (S v1)]; ring

set_option maxHeartbeats 2000000 in
/-- Pure back-peeling on `Fin 6` for the `OptA` lexicographically optimal schedule `Sch`. -/
private lemma opta_peel_fin6 {L : Finset Block13} (H : D6Star L)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (T : Finset Block13)
    (hT_sub : T ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7) (hn4_2 : (T.filter fun b => b.card = 4).card = 2)
    (t0 : Block13) (_ht0T : t0 ∈ T) (ht0_3 : t0.card = 3)
    (blk : Fin 6 → Block13)
    (hblk_mem : ∀ c, blk c ∈ T.erase t0)
    (hblk_inj : Function.Injective blk)
    (hblk_disj : ∀ c, Disjoint (H.starTri c) (blk c))
    (s : Fin 13)
    (hsP : s ∈ (univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)
    (hs_max : ∀ v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1),
      4 - 2 * (T.filter fun b => v ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card ≤
      4 - 2 * (T.filter fun b => s ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => s ∈ b).card)
    (_hs_nt0 : s ∉ t0)
    (Out : Finset (Fin 13))
    (hOut_sub : Out ⊆ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).erase s)
    (hOut_le2 : Out.card ≤ 2)
    (hOut_P5 : ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1).card ≤ 5 → Out.card ≤ 1)
    (hP_Out_le4 : (((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1) \ Out).card ≤ 4)
    (ht0_P_le1 : (t0 ∩ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1)).card ≤ 1)
    (ht0_sub_Out : t0 ∩ ((univ.erase H.v0).filter fun v => (T.filter fun b => v ∈ b).card ≤ 1) ⊆ Out)
    (hOut_d1 : ∀ v ∈ Out, (T.filter fun b => v ∈ b).card = 1)
    (hOut_q0 : (Out.filter fun v => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0).card ≤ 1)
    (need6 : Fin 13 → ℕ)
    (hneed6_def : ∀ v, need6 v =
      if v ∈ (univ.erase H.v0).filter (fun v => (T.filter fun b => v ∈ b).card ≤ 1) then
        if v ∈ Out then 3 - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
        else 4 - 2 * (T.filter fun b => v ∈ b).card - ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card - if v = s then 1 else 0
      else 0)
    (Sc : Fin 6 → Block13)
    (hSc_def : ∀ c, Sc c = (H.starTri c).erase H.v0 ∪ blk c)
    (forb6 : Fin 13 → Finset (Fin 6))
    (hforb6_def : ∀ v, forb6 v = univ.filter fun c : Fin 6 => v ∈ Sc c)
    (hit6 : Fin 13 → Fin 6 → ℕ)
    (hhit6_def : ∀ v c, hit6 v c =
      if c ∉ forb6 v ∧ ∃ B ∈ T, v ∈ B ∧ (B ∩ Sc c).Nonempty then 1 else 0)
    (pen : Fin 13 → Fin 6 → ℕ)
    (hpen_def : ∀ v c, pen v c =
      if v = s then 0 else if v ∈ Out then 10 * (1 - hit6 v c) else 1 - hit6 v c)
    (E2 : (Fin 13 → Finset (Fin 6)) → ℕ)
    (hE2_def : ∀ S, E2 S = 100 * (∑ v : Fin 13, ∑ c ∈ S v, pen v c) +
      ∑ p ∈ Out.offDiag, (S p.1 ∩ S p.2).card)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_card : ∀ v, (Sch v).card = need6 v)
    (hSch_disj : ∀ v, Disjoint (Sch v) (forb6 v))
    (hload_le8 : ∀ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + (Sc c).card ≤ 8)
    (hcut : ∀ c_hi c_lo : Fin 6,
      ((univ.filter fun v => c_lo ∈ Sch v).card + (Sc c_lo).card) + 2 ≤
        (univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card →
      ∃ R : Finset (Fin 6), c_hi ∈ R ∧ c_lo ∉ R ∧
        (∀ c ∈ R, ((univ.filter fun v => c_hi ∈ Sch v).card + (Sc c_hi).card) - 1 ≤
          (univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ Sch v → ∀ c' ∉ R, c' ∈ Sch v ∨ c' ∈ forb6 v))
    (hE2_min : ∀ S' : Fin 13 → Finset (Fin 6),
      (∀ v, (S' v).card = need6 v) → (∀ v, Disjoint (S' v) (forb6 v)) →
      ∑ c : Fin 6, ((univ.filter fun v => c ∈ Sch v).card + (Sc c).card) ^ 2 =
        ∑ c : Fin 6, ((univ.filter fun v => c ∈ S' v).card + (Sc c).card) ^ 2 →
      E2 Sch ≤ E2 S')
    (hH1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1) (hH2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2) (hH3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3)
    (U : Finset (Fin 6)) (hUne : U.Nonempty) :
    let dT := fun v : Fin 13 => (T.filter fun b => v ∈ b).card
    let q4 := fun v : Fin 13 => ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let P := (univ.erase H.v0).filter fun v => dT v ≤ 1
    ∃ c ∈ U, ∀ b : ℕ,
      ((P.filter fun v => c ∈ Sch v).filter fun v =>
        10 - 2 * dT v - q4 v - (Sc c).card + hit6 v c -
          min ((U.erase c).filter fun p => p ∉ forb6 v).card ((Sch v ∩ U).card - 1) ≤ b).card ≤ b := by
  intro dT q4 P
  obtain ⟨_, hP_le6, hP4, hP5, hP6⟩ := opta_pair_count_bounds H hlin hb4 T hT_sub hT7 hn4_2
  let hit6' (v : Fin 13) (c : Fin 6) : ℕ := if v ∈ P then hit6 v c else 0
  let colB (v : Fin 13) : Option (Fin 6) := if h : ∃ c : Fin 6, v ∈ blk c then some h.choose else none
  have hblk_T : ∀ c : Fin 6, blk c ∈ T := fun c => mem_of_mem_erase (hblk_mem c)
  have hblk_surj : ∀ B ∈ T.erase t0, ∃ c : Fin 6, blk c = B := by
    have hT6 : (T.erase t0).card = 6 := by rw [card_erase_of_mem _ht0T, hT7]
    have him_eq : (univ : Finset (Fin 6)).image blk = T.erase t0 :=
      eq_of_subset_of_card_le (image_subset_iff.mpr fun c _ => hblk_mem c)
        (by rw [card_image_of_injective _ hblk_inj, card_univ, Fintype.card_fin, hT6])
    intro B hB
    obtain ⟨c, _, hc⟩ := mem_image.mp (him_eq.symm ▸ hB)
    exact ⟨c, hc⟩
  have hSc_card : ∀ c : Fin 6, (Sc c).card = 2 + (blk c).card := fun c => by
    rw [hSc_def c, card_union_of_disjoint ((hblk_disj c).mono_left (erase_subset _ _)),
      card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
  have hbSc_56 : ∀ c : Fin 6, (Sc c).card = 5 ∨ (Sc c).card = 6 := fun c => by
    have h3 : 3 ≤ (blk c).card := (mem_filter.mp (mem_filter.mp (hT_sub (hblk_T c))).1).2
    have h4 : (blk c).card ≤ 4 := hb4 (blk c) (mem_filter.mp (mem_filter.mp (hT_sub (hblk_T c))).1).1
    rw [hSc_card c]; omega
  have hB6_card : (univ.filter fun c : Fin 6 => (Sc c).card = 6).card = 2 := by
    have him : (univ.filter fun c : Fin 6 => (Sc c).card = 6).image blk = T.filter fun b => b.card = 4 := by
      ext B; simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc6, rfl⟩; exact ⟨hblk_T c, by rw [hSc_card c] at hc6; omega⟩
      · rintro ⟨hBT, hB4⟩
        have hBne : B ≠ t0 := fun e => by rw [e, ht0_3] at hB4; omega
        obtain ⟨c, hc⟩ := hblk_surj B (mem_erase.mpr ⟨hBne, hBT⟩)
        exact ⟨c, by rw [hSc_card c, hc, hB4], hc⟩
    rw [← card_image_of_injective _ hblk_inj, him, hn4_2]
  have hfilter_P_eq : ∀ c : Fin 6, (P.filter fun v => c ∈ Sch v) = univ.filter fun v => c ∈ Sch v := fun c => by
    ext v; simp only [mem_filter, mem_univ, true_and]
    refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
    by_contra hnv
    have h0 : (Sch v).card = 0 := by rw [hSch_card v, hneed6_def v, if_neg hnv]
    exact notMem_empty c (card_eq_zero.mp h0 ▸ hv)
  have hcolB_some : ∀ v ∈ P, ∀ cb, colB v = some cb →
      dT v = 1 ∧ cb ≠ H.colOf v ∧ (q4 v = 1 ↔ (Sc cb).card = 6) := fun v hvP cb hcb => by
    have hex : ∃ c : Fin 6, v ∈ blk c := by
      by_contra h; dsimp only [colB] at hcb; rw [dif_neg h] at hcb; nomatch hcb
    have hcb_eq : hex.choose = cb := by dsimp only [colB] at hcb; rw [dif_pos hex] at hcb; exact Option.some.inj hcb
    have hvblk : v ∈ blk cb := hcb_eq ▸ hex.choose_spec
    have hd1 : dT v = 1 := by
      have hge : 1 ≤ dT v := card_pos.mpr ⟨blk cb, mem_filter.mpr ⟨hblk_T cb, hvblk⟩⟩
      have hle : dT v ≤ 1 := (mem_filter.mp hvP).2; omega
    have hvne : v ≠ H.v0 := (mem_erase.mp (mem_filter.mp hvP).1).1
    have hcb_ne : cb ≠ H.colOf v := fun e => disjoint_left.mp (hblk_disj cb) (e ▸ H.hcol_mem v hvne) hvblk
    have hq_iff : q4 v = 1 ↔ (Sc cb).card = 6 := by
      have hT_eq : T.filter (fun b => v ∈ b) = {blk cb} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hblk_T cb, hvblk⟩))
          (by rw [card_singleton]; exact hd1.le)).symm
      have hq_eq : q4 v = if (blk cb).card = 4 then 1 else 0 := by
        have hfeq : (T.filter fun b => b.card = 4).filter (fun b => v ∈ b) =
            (T.filter fun b => v ∈ b).filter (fun b => b.card = 4) := by
          ext b; simp only [mem_filter]; tauto
        dsimp only [q4]; rw [hfeq, hT_eq, filter_singleton]; split_ifs <;> simp
      by_cases h4 : (blk cb).card = 4
      · simp [hq_eq, hSc_card cb, h4]
      · simp [hq_eq, hSc_card cb, h4]; omega
    exact ⟨hd1, hcb_ne, hq_iff⟩
  have hcolB_none_mem : ∀ v ∈ P, dT v = 1 → colB v = none → v ∈ t0 ∩ P := fun v hvP hd1 hcb => by
    have hno : ¬ ∃ c : Fin 6, v ∈ blk c := by
      intro hex; dsimp only [colB] at hcb; rw [dif_pos hex] at hcb; nomatch hcb
    obtain ⟨B, hB⟩ := card_pos.mp (by omega : 0 < dT v)
    have hBT := (mem_filter.mp hB).1; have hvB := (mem_filter.mp hB).2
    have hB_t0 : B = t0 := by
      by_contra hne
      obtain ⟨c, hc⟩ := hblk_surj B (mem_erase.mpr ⟨hne, hBT⟩)
      exact hno ⟨c, hc.symm ▸ hvB⟩
    exact mem_inter.mpr ⟨hB_t0 ▸ hvB, hvP⟩
  have hcolB_none : (P.filter fun v => dT v = 1 ∧ colB v = none).card ≤ 1 ∧
      ∀ v ∈ P, dT v = 1 → colB v = none → v ∈ Out ∧ q4 v = 0 := by
    refine ⟨(card_le_card fun v hv => hcolB_none_mem v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2).trans ht0_P_le1,
      fun v hvP hd1 hcb => ?_⟩
    have hvt0P := hcolB_none_mem v hvP hd1 hcb
    refine ⟨ht0_sub_Out hvt0P, ?_⟩
    have hT_eq : T.filter (fun b => v ∈ b) = {t0} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨_ht0T, (mem_inter.mp hvt0P).1⟩))
        (by rw [card_singleton]; exact hd1.le)).symm
    have hfeq : (T.filter fun b => b.card = 4).filter (fun b => v ∈ b) =
        (T.filter fun b => v ∈ b).filter (fun b => b.card = 4) := by
      ext b; simp only [mem_filter]; tauto
    dsimp only [q4]; rw [hfeq, hT_eq, filter_singleton, if_neg (by omega), card_empty]
  have hforb_eq : ∀ v ∈ P, forb6 v = match colB v with | none => {H.colOf v} | some cb => {H.colOf v, cb} := fun v hvP => by
    have hvne : v ≠ H.v0 := (mem_erase.mp (mem_filter.mp hvP).1).1
    have hd1 : dT v ≤ 1 := (mem_filter.mp hvP).2
    cases hcb : colB v with
    | none =>
      have hno : ¬ ∃ c : Fin 6, v ∈ blk c := by
        intro hex; dsimp only [colB] at hcb; rw [dif_pos hex] at hcb; nomatch hcb
      ext c; rw [hforb6_def v, mem_filter, mem_singleton]
      simp only [mem_univ, true_and, hSc_def c, mem_union, mem_erase]
      exact ⟨fun h => h.elim (fun h1 => (H.hcol_unique v hvne c h1.2).symm) (fun h2 => absurd ⟨c, h2⟩ hno),
        fun h => Or.inl ⟨hvne, h ▸ H.hcol_mem v hvne⟩⟩
    | some cb =>
      have hvblk : v ∈ blk cb := by
        have hex : ∃ c : Fin 6, v ∈ blk c := by
          by_contra h; dsimp only [colB] at hcb; rw [dif_neg h] at hcb; nomatch hcb
        dsimp only [colB] at hcb; rw [dif_pos hex] at hcb
        exact Option.some.inj hcb ▸ hex.choose_spec
      ext c; rw [hforb6_def v, mem_filter, mem_insert, mem_singleton]
      simp only [mem_univ, true_and, hSc_def c, mem_union, mem_erase]
      refine ⟨fun h => h.elim (fun h1 => Or.inl (H.hcol_unique v hvne c h1.2).symm) (fun h2 => Or.inr ?_),
        fun h => h.elim (fun e => Or.inl ⟨hvne, e ▸ H.hcol_mem v hvne⟩) (fun e => Or.inr (e ▸ hvblk))⟩
      by_contra hne
      have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hblk_T c, h2⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hblk_T cb, hvblk⟩)) : ({blk c, blk cb} : Finset Block13) ⊆ T.filter fun b => v ∈ b)
      rw [card_pair (fun e => hne (hblk_inj e))] at h2; dsimp only [dT] at hd1; omega
  have hstar_le2 : ∀ c : Fin 6, (P.filter fun v => H.colOf v = c).card ≤ 2 := fun c => by
    have hsub : P.filter (fun v => H.colOf v = c) ⊆ (H.starTri c).erase H.v0 := fun v hv => by
      have hvne : v ≠ H.v0 := (mem_erase.mp (mem_filter.mp (mem_filter.mp hv).1).1).1
      exact mem_erase.mpr ⟨hvne, (mem_filter.mp hv).2 ▸ H.hcol_mem v hvne⟩
    have h2 : ((H.starTri c).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
    exact (card_le_card hsub).trans h2.le
  have hblk_le : ∀ c : Fin 6, (P.filter fun v => colB v = some c).card ≤ (Sc c).card - 2 := fun c => by
    have hsub : P.filter (fun v => colB v = some c) ⊆ blk c := fun v hv => by
      have hcb := (mem_filter.mp hv).2
      have hex : ∃ c' : Fin 6, v ∈ blk c' := by
        by_contra h; dsimp only [colB] at hcb; rw [dif_neg h] at hcb; nomatch hcb
      dsimp only [colB] at hcb; rw [dif_pos hex] at hcb
      exact Option.some.inj hcb ▸ hex.choose_spec
    have := card_le_card hsub; rw [hSc_card c]; omega
  have hlin_col : ∀ v1 ∈ P, ∀ v2 ∈ P, v1 ≠ v2 → ∀ cb, colB v1 = some cb → colB v2 = some cb → H.colOf v1 ≠ H.colOf v2 :=
    fun v1 hv1 v2 hv2 hne cb h1 h2 heq => by
      have h1ne : v1 ≠ H.v0 := (mem_erase.mp (mem_filter.mp hv1).1).1
      have h2ne : v2 ≠ H.v0 := (mem_erase.mp (mem_filter.mp hv2).1).1
      have hv1b : v1 ∈ blk cb := by
        have hex : ∃ c, v1 ∈ blk c := by by_contra h; dsimp only [colB] at h1; rw [dif_neg h] at h1; nomatch h1
        dsimp only [colB] at h1; rw [dif_pos hex] at h1; exact Option.some.inj h1 ▸ hex.choose_spec
      have hv2b : v2 ∈ blk cb := by
        have hex : ∃ c, v2 ∈ blk c := by by_contra h; dsimp only [colB] at h2; rw [dif_neg h] at h2; nomatch h2
        dsimp only [colB] at h2; rw [dif_pos hex] at h2; exact Option.some.inj h2 ▸ hex.choose_spec
      have hsub : ({v1, v2} : Block13) ⊆ blk cb ∩ H.starTri (H.colOf v1) :=
        insert_subset (mem_inter.mpr ⟨hv1b, H.hcol_mem v1 h1ne⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv2b, heq ▸ H.hcol_mem v2 h2ne⟩))
      have hle := (card_le_card hsub).trans (hlin (blk cb) (mem_filter.mp (mem_filter.mp (hT_sub (hblk_T cb))).1).1
        (H.starTri (H.colOf v1)) (mem_filter.mp (H.hstar_mem _)).1
        (fun e => (mem_filter.mp (hT_sub (hblk_T cb))).2 (e ▸ H.hstar_v0 _)))
      rw [card_pair hne] at hle; omega
  have hhit_01 : ∀ v c, hit6' v c ≤ 1 := fun v c => by
    dsimp only [hit6']; split_ifs; · rw [hhit6_def v c]; split_ifs <;> omega
    · omega
  have hhit_dT : ∀ v c, hit6' v c = 1 → dT v = 1 ∧ c ∉ forb6 v := fun v c h1 => by
    dsimp only [hit6'] at h1
    by_cases hv : v ∈ P
    · rw [if_pos hv, hhit6_def v c] at h1
      by_cases hc : c ∉ forb6 v ∧ ∃ B ∈ T, v ∈ B ∧ (B ∩ Sc c).Nonempty
      · obtain ⟨hcnf, B, hBT, hvB, _⟩ := hc
        have hge : 1 ≤ dT v := card_pos.mpr ⟨B, mem_filter.mpr ⟨hBT, hvB⟩⟩
        have hle : dT v ≤ 1 := (mem_filter.mp hv).2; exact ⟨by omega, hcnf⟩
      · rw [if_neg hc] at h1; omega
    · rw [if_neg hv] at h1; omega
  have hhit_lb : ∀ v ∈ P, 2 * dT v + q4 v ≤ (univ.filter fun c => hit6' v c = 1).card := fun v hvP => by
    have hfeq : (univ.filter fun c => hit6' v c = 1) = univ.filter fun c => hit6 v c = 1 := by
      ext c; simp only [hit6', mem_filter, mem_univ, true_and, if_pos hvP]
    rw [hfeq]
    exact opta_hit_card_lb H hlin hb4 T hT_sub t0 _ht0T blk hblk_mem hblk_disj Sc hSc_def forb6 hforb6_def hit6 hhit6_def v
      (mem_filter.mp hvP).1 (mem_filter.mp hvP).2
  have hS0 : ∀ v ∈ P, ∀ c1 ∈ Sch v, ∀ c2, c2 ∉ Sch v → c2 ∉ forb6 v →
      (P.filter fun u => c1 ∈ Sch u).card + (Sc c1).card ≤ (P.filter fun u => c2 ∈ Sch u).card + (Sc c2).card + 1 :=
    fun v _ c1 h1 c2 h2 hf => by
      rw [hfilter_P_eq c1, hfilter_P_eq c2]; exact opta_swap1_load hcut v c1 c2 h1 h2 hf
  have hS1 : ∀ v ∈ P, v ≠ s → ∀ c1 ∈ Sch v, hit6' v c1 = 0 → ∀ c2, c2 ∉ Sch v → hit6' v c2 = 1 →
      (P.filter fun u => c1 ∈ Sch u).card + (Sc c1).card ≤ (P.filter fun u => c2 ∈ Sch u).card + (Sc c2).card :=
    fun v hvP hvnes c1 h1 hh1 c2 h2 hh2 => by
      have hf2 : c2 ∉ forb6 v := (hhit_dT v c2 hh2).2
      have hle1 := hS0 v hvP c1 h1 c2 h2 hf2
      by_contra hgt
      have heq_load : (univ.filter fun u => c1 ∈ Sch u).card + (Sc c1).card =
          (univ.filter fun u => c2 ∈ Sch u).card + (Sc c2).card + 1 := by
        rw [← hfilter_P_eq c1, ← hfilter_P_eq c2]; omega
      have hE2 := opta_swap1_E2 hSch_card hSch_disj hE2_min v c1 c2 h1 h2 hf2 heq_load
      have hps := opta_pen_swap1 pen Sch v c1 c2 h1 h2
      have hp1 : 1 ≤ pen v c1 := by
        rw [hpen_def v c1, if_neg hvnes]; dsimp only [hit6'] at hh1; rw [if_pos hvP] at hh1; rw [hh1]; split_ifs <;> omega
      have hp2 : pen v c2 = 0 := by
        rw [hpen_def v c2, if_neg hvnes]; dsimp only [hit6'] at hh2; rw [if_pos hvP] at hh2; rw [hh2]; split_ifs <;> omega
      have hov := opta_ov_le12 Out hOut_le2 (fun u => if u = v then insert c2 ((Sch v).erase c1) else Sch u)
      have hov0 : 0 ≤ ∑ p ∈ Out.offDiag, (Sch p.1 ∩ Sch p.2).card := Nat.zero_le _
      rw [hE2_def Sch, hE2_def] at hE2; linarith
  have hS6 : ∀ v1 ∈ Out, ∀ v2 ∈ Out, v1 ≠ v2 → ∀ c1 ∈ Sch v1, c1 ∈ Sch v2 →
      ∀ c2, c2 ∉ Sch v1 → c2 ∉ Sch v2 → c2 ∉ forb6 v1 → hit6' v1 c1 ≤ hit6' v1 c2 →
      (P.filter fun u => c1 ∈ Sch u).card + (Sc c1).card ≤ (P.filter fun u => c2 ∈ Sch u).card + (Sc c2).card :=
    fun v1 hv1O v2 hv2O hv12 c1 hc11 hc12 c2 hc21 hc22 hf2 hhit_le => by
      have hv1P : v1 ∈ P := mem_of_mem_erase (hOut_sub hv1O)
      have hle1 := hS0 v1 hv1P c1 hc11 c2 hc21 hf2
      by_contra hgt
      have heq_load : (univ.filter fun u => c1 ∈ Sch u).card + (Sc c1).card =
          (univ.filter fun u => c2 ∈ Sch u).card + (Sc c2).card + 1 := by
        rw [← hfilter_P_eq c1, ← hfilter_P_eq c2]; omega
      have hE2 := opta_swap1_E2 hSch_card hSch_disj hE2_min v1 c1 c2 hc11 hc21 hf2 heq_load
      have hps := opta_pen_swap1 pen Sch v1 c1 c2 hc11 hc21
      have hple : pen v1 c2 ≤ pen v1 c1 := by
        rw [hpen_def v1 c1, hpen_def v1 c2]; dsimp only [hit6'] at hhit_le; rw [if_pos hv1P, if_pos hv1P] at hhit_le
        split_ifs <;> omega
      let S' : Fin 13 → Finset (Fin 6) := fun u => if u = v1 then insert c2 ((Sch v1).erase c1) else Sch u
      have hov1 := opta_ov_Out2 Out hOut_le2 v1 v2 hv1O hv2O hv12 Sch
      have hov2 := opta_ov_Out2 Out hOut_le2 v1 v2 hv1O hv2O hv12 S'
      have hinter : S' v1 ∩ S' v2 = (Sch v1 ∩ Sch v2).erase c1 := by
        dsimp only [S']; rw [if_pos rfl, if_neg hv12.symm]
        ext c; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, h1⟩, h2⟩; exact absurd h2 hc22; exact ⟨hne, h1, h2⟩
        · rintro ⟨hne, h1, h2⟩; exact ⟨Or.inr ⟨hne, h1⟩, h2⟩
      have hcard_drop : (S' v1 ∩ S' v2).card + 1 = (Sch v1 ∩ Sch v2).card := by
        rw [hinter, card_erase_of_mem (mem_inter.mpr ⟨hc11, hc12⟩)]
        have : 1 ≤ (Sch v1 ∩ Sch v2).card := card_pos.mpr ⟨c1, mem_inter.mpr ⟨hc11, hc12⟩⟩; omega
      change E2 Sch ≤ E2 S' at hE2; rw [hE2_def Sch, hE2_def S', hov1, hov2] at hE2
      change (∑ u : Fin 13, ∑ c ∈ S' u, pen u c) + pen v1 c1 = (∑ u : Fin 13, ∑ c ∈ Sch u, pen u c) + pen v1 c2 at hps
      linarith
  have hS_s : ∀ v ∈ P, v ≠ s → ∀ c1 ∈ Sch v, hit6' v c1 = 0 →
      ∀ c2 ∈ Sch s, c2 ∉ Sch v → hit6' v c2 = 1 → c1 ∈ Sch s ∨ c1 ∈ forb6 s :=
    fun v hvP hvnes c1 hc1 hh1 c2 hc2s hc2nv hh2 => by
      by_contra hno; push Not at hno
      have hf2 : c2 ∉ forb6 v := (hhit_dT v c2 hh2).2
      have hE2 := opta_swap2_E2 hSch_card hSch_disj hE2_min v s hvnes c1 c2 hc1 hc2nv hf2 hc2s hno.1 hno.2
      have hps := opta_pen_swap2 pen Sch v s hvnes c1 c2 hc1 hc2nv hc2s hno.1
      have hpv1 : 1 ≤ pen v c1 := by
        rw [hpen_def v c1, if_neg hvnes]; dsimp only [hit6'] at hh1; rw [if_pos hvP] at hh1; rw [hh1]; split_ifs <;> omega
      have hpv2 : pen v c2 = 0 := by
        rw [hpen_def v c2, if_neg hvnes]; dsimp only [hit6'] at hh2; rw [if_pos hvP] at hh2; rw [hh2]; split_ifs <;> omega
      have hps1 : pen s c1 = 0 := by rw [hpen_def s c1, if_pos rfl]
      have hps2 : pen s c2 = 0 := by rw [hpen_def s c2, if_pos rfl]
      have hov := opta_ov_le12 Out hOut_le2 (fun u => if u = v then insert c2 ((Sch v).erase c1) else if u = s then insert c1 ((Sch s).erase c2) else Sch u)
      have hov0 : 0 ≤ ∑ p ∈ Out.offDiag, (Sch p.1 ∩ Sch p.2).card := Nat.zero_le _
      rw [hE2_def Sch, hE2_def] at hE2; linarith
  have hS_out : ∀ v ∈ Out, ∀ w ∈ P \ Out, ∀ c1 ∈ Sch v, hit6' v c1 = 0 →
      ∀ c2 ∈ Sch w, c2 ∉ Sch v → hit6' v c2 = 1 → c1 ∈ Sch w ∨ c1 ∈ forb6 w :=
    fun v hvO w hwPO c1 hc1 hh1 c2 hc2w hc2nv hh2 => by
      by_contra hno; push Not at hno
      have hvP : v ∈ P := mem_of_mem_erase (hOut_sub hvO)
      have hvnes : v ≠ s := (mem_erase.mp (hOut_sub hvO)).1
      have hvw : v ≠ w := fun e => (mem_sdiff.mp hwPO).2 (e ▸ hvO)
      have hf2 : c2 ∉ forb6 v := (hhit_dT v c2 hh2).2
      have hE2 := opta_swap2_E2 hSch_card hSch_disj hE2_min v w hvw c1 c2 hc1 hc2nv hf2 hc2w hno.1 hno.2
      have hps := opta_pen_swap2 pen Sch v w hvw c1 c2 hc1 hc2nv hc2w hno.1
      have hpv1 : pen v c1 = 10 := by
        rw [hpen_def v c1, if_neg hvnes, if_pos hvO]; dsimp only [hit6'] at hh1; rw [if_pos hvP] at hh1; rw [hh1]
      have hpv2 : pen v c2 = 0 := by
        rw [hpen_def v c2, if_neg hvnes, if_pos hvO]; dsimp only [hit6'] at hh2; rw [if_pos hvP] at hh2; rw [hh2]
      have hpw1 : pen w c1 ≤ 1 := by
        rw [hpen_def w c1]; split_ifs with h1 h2; omega; exact absurd h2 (mem_sdiff.mp hwPO).2; omega
      have hov := opta_ov_le12 Out hOut_le2 (fun u => if u = v then insert c2 ((Sch v).erase c1) else if u = w then insert c1 ((Sch w).erase c2) else Sch u)
      have hov0 : 0 ≤ ∑ p ∈ Out.offDiag, (Sch p.1 ∩ Sch p.2).card := Nat.zero_le _
      have hpw2_0 : 0 ≤ pen w c2 := Nat.zero_le _
      rw [hE2_def Sch, hE2_def] at hE2; linarith
  have hS_mid : ∀ v ∈ P \ Out, v ≠ s → ∀ w ∈ P \ Out, w ≠ s → v ≠ w →
      ∀ c1 ∈ Sch v, hit6' v c1 = 0 → ∀ c2 ∈ Sch w, c2 ∉ Sch v → hit6' v c2 = 1 →
      hit6' w c2 ≤ hit6' w c1 → c1 ∈ Sch w ∨ c1 ∈ forb6 w :=
    fun v hvPO hvnes w hwPO hwnes hvw c1 hc1 hh1 c2 hc2w hc2nv hh2 hhw => by
      by_contra hno; push Not at hno
      have hvP := (mem_sdiff.mp hvPO).1; have hwP := (mem_sdiff.mp hwPO).1
      have hf2 : c2 ∉ forb6 v := (hhit_dT v c2 hh2).2
      have hE2 := opta_swap2_E2 hSch_card hSch_disj hE2_min v w hvw c1 c2 hc1 hc2nv hf2 hc2w hno.1 hno.2
      let S' : Fin 13 → Finset (Fin 6) := fun u =>
        if u = v then insert c2 ((Sch v).erase c1) else if u = w then insert c1 ((Sch w).erase c2) else Sch u
      have hps := opta_pen_swap2 pen Sch v w hvw c1 c2 hc1 hc2nv hc2w hno.1
      have hpv1 : pen v c1 = 1 := by
        rw [hpen_def v c1, if_neg hvnes, if_neg (mem_sdiff.mp hvPO).2]; dsimp only [hit6'] at hh1; rw [if_pos hvP] at hh1; rw [hh1]
      have hpv2 : pen v c2 = 0 := by
        rw [hpen_def v c2, if_neg hvnes, if_neg (mem_sdiff.mp hvPO).2]; dsimp only [hit6'] at hh2; rw [if_pos hvP] at hh2; rw [hh2]
      have hpw_le : pen w c1 ≤ pen w c2 := by
        rw [hpen_def w c1, hpen_def w c2, if_neg hwnes, if_neg hwnes, if_neg (mem_sdiff.mp hwPO).2, if_neg (mem_sdiff.mp hwPO).2]
        dsimp only [hit6'] at hhw; rw [if_pos hwP, if_pos hwP] at hhw; omega
      have hov_eq : ∑ p ∈ Out.offDiag, (S' p.1 ∩ S' p.2).card = ∑ p ∈ Out.offDiag, (Sch p.1 ∩ Sch p.2).card :=
        sum_congr rfl fun p hp => by
          have h1v : p.1 ≠ v := fun e => (mem_sdiff.mp hvPO).2 (e ▸ (mem_offDiag.mp hp).1)
          have h1w : p.1 ≠ w := fun e => (mem_sdiff.mp hwPO).2 (e ▸ (mem_offDiag.mp hp).1)
          have h2v : p.2 ≠ v := fun e => (mem_sdiff.mp hvPO).2 (e ▸ (mem_offDiag.mp hp).2.1)
          have h2w : p.2 ≠ w := fun e => (mem_sdiff.mp hwPO).2 (e ▸ (mem_offDiag.mp hp).2.1)
          dsimp only [S']; rw [if_neg h1v, if_neg h1w, if_neg h2v, if_neg h2w]
      change E2 Sch ≤ E2 S' at hE2; rw [hE2_def Sch, hE2_def S', hov_eq] at hE2
      change (∑ u : Fin 13, ∑ c ∈ S' u, pen u c) + pen v c1 + pen w c2 = (∑ u : Fin 13, ∑ c ∈ Sch u, pen u c) + pen v c2 + pen w c1 at hps
      linarith
  have hS_oo : ∀ v1 ∈ Out, ∀ v2 ∈ Out, v1 ≠ v2 →
      ∀ c1 ∈ Sch v1, c1 ∉ Sch v2 → c1 ∉ forb6 v2 →
      ∀ c2 ∈ Sch v2, c2 ∉ Sch v1 → c2 ∉ forb6 v1 →
      hit6' v1 c2 + hit6' v2 c1 ≤ hit6' v1 c1 + hit6' v2 c2 :=
    fun v1 hv1O v2 hv2O hv12 c1 hc11 hc12 hf12 c2 hc22 hc21 hf21 => by
      by_contra hgt
      have hv1P : v1 ∈ P := mem_of_mem_erase (hOut_sub hv1O)
      have hv2P : v2 ∈ P := mem_of_mem_erase (hOut_sub hv2O)
      have hv1nes : v1 ≠ s := (mem_erase.mp (hOut_sub hv1O)).1
      have hv2nes : v2 ≠ s := (mem_erase.mp (hOut_sub hv2O)).1
      have hE2 := opta_swap2_E2 hSch_card hSch_disj hE2_min v1 v2 hv12 c1 c2 hc11 hc21 hf21 hc22 hc12 hf12
      have hps := opta_pen_swap2 pen Sch v1 v2 hv12 c1 c2 hc11 hc21 hc22 hc12
      have h11 := hhit_01 v1 c1; have h12 := hhit_01 v1 c2; have h21 := hhit_01 v2 c1; have h22 := hhit_01 v2 c2
      simp only [hit6', if_pos hv1P, if_pos hv2P] at hgt h11 h12 h21 h22
      have hp11 : pen v1 c1 = 10 * (1 - hit6 v1 c1) := by rw [hpen_def v1 c1, if_neg hv1nes, if_pos hv1O]
      have hp12 : pen v1 c2 = 10 * (1 - hit6 v1 c2) := by rw [hpen_def v1 c2, if_neg hv1nes, if_pos hv1O]
      have hp21 : pen v2 c1 = 10 * (1 - hit6 v2 c1) := by rw [hpen_def v2 c1, if_neg hv2nes, if_pos hv2O]
      have hp22 : pen v2 c2 = 10 * (1 - hit6 v2 c2) := by rw [hpen_def v2 c2, if_neg hv2nes, if_pos hv2O]
      have hpd : pen v1 c2 + pen v2 c1 + 10 ≤ pen v1 c1 + pen v2 c2 := by rw [hp11, hp12, hp21, hp22]; omega
      have hov := opta_ov_le12 Out hOut_le2 (fun u => if u = v1 then insert c2 ((Sch v1).erase c1) else if u = v2 then insert c1 ((Sch v2).erase c2) else Sch u)
      have hov0 : 0 ≤ ∑ p ∈ Out.offDiag, (Sch p.1 ∩ Sch p.2).card := Nat.zero_le _
      rw [hE2_def Sch, hE2_def] at hE2; linarith
  have hS_ov2_s : ∀ v1 ∈ Out, ∀ v2 ∈ Out, v1 ≠ v2 →
      ∀ c1 ∈ Sch v1, c1 ∈ Sch v2 →
      ∀ c2 ∈ Sch s, c2 ∉ Sch v1 → c2 ∉ Sch v2 → c2 ∉ forb6 v1 →
      hit6' v1 c1 ≤ hit6' v1 c2 → c1 ∈ Sch s ∨ c1 ∈ forb6 s :=
    fun v1 hv1O v2 hv2O hv12 c1 hc11 hc12 c2 hc2s hc21 hc22 hf2 hhit_le => by
      by_contra hno; push Not at hno
      have hv1P : v1 ∈ P := mem_of_mem_erase (hOut_sub hv1O)
      have hv1nes : v1 ≠ s := (mem_erase.mp (hOut_sub hv1O)).1
      have hv2nes : v2 ≠ s := (mem_erase.mp (hOut_sub hv2O)).1
      have hE2 := opta_swap2_E2 hSch_card hSch_disj hE2_min v1 s hv1nes c1 c2 hc11 hc21 hf2 hc2s hno.1 hno.2
      let S' : Fin 13 → Finset (Fin 6) := fun u =>
        if u = v1 then insert c2 ((Sch v1).erase c1) else if u = s then insert c1 ((Sch s).erase c2) else Sch u
      have hps := opta_pen_swap2 pen Sch v1 s hv1nes c1 c2 hc11 hc21 hc2s hno.1
      have hple : pen v1 c2 ≤ pen v1 c1 := by
        rw [hpen_def v1 c1, hpen_def v1 c2]; dsimp only [hit6'] at hhit_le; rw [if_pos hv1P, if_pos hv1P] at hhit_le
        split_ifs <;> omega
      have hps1 : pen s c1 = 0 := by rw [hpen_def s c1, if_pos rfl]
      have hps2 : pen s c2 = 0 := by rw [hpen_def s c2, if_pos rfl]
      have hov1 := opta_ov_Out2 Out hOut_le2 v1 v2 hv1O hv2O hv12 Sch
      have hov2 := opta_ov_Out2 Out hOut_le2 v1 v2 hv1O hv2O hv12 S'
      have hinter : S' v1 ∩ S' v2 = (Sch v1 ∩ Sch v2).erase c1 := by
        dsimp only [S']; rw [if_pos rfl, if_neg hv12.symm, if_neg hv2nes]
        ext c; simp only [mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hne, h1⟩, h2⟩; exact absurd h2 hc22; exact ⟨hne, h1, h2⟩
        · rintro ⟨hne, h1, h2⟩; exact ⟨Or.inr ⟨hne, h1⟩, h2⟩
      have hcard_drop : (S' v1 ∩ S' v2).card + 1 = (Sch v1 ∩ Sch v2).card := by
        rw [hinter, card_erase_of_mem (mem_inter.mpr ⟨hc11, hc12⟩)]
        have : 1 ≤ (Sch v1 ∩ Sch v2).card := card_pos.mpr ⟨c1, mem_inter.mpr ⟨hc11, hc12⟩⟩; omega
      change E2 Sch ≤ E2 S' at hE2; rw [hE2_def Sch, hE2_def S', hov1, hov2] at hE2
      change (∑ u : Fin 13, ∑ c ∈ S' u, pen u c) + pen v1 c1 + pen s c2 = (∑ u : Fin 13, ∑ c ∈ Sch u, pen u c) + pen v1 c2 + pen s c1 at hps
      linarith
  have hS1s : ∀ v ∈ P, v ≠ s → ∀ x ∈ Sch v, hit6' v x = 0 → ∀ y, y ∉ Sch v → hit6' v y = 1 →
      ((P.filter (x ∈ Sch ·)).card + (Sc x).card ≤ (P.filter (y ∈ Sch ·)).card + (Sc y).card) ∧
      (y ∈ Sch s → x ∈ Sch s ∨ x ∈ forb6 s) := fun v hv hns x hx hh0 y hyn hh1 =>
    ⟨hS1 v hv hns x hx hh0 y hyn hh1, fun hys => hS_s v hv hns x hx hh0 y hys hyn hh1⟩
  have hS6s : ∀ u ∈ Out, ∀ v ∈ Out, u ≠ v → ∀ x ∈ Sch u, x ∈ Sch v →
      ∀ y, y ∉ Sch u → y ∉ Sch v → y ∉ forb6 u → hit6' u x ≤ hit6' u y →
      ((P.filter (x ∈ Sch ·)).card + (Sc x).card ≤ (P.filter (y ∈ Sch ·)).card + (Sc y).card) ∧
      (y ∈ Sch s → x ∈ Sch s ∨ x ∈ forb6 s) := fun u hu v hv huv x hxu hxv y hyu hyv hyf hle =>
    ⟨hS6 u hu v hv huv x hxu hxv y hyu hyv hyf hle, fun hys => hS_ov2_s u hu v hv huv x hxu hxv y hys hyu hyv hyf hle⟩
  have hPinfo : ∀ v ∈ P, dT v ≤ 1 ∧ q4 v ≤ dT v ∧ 4 - 2 * dT v - q4 v ≤ 4 - 2 * dT s - q4 s ∧
      forb6 v = (colB v).elim {H.colOf v} ({H.colOf v, ·}) ∧ 2 * dT v + q4 v ≤ (univ.filter (hit6' v · = 1)).card := fun v hv =>
    ⟨(mem_filter.mp hv).2, card_le_card (filter_subset_filter _ (filter_subset _ _)), hs_max v hv,
      by have hf := hforb_eq v hv; cases hcb : colB v <;> simp [hcb] at hf ⊢ <;> exact hf,
      hhit_lb v hv⟩
  have hSinfo : ∀ v, (Sch v).card = (if v ∈ P then if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0 else 0) ∧
      Disjoint (Sch v) (forb6 v) := fun v => ⟨(hSch_card v).trans (hneed6_def v), hSch_disj v⟩
  have hcinfo : ∀ c, ((Sc c).card = 5 ∨ (Sc c).card = 6) ∧ (P.filter (c ∈ Sch ·)).card + (Sc c).card ≤ 8 ∧
      (P.filter (H.colOf · = c)).card ≤ 2 ∧ (P.filter (colB · = some c)).card ≤ (Sc c).card - 2 := fun c =>
    ⟨hbSc_56 c, by rw [hfilter_P_eq c]; exact hload_le8 c, hstar_le2 c, hblk_le c⟩
  have hfail_absurd : ¬ ∀ c ∈ U, ∃ k, ((P.filter (c ∈ Sch ·)).filter fun v =>
      10 - 2 * dT v - q4 v - (Sc c).card + hit6' v c -
        min ((U.erase c).filter (· ∉ forb6 v)).card ((Sch v ∩ U).card - 1) ≤ k).card > k := fun hfail => by
    have hle6 : U.card ≤ 6 := (card_le_card (subset_univ U)).trans (by rw [card_univ, Fintype.card_fin])
    have hpos : 1 ≤ U.card := card_pos.mpr hUne
    have hcases : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 5 ∨ U.card = 6 := by omega
    rcases hcases with h1' | h2' | h3' | h4' | h5' | h6'
    · exact hH1 P Out s dT q4 (fun c => (Sc c).card) forb6 Sch hit6' H.colOf colB
        hsP hOut_sub hOut_le2 hOut_P5 hP_Out_le4 hP_le6 hP4 hP5 hP6 hPinfo hOut_d1 hOut_q0
        hSinfo hcinfo hB6_card hcolB_none.1 hcolB_none.2 hcolB_some hlin_col
        (fun v c => ⟨hhit_01 v c, hhit_dT v c⟩) hS0 hS1s hS6s hS_out U (Or.inl h1') hfail
    · exact hH1 P Out s dT q4 (fun c => (Sc c).card) forb6 Sch hit6' H.colOf colB
        hsP hOut_sub hOut_le2 hOut_P5 hP_Out_le4 hP_le6 hP4 hP5 hP6 hPinfo hOut_d1 hOut_q0
        hSinfo hcinfo hB6_card hcolB_none.1 hcolB_none.2 hcolB_some hlin_col
        (fun v c => ⟨hhit_01 v c, hhit_dT v c⟩) hS0 hS1s hS6s hS_out U (Or.inr (Or.inl h2')) hfail
    · exact hH3 P Out s dT q4 (fun c => (Sc c).card) forb6 Sch hit6' H.colOf colB
        hsP hOut_sub hOut_le2 hOut_P5 hP_Out_le4 hP_le6 hP4 hP5 hP6 hPinfo hOut_d1 hOut_q0
        hSinfo hcinfo hB6_card hcolB_none.1 hcolB_none.2 hcolB_some hlin_col
        (fun v c => ⟨hhit_01 v c, hhit_dT v c⟩) hS0 hS1s hS6s hS_out U h3' hfail
    · exact hH2 P Out s dT q4 (fun c => (Sc c).card) forb6 Sch hit6' H.colOf colB
        hsP hOut_sub hOut_le2 hOut_P5 hP_Out_le4 hP_le6 hP4 hP5 hP6 hPinfo hOut_d1 hOut_q0
        hSinfo hcinfo hB6_card hcolB_none.1 hcolB_none.2 hcolB_some hlin_col
        (fun v c => ⟨hhit_01 v c, hhit_dT v c⟩) hS0 hS1s hS6s hS_out U h4' hfail
    · exact hH1 P Out s dT q4 (fun c => (Sc c).card) forb6 Sch hit6' H.colOf colB
        hsP hOut_sub hOut_le2 hOut_P5 hP_Out_le4 hP_le6 hP4 hP5 hP6 hPinfo hOut_d1 hOut_q0
        hSinfo hcinfo hB6_card hcolB_none.1 hcolB_none.2 hcolB_some hlin_col
        (fun v c => ⟨hhit_01 v c, hhit_dT v c⟩) hS0 hS1s hS6s hS_out U (Or.inr (Or.inr (Or.inl h5'))) hfail
    · exact hH1 P Out s dT q4 (fun c => (Sc c).card) forb6 Sch hit6' H.colOf colB
        hsP hOut_sub hOut_le2 hOut_P5 hP_Out_le4 hP_le6 hP4 hP5 hP6 hPinfo hOut_d1 hOut_q0
        hSinfo hcinfo hB6_card hcolB_none.1 hcolB_none.2 hcolB_some hlin_col
        (fun v c => ⟨hhit_01 v c, hhit_dT v c⟩) hS0 hS1s hS6s hS_out U (Or.inr (Or.inr (Or.inr h6'))) hfail
  push Not at hfail_absurd
  obtain ⟨c, hcU, hok⟩ := hfail_absurd
  refine ⟨c, hcU, fun b => ?_⟩
  have h1 := hok b
  have hfeq : (P.filter (c ∈ Sch ·)).filter (fun v =>
      10 - 2 * dT v - q4 v - (Sc c).card + hit6' v c -
        min ((U.erase c).filter (· ∉ forb6 v)).card ((Sch v ∩ U).card - 1) ≤ b) =
      (P.filter fun v => c ∈ Sch v).filter fun v =>
        10 - 2 * dT v - q4 v - (Sc c).card + hit6 v c -
          min ((U.erase c).filter fun p => p ∉ forb6 v).card ((Sch v ∩ U).card - 1) ≤ b := by
    ext v; simp only [mem_filter, hit6']
    by_cases hvP : v ∈ P <;> simp [hvP]
  rw [← hfeq]; exact h1

/-- Main `OptA` closer: closes `|T| = 7`, `¬C2`, `n_4 = 2` in `D6Star`. -/
private lemma close_k7_T7_notC2_n4_2 {L : Finset Block13} (H : D6Star L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (T : Finset Block13)
    (hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b)
    (hT7 : T.card = 7)
    (hn4_2 : (T.filter fun b => b.card = 4).card = 2)
    (hnoC2 : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t)
    (hH1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1) (hH2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2) (hH3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let V' := univ.erase H.v0
  let dT (v : Fin 13) : ℕ := (T.filter fun b => v ∈ b).card
  let q4 (v : Fin 13) : ℕ := ((T.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  let P := V'.filter fun v => dT v ≤ 1
  have hT_sub : T ⊆ L3.filter fun b => H.v0 ∉ b := by rw [hT_def]
  obtain ⟨hP_ge1, hP_le6, _, _, _⟩ := opta_pair_count_bounds H hlin hb4 T hT_sub hT7 hn4_2
  change 1 ≤ P.card at hP_ge1
  change P.card ≤ 6 at hP_le6
  have hP_ne : P.Nonempty := card_pos.mp (by omega)
  let score0 (v : Fin 13) : ℕ := 4 - 2 * dT v - q4 v
  obtain ⟨s, hsP, hs_max⟩ := exists_max_image P score0 hP_ne
  obtain ⟨t0, ht0T, ht0_3, hs_nt0, ht0_P_le1, f, hfinj, hfav⟩ :=
    exists_good_triple_t0 H hlin hb4 T hT_sub hT7 hn4_2 hnoC2 P rfl hP_le6 s hsP
  obtain ⟨Out, hOut_sub, hOut_le2, hOut_P5, hA6_le4, ht0_sub_Out, hOut_d1, hOut_q0, hsum_need6⟩ :=
    opta_choose_Out H hsize hlin hcov hb4 T hT_def hT7 hn4_2 s hsP hs_max t0 ht0T ht0_3 hs_nt0 ht0_P_le1
  have hT6_card : (T.erase t0).card = 6 := by rw [card_erase_of_mem ht0T, hT7]
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by rw [Fintype.card_coe, hT6_card, Fintype.card_fin]⟩
  let eqv6 : ↑(T.erase t0) ≃ Fin 6 := Equiv.ofBijective f hf_bij
  let blk (c : Fin 6) : Block13 := (eqv6.symm c).1
  have hblk_mem : ∀ c : Fin 6, blk c ∈ T.erase t0 := fun c => (eqv6.symm c).2
  have hblk_inj : Function.Injective blk := fun c1 c2 h => eqv6.symm.injective (Subtype.ext h)
  have hblk_disj : ∀ c : Fin 6, Disjoint (H.starTri c) (blk c) := fun c => by
    have hav : c ∈ H.avail (blk c) := by
      have h1 := hfav (eqv6.symm c)
      have h2 : f (eqv6.symm c) = c := eqv6.apply_symm_apply c
      rw [h2] at h1; exact h1
    have hnh : c ∉ H.hit (blk c) := (mem_sdiff.mp hav).2
    have hnv0 : H.v0 ∉ blk c := (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).2
    exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp fun hne =>
      hnh ((H.hit_mem_iff (blk c) hnv0 c).mpr (inter_comm (H.starTri c) (blk c) ▸ hne)))
  let Sc (c : Fin 6) : Block13 := (H.starTri c).erase H.v0 ∪ blk c
  let forb6 (v : Fin 13) : Finset (Fin 6) := univ.filter fun c : Fin 6 => v ∈ Sc c
  let need6 (v : Fin 13) : ℕ :=
    if v ∈ P then (if v ∈ Out then 3 - q4 v else 4 - 2 * dT v - q4 v - if v = s then 1 else 0) else 0
  let hit6 (v : Fin 13) (c : Fin 6) : ℕ :=
    if c ∉ forb6 v ∧ ∃ B ∈ T, v ∈ B ∧ (B ∩ Sc c).Nonempty then 1 else 0
  let pen (v : Fin 13) (c : Fin 6) : ℕ :=
    if v = s then 0 else if v ∈ Out then 10 * (1 - hit6 v c) else 1 - hit6 v c
  let E2 (S : Fin 13 → Finset (Fin 6)) : ℕ :=
    100 * (∑ v : Fin 13, ∑ c ∈ S v, pen v c) + ∑ p ∈ Out.offDiag, (S p.1 ∩ S p.2).card
  have hfeas : ∀ v : Fin 13, need6 v + (forb6 v).card ≤ 6 := fun v => by
    dsimp only [need6]
    by_cases hv : v ∈ P
    · rw [if_pos hv]
      have hvV' := (mem_filter.mp hv).1; have hvne := (mem_erase.mp hvV').1
      have hd1 : dT v ≤ 1 := (mem_filter.mp hv).2
      have hforb_le : (forb6 v).card ≤ 1 + dT v := by
        have hsub : forb6 v ⊆ insert (H.colOf v) (univ.filter fun c : Fin 6 => v ∈ blk c) := fun c hc => by
          rcases mem_union.mp (mem_filter.mp hc).2 with h1 | h2
          · exact mem_insert.mpr (Or.inl (H.hcol_unique v hvne c (mem_erase.mp h1).2).symm)
          · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ c, h2⟩)
        have hblk_le : (univ.filter fun c : Fin 6 => v ∈ blk c).card ≤ dT v := by
          refine card_le_card_of_injOn blk
            (fun c hc => mem_coe.mpr (mem_filter.mpr ⟨mem_of_mem_erase (hblk_mem c), (mem_filter.mp (mem_coe.mp hc)).2⟩))
            (fun _ _ _ _ h => hblk_inj h)
        have hle := (card_le_card hsub).trans (card_insert_le _ _)
        omega
      have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
      by_cases ho : v ∈ Out
      · rw [if_pos ho]; have := hOut_d1 v ho; omega
      · rw [if_neg ho]; split_ifs <;> omega
    · rw [if_neg hv, zero_add]; exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  let Valid := fun S : Fin 13 → Finset (Fin 6) =>
    (∀ v, (S v).card = need6 v) ∧ (∀ v, Disjoint (S v) (forb6 v))
  let E1 := fun S : Fin 13 → Finset (Fin 6) =>
    ∑ c : Fin 6, ((univ.filter fun v => c ∈ S v).card + (Sc c).card) ^ 2
  obtain ⟨Sch, hSch_card, hSch_disj, hcut, hE2_min⟩ :=
    exists_weighted_lex_schedule_E2 forb6 need6 (fun c => (Sc c).card) E2 hfeas
  have hload_le8 : ∀ c : Fin 6, (univ.filter fun v => c ∈ Sch v).card + (Sc c).card ≤ 8 :=
    opta_max_load_le_8 H hlin hb4 T hT_sub hT7 hn4_2 t0 ht0T ht0_3 blk hblk_mem hblk_inj hblk_disj
      s hsP hs_nt0 Out hOut_sub ht0_sub_Out hOut_d1 hOut_q0 need6 (fun _ => rfl) hsum_need6
      Sc (fun _ => rfl) forb6 (fun _ => rfl) Sch hSch_card hSch_disj hcut
  let CanLast (U : Finset (Fin 6)) (c : Fin 6) : Prop := ∀ b : ℕ,
    ((P.filter fun v => c ∈ Sch v).filter fun v =>
      10 - 2 * dT v - q4 v - (Sc c).card + hit6 v c -
        min ((U.erase c).filter fun p => p ∉ forb6 v).card ((Sch v ∩ U).card - 1) ≤ b).card ≤ b
  obtain ⟨ord6, hord6⟩ := exists_peel_order CanLast fun U hUne =>
    opta_peel_fin6 H hlin hb4 T hT_sub hT7 hn4_2 t0 ht0T ht0_3 blk hblk_mem hblk_inj hblk_disj
      s hsP hs_max hs_nt0 Out hOut_sub hOut_le2 hOut_P5 hA6_le4 ht0_P_le1 ht0_sub_Out hOut_d1 hOut_q0
      need6 (fun _ => rfl) Sc (fun _ => rfl) forb6 (fun _ => rfl) hit6 (fun _ _ => rfl)
      pen (fun _ _ => rfl) E2 (fun _ => rfl) Sch hSch_card hSch_disj hload_le8 hcut hE2_min hH1 hH2 hH3 U hUne
  let Sfull7 (c : Fin 7) : Block13 := if h : c.val < 6 then insert H.v0 (Sc ⟨c.val, h⟩) else t0
  let c3 (A : ↑L3) : Fin 7 :=
    if h0 : H.v0 ∈ A.1 then (H.hstar_all A.1 A.2 h0).choose.castSucc
    else if ht : A.1 = t0 then 6
    else (f ⟨A.1, mem_erase.mpr ⟨ht, hT_def.symm ▸ mem_filter.mpr ⟨A.2, h0⟩⟩⟩).castSucc
  have hc3_sub : ∀ A : ↑L3, A.1 ⊆ Sfull7 (c3 A) := fun A => by
    dsimp only [c3]
    by_cases h0 : H.v0 ∈ A.1
    · rw [dif_pos h0]; set c := (H.hstar_all A.1 A.2 h0).choose
      have hc_eq : H.starTri c = A.1 := (H.hstar_all A.1 A.2 h0).choose_spec
      dsimp only [Sfull7]; rw [dif_pos (show c.castSucc.val < 6 from c.isLt)]
      intro x hx; rw [← hc_eq] at hx
      by_cases hx0 : x = H.v0
      · exact hx0 ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨hx0, hx⟩))
    · rw [dif_neg h0]
      by_cases ht : A.1 = t0
      · rw [dif_pos ht]; dsimp only [Sfull7]; rw [dif_neg (by decide), ht]
      · rw [dif_neg ht]
        set aT : ↑(T.erase t0) := ⟨A.1, mem_erase.mpr ⟨ht, hT_def.symm ▸ mem_filter.mpr ⟨A.2, h0⟩⟩⟩
        set c := f aT
        dsimp only [Sfull7]; rw [dif_pos (show c.castSucc.val < 6 from c.isLt)]
        have hblk_eq : blk c = A.1 := by
          dsimp only [blk]; have : eqv6.symm c = aT := eqv6.symm_apply_apply aT; rw [this]
        intro x hx; exact mem_insert_of_mem (mem_union_right _ (hblk_eq.symm ▸ hx))
  have hc3_prop : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hne heq => by
    dsimp only [c3] at heq
    by_cases hA0 : H.v0 ∈ A.1 <;> by_cases hB0 : H.v0 ∈ B.1
    · rw [dif_pos hA0, dif_pos hB0] at heq
      have h1 := (H.hstar_all A.1 A.2 hA0).choose_spec
      have h2 := (H.hstar_all B.1 B.2 hB0).choose_spec
      rw [Fin.castSucc_injective 6 heq] at h1
      exact hAB (Subtype.ext (h1.symm.trans h2))
    · rw [dif_pos hA0, dif_neg hB0] at heq
      by_cases hBt : B.1 = t0
      · rw [dif_pos hBt] at heq; exact Fin.castSucc_ne_last _ heq
      · rw [dif_neg hBt] at heq
        set c := (H.hstar_all A.1 A.2 hA0).choose
        have hA_eq : H.starTri c = A.1 := (H.hstar_all A.1 A.2 hA0).choose_spec
        set bT : ↑(T.erase t0) := ⟨B.1, mem_erase.mpr ⟨hBt, hT_def.symm ▸ mem_filter.mpr ⟨B.2, hB0⟩⟩⟩
        have hfc : f bT = c := (Fin.castSucc_injective 6 heq).symm
        have hB_eq : blk c = B.1 := by dsimp only [blk]; rw [← hfc]; exact congrArg Subtype.val (eqv6.symm_apply_apply bT)
        exact not_disjoint_iff_nonempty_inter.mpr hne (hA_eq ▸ hB_eq ▸ hblk_disj c)
    · rw [dif_neg hA0, dif_pos hB0] at heq
      by_cases hAt : A.1 = t0
      · rw [dif_pos hAt] at heq; exact Fin.castSucc_ne_last _ heq.symm
      · rw [dif_neg hAt] at heq
        set c := (H.hstar_all B.1 B.2 hB0).choose
        have hB_eq : H.starTri c = B.1 := (H.hstar_all B.1 B.2 hB0).choose_spec
        set aT : ↑(T.erase t0) := ⟨A.1, mem_erase.mpr ⟨hAt, hT_def.symm ▸ mem_filter.mpr ⟨A.2, hA0⟩⟩⟩
        have hfc : f aT = c := Fin.castSucc_injective 6 heq
        have hA_eq : blk c = A.1 := by dsimp only [blk]; rw [← hfc]; exact congrArg Subtype.val (eqv6.symm_apply_apply aT)
        exact not_disjoint_iff_nonempty_inter.mpr hne (hA_eq ▸ hB_eq ▸ (hblk_disj c).symm)
    · rw [dif_neg hA0, dif_neg hB0] at heq
      by_cases hAt : A.1 = t0 <;> by_cases hBt : B.1 = t0
      · exact hAB (Subtype.ext (hAt.trans hBt.symm))
      · rw [dif_pos hAt, dif_neg hBt] at heq; exact Fin.castSucc_ne_last _ heq.symm
      · rw [dif_neg hAt, dif_pos hBt] at heq; exact Fin.castSucc_ne_last _ heq
      · rw [dif_neg hAt, dif_neg hBt] at heq
        have h1 := hfinj (Fin.castSucc_injective 6 heq)
        exact hAB (Subtype.ext (congrArg (Subtype.val : ↑(T.erase t0) → Block13) h1))
  let ord7 (t : Fin 7) : Fin 7 := if h : t.val < 6 then (ord6 ⟨t.val, h⟩).castSucc else 6
  have hord7_inj : Function.Injective ord7 := fun t1 t2 h => by
    dsimp only [ord7] at h; split_ifs at h with h1 h2 h2
    · exact Fin.ext (by simpa using congrArg Fin.val (ord6.injective (Fin.castSucc_injective 6 h)))
    · exact absurd h (Fin.castSucc_ne_last _)
    · exact absurd h.symm (Fin.castSucc_ne_last _)
    · exact Fin.ext (by omega)
  let A7 (t : Fin 7) : Block13 :=
    if h : t.val < 6 then P.filter fun v => ord6 ⟨t.val, h⟩ ∈ Sch v else P \ Out
  let need7 (v : Fin 13) : ℕ := if v ∈ P then (if v ∈ Out then 0 else 1) + need6 v else 0
  have hneed7_cov : ∀ v : Fin 13, need7 v ≤ (univ.filter fun t : Fin 7 => v ∈ A7 t).card := fun v => by
    dsimp only [need7]
    by_cases hv : v ∈ P
    · rw [if_pos hv]
      by_cases ho : v ∈ Out
      · rw [if_pos ho, zero_add]
        have hsub : (Sch v).image (fun c => (ord6.symm c).castSucc) ⊆ univ.filter fun t : Fin 7 => v ∈ A7 t := fun t ht => by
          obtain ⟨c, hcS, rfl⟩ := mem_image.mp ht
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          dsimp only [A7]; rw [dif_pos (show ((ord6.symm c).castSucc : Fin 7).val < 6 from (ord6.symm c).isLt)]
          have heq : (⟨((ord6.symm c).castSucc : Fin 7).val, (ord6.symm c).isLt⟩ : Fin 6) = ord6.symm c := Fin.ext rfl
          rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hv, hcS⟩
        calc need6 v = (Sch v).card := (hSch_card v).symm
          _ = ((Sch v).image fun c => (ord6.symm c).castSucc).card :=
              (card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h))).symm
          _ ≤ _ := card_le_card hsub
      · rw [if_neg ho]
        have hsub : insert (6 : Fin 7) ((Sch v).image fun c => (ord6.symm c).castSucc) ⊆
            univ.filter fun t : Fin 7 => v ∈ A7 t := fun t ht => by
          rcases mem_insert.mp ht with rfl | h2
          · exact mem_filter.mpr ⟨mem_univ _, by dsimp only [A7]; rw [dif_neg (by decide)]; exact mem_sdiff.mpr ⟨hv, ho⟩⟩
          · obtain ⟨c, hcS, rfl⟩ := mem_image.mp h2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            dsimp only [A7]; rw [dif_pos (show ((ord6.symm c).castSucc : Fin 7).val < 6 from (ord6.symm c).isLt)]
            have heq : (⟨((ord6.symm c).castSucc : Fin 7).val, (ord6.symm c).isLt⟩ : Fin 6) = ord6.symm c := Fin.ext rfl
            rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hv, hcS⟩
        have hnot6 : (6 : Fin 7) ∉ (Sch v).image fun c => (ord6.symm c).castSucc := fun hm => by
          obtain ⟨c, _, hc⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last _ hc
        calc 1 + need6 v = 1 + (Sch v).card := by rw [hSch_card v]
          _ = (insert (6 : Fin 7) ((Sch v).image fun c => (ord6.symm c).castSucc)).card := by
              rw [card_insert_of_notMem hnot6,
                card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h))]; omega
          _ ≤ _ := card_le_card hsub
    · rw [if_neg hv]; exact Nat.zero_le _
  have hd2_formula : ∀ v ∈ V', (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * dT v + q4 v = 10 :=
    fun v hv => deg2_formula_D6 H hsize hlin hcov hb4 T hT_def v hv
  have hstair : ∀ t : Fin 7, ∃ (r : ℕ) (g : Fin r → Fin 13), Function.Injective g ∧
      A7 t = univ.image g ∧
      ∀ j : Fin r, j.val + 1 +
          min ((univ.filter fun t' : Fin 7 => t'.val < t.val ∧ g j ∉ Sfull7 (ord7 t')).card)
              (need7 (g j) - 1 - (univ.filter fun t' : Fin 7 => t.val < t'.val ∧ g j ∈ A7 t').card) ≤
        ((L.filter fun e => e.card = 2 ∧ g j ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := by
    intro t
    by_cases ht6 : t.val < 6
    · set t' : Fin 6 := ⟨t.val, ht6⟩
      set c : Fin 6 := ord6 t'
      let U : Finset (Fin 6) := univ.filter fun p : Fin 6 => (ord6.symm p).val ≤ t'.val
      have hA_eq : A7 t = P.filter fun v => c ∈ Sch v := by dsimp only [A7]; rw [dif_pos ht6]
      have hord_eq : ord7 t = c.castSucc := by dsimp only [ord7]; rw [dif_pos ht6]
      have hSfull_eq : Sfull7 (ord7 t) = insert H.v0 (Sc c) := by
        rw [hord_eq]; dsimp only [Sfull7]; rw [dif_pos (show c.castSucc.val < 6 from c.isLt)]; rfl
      have hv0_notSc : H.v0 ∉ Sc c := fun h => by
        rcases mem_union.mp h with h1 | h2
        · exact (mem_erase.mp h1).1 rfl
        · exact (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).2 h2
      let sc (v : Fin 13) : ℕ :=
        10 - 2 * dT v - q4 v - (Sc c).card + hit6 v c -
          min ((U.erase c).filter fun p => p ∉ forb6 v).card ((Sch v ∩ U).card - 1)
      have hsc_stair : ∀ b : ℕ, ((P.filter fun v => c ∈ Sch v).filter fun v => sc v ≤ b).card ≤ b :=
        hord6 t'
      obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (P.filter fun v => c ∈ Sch v) sc hsc_stair
      refine ⟨r, g, hginj, hA_eq ▸ hA_im, fun j => ?_⟩
      set v := g j
      have hvA : v ∈ P.filter fun v => c ∈ Sch v := hA_im ▸ mem_image_of_mem g (mem_univ j)
      have hvP := (mem_filter.mp hvA).1; have hcS := (mem_filter.mp hvA).2
      have hvV' := (mem_filter.mp hvP).1; have hvne := (mem_erase.mp hvV').1
      have hv_notSc : v ∉ Sc c := fun hm =>
        disjoint_left.mp (hSch_disj v) hcS (mem_filter.mpr ⟨mem_univ c, hm⟩)
      have hv_notSfull : v ∉ insert H.v0 (Sc c) := fun hm => by
        rcases mem_insert.mp hm with h1 | h2; exact hvne h1; exact hv_notSc h2
      have hav_lb : 10 - 2 * dT v - q4 v - (Sc c).card + hit6 v c ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card := by
        rw [hSfull_eq]
        have hd2 := hd2_formula v hvV'
        have hd1 := (mem_filter.mp hvP).2
        have hq_le : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
        have hSc_le6 : (Sc c).card ≤ 6 := by
          dsimp only [Sc]
          have h1 := card_union_le ((H.starTri c).erase H.v0) (blk c)
          have h2 : ((H.starTri c).erase H.v0).card = 2 := by rw [card_erase_of_mem (H.hstar_v0 c), H.hstar_card c]
          have h3 : (blk c).card ≤ 4 := hb4 (blk c) (mem_filter.mp (mem_filter.mp (hT_sub (mem_of_mem_erase (hblk_mem c)))).1).1
          omega
        by_cases hhit : c ∉ forb6 v ∧ ∃ B ∈ T, v ∈ B ∧ (B ∩ Sc c).Nonempty
        · have h1 : hit6 v c = 1 := if_pos hhit
          rw [h1]
          obtain ⟨B, hBT, hvB, w0, hw0⟩ := hhit.2
          have hlb := H.avail_lb_v0_hit hlin (insert H.v0 (Sc c)) v hvne hv_notSfull
            B (mem_filter.mp (hT_sub hBT)).1 hvB w0 (mem_inter.mp hw0).1
            (by rw [erase_insert hv0_notSc]; exact (mem_inter.mp hw0).2)
          rw [erase_insert hv0_notSc] at hlb; omega
        · have h0 : hit6 v c = 0 := if_neg hhit
          rw [h0, add_zero]
          have hlb := H.avail_lb_v0 hlin (insert H.v0 (Sc c)) v hvne hv_notSfull
          rw [erase_insert hv0_notSc] at hlb; omega
      have hpast_le : (univ.filter fun t'' : Fin 7 => t''.val < t.val ∧ v ∉ Sfull7 (ord7 t'')).card ≤
          ((U.erase c).filter fun p => p ∉ forb6 v).card := by
        refine card_le_card_of_injOn (fun t'' => if h : t''.val < 6 then ord6 ⟨t''.val, h⟩ else c)
          (fun t'' ht'' => by
            have htm := mem_coe.mp ht''
            have hlt_t := (mem_filter.mp htm).2.1
            have hlt6 : t''.val < 6 := by omega
            have hnotS := (mem_filter.mp htm).2.2
            dsimp only; rw [dif_pos hlt6]
            set p := ord6 ⟨t''.val, hlt6⟩
            have ht'_val : t'.val = t.val := rfl
            have hp_ne : p ≠ c := fun e => by
              have := congrArg Fin.val (ord6.injective e); change t''.val = t'.val at this; omega
            have hpU : p ∈ U := mem_filter.mpr ⟨mem_univ _, by dsimp only [p]; rw [Equiv.symm_apply_apply]; change t''.val ≤ t'.val; omega⟩
            have hp_nf : p ∉ forb6 v := fun hf => by
              apply hnotS; dsimp only [ord7]; rw [dif_pos hlt6]
              dsimp only [Sfull7]; rw [dif_pos (show p.castSucc.val < 6 from p.isLt)]
              have hpeq : (⟨p.castSucc.val, p.isLt⟩ : Fin 6) = p := Fin.ext rfl
              rw [hpeq]; exact mem_insert_of_mem (mem_filter.mp hf).2
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hp_ne, hpU⟩, hp_nf⟩))
          (fun a ha b hb heq => by
            have ha6 : a.val < 6 := by have := (mem_filter.mp (mem_coe.mp ha)).2.1; omega
            have hb6 : b.val < 6 := by have := (mem_filter.mp (mem_coe.mp hb)).2.1; omega
            dsimp only at heq; rw [dif_pos ha6, dif_pos hb6] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (ord6.injective heq)))
      have hnrem_le : need7 v - 1 - (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card ≤
          (Sch v ∩ U).card - 1 := by
        have hsd := card_sdiff_add_card_inter (Sch v) U
        rw [hSch_card v] at hsd
        have hfut_lb : (if v ∈ Out then 0 else 1) + (Sch v \ U).card ≤
            (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card := by
          have him_sub : (Sch v \ U).image (fun p => (ord6.symm p).castSucc) ⊆
              univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' := fun t'' ht'' => by
            obtain ⟨p, hp, rfl⟩ := mem_image.mp ht''
            have hpS := (mem_sdiff.mp hp).1; have hpnU := (mem_sdiff.mp hp).2
            have hgt : t.val < ((ord6.symm p).castSucc : Fin 7).val := by
              by_contra hle
              apply hpnU
              have ht'_val : t'.val = t.val := rfl
              exact mem_filter.mpr ⟨mem_univ _, by simp only [Fin.val_castSucc] at hle; omega⟩
            refine mem_filter.mpr ⟨mem_univ _, hgt, ?_⟩
            dsimp only [A7]; rw [dif_pos (show ((ord6.symm p).castSucc : Fin 7).val < 6 from (ord6.symm p).isLt)]
            have heq : (⟨((ord6.symm p).castSucc : Fin 7).val, (ord6.symm p).isLt⟩ : Fin 6) = ord6.symm p := Fin.ext rfl
            rw [heq, Equiv.apply_symm_apply]; exact mem_filter.mpr ⟨hvP, hpS⟩
          have him_card : ((Sch v \ U).image fun p => (ord6.symm p).castSucc).card = (Sch v \ U).card :=
            card_image_of_injective _ (fun a b h => ord6.symm.injective (Fin.castSucc_injective 6 h))
          by_cases ho : v ∈ Out
          · rw [if_pos ho, zero_add, ← him_card]; exact card_le_card him_sub
          · rw [if_neg ho]
            have h6_mem : (6 : Fin 7) ∈ univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'' :=
              mem_filter.mpr ⟨mem_univ _, by omega, by dsimp only [A7]; rw [dif_neg (by decide)]; exact mem_sdiff.mpr ⟨hvP, ho⟩⟩
            have hnot6 : (6 : Fin 7) ∉ (Sch v \ U).image fun p => (ord6.symm p).castSucc := fun hm => by
              obtain ⟨p, _, hp⟩ := mem_image.mp hm; exact Fin.castSucc_ne_last _ hp
            have hle := card_le_card (insert_subset h6_mem him_sub)
            rw [card_insert_of_notMem hnot6, him_card] at hle; omega
        dsimp only [need7]; rw [if_pos hvP]; omega
      have h1 := hsc_ge j
      change j.val + 1 ≤ sc v at h1
      have hmin_le : min ((univ.filter fun t'' : Fin 7 => t''.val < t.val ∧ v ∉ Sfull7 (ord7 t'')).card)
          (need7 v - 1 - (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card) ≤
          min ((U.erase c).filter fun p => p ∉ forb6 v).card ((Sch v ∩ U).card - 1) :=
        min_le_min hpast_le hnrem_le
      dsimp only [sc] at h1; omega
    · -- t = 6 (t0 LAST): A7 6 = P \ Out (|P \ Out| ≤ 4, s ∈ P \ Out) -> [3, 3, 3, 4]!
      have hA_eq : A7 t = P \ Out := by dsimp only [A7]; rw [dif_neg ht6]
      have hord_eq : ord7 t = 6 := by dsimp only [ord7]; rw [dif_neg ht6]
      have hSfull_eq : Sfull7 (ord7 t) = t0 := by rw [hord_eq]; dsimp only [Sfull7]; rw [dif_neg (by decide)]
      have hfut0 : ∀ v : Fin 13, (univ.filter fun t'' : Fin 7 => t.val < t''.val ∧ v ∈ A7 t'').card = 0 := fun v =>
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t'' _ h => by have := t''.isLt; omega)
      let avail_cnt (v : Fin 13) : ℕ :=
        ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Sfull7 (ord7 t))).card
      let sc (v : Fin 13) : ℕ := avail_cnt v - (need7 v - 1)
      have hs_inA : s ∈ P \ Out := mem_sdiff.mpr ⟨hsP, fun h => (mem_erase.mp (hOut_sub h)).1 rfl⟩
      have hsc_base : ∀ v ∈ P \ Out, 3 + (if v = s then 1 else 0) ≤ sc v := fun v hvA => by
        have hvP := (mem_sdiff.mp hvA).1; have hvno := (mem_sdiff.mp hvA).2
        have hvV' := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
        have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
        have hd2 := hd2_formula v hvV'
        have hv_nt0 : v ∉ t0 := fun h => hvno (ht0_sub_Out (mem_inter.mpr ⟨h, hvP⟩))
        have hlb : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ avail_cnt v + 3 := by
          dsimp only [avail_cnt]; rw [hSfull_eq, ← ht0_3]
          exact avail_lb_no_v0 hlin t0 v hv_nt0
        dsimp only [sc, need7, need6]; rw [if_pos hvP, if_neg hvno, if_pos hvP, if_neg hvno]
        split_ifs <;> omega
      have hsc_stair : ∀ b : ℕ, ((P \ Out).filter fun v => sc v ≤ b).card ≤ b := fun b => by
        by_cases hb3 : b < 3
        · have : (P \ Out).filter (fun v => sc v ≤ b) = ∅ :=
            filter_eq_empty_iff.mpr fun v hv => by have := hsc_base v hv; omega
          rw [this, card_empty]; exact Nat.zero_le _
        · by_cases hb3e : b = 3
          · have hsub : (P \ Out).filter (fun v => sc v ≤ b) ⊆ (P \ Out).erase s := fun v hv =>
              mem_erase.mpr ⟨fun h => by subst h; have := hsc_base v (mem_filter.mp hv).1; rw [if_pos rfl] at this; have := (mem_filter.mp hv).2; omega,
                (mem_filter.mp hv).1⟩
            have hle := card_le_card hsub; rw [card_erase_of_mem hs_inA] at hle
            have hA6 : (P \ Out).card ≤ 4 := hA6_le4
            omega
          · have hA6 : (P \ Out).card ≤ 4 := hA6_le4
            exact (card_le_card (filter_subset _ _)).trans (by omega)
      obtain ⟨r, g, hginj, hA_im, hsc_ge⟩ := exists_staircase_enum (P \ Out) sc hsc_stair
      refine ⟨r, g, hginj, hA_eq ▸ hA_im, fun j => ?_⟩
      have h1 := hsc_ge j; rw [hfut0 (g j), Nat.sub_zero]
      calc j.val + 1 + min ((univ.filter fun t'' : Fin 7 => t''.val < t.val ∧ g j ∉ Sfull7 (ord7 t'')).card)
              (need7 (g j) - 1)
          ≤ j.val + 1 + (need7 (g j) - 1) := Nat.add_le_add_left (min_le_right _ _) _
        _ ≤ avail_cnt (g j) := by dsimp only [sc] at h1; omega
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, hN0_pdisj, hN0_cov⟩ :=
    build_precover_dynamic_future L Sfull7 ord7 hord7_inj need7 A7 hneed7_cov hstair
  have hv_inP_of_d3 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ∈ P := fun v hd3 => by
    have hvne : v ≠ H.v0 := fun e => by
      subst e; have h6 : (L3.filter fun b => H.v0 ∈ b).card = 6 := by
        have hsub : (univ : Finset (Fin 6)).image H.starTri ⊆ L3.filter fun b => H.v0 ∈ b := fun b hb => by
          obtain ⟨c, _, rfl⟩ := mem_image.mp hb; exact mem_filter.mpr ⟨H.hstar_mem c, H.hstar_v0 c⟩
        have hle := card_le_card hsub; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at hle
        have hrev : L3.filter (fun b => H.v0 ∈ b) ⊆ (univ : Finset (Fin 6)).image H.starTri := fun b hb => by
          obtain ⟨c, hc⟩ := H.hstar_all b (mem_filter.mp hb).1 (mem_filter.mp hb).2
          exact mem_image.mpr ⟨c, mem_univ c, hc⟩
        have := card_le_card hrev; rw [card_image_of_injective _ H.hstar_inj, card_univ, Fintype.card_fin] at this; omega
      change (L3.filter fun b => H.v0 ∈ b).card ≤ 2 at hd3; omega
    have hvV' : v ∈ V' := mem_erase.mpr ⟨hvne, mem_univ v⟩
    have hdT_le1 : dT v ≤ 1 := by
      have h1 : (L3.filter fun b => v ∈ b).card = 1 + dT v := by
        have hdj : Disjoint (L3.filter fun b => H.v0 ∈ b ∧ v ∈ b) (T.filter fun b => v ∈ b) :=
          disjoint_left.mpr fun b h1 h2 => (mem_filter.mp (hT_sub (mem_filter.mp h2).1)).2 (mem_filter.mp h1).2.1
        have hun : (L3.filter fun b => H.v0 ∈ b ∧ v ∈ b) ∪ (T.filter fun b => v ∈ b) = L3.filter fun b => v ∈ b := by
          ext b; simp only [mem_union, mem_filter]
          constructor
          · rintro (⟨hb, _, hv⟩ | ⟨hbT, hv⟩)
            · exact ⟨hb, hv⟩
            · exact ⟨(mem_filter.mp (hT_sub hbT)).1, hv⟩
          · rintro ⟨hb, hv⟩
            by_cases h0 : H.v0 ∈ b
            · exact Or.inl ⟨hb, h0, hv⟩
            · exact Or.inr ⟨hT_def.symm ▸ mem_filter.mpr ⟨hb, h0⟩, hv⟩
        have hstar1 : (L3.filter fun b => H.v0 ∈ b ∧ v ∈ b) = {H.starTri (H.colOf v)} :=
          eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨H.hstar_mem _, H.hstar_v0 _, H.hcol_mem v hvne⟩,
            fun b hb => by
              obtain ⟨c, hc⟩ := H.hstar_all b (mem_filter.mp hb).1 (mem_filter.mp hb).2.1
              rw [← hc, H.hcol_unique v hvne c (hc ▸ (mem_filter.mp hb).2.2)]⟩
        have hc := card_union_of_disjoint hdj; rw [hun, hstar1, card_singleton] at hc
        change (L3.filter fun b => v ∈ b).card = 1 + dT v at hc; exact hc
      change (L3.filter fun b => v ∈ b).card ≤ 2 at hd3; omega
    exact mem_filter.mpr ⟨hvV', hdT_le1⟩
  refine close_of_k7_precover_any L hsize hlin hcov hMcore c3 hc3_prop N0 hN0_sub hN0_match
    (fun A e he => (hN0_disjS (c3 A) e he).symm.mono_left (hc3_sub A)) hN0_pdisj s ?_ ?_
  · intro v hd3
    have hvP := hv_inP_of_d3 v hd3
    have hvV' := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
    have hcov_v := hN0_cov v; have hd2 := hd2_formula v hvV'
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
    dsimp only [need7, need6] at hcov_v; rw [if_pos hvP, if_pos hvP] at hcov_v
    by_cases ho : v ∈ Out
    · rw [if_pos ho, if_pos ho] at hcov_v; have : dT v = 1 := hOut_d1 v ho; omega
    · rw [if_neg ho, if_neg ho] at hcov_v; split_ifs at hcov_v <;> omega
  · intro v hd3 hnes
    have hvP := hv_inP_of_d3 v hd3
    have hvV' := (mem_filter.mp hvP).1; have hd1 := (mem_filter.mp hvP).2
    have hcov_v := hN0_cov v; have hd2 := hd2_formula v hvV'
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (univ.biUnion N0)
    have hq : q4 v ≤ dT v := card_le_card (filter_subset_filter _ (filter_subset _ _))
    dsimp only [need7, need6] at hcov_v; rw [if_pos hvP, if_pos hvP] at hcov_v
    by_cases ho : v ∈ Out
    · rw [if_pos ho, if_pos ho] at hcov_v; have : dT v = 1 := hOut_d1 v ho; omega
    · rw [if_neg ho, if_neg ho, if_neg hnes] at hcov_v; omega

end E19D6N4OptA

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro hH1 hH2 hH3 L L3 hsize hlin hcov hMcore hL3_13 _hLlo _hLhi _hW12 hex4 v0 hv0 hnoC2
  exfalso
  open Finset E19D6N4Engine E19D6N4Color E19D6N4K6 E19D6N4K7 E19D6N4OptA in
  have hrun : False := by
    obtain ⟨H, hv0_eq⟩ := build_D6Star L hlin v0 hv0
    subst hv0_eq
    obtain ⟨b₁, hb₁L, b₂, hb₂L, hb12, hb₁4, hb₂4, hother3⟩ := hex4
    have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
      by_cases h1 : b = b₁
      · subst h1; omega
      · by_cases h2 : b = b₂
        · subst h2; omega
        · have := hother3 b hb h1 h2; omega
    let T : Finset Block13 := L3.filter fun b => H.v0 ∉ b
    have hT_def : T = (L.filter fun b => 3 ≤ b.card).filter fun b => H.v0 ∉ b := rfl
    have hStar_T_card : (L3.filter fun b => H.v0 ∈ b).card + T.card = L3.card := by
      have hdj : Disjoint (L3.filter fun b => H.v0 ∈ b) T :=
        disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : (L3.filter fun b => H.v0 ∈ b) ∪ T = L3 := by
        ext b; simp only [mem_union, mem_filter, T]
        exact ⟨fun h => h.elim And.left And.left, fun hb => by by_cases h : H.v0 ∈ b; exact Or.inl ⟨hb, h⟩; exact Or.inr ⟨hb, h⟩⟩
      rw [← card_union_of_disjoint hdj, hun]
    have hT7 : T.card = 7 := by omega
    have hb₁_L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
    have hb₂_L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
    have hb₁_nv0 : H.v0 ∉ b₁ := fun h => by
      obtain ⟨c, hc⟩ := H.hstar_all b₁ hb₁_L3 h
      have := H.hstar_card c; rw [hc] at this; omega
    have hb₂_nv0 : H.v0 ∉ b₂ := fun h => by
      obtain ⟨c, hc⟩ := H.hstar_all b₂ hb₂_L3 h
      have := H.hstar_card c; rw [hc] at this; omega
    have hT4_eq : T.filter (fun b => b.card = 4) = {b₁, b₂} := by
      ext b
      simp only [mem_filter, mem_insert, mem_singleton, T, L3]
      constructor
      · rintro ⟨⟨⟨hbL, _⟩, _⟩, hb4'⟩
        by_contra hne; push Not at hne
        have := hother3 b hbL hne.1 hne.2; omega
      · rintro (rfl | rfl)
        · exact ⟨⟨⟨hb₁L, by omega⟩, hb₁_nv0⟩, hb₁4⟩
        · exact ⟨⟨⟨hb₂L, by omega⟩, hb₂_nv0⟩, hb₂4⟩
    have hn4_2 : (T.filter fun b => b.card = 4).card = 2 := by
      rw [hT4_eq, card_pair hb12]
    have hnoC2' : ∀ c : Fin 6, ∃ t ∈ T, c ∈ H.avail t := fun c => by
      by_contra hall; push Not at hall
      apply hnoC2
      refine ⟨H.starTri c, H.hstar_mem c, H.hstar_v0 c, fun t htL3 hnv0 => ?_⟩
      have htT : t ∈ T := mem_filter.mpr ⟨htL3, hnv0⟩
      have hnav : c ∉ H.avail t := hall t htT
      have hhit : c ∈ H.hit t := by
        by_contra hnh; exact hnav (mem_sdiff.mpr ⟨mem_univ c, hnh⟩)
      have hne := (H.hit_mem_iff t hnv0 c).mp hhit
      rwa [inter_comm]
    exact close_k7_T7_notC2_n4_2 H hsize hlin hcov hb4 hMcore T hT_def hT7 hn4_2 hnoC2' hH1 hH2 hH3
  exact hrun

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
