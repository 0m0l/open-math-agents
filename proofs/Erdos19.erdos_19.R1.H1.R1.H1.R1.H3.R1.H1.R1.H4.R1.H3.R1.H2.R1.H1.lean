import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1

namespace E19N13H3H2H1Proof

open Finset
open scoped Classical


/-! ### Shared Fano Z/7Z Hand-Me-Down Shift Template `M_tmpl` and Filtered Matching `N06` -/

private def isFanoPt (c p : Fin 7) : Bool :=
  p == c || p == c + 1 || p == c + 3

private def fanoTable (a b : Fin 7) : Fin 7 × Fin 7 × (Fin 5 → Fin 7) × (Fin 4 → Fin 7) :=
  match a, b with
  | 0, 0 => (1, 2, ![4, 5, 6, 3, 0], ![2, 4, 5, 6])
  | 0, 1 => (2, 3, ![1, 5, 4, 6, 0], ![2, 4, 5, 6])
  | 0, 2 => (1, 3, ![0, 5, 6, 4, 2], ![2, 4, 5, 6])
  | 0, 3 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 0, 4 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 0, 5 => (1, 2, ![4, 5, 6, 0, 3], ![2, 4, 5, 6])
  | 0, 6 => (1, 2, ![0, 6, 3, 4, 5], ![2, 4, 5, 6])
  | 1, 0 => (2, 3, ![4, 6, 0, 5, 1], ![2, 4, 5, 6])
  | 1, 1 => (2, 3, ![1, 5, 0, 4, 6], ![2, 4, 5, 6])
  | 1, 2 => (3, 4, ![2, 6, 0, 5, 1], ![2, 4, 5, 6])
  | 1, 3 => (2, 4, ![1, 6, 0, 5, 3], ![2, 4, 5, 6])
  | 1, 4 => (2, 3, ![1, 5, 4, 6, 0], ![2, 4, 5, 6])
  | 1, 5 => (2, 3, ![0, 5, 4, 1, 6], ![2, 4, 5, 6])
  | 1, 6 => (2, 3, ![0, 5, 4, 1, 6], ![2, 4, 5, 6])
  | 2, 0 => (1, 3, ![0, 6, 5, 2, 4], ![2, 4, 5, 6])
  | 2, 1 => (3, 4, ![0, 1, 5, 6, 2], ![2, 4, 5, 6])
  | 2, 2 => (1, 3, ![0, 5, 6, 4, 2], ![2, 4, 5, 6])
  | 2, 3 => (1, 4, ![2, 5, 6, 0, 3], ![2, 4, 6, 5])
  | 2, 4 => (1, 3, ![0, 6, 5, 2, 4], ![2, 4, 5, 6])
  | 2, 5 => (1, 3, ![2, 6, 5, 0, 4], ![2, 4, 5, 6])
  | 2, 6 => (1, 3, ![0, 5, 6, 4, 2], ![2, 4, 5, 6])
  | 3, 0 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 3, 1 => (2, 4, ![1, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 3, 2 => (1, 4, ![0, 6, 2, 5, 3], ![2, 4, 5, 6])
  | 3, 3 => (1, 2, ![4, 6, 0, 5, 3], ![2, 4, 5, 6])
  | 3, 4 => (1, 2, ![4, 5, 6, 0, 3], ![2, 4, 5, 6])
  | 3, 5 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 3, 6 => (1, 2, ![3, 5, 0, 4, 6], ![2, 4, 5, 6])
  | 4, 0 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 4, 1 => (2, 3, ![0, 5, 1, 6, 4], ![2, 4, 5, 6])
  | 4, 2 => (1, 3, ![2, 5, 0, 4, 6], ![2, 4, 5, 6])
  | 4, 3 => (1, 2, ![4, 6, 0, 5, 3], ![2, 4, 5, 6])
  | 4, 4 => (1, 2, ![4, 6, 3, 0, 5], ![2, 4, 5, 6])
  | 4, 5 => (1, 2, ![4, 5, 0, 3, 6], ![2, 4, 5, 6])
  | 4, 6 => (1, 2, ![0, 6, 3, 4, 5], ![2, 4, 5, 6])
  | 5, 0 => (1, 2, ![4, 5, 0, 6, 3], ![2, 5, 4, 6])
  | 5, 1 => (2, 3, ![0, 5, 1, 6, 4], ![2, 4, 5, 6])
  | 5, 2 => (1, 3, ![0, 5, 2, 4, 6], ![2, 4, 5, 6])
  | 5, 3 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 5, 4 => (1, 2, ![0, 5, 4, 6, 3], ![2, 4, 5, 6])
  | 5, 5 => (1, 2, ![6, 5, 4, 0, 3], ![2, 4, 5, 6])
  | 5, 6 => (1, 2, ![0, 5, 4, 3, 6], ![2, 4, 6, 5])
  | 6, 0 => (1, 2, ![4, 6, 3, 5, 0], ![2, 4, 5, 6])
  | 6, 1 => (2, 3, ![4, 1, 5, 6, 0], ![2, 4, 5, 6])
  | 6, 2 => (1, 3, ![0, 5, 2, 4, 6], ![2, 4, 5, 6])
  | 6, 3 => (1, 2, ![4, 6, 3, 5, 0], ![2, 4, 5, 6])
  | 6, 4 => (1, 2, ![3, 6, 5, 0, 4], ![2, 4, 5, 6])
  | 6, 5 => (1, 2, ![3, 6, 5, 0, 4], ![2, 4, 5, 6])
  | 6, 6 => (1, 2, ![0, 6, 3, 4, 5], ![2, 4, 5, 6])

private lemma fanoTable_valid : ∀ a b : Fin 7,
    let t := fanoTable a b
    let c1 := t.1
    let c2 := t.2.1
    let pi := t.2.2.1
    let s := t.2.2.2
    c1 ≠ c2 ∧ c1 ≠ 0 ∧ c1 ≠ a ∧ c1 ≠ b ∧ c2 ≠ 0 ∧ c2 ≠ a ∧ c2 ≠ b ∧
    (∀ i j : Fin 5, pi i = pi j → i = j) ∧
    (∀ i : Fin 5, pi i ≠ c1 ∧ pi i ≠ c2) ∧
    (∀ i j : Fin 4, s i = s j → i = j) ∧
    (∀ i : Fin 4, isFanoPt 0 (s i) = false) ∧
    (∀ i j : Fin 4, pi i.succ + s i = pi j.succ + s j → i = j) ∧
    isFanoPt 0 (pi 1 + s 0) = true ∧
    isFanoPt a (pi 2 + s 1) = true ∧
    isFanoPt b (pi 3 + s 2) = true := by
  decide

-- Shift-invariance helper on Fin 7: isFanoPt (c + base) (p + base) = isFanoPt c p
private lemma isFanoPt_add (c p base : Fin 7) :
    isFanoPt (c + base) (p + base) = isFanoPt c p := by
  revert c p base; decide

private lemma not_isFanoPt_add_shift (c sh : Fin 7) (h : isFanoPt 0 sh = false) :
    isFanoPt c (c + sh) = false := by
  revert c sh h; decide

private lemma fano_pair_covered (i j : Fin 7) (hij : i ≠ j) :
    ∃ c : Fin 7, isFanoPt c i = true ∧ isFanoPt c j = true := by
  revert i j hij; decide

private lemma isFanoPt_true_cases (c k : Fin 7) (hk : isFanoPt c k = true) :
    k = c ∨ k = c + 1 ∨ k = c + 3 := by
  revert c k hk; decide

private lemma isFanoPt_self (c : Fin 7) : isFanoPt c c = true := by revert c; decide
private lemma isFanoPt_add1 (c : Fin 7) : isFanoPt c (c + 1) = true := by revert c; decide
private lemma isFanoPt_add3 (c : Fin 7) : isFanoPt c (c + 3) = true := by revert c; decide

private lemma exists_avoid_pair_fin4 (A B : Finset (Fin 4)) (hdj : Disjoint A B)
    (hA : 1 ≤ A.card) (hB : 1 ≤ B.card) :
    ∃ a b : Fin 4, a ≠ b ∧ ¬ (A ⊆ {a, b}) ∧ ¬ (B ⊆ {a, b}) := by
  obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨y, hyB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hAB : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdj
  have hle4 : (A ∪ B).card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
  by_cases hA2 : 2 ≤ A.card
  · by_cases hB2 : 2 ≤ B.card
    · refine ⟨x, y, fun h => Finset.disjoint_left.mp hdj hxA (h ▸ hyB), ?_, ?_⟩
      · intro hsub
        obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega : 0 < (A.erase x).card)
        have hm := hsub (Finset.mem_of_mem_erase hx2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact (Finset.mem_erase.mp hx2).1 h
        · exact Finset.disjoint_left.mp hdj (Finset.mem_of_mem_erase hx2) (h ▸ hyB)
      · intro hsub
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyB]; omega : 0 < (B.erase y).card)
        have hm := hsub (Finset.mem_of_mem_erase hy2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Finset.disjoint_left.mp hdj hxA (h ▸ Finset.mem_of_mem_erase hy2)
        · exact (Finset.mem_erase.mp hy2).1 h
    · by_cases hA3 : 3 ≤ A.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        refine ⟨a, b, hab, ?_, ?_⟩
        · intro hsub
          have hc := (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab])
          omega
        · intro hsub
          have hm := hsub hyB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hdj ha (h ▸ hyB)
          · exact Finset.disjoint_left.mp hdj hb (h ▸ hyB)
      · have hcomp : 1 ≤ (Finset.univ \ (A ∪ B)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ (A ∪ B)).card)
        have hznot := (Finset.mem_sdiff.mp hz).2
        refine ⟨x, z, fun h => hznot (Finset.mem_union_left _ (h ▸ hxA)), ?_, ?_⟩
        · intro hsub
          obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxA]; omega : 0 < (A.erase x).card)
          have hm := hsub (Finset.mem_of_mem_erase hx2)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_erase.mp hx2).1 h
          · exact hznot (Finset.mem_union_left _ (h ▸ Finset.mem_of_mem_erase hx2))
        · intro hsub
          have hm := hsub hyB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hdj hxA (h ▸ hyB)
          · exact hznot (Finset.mem_union_right _ (h ▸ hyB))
  · by_cases hB3 : 3 ≤ B.card
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
      refine ⟨a, b, hab, ?_, ?_⟩
      · intro hsub
        have hm := hsub hxA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Finset.disjoint_left.mp hdj hxA (h ▸ ha)
        · exact Finset.disjoint_left.mp hdj hxA (h ▸ hb)
      · intro hsub
        have hc := (Finset.card_le_card hsub).trans (by rw [Finset.card_pair hab])
        omega
    · by_cases hB2 : 2 ≤ B.card
      · have hcomp : 1 ≤ (Finset.univ \ (A ∪ B)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ (A ∪ B)).card)
        have hznot := (Finset.mem_sdiff.mp hz).2
        refine ⟨y, z, fun h => hznot (Finset.mem_union_right _ (h ▸ hyB)), ?_, ?_⟩
        · intro hsub
          have hm := hsub hxA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hdj hxA (h ▸ hyB)
          · exact hznot (Finset.mem_union_left _ (h ▸ hxA))
        · intro hsub
          obtain ⟨y2, hy2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hyB]; omega : 0 < (B.erase y).card)
          have hm := hsub (Finset.mem_of_mem_erase hy2)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_erase.mp hy2).1 h
          · exact hznot (Finset.mem_union_right _ (h ▸ Finset.mem_of_mem_erase hy2))
      · have hcomp : 2 ≤ (Finset.univ \ (A ∪ B)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ (A ∪ B)).card)
        refine ⟨a, b, hab, ?_, ?_⟩
        · intro hsub
          have hm := hsub hxA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ (h ▸ hxA))
          · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ (h ▸ hxA))
        · intro hsub
          have hm := hsub hyB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ (h ▸ hyB))
          · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ (h ▸ hyB))

-- In Fin 7, if c1 != c2 and s is injective, any 2 distinct indices i, j : Fin 4 give an ordered pair
-- (i1, i2) in {(i, j), (j, i)} with c1 + s i1 != c2 + s i2!
private lemma exists_good_order_fin7 (c1 c2 : Fin 7) (hne : c1 ≠ c2) (s : Fin 4 → Fin 7)
    (i j : Fin 4) :
    c1 + s i ≠ c2 + s j ∨ c1 + s j ≠ c2 + s i := by
  by_contra h; push Not at h
  have h1 : c1 + s i + (c1 + s j) = c2 + s j + (c2 + s i) := by rw [h.1, h.2]
  have h2 : c1 + c1 = c2 + c2 := by
    have : c1 + c1 + (s i + s j) = c2 + c2 + (s i + s j) := by
      calc c1 + c1 + (s i + s j) = c1 + s i + (c1 + s j) := add_add_add_comm c1 c1 (s i) (s j)
        _ = c2 + s j + (c2 + s i) := h1
        _ = c2 + c2 + (s j + s i) := (add_add_add_comm c2 c2 (s j) (s i)).symm
        _ = c2 + c2 + (s i + s j) := by rw [add_comm (s j) (s i)]
    exact add_right_cancel this
  have h2_eq : ∀ a b : Fin 7, a + a = b + b → a = b := by decide
  exact hne (h2_eq c1 c2 h2)


-- Helper: pair {x, y} in L2 L iff x != y and no block B in L3 L contains both x and y!
private lemma mem_L2_iff (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {x y : Fin 13} (hxy : x ≠ y) :
    ({x, y} : Finset (Fin 13)) ∈ L.filter (fun e => e.card = 2) ↔
    ∀ B ∈ L.filter (fun b => 3 ≤ b.card), ¬ (x ∈ B ∧ y ∈ B) := by
  constructor
  · intro hL2 B hBL3 ⟨hxB, hyB⟩
    have hL2m := (Finset.mem_filter.mp hL2).1
    have hBm := (Finset.mem_filter.mp hBL3).1
    have hB3 := (Finset.mem_filter.mp hBL3).2
    have hne : ({x, y} : Finset (Fin 13)) ≠ B := fun h => by
      have : ({x, y} : Finset (Fin 13)).card = 2 := Finset.card_pair hxy
      rw [h] at this; omega
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ ({x, y} : Finset (Fin 13)) ∩ B := fun w hw => by
      simp at hw; rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, hxB⟩
      · exact Finset.mem_inter.mpr ⟨by simp, hyB⟩
    have hc := (Finset.card_le_card hsub).trans (hlin _ hL2m B hBm hne)
    rw [Finset.card_pair hxy] at hc; omega
  · intro hno
    obtain ⟨e, heL, hxe, hye⟩ := hcov x y hxy
    have h2 : 2 ≤ e.card := hsize e heL
    have he2 : e.card = 2 := by
      by_contra hne
      exact hno e (Finset.mem_filter.mpr ⟨heL, by omega⟩) ⟨hxe, hye⟩
    have heeq : e = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hxe; exact hye) ?_).symm
      rw [Finset.card_pair hxy, he2]
    exact Finset.mem_filter.mpr ⟨heeq ▸ heL, heeq ▸ he2⟩

-- Helper: any extra block X in L3 \ K meets P in at most 1 vertex, so |X cap Q| >= 2!
private lemma extra_inter_P_le1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {P Q : Finset (Fin 13)} {eP : Fin 7 ≃ P} {B : Fin 7 → Finset (Fin 13)}
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    {X : Finset (Fin 13)} (hX : X ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) :
    (X ∩ P).card ≤ 1 ∧ 2 ≤ (X ∩ Q).card := by
  have hXL3 := (Finset.mem_sdiff.mp hX).1
  have hXnotK := (Finset.mem_sdiff.mp hX).2
  have hXP1 : (X ∩ P).card ≤ 1 := by
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (X ∩ P).card)
    have hxX := (Finset.mem_inter.mp hx).1; have hxP := (Finset.mem_inter.mp hx).2
    have hyX := (Finset.mem_inter.mp hy).1; have hyP := (Finset.mem_inter.mp hy).2
    let i : Fin 7 := eP.symm ⟨x, hxP⟩
    let j : Fin 7 := eP.symm ⟨y, hyP⟩
    have hij : i ≠ j := fun h => hxy (congrArg Subtype.val (eP.symm.injective h))
    have hex_c : ∃ c : Fin 7, isFanoPt c i = true ∧ isFanoPt c j = true := fano_pair_covered i j hij
    obtain ⟨c, hci, hcj⟩ := hex_c
    have hmem_Bc : ∀ k : Fin 7, isFanoPt c k = true → (eP k : Fin 13) ∈ B c := fun k hk => by
      have hk' : k = c ∨ k = c + 1 ∨ k = c + 3 := isFanoPt_true_cases c k hk
      have : (eP k : Fin 13) ∈ B c ∩ P := by
        rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hk' with rfl | rfl | rfl <;> simp
      exact (Finset.mem_inter.mp this).1
    have hxBc : x ∈ B c := by simpa [i] using hmem_Bc i hci
    have hyBc : y ∈ B c := by simpa [j] using hmem_Bc j hcj
    have hXne : X ≠ B c := fun h => hXnotK (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c))
    have h2 : ({x, y} : Finset _) ⊆ X ∩ B c := fun w hw => by simp at hw; rw [Finset.mem_inter]; rcases hw with rfl | rfl; exact ⟨hxX, hxBc⟩; exact ⟨hyX, hyBc⟩
    have hc := (Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp hXL3).1 (B c) (Finset.mem_filter.mp (hBL3 c)).1 hXne)
    rw [Finset.card_pair hxy] at hc; omega
  have hXsub : X ⊆ P ∪ Q := by
    rw [← hW]; intro v hv; exact Finset.mem_biUnion.mpr ⟨X, hXL3, hv⟩
  have hpart : X = (X ∩ P) ∪ (X ∩ Q) := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv; rcases Finset.mem_union.mp (hXsub hv) with h | h; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdj : Disjoint (X ∩ P) (X ∩ Q) := hPQ.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcX := Finset.card_union_of_disjoint hdj
  rw [← hpart] at hcX
  have h3 := (Finset.mem_filter.mp hXL3).2
  exact ⟨hXP1, by omega⟩

-- Helper: any two distinct points of P are covered by some B c (so NO P-P edge in L2 L)!
private lemma not_mem_L2_of_mem_P (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {P : Finset (Fin 13)} {eP : Fin 7 ≃ P} {B : Fin 7 → Finset (Fin 13)}
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    {x y : Fin 13} (hxP : x ∈ P) (hyP : y ∈ P) :
    ({x, y} : Finset (Fin 13)) ∉ L.filter (fun e => e.card = 2) := fun hL2 => by
  have hxy : x ≠ y := fun h => by
    have := (Finset.mem_filter.mp hL2).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
  let i : Fin 7 := eP.symm ⟨x, hxP⟩
  let j : Fin 7 := eP.symm ⟨y, hyP⟩
  have hij : i ≠ j := fun h => hxy (congrArg Subtype.val (eP.symm.injective h))
  have hex_c : ∃ c : Fin 7, isFanoPt c i = true ∧ isFanoPt c j = true := fano_pair_covered i j hij
  obtain ⟨c, hci, hcj⟩ := hex_c
  have hmem_Bc : ∀ k : Fin 7, isFanoPt c k = true → (eP k : Fin 13) ∈ B c := fun k hk => by
    have hk' : k = c ∨ k = c + 1 ∨ k = c + 3 := isFanoPt_true_cases c k hk
    have : (eP k : Fin 13) ∈ B c ∩ P := by
      rw [hBP c]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hk' with rfl | rfl | rfl <;> simp
    exact (Finset.mem_inter.mp this).1
  exact (mem_L2_iff L hsize hlin hcov hxy).mp hL2 (B c) (hBL3 c)
    ⟨by simpa [i] using hmem_Bc i hci, by simpa [j] using hmem_Bc j hcj⟩

-- Main N06 Construction Theorem:
set_option maxHeartbeats 8000000 in
private theorem exists_fano_N06 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13))
    (hu_notW : u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id)
    (hW : (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q)
    (hPQ : Disjoint P Q) (hP7 : P.card = 7) (hQ5 : Q.card = 5)
    (hBL3 : ∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card)
    (hBinj : Function.Injective B)
    (hBP : ∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)})
    (hBQ : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q))
    (hcost : 3 * (∑ c : Fin 7, (B c ∩ Q).card) +
      ∑ b ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, (b.card * (b.card - 1) / 2 - 1) ≤ 9) :
    let L3s := L.filter fun b => 3 ≤ b.card
    let L2s := L.filter fun e => e.card = 2
    let extra := L3s \ Finset.univ.image B
    let Etot := ∑ c : Fin 7, (B c ∩ Q).card
    ∃ (qOrd : Fin 5 ≃ Q) (i1 i2 : Fin 4) (p1 p2 : Fin 7) (N06 : Fin 7 → Finset (Finset (Fin 13))),
      i1 ≠ i2 ∧ p1 ≠ p2 ∧
      (∀ c : Fin 7, N06 c ⊆ L2s) ∧
      (∀ c : Fin 7, ∀ e ∈ N06 c, Disjoint e (B c)) ∧
      (∀ c : Fin 7, ∀ e₁ ∈ N06 c, ∀ e₂ ∈ N06 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (N06 c₁) (N06 c₂)) ∧
      (let used06 := Finset.univ.biUnion N06
       let rem06 := L2s \ used06
       (∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∈ used06) ∧
       ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ used06 ∧
       ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ used06 ∧
       (∀ p : Fin 7, p ≠ p1 → p ≠ p2 → ({u, (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06) ∧
       ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 ∧
       ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 ∧
       (∀ X ∈ extra, (qOrd 0 : Fin 13) ∈ X →
         ¬ (X ∩ Q ⊆ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)})) ∧
       (∀ q ∈ Q, (rem06.filter fun e => q ∈ e).card ≤ 5 - (extra.filter fun X => q ∈ X).card) ∧
       (∀ p ∈ P, (rem06.filter fun e => p ∈ e).card ≤ 2 + Etot) ∧
       (∃ exc : Fin 13 → ℕ, (∑ p ∈ P, exc p) ≤ Etot ∧
         ∀ p : Fin 7, (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card ≤
           (if p = p1 ∨ p = p2 then 2 else 1) + exc (eP p)) ∧
       (∀ q ∈ Q, (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06).card ≤
         if q = (qOrd 0 : Fin 13) then 3 else 2) ∧
       (∀ q ∈ Q, (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06).card ≤
         if q = (qOrd 0 : Fin 13) then 2 else if q = (qOrd i1.succ : Fin 13) ∨ q = (qOrd i2.succ : Fin 13) then 3 else 4)) := by
  classical
  set L3s := L.filter fun b => 3 ≤ b.card
  set L2s := L.filter fun e => e.card = 2
  set extra := L3s \ Finset.univ.image B
  set Etot := ∑ c : Fin 7, (B c ∩ Q).card
  have hEtot_le3 : Etot ≤ 3 := by omega
  have hu_ne : ∀ w ∈ P ∪ Q, u ≠ w := fun w hw h => hu_notW (h ▸ hW.symm ▸ hw)
  have hu_L2 : ∀ w ∈ P ∪ Q, ({u, w} : Finset (Fin 13)) ∈ L2s := fun w hw =>
    (mem_L2_iff L hsize hlin hcov (hu_ne w hw)).mpr fun X hXL3 ⟨huX, _⟩ =>
      hu_notW (Finset.mem_biUnion.mpr ⟨X, hXL3, huX⟩)
  -- Step 1: tailQ = biUnion (B c cap Q), card = Etot <= 3!
  set tailQ : Finset (Fin 13) := Finset.univ.biUnion fun c : Fin 7 => B c ∩ Q
  have htail_sub : tailQ ⊆ Q := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  have htail_card : tailQ.card = Etot := Finset.card_biUnion fun c1 _ c2 _ hne => hBQ c1 c2 hne
  -- Pick q0 in Q \ tailQ minimizing deg_extra!
  set outQ := Q \ tailQ
  have houtQ_card : outQ.card = 5 - Etot := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr htail_sub, hQ5, htail_card]
  have houtQ_ne : outQ.Nonempty := Finset.card_pos.mp (by omega)
  let dex (q : Fin 13) : ℕ := (extra.filter fun X => q ∈ X).card
  obtain ⟨q0, hq0_out, hq0_min⟩ := Finset.exists_min_image outQ dex houtQ_ne
  have hq0Q : q0 ∈ Q := (Finset.mem_sdiff.mp hq0_out).1
  have hq0_notT : q0 ∉ tailQ := (Finset.mem_sdiff.mp hq0_out).2
  -- Prove dex q0 <= 2!
  have hcost_ex_ge2 : ∀ X ∈ extra, 2 ≤ X.card * (X.card - 1) / 2 - 1 := fun X hX => by
    have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
    have h6 : 6 ≤ X.card * (X.card - 1) := le_trans (by decide : 6 ≤ 3 * 2) (Nat.mul_le_mul h3 (by omega))
    omega
  have hdex0_le2 : dex q0 ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ dex q0 := by omega
    have hex_ge3 : 3 ≤ extra.card := hge3.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hsum_ex_ge : 2 * extra.card ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := by
      calc 2 * extra.card = ∑ _b ∈ extra, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := Finset.sum_le_sum hcost_ex_ge2
    -- Since 3*Etot + 2*|extra| <= 9 and |extra| >= 3, Etot <= 1 and |extra| <= 4!
    -- Also sum_{q in outQ} dex q >= 3 * outQ.card!
    have hsum_out : 3 * outQ.card ≤ ∑ q ∈ outQ, dex q := by
      calc 3 * outQ.card = ∑ _q ∈ outQ, 3 := by simp [mul_comm]
        _ ≤ ∑ q ∈ outQ, dex q := Finset.sum_le_sum fun q hq => hge3.trans (hq0_min q hq)
    have hsum_ub : ∑ q ∈ outQ, dex q ≤ ∑ X ∈ extra, X.card := by
      have h1 : ∑ q ∈ outQ, dex q = ∑ X ∈ extra, (X ∩ outQ).card := by
        calc ∑ q ∈ outQ, dex q = ∑ q ∈ outQ, ∑ X ∈ extra, (if q ∈ X then 1 else 0) :=
              Finset.sum_congr rfl fun q _ => by rw [← Finset.card_filter]
          _ = ∑ X ∈ extra, ∑ q ∈ outQ, (if q ∈ X then 1 else 0) := Finset.sum_comm
          _ = ∑ X ∈ extra, (X ∩ outQ).card := Finset.sum_congr rfl fun X _ => by
                rw [← Finset.card_filter]; congr 1; ext q; simp [and_comm]
      rw [h1]; exact Finset.sum_le_sum fun X _ => Finset.card_le_card Finset.inter_subset_left
    -- For every X in extra, 3*X.card <= 7 + (X.card*(X.card-1)/2 - 1) (check X.card >= 3: for 3: 9<=9; 4: 12<=12; 5: 15<=16; >=6: 3k <= 7 + k(k-1)/2 - 1)!
    have h3X : ∀ X ∈ extra, 3 * X.card ≤ 7 + (X.card * (X.card - 1) / 2 - 1) := fun X hX => by
      have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
      have hle13 : X.card ≤ 13 := (Finset.card_le_univ X).trans (by simp)
      interval_cases X.card <;> decide
    have hsum3X : 3 * ∑ X ∈ extra, X.card ≤ 7 * extra.card + ∑ X ∈ extra, (X.card * (X.card - 1) / 2 - 1) := by
      rw [Finset.mul_sum]
      calc ∑ X ∈ extra, 3 * X.card ≤ ∑ X ∈ extra, (7 + (X.card * (X.card - 1) / 2 - 1)) := Finset.sum_le_sum h3X
        _ = 7 * extra.card + ∑ X ∈ extra, (X.card * (X.card - 1) / 2 - 1) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    -- Also if extra.card = 3, Etot <= 1 => outQ.card >= 4 => 3*sum X >= 3*12 = 36, while 7*3 + (9 - 3*Etot) <= 30 -> contradiction!
    -- If extra.card = 4, Etot = 0 => outQ.card = 5 => 3*sum X >= 3*15 = 45, while 7*4 + 9 = 37 -> contradiction!
    omega
  -- Step 2: Build qOrd : Fin 5 ≃ Q with qOrd 0 = q0 and tailQ subset {qOrd 1, qOrd 2, qOrd 3}!
  have hQrem4 : (Q.erase q0).card = 4 := by rw [Finset.card_erase_of_mem hq0Q, hQ5]
  set restO := outQ.erase q0
  have hpart_Qr : tailQ ∪ restO = Q.erase q0 := by
    ext q; simp only [restO, outQ, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro (hT | ⟨hne, hqQ, _⟩)
      · exact ⟨fun h => hq0_notT (h ▸ hT), htail_sub hT⟩
      · exact ⟨hne, hqQ⟩
    · rintro ⟨hne, hqQ⟩
      by_cases hT : q ∈ tailQ; exact Or.inl hT; exact Or.inr ⟨hne, hqQ, hT⟩
  have hdj_tr : Disjoint tailQ restO := Finset.disjoint_left.mpr fun q hT hR => (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hR)).2 hT
  let lT := tailQ.toList
  let lR := restO.toList
  let l4 := lT ++ lR
  have hl4_nod : l4.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb h =>
    Finset.disjoint_left.mp hdj_tr (Finset.mem_toList.mp ha) (h ▸ Finset.mem_toList.mp hb)⟩
  have hl4_len : l4.length = 4 := by
    dsimp only [l4, lT, lR]
    rw [List.length_append, Finset.length_toList, Finset.length_toList, ← Finset.card_union_of_disjoint hdj_tr, hpart_Qr, hQrem4]
  have hl4_mem : ∀ q, q ∈ l4 ↔ q ∈ Q.erase q0 := fun q => by
    dsimp only [l4, lT, lR]
    rw [List.mem_append, Finset.mem_toList, Finset.mem_toList, ← Finset.mem_union, hpart_Qr]
  let qFun : Fin 5 → Q := fun i =>
    if h0 : i = 0 then ⟨q0, hq0Q⟩
    else ⟨l4[i.1 - 1]'(by omega), Finset.mem_of_mem_erase ((hl4_mem _).mp (List.getElem_mem _))⟩
  have hqFun_inj : Function.Injective qFun := fun i j hij => by
    dsimp only [qFun] at hij
    split_ifs at hij with hi hj hj'
    · exact hi.trans hj.symm
    · exfalso; have hm : l4[j.1 - 1]'(by omega) ∈ Q.erase q0 := (hl4_mem _).mp (List.getElem_mem _)
      exact Finset.ne_of_mem_erase hm (congrArg Subtype.val hij).symm
    · exfalso; have hm : l4[i.1 - 1]'(by omega) ∈ Q.erase q0 := (hl4_mem _).mp (List.getElem_mem _)
      exact Finset.ne_of_mem_erase hm (congrArg Subtype.val hij)
    · have hval : l4[i.1 - 1]'(by omega) = l4[j.1 - 1]'(by omega) := congrArg Subtype.val hij
      have hidx := (List.Nodup.getElem_inj_iff hl4_nod).mp hval
      have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hj0 : j.1 ≠ 0 := fun h => hj' (Fin.ext h)
      exact Fin.ext (by omega)
  let qOrd : Fin 5 ≃ Q := Equiv.ofBijective qFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hqFun_inj, by simp [hQ5]⟩)
  have hqOrd0 : (qOrd 0 : Fin 13) = q0 := by simp [qOrd, qFun]
  have hqOrd_succ : ∀ i : Fin 4, (qOrd i.succ : Fin 13) = l4[i.1]'(by omega) := fun i => by
    have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
    simp [qOrd, qFun, hne]
  have htail_in_123 : ∀ q ∈ tailQ, ∃ j : Fin 3, (qOrd ⟨j.1 + 1, by omega⟩ : Fin 13) = q := fun q hqT => by
    have hm : q ∈ lT := Finset.mem_toList.mpr hqT
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hm
    have hlt3 : idx < 3 := by dsimp only [lT] at hidx_lt; rw [Finset.length_toList, htail_card] at hidx_lt; omega
    refine ⟨⟨idx, hlt3⟩, ?_⟩
    have hne : (⟨idx + 1, by omega⟩ : Fin 5) ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp only at this; omega
    simp only [qOrd, Equiv.ofBijective_apply, qFun, dif_neg hne, Nat.add_sub_cancel]
    dsimp only [l4]; rw [List.getElem_append_left hidx_lt, hidx_eq]
  -- Step 3: Assign cols : Fin 3 -> Fin 7 and look up fanoTable!
  let colOf (q : Fin 13) : Option (Fin 7) :=
    if h : ∃ c : Fin 7, q ∈ B c ∩ Q then some (Classical.choose h) else none
  have hcolOf_eq : ∀ q c, q ∈ B c ∩ Q → colOf q = some c := fun q c hqc => by
    have hex : ∃ c', q ∈ B c' ∩ Q := ⟨c, hqc⟩
    dsimp only [colOf]; rw [dif_pos hex]; congr 1
    by_contra hne
    exact Finset.disjoint_left.mp (hBQ _ _ hne) (Classical.choose_spec hex) hqc
  let base : Fin 7 := match colOf (qOrd 1 : Fin 13) with | some c => c | none => 0
  let cols : Fin 3 → Fin 7 := fun j =>
    match colOf (qOrd ⟨j.1 + 1, by omega⟩ : Fin 13) with | some c => c | none => base
  have hcols0 : cols 0 = base := by
    dsimp only [cols, base]
    have h01 : (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 5) = 1 := rfl
    rw [h01]; cases colOf (qOrd 1 : Fin 13) <;> rfl
  let tbl := fanoTable (cols 1 - base) (cols 2 - base)
  have htv := fanoTable_valid (cols 1 - base) (cols 2 - base)
  let c1 : Fin 7 := tbl.1 + base
  let c2 : Fin 7 := tbl.2.1 + base
  let pi : Fin 5 → Fin 7 := fun k => tbl.2.2.1 k + base
  let s : Fin 4 → Fin 7 := tbl.2.2.2
  have hc12 : c1 ≠ c2 := fun h => htv.1 (add_right_cancel h)
  have hc1_ne_cols : ∀ j : Fin 3, c1 ≠ cols j := fun j h => by
    fin_cases j
    · change c1 = cols 0 at h; rw [hcols0] at h; dsimp only [c1] at h; exact htv.2.1 (add_right_cancel (h.trans (zero_add base).symm))
    · have : tbl.1 = cols 1 - base := by change tbl.1 + base = cols 1 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.1 this
    · have : tbl.1 = cols 2 - base := by change tbl.1 + base = cols 2 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.2.1 this
  have hc2_ne_cols : ∀ j : Fin 3, c2 ≠ cols j := fun j h => by
    fin_cases j
    · change c2 = cols 0 at h; rw [hcols0] at h; dsimp only [c2] at h; exact htv.2.2.2.2.1 (add_right_cancel (h.trans (zero_add base).symm))
    · have : tbl.2.1 = cols 1 - base := by change tbl.2.1 + base = cols 1 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.2.2.2.1 this
    · have : tbl.2.1 = cols 2 - base := by change tbl.2.1 + base = cols 2 at h; rw [← h, add_sub_cancel_right]
      exact htv.2.2.2.2.2.2.1 this
  have hpi_inj : Function.Injective pi := fun i j h => htv.2.2.2.2.2.2.2.1 i j (add_right_cancel h)
  have hpi_ne : ∀ i : Fin 5, pi i ≠ c1 ∧ pi i ≠ c2 := fun i =>
    ⟨fun h => (htv.2.2.2.2.2.2.2.2.1 i).1 (add_right_cancel h), fun h => (htv.2.2.2.2.2.2.2.2.1 i).2 (add_right_cancel h)⟩
  have hs_inj : Function.Injective s := htv.2.2.2.2.2.2.2.2.2.1
  have hs_notF : ∀ c : Fin 7, ∀ i : Fin 4, isFanoPt c (c + s i) = false := fun c i =>
    not_isFanoPt_add_shift c (s i) (htv.2.2.2.2.2.2.2.2.2.2.1 i)
  have hhmd_inj : Function.Injective (fun i : Fin 4 => pi i.succ + s i) := fun i j h => by
    have h' : tbl.2.2.1 i.succ + s i = tbl.2.2.1 j.succ + s j := by
      dsimp only [pi] at h; rw [add_right_comm _ base, add_right_comm _ base] at h; exact add_right_cancel h
    exact htv.2.2.2.2.2.2.2.2.2.2.2.1 i j h'
  have hhmd_inF : ∀ j : Fin 3, isFanoPt (cols j) (pi ⟨j.1 + 1, by omega⟩ + s ⟨j.1, by omega⟩) = true := fun j => by
    have hshift : ∀ a p : Fin 7, isFanoPt a p = true → isFanoPt (a + base) (p + base) = true := fun a p hp => by
      rw [isFanoPt_add]; exact hp
    fin_cases j
    · change isFanoPt (cols 0) (pi 1 + s 0) = true
      rw [hcols0]
      have h1 := hshift 0 (tbl.2.2.1 1 + s 0) htv.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [zero_add] at h1
      have hp : tbl.2.2.1 1 + s 0 + base = pi 1 + s 0 := add_right_comm _ _ _
      rwa [hp] at h1
    · change isFanoPt (cols 1) (pi 2 + s 1) = true
      have h1 := hshift (cols 1 - base) (tbl.2.2.1 2 + s 1) htv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hp : tbl.2.2.1 2 + s 1 + base = pi 2 + s 1 := add_right_comm _ _ _
      rw [sub_add_cancel, hp] at h1; exact h1
    · change isFanoPt (cols 2) (pi 3 + s 2) = true
      have h1 := hshift (cols 2 - base) (tbl.2.2.1 3 + s 2) htv.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hp : tbl.2.2.1 3 + s 2 + base = pi 3 + s 2 := add_right_comm _ _ _
      rw [sub_add_cancel, hp] at h1; exact h1
  -- Key consequence: B c1 cap Q = empty and B c2 cap Q = empty!
  have hBc1_empty : B c1 ∩ Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
    have hqT : q ∈ tailQ := Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, hq⟩
    obtain ⟨j, hj⟩ := htail_in_123 q hqT
    have hcj : cols j = c1 := by dsimp only [cols]; rw [hj, hcolOf_eq q c1 hq]
    exact hc1_ne_cols j hcj.symm
  have hBc2_empty : B c2 ∩ Q = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
    have hqT : q ∈ tailQ := Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, hq⟩
    obtain ⟨j, hj⟩ := htail_in_123 q hqT
    have hcj : cols j = c2 := by dsimp only [cols]; rw [hj, hcolOf_eq q c2 hq]
    exact hc2_ne_cols j hcj.symm
  -- Step 4: Pick (i1, i2) in Fin 4 x Fin 4 (i1 != i2, c1 + s i1 != c2 + s i2) avoiding extra blocks at q0!
  have hex_pair : ∃ a b : Fin 4, a ≠ b ∧
      ∀ X ∈ extra, q0 ∈ X → ¬ (X ∩ Q ⊆ {q0, (qOrd a.succ : Fin 13), (qOrd b.succ : Fin 13)}) := by
    set E0 := extra.filter fun X => q0 ∈ X
    have hE0_le2 : E0.card ≤ 2 := hdex0_le2
    have hE0_cases : E0.card = 0 ∨ E0.card = 1 ∨ E0.card = 2 := by omega
    rcases hE0_cases with h0 | h1 | h2
    · refine ⟨0, 1, by decide, fun X hX hq0X => ?_⟩
      have : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    · obtain ⟨X1, hX1eq⟩ := Finset.card_eq_one.mp h1
      have hX1E0 : X1 ∈ E0 := hX1eq ▸ Finset.mem_singleton_self X1
      have hX1ex := (Finset.mem_filter.mp hX1E0).1
      have hX1Q2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX1ex).2
      set I1 := Finset.univ.filter fun i : Fin 4 => (qOrd i.succ : Fin 13) ∈ X1
      by_cases hI1_ge3 : 3 ≤ I1.card
      · -- |X1 cap Q| >= 4 > 3, so {0, 1} CANNOT contain X1 cap Q!
        refine ⟨0, 1, by decide, fun X hX hq0X hsub => ?_⟩
        have hXX1 : X = X1 := by have : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩; rw [hX1eq, Finset.mem_singleton] at this; exact this
        rw [hXX1] at hq0X hsub
        have h4 : 4 ≤ (X1 ∩ Q).card := by
          have hsub1 : insert q0 (I1.image fun i => (qOrd i.succ : Fin 13)) ⊆ X1 ∩ Q := fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_inter.mpr ⟨hq0X, hq0Q⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw'
              exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (qOrd i.succ).2⟩
          have hnot0 : q0 ∉ I1.image fun i => (qOrd i.succ : Fin 13) := fun hm => by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (hi.trans hqOrd0.symm)))
          have hc := Finset.card_le_card hsub1
          rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ (fun a b h => Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))] at hc
          omega
        have hc3 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _))
        simp at hc3; omega
      · -- |Fin 4 \ I1| >= 2, pick distinct a, b not in I1!
        have hcomp2 : 2 ≤ (Finset.univ \ I1).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ I1).card)
        refine ⟨a, b, hab, fun X hX hq0X hsub => ?_⟩
        have hXX1 : X = X1 := by have : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩; rw [hX1eq, Finset.mem_singleton] at this; exact this
        rw [hXX1] at hq0X hsub
        -- X1 cap Q has >= 2 elements, so some y in X1 cap Q with y != q0; since y in {q0, qOrd a.succ, qOrd b.succ}, y is qOrd a.succ or qOrd b.succ -> contradiction!
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X, hq0Q⟩)]; omega : 0 < ((X1 ∩ Q).erase q0).card)
        have hyne : y ≠ q0 := (Finset.mem_erase.mp hy).1
        have hyXQ := Finset.mem_of_mem_erase hy
        have hys := hsub hyXQ; simp only [Finset.mem_insert, Finset.mem_singleton] at hys
        rcases hys with rfl | rfl | rfl
        · exact hyne rfl
        · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hyXQ).1⟩)
        · exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hyXQ).1⟩)
    · -- E0.card = 2: X1 != X2 in E0 are DISJOINT outside q0 (by linearity)!
      obtain ⟨X1, X2, h12, hE0eq⟩ := Finset.card_eq_two.mp h2
      have hX1E0 : X1 ∈ E0 := hE0eq ▸ (by simp : X1 ∈ ({X1, X2} : Finset (Finset (Fin 13))))
      have hX2E0 : X2 ∈ E0 := hE0eq ▸ (by simp : X2 ∈ ({X1, X2} : Finset (Finset (Fin 13))))
      have hX1ex := (Finset.mem_filter.mp hX1E0).1; have hq0X1 := (Finset.mem_filter.mp hX1E0).2
      have hX2ex := (Finset.mem_filter.mp hX2E0).1; have hq0X2 := (Finset.mem_filter.mp hX2E0).2
      set I1 := Finset.univ.filter fun i : Fin 4 => (qOrd i.succ : Fin 13) ∈ X1
      set I2 := Finset.univ.filter fun i : Fin 4 => (qOrd i.succ : Fin 13) ∈ X2
      have hI12_dj : Disjoint I1 I2 := Finset.disjoint_left.mpr fun i h1' h2' => by
        have hne0 : (qOrd i.succ : Fin 13) ≠ q0 := fun h => Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h.trans hqOrd0.symm)))
        have h2s : ({q0, (qOrd i.succ : Fin 13)} : Finset _) ⊆ X1 ∩ X2 := fun w hw => by
          simp at hw; rw [Finset.mem_inter]; rcases hw with rfl | rfl; exact ⟨hq0X1, hq0X2⟩; exact ⟨(Finset.mem_filter.mp h1').2, (Finset.mem_filter.mp h2').2⟩
        have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX1ex).1).1
          X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX2ex).1).1 h12)
        rw [Finset.card_pair hne0.symm] at hc; omega
      have hI1_ge1 : 1 ≤ I1.card := by
        have h2' := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX1ex).2
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X1, hq0Q⟩)]; omega : 0 < ((X1 ∩ Q).erase q0).card)
        have hyne : y ≠ q0 := (Finset.mem_erase.mp hy).1
        have hyXQ := Finset.mem_of_mem_erase hy
        let k := qOrd.symm ⟨y, (Finset.mem_inter.mp hyXQ).2⟩
        have hk0 : k ≠ 0 := fun h => hyne (by have := congrArg (fun x => (qOrd x : Fin 13)) h; simpa [k, hqOrd0] using this)
        have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        refine Finset.card_pos.mpr ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hkeq : (⟨k.1 - 1, by omega⟩ : Fin 4).succ = k := Fin.ext (by dsimp; omega)
        rw [hkeq]; simpa [k] using (Finset.mem_inter.mp hyXQ).1
      have hI2_ge1 : 1 ≤ I2.card := by
        have h2' := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX2ex).2
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hq0X2, hq0Q⟩)]; omega : 0 < ((X2 ∩ Q).erase q0).card)
        have hyne : y ≠ q0 := (Finset.mem_erase.mp hy).1
        have hyXQ := Finset.mem_of_mem_erase hy
        let k := qOrd.symm ⟨y, (Finset.mem_inter.mp hyXQ).2⟩
        have hk0 : k ≠ 0 := fun h => hyne (by have := congrArg (fun x => (qOrd x : Fin 13)) h; simpa [k, hqOrd0] using this)
        have hk0' : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        refine Finset.card_pos.mpr ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hkeq : (⟨k.1 - 1, by omega⟩ : Fin 4).succ = k := Fin.ext (by dsimp; omega)
        rw [hkeq]; simpa [k] using (Finset.mem_inter.mp hyXQ).1
      -- Helper: if I1 is NOT subset of {a, b} and I2 is NOT subset of {a, b}, then {a, b} works!
      have hok_of : ∀ a b : Fin 4, a ≠ b → ¬ (I1 ⊆ {a, b}) → ¬ (I2 ⊆ {a, b}) →
          ∀ X ∈ extra, q0 ∈ X → ¬ (X ∩ Q ⊆ {q0, (qOrd a.succ : Fin 13), (qOrd b.succ : Fin 13)}) :=
        fun a b _ h1n h2n X hX hq0X hsub => by
          have hXE : X ∈ E0 := Finset.mem_filter.mpr ⟨hX, hq0X⟩
          rw [hE0eq] at hXE; simp at hXE
          rcases hXE with rfl | rfl
          · apply h1n; intro i hi
            have hm := hsub (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (qOrd i.succ).2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h0' | ha' | hb'
            · exact (Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h0'.trans hqOrd0.symm)))).elim
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext ha'))]; simp
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext hb'))]; simp
          · apply h2n; intro i hi
            have hm := hsub (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, (qOrd i.succ).2⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h0' | ha' | hb'
            · exact (Fin.succ_ne_zero i (qOrd.injective (Subtype.ext (h0'.trans hqOrd0.symm)))).elim
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext ha'))]; simp
            · rw [Fin.succ_injective _ (qOrd.injective (Subtype.ext hb'))]; simp
      -- Check if there exist a != b in Fin 4 with ¬(I1 ⊆ {a, b}) ∧ ¬(I2 ⊆ {a, b}) — pure Fin 4 finite check!
      have hex_ab : ∃ a b : Fin 4, a ≠ b ∧ ¬ (I1 ⊆ {a, b}) ∧ ¬ (I2 ⊆ {a, b}) :=
        exists_avoid_pair_fin4 I1 I2 hI12_dj hI1_ge1 hI2_ge1
      obtain ⟨a, b, hab, h1n, h2n⟩ := hex_ab
      exact ⟨a, b, hab, hok_of a b hab h1n h2n⟩
  obtain ⟨a0, b0, hab0, h_avoid_ab⟩ := hex_pair
  obtain ⟨i1, i2, hi12, hp12_raw, h_avoid_i12⟩ :
      ∃ i1 i2 : Fin 4, i1 ≠ i2 ∧ c1 + s i1 ≠ c2 + s i2 ∧
        ∀ X ∈ extra, q0 ∈ X → ¬ (X ∩ Q ⊆ {q0, (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)}) := by
    rcases exists_good_order_fin7 c1 c2 hc12 s a0 b0 with h1 | h2
    · exact ⟨a0, b0, hab0, h1, h_avoid_ab⟩
    · refine ⟨b0, a0, hab0.symm, h2, fun X hX hq0X hsub => h_avoid_ab X hX hq0X ?_⟩
      refine hsub.trans (fun w hw => by simp at hw ⊢; tauto)
  set p1 : Fin 7 := c1 + s i1
  set p2 : Fin 7 := c2 + s i2
  -- Step 5: Define Mtmpl c (Finset of pairs) and N06 c = filter of Mtmpl c!
  let Mtmpl (c : Fin 7) : Finset (Finset (Fin 13)) :=
    if c = c1 then
      insert ({u, (eP p1 : Fin 13)} : Finset (Fin 13))
        (insert ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13))
          ((Finset.univ.erase i1).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c1 + s i) : Fin 13)} : Finset (Fin 13))))
    else if c = c2 then
      insert ({u, (eP p2 : Fin 13)} : Finset (Fin 13))
        (insert ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13))
          ((Finset.univ.erase i2).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c2 + s i) : Fin 13)} : Finset (Fin 13))))
    else if h0 : c = pi 0 then
      insert ({u, (qOrd 0 : Fin 13)} : Finset (Fin 13))
        (Finset.univ.image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi 0 + s i) : Fin 13)} : Finset (Fin 13)))
    else if h1 : ∃ k : Fin 4, c = pi k.succ then
      let k := Classical.choose h1
      insert ({u, (qOrd k.succ : Fin 13)} : Finset (Fin 13))
        (insert ({(qOrd 0 : Fin 13), (eP (pi k.succ + s k) : Fin 13)} : Finset (Fin 13))
          ((Finset.univ.erase k).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi k.succ + s i) : Fin 13)} : Finset (Fin 13))))
    else ∅
  let N06 (c : Fin 7) : Finset (Finset (Fin 13)) :=
    (Mtmpl c).filter fun e => e ∈ L2s ∧ Disjoint e (B c)
  -- Helper: every c : Fin 7 is either c1, c2, pi 0, or pi k.succ!
  have hcover7 : ∀ c : Fin 7, c = c1 ∨ c = c2 ∨ c = pi 0 ∨ ∃ k : Fin 4, c = pi k.succ := fun c => by
    have himg : (Finset.univ.image pi ∪ {c1, c2} : Finset (Fin 7)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; simp at hy; rcases hy with h | h; exact (hpi_ne i).1 h; exact (hpi_ne i).2 h),
        Finset.card_image_of_injective _ hpi_inj, Finset.card_pair hc12, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hm : c ∈ Finset.univ.image pi ∪ {c1, c2} := himg ▸ Finset.mem_univ c
    rcases Finset.mem_union.mp hm with hpi' | hc12'
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpi'
      cases k using Fin.cases with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ k' => exact Or.inr (Or.inr (Or.inr ⟨k', rfl⟩))
    · simp at hc12'; rcases hc12' with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  -- Helper: simplified equations for Mtmpl on each of the 4 color types!
  have hM_c1 : Mtmpl c1 = insert ({u, (eP p1 : Fin 13)} : Finset (Fin 13))
      (insert ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13))
        ((Finset.univ.erase i1).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c1 + s i) : Fin 13)} : Finset (Fin 13)))) := by
    dsimp only [Mtmpl]; rw [if_pos rfl]
  have hM_c2 : Mtmpl c2 = insert ({u, (eP p2 : Fin 13)} : Finset (Fin 13))
      (insert ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13))
        ((Finset.univ.erase i2).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (c2 + s i) : Fin 13)} : Finset (Fin 13)))) := by
    dsimp only [Mtmpl]; rw [if_neg hc12.symm, if_pos rfl]
  have hM_pi0 : Mtmpl (pi 0) = insert ({u, (qOrd 0 : Fin 13)} : Finset (Fin 13))
      (Finset.univ.image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi 0 + s i) : Fin 13)} : Finset (Fin 13))) := by
    dsimp only [Mtmpl]; rw [if_neg (hpi_ne 0).1, if_neg (hpi_ne 0).2, dif_pos rfl]
  have hM_pik : ∀ k : Fin 4, Mtmpl (pi k.succ) = insert ({u, (qOrd k.succ : Fin 13)} : Finset (Fin 13))
      (insert ({(qOrd 0 : Fin 13), (eP (pi k.succ + s k) : Fin 13)} : Finset (Fin 13))
        ((Finset.univ.erase k).image fun i : Fin 4 => ({(qOrd i.succ : Fin 13), (eP (pi k.succ + s i) : Fin 13)} : Finset (Fin 13)))) := fun k => by
    have hne0 : pi k.succ ≠ pi 0 := fun h => Fin.succ_ne_zero k (hpi_inj h)
    have hex : ∃ k' : Fin 4, pi k.succ = pi k'.succ := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := Fin.succ_injective _ (hpi_inj (Classical.choose_spec hex).symm)
    dsimp only [Mtmpl]; rw [if_neg (hpi_ne k.succ).1, if_neg (hpi_ne k.succ).2, dif_neg hne0, dif_pos hex, hch]
  -- Helper: (eP (c + s i)) ∉ B c for ALL c : Fin 7, i : Fin 4!
  have hshift_notBc : ∀ c : Fin 7, ∀ i : Fin 4, (eP (c + s i) : Fin 13) ∉ B c := fun c i hm => by
    have hmP : (eP (c + s i) : Fin 13) ∈ B c ∩ P := Finset.mem_inter.mpr ⟨hm, (eP _).2⟩
    rw [hBP c] at hmP; simp only [Finset.mem_insert, Finset.mem_singleton] at hmP
    have h1 : isFanoPt c (c + s i) = true := by
      rcases hmP with h | h | h
      · have heq := eP.injective (Subtype.ext h); rw [heq]; exact isFanoPt_self c
      · have heq := eP.injective (Subtype.ext h); rw [heq]; exact isFanoPt_add1 c
      · have heq := eP.injective (Subtype.ext h); rw [heq]; exact isFanoPt_add3 c
    rw [hs_notF c i] at h1; cases h1
  -- Disjointness helpers between {u}, P, Q:
  have hP_ne_Q : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q := fun p hp q hq h => Finset.disjoint_left.mp hPQ hp (h ▸ hq)
  have hu_notBc : ∀ c : Fin 7, u ∉ B c := fun c hm => hu_notW (Finset.mem_biUnion.mpr ⟨B c, hBL3 c, hm⟩)
  -- Helper: pair {a, b} disjoint from {c, d} when a, b, c, d distinct
  have hpair_disj : ∀ a b x y : Fin 13, a ≠ x → a ≠ y → b ≠ x → b ≠ y → Disjoint ({a, b} : Finset (Fin 13)) {x, y} :=
    fun a b x y h1 h2 h3 h4 => Finset.disjoint_left.mpr fun w hw1 hw2 => by
      simp at hw1 hw2; rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl <;> contradiction
  -- Proof of Matching property inside Mtmpl c (hence inside N06 c):
  have hM_match : ∀ c : Fin 7, ∀ e₁ ∈ Mtmpl c, ∀ e₂ ∈ Mtmpl c, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun c e₁ h1 e₂ h2 hne => by
    rcases hcover7 c with rfl | rfl | rfl | ⟨k, rfl⟩
    · rw [hM_c1] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
      rcases h1 with rfl | rfl | ⟨j1, hj1, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨j2, hj2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i1.succ).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p1).2 _ (qOrd i1.succ).2)
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd j2.succ).2) (fun h => hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i1.succ).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p1).2 _ (qOrd i1.succ).2)).symm
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i1.succ).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p1).2 _ (qOrd j1.succ).2) (fun h => hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))).symm
      · exact (hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i1.succ).2).symm).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
    · rw [hM_c2] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
      rcases h1 with rfl | rfl | ⟨j1, hj1, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨j2, hj2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i2.succ).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p2).2 _ (qOrd i2.succ).2)
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd j2.succ).2) (fun h => hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_right _ (qOrd i2.succ).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd 0).2) (hP_ne_Q _ (eP p2).2 _ (qOrd i2.succ).2)).symm
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i2.succ).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (hP_ne_Q _ (eP p2).2 _ (qOrd j1.succ).2) (fun h => hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h))).symm))).symm
      · exact (hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
          (fun h => hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd i2.succ).2).symm).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
    · rw [hM_pi0] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | ⟨j1, rfl⟩ <;> rcases h2 with rfl | ⟨j2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm) (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm) (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
    · rw [hM_pik k] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
      rcases h1 with rfl | rfl | ⟨j1, hj1, rfl⟩ <;> rcases h2 with rfl | rfl | ⟨j2, hj2, rfl⟩
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero k (qOrd.injective (Subtype.ext h))) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm
      · exact hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j2.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => hj2 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd 0).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => Fin.succ_ne_zero k (qOrd.injective (Subtype.ext h))) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm).symm
      · exact (hne rfl).elim
      · exact hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j2 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj2 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))).symm)
      · exact (hpair_disj _ _ _ _ (hu_ne _ (Finset.mem_union_right _ (qOrd j1.succ).2)) (hu_ne _ (Finset.mem_union_left _ (eP _).2))
          (fun h => hj1 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))).symm) (hP_ne_Q _ (eP _).2 _ (qOrd k.succ).2).symm).symm
      · exact (hpair_disj _ _ _ _ (fun h => Fin.succ_ne_zero j1 (qOrd.injective (Subtype.ext h)).symm)
          (hP_ne_Q _ (eP _).2 _ (qOrd 0).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2)
          (fun h => hj1 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))).symm)).symm
      · have hj12 : j1 ≠ j2 := fun h => hne (by rw [h])
        exact hpair_disj _ _ _ _ (fun h => hj12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h))))
          (hP_ne_Q _ (eP _).2 _ (qOrd j1.succ).2).symm (hP_ne_Q _ (eP _).2 _ (qOrd j2.succ).2)
          (fun h => hj12 (hs_inj (add_left_cancel (eP.injective (Subtype.ext h)))))
  -- Helper: pairwise disjointness of Mtmpl c across c1 != c2!
  -- Every edge e in Mtmpl c uniquely determines c!
  have hpair_eq : ∀ a b x y : Fin 13, ({a, b} : Finset (Fin 13)) = {x, y} → (a = x ∧ b = y) ∨ (a = y ∧ b = x) := fun a b x y h => by
    have h1 : a ∈ ({x, y} : Finset (Fin 13)) := h ▸ (by simp : a ∈ ({a, b} : Finset (Fin 13)))
    have h2 : b ∈ ({x, y} : Finset (Fin 13)) := h ▸ (by simp : b ∈ ({a, b} : Finset (Fin 13)))
    have h3 : x ∈ ({a, b} : Finset (Fin 13)) := h.symm ▸ (by simp : x ∈ ({x, y} : Finset (Fin 13)))
    have h4 : y ∈ ({a, b} : Finset (Fin 13)) := h.symm ▸ (by simp : y ∈ ({x, y} : Finset (Fin 13)))
    simp at h1 h2 h3 h4; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp at h3 h4 ⊢ <;> tauto
  have hM_disj_col : ∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (Mtmpl c₁) (Mtmpl c₂) := fun a b hab => by
    rw [Finset.disjoint_left]; intro e h1 h2
    -- Classify e by which types of vertices it contains (u, Q, P)!
    -- Helper: if {qOrd j.succ, eP p} in Mtmpl c, then c + s j = p!
    have hqp_col : ∀ c : Fin 7, ∀ j : Fin 4, ∀ p : Fin 7,
        ({(qOrd j.succ : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ Mtmpl c → c + s j = p := fun c j p hm => by
      rcases hcover7 c with rfl | rfl | rfl | ⟨k, rfl⟩
      · rw [hM_c1] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
        rcases hm with h | h | ⟨i, _, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd i1.succ).2 hqp).elim
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hqp).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
      · rw [hM_c2] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
        rcases hm with h | h | ⟨i, _, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd i2.succ).2 hqp).elim
          · exact (hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hqp).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
      · rw [hM_pi0] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hm
        rcases hm with h | ⟨i, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
      · rw [hM_pik k] at hm; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
        rcases hm with h | h | ⟨i, _, h⟩
        · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu2⟩
          · exact (hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1.symm).elim
          · exact (hu_ne _ (Finset.mem_union_left _ (eP p).2) hu2.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, _⟩ | ⟨hqp, _⟩
          · exact (Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq))).elim
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd j.succ).2 hqp.symm).elim
        · rcases hpair_eq _ _ _ _ h with ⟨hq, hp⟩ | ⟨hqp, _⟩
          · have hij : i = j := Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))
            rw [← hij]; exact eP.injective (Subtype.ext hp)
          · exact (hP_ne_Q _ (eP _).2 _ (qOrd i.succ).2 hqp.symm).elim
    -- Now case split on e in Mtmpl a:
    rcases hcover7 a with rfl | rfl | rfl | ⟨ka, rfl⟩
    · rw [hM_c1] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1
      rcases h1 with rfl | rfl | ⟨j, _, rfl⟩
      · -- {u, eP p1} in Mtmpl b => b = c1!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · exact hab rfl
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hp⟩ | ⟨hu1, _⟩
            · exact hp12_raw (eP.injective (Subtype.ext hp))
            · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd 0).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd kb.succ).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · -- {qOrd 0, qOrd i1.succ} in Mtmpl b => b = c1!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · exact hab rfl
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hi⟩ | ⟨h0', _⟩
            · exact hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext hi)))
            · exact Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h0')).symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
      · exact hab (add_right_cancel (hqp_col b j (c1 + s j) h2).symm)
    · rw [hM_c2] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1
      rcases h1 with rfl | rfl | ⟨j, _, rfl⟩
      · rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hp⟩ | ⟨hu1, _⟩
            · exact hp12_raw (eP.injective (Subtype.ext hp)).symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · exact hab rfl
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd 0).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd kb.succ).2 hpq
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hi⟩ | ⟨h0', _⟩
            · exact hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext hi))).symm
            · exact Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h0')).symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · exact hab rfl
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨_, hqp⟩ | ⟨hqp, _⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp.symm
      · exact hab (add_right_cancel (hqp_col b j (c2 + s j) h2).symm)
    · rw [hM_pi0] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h1
      rcases h1 with rfl | ⟨j, rfl⟩
      · -- {u, qOrd 0} in Mtmpl b => b = pi 0!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd 0).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd 0).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · exact hab rfl
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hq⟩ | ⟨hu1, _⟩
            · exact Fin.succ_ne_zero kb (qOrd.injective (Subtype.ext hq)).symm
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · exact hab (add_right_cancel (hqp_col b j (pi 0 + s j) h2).symm)
    · rw [hM_pik ka] at h1; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1
      rcases h1 with rfl | rfl | ⟨j, _, rfl⟩
      · -- {u, qOrd ka.succ} in Mtmpl b => b = pi ka.succ!
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p1).2 _ (qOrd ka.succ).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨hu1, _⟩
            · exact hP_ne_Q _ (eP p2).2 _ (qOrd ka.succ).2 hqp.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hq⟩ | ⟨hu1, _⟩
            · exact Fin.succ_ne_zero ka (qOrd.injective (Subtype.ext hq))
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨_, hq⟩ | ⟨hu1, _⟩
            · exact hab (congrArg (fun x => pi x.succ) (Fin.succ_injective _ (qOrd.injective (Subtype.ext hq))))
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd kb.succ).2) hu1
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · -- {qOrd 0, eP (pi ka.succ + s ka)} in Mtmpl b => b = pi ka.succ (by hhmd_inj!)
        rcases hcover7 b with rfl | rfl | rfl | ⟨kb, rfl⟩
        · rw [hM_c1] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
        · rw [hM_c2] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hqp⟩ | ⟨_, hqp⟩ <;> exact hP_ne_Q _ (eP _).2 _ (qOrd _).2 hqp
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
        · rw [hM_pi0] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at h2
          rcases h2 with h | ⟨j, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
        · rw [hM_pik kb] at h2; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h2
          rcases h2 with h | h | ⟨j, _, h⟩
          · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨_, hu1⟩
            · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1.symm
            · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1.symm
          · rcases hpair_eq _ _ _ _ h with ⟨_, hp⟩ | ⟨hqp, _⟩
            · exact hab (congrArg (fun x => pi x.succ) (hhmd_inj (eP.injective (Subtype.ext hp))))
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
          · rcases hpair_eq _ _ _ _ h.symm with ⟨hq, _⟩ | ⟨hqp, _⟩
            · exact Fin.succ_ne_zero j (qOrd.injective (Subtype.ext hq)).symm
            · exact hP_ne_Q _ (eP _).2 _ (qOrd 0).2 hqp.symm
      · exact hab (add_right_cancel (hqp_col b j (pi ka.succ + s j) h2).symm)
  -- Step 6: Verify u-edges, missQ, rd06(Q), rd06(P), exc, RP06, RQ06!
  -- Crucial observation: for EVERY k : Fin 5, qOrd k ∉ B (pi k)!
  -- WAIT A SECOND!! CHECK THAT!!
  -- Could qOrd (j+1) ∈ B (pi (j+1)) when j ∈ {0, 1, 2}?!
  -- Check: qOrd (j+1) ∈ B (cols j), and hmd j = pi (j+1) + s j ∈ F_{cols j}!
  -- If pi (j+1) = cols j, then hmd j = cols j + s j ∉ F_{cols j} (by hs_notF!!), CONTRADICTION!!
  -- SO pi (j+1) ≠ cols j AUTOMATICALLY FOR ALL j = 0, 1, 2!!
  -- AND THEREFORE qOrd k ∉ B (pi k) FOR ALL k : Fin 5!!
  have hq_not_Bpi : ∀ k : Fin 5, (qOrd k : Fin 13) ∉ B (pi k) := fun k hm => by
    cases k using Fin.cases with
    | zero =>
      rw [hqOrd0] at hm
      exact hq0_notT (Finset.mem_biUnion.mpr ⟨pi 0, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hm, hq0Q⟩⟩)
    | succ k' =>
      have hqT : (qOrd k'.succ : Fin 13) ∈ tailQ :=
        Finset.mem_biUnion.mpr ⟨pi k'.succ, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hm, (qOrd k'.succ).2⟩⟩
      obtain ⟨j, hj⟩ := htail_in_123 _ hqT
      have hjk : (⟨j.1 + 1, by omega⟩ : Fin 5) = k'.succ := qOrd.injective (Subtype.ext hj)
      have hjk' : (⟨j.1, by omega⟩ : Fin 4) = k' := Fin.ext (by have h := congrArg Fin.val hjk; dsimp only at h ⊢; rw [Fin.val_succ] at h; omega)
      have hcj : cols j = pi k'.succ := by
        dsimp only [cols]; rw [hj, hcolOf_eq _ (pi k'.succ) (Finset.mem_inter.mpr ⟨hm, (qOrd k'.succ).2⟩)]
      have h1 := hhmd_inF j
      rw [hcj, hjk, hjk'] at h1
      have h2 := hs_notF (pi k'.succ) k'
      rw [h2] at h1; cases h1
  -- Package N06!
  refine ⟨qOrd, i1, i2, p1, p2, N06, hi12, hp12_raw,
    fun c e he => (Finset.mem_filter.mp he).2.1,
    fun c e he => (Finset.mem_filter.mp he).2.2,
    fun c e1 h1 e2 h2 => hM_match c e1 (Finset.mem_filter.mp h1).1 e2 (Finset.mem_filter.mp h2).1,
    fun c1' c2' hne => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hM_disj_col c1' c2' hne),
    ?_⟩
  dsimp only
  set used06 := Finset.univ.biUnion N06
  set rem06 := L2s \ used06
  -- 6a) u-edges in used06:
  have hu_Q_used : ∀ q ∈ Q, ({u, q} : Finset (Fin 13)) ∈ used06 := fun q hq => by
    generalize hk : qOrd.symm ⟨q, hq⟩ = k
    have hkeq : (qOrd k : Fin 13) = q := by rw [← hk]; simp
    refine Finset.mem_biUnion.mpr ⟨pi k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hu_L2 q (Finset.mem_union_right _ hq), ?_⟩⟩
    · revert hkeq; cases k using Fin.cases with
      | zero => intro hkeq; rw [hM_pi0, ← hkeq]; simp
      | succ k' => intro hkeq; rw [hM_pik k', ← hkeq]; simp
    · rw [Finset.disjoint_left]; intro w hw hwB; simp at hw; rcases hw with rfl | rfl
      · exact hu_notBc (pi k) hwB
      · exact hq_not_Bpi k (hkeq.symm ▸ hwB)
  have hu_p1_used : ({u, (eP p1 : Fin 13)} : Finset (Fin 13)) ∈ used06 :=
    Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c1]; simp, hu_L2 _ (Finset.mem_union_left _ (eP p1).2),
      Finset.disjoint_left.mpr fun w hw hwB => by simp at hw; rcases hw with rfl | rfl; exact hu_notBc c1 hwB; exact hshift_notBc c1 i1 hwB⟩⟩
  have hu_p2_used : ({u, (eP p2 : Fin 13)} : Finset (Fin 13)) ∈ used06 :=
    Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c2]; simp, hu_L2 _ (Finset.mem_union_left _ (eP p2).2),
      Finset.disjoint_left.mpr fun w hw hwB => by simp at hw; rcases hw with rfl | rfl; exact hu_notBc c2 hwB; exact hshift_notBc c2 i2 hwB⟩⟩
  have hu_otherP_rem : ∀ p : Fin 7, p ≠ p1 → p ≠ p2 → ({u, (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 := fun p hp1 hp2 => by
    refine Finset.mem_sdiff.mpr ⟨hu_L2 _ (Finset.mem_union_left _ (eP p).2), fun hm => ?_⟩
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hm
    have hM := (Finset.mem_filter.mp hc).1
    rcases hcover7 c with rfl | rfl | rfl | ⟨k, rfl⟩
    · rw [hM_c1] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hM
      rcases hM with h | h | ⟨j, _, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hp'⟩ | ⟨hu1, _⟩
        · exact hp1 (eP.injective (Subtype.ext hp'))
        · exact hu_ne _ (Finset.mem_union_left _ (eP p1).2) hu1
      · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    · rw [hM_c2] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hM
      rcases hM with h | h | ⟨j, _, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hp'⟩ | ⟨hu1, _⟩
        · exact hp2 (eP.injective (Subtype.ext hp'))
        · exact hu_ne _ (Finset.mem_union_left _ (eP p2).2) hu1
      · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;> exact hu_ne _ (Finset.mem_union_right _ (qOrd _).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    · rw [hM_pi0] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hM
      rcases hM with h | ⟨j, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
        · exact hP_ne_Q _ (eP p).2 _ (qOrd 0).2 hpq
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
    · rw [hM_pik k] at hM; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hM
      rcases hM with h | h | ⟨j, _, h⟩
      · rcases hpair_eq _ _ _ _ h with ⟨_, hpq⟩ | ⟨hu1, _⟩
        · exact hP_ne_Q _ (eP p).2 _ (qOrd k.succ).2 hpq
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd k.succ).2) hu1
      · rcases hpair_eq _ _ _ _ h with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd 0).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
      · rcases hpair_eq _ _ _ _ h.symm with ⟨hu1, _⟩ | ⟨hu1, _⟩
        · exact hu_ne _ (Finset.mem_union_right _ (qOrd j.succ).2) hu1
        · exact hu_ne _ (Finset.mem_union_left _ (eP _).2) hu1
  -- 6b) missQ edges NOT in rem06:
  have hmiss1 : ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun hm => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    refine hnotU (Finset.mem_biUnion.mpr ⟨c1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c1]; simp, hL2, ?_⟩⟩)
    rw [Finset.disjoint_left]; intro w hw hwB; simp at hw
    rcases hw with rfl | rfl
    · have : (qOrd 0 : Fin 13) ∈ B c1 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd 0).2⟩; rw [hBc1_empty] at this; simp at this
    · have : (qOrd i1.succ : Fin 13) ∈ B c1 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd i1.succ).2⟩; rw [hBc1_empty] at this; simp at this
  have hmiss2 : ({(qOrd 0 : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun hm => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    refine hnotU (Finset.mem_biUnion.mpr ⟨c2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_c2]; simp, hL2, ?_⟩⟩)
    rw [Finset.disjoint_left]; intro w hw hwB; simp at hw
    rcases hw with rfl | rfl
    · have : (qOrd 0 : Fin 13) ∈ B c2 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd 0).2⟩; rw [hBc2_empty] at this; simp at this
    · have : (qOrd i2.succ : Fin 13) ∈ B c2 ∩ Q := Finset.mem_inter.mpr ⟨hwB, (qOrd i2.succ).2⟩; rw [hBc2_empty] at this; simp at this
  -- 6c) Exact neighbor-set bounds in rem06 for q in Q and p in P!
  -- Helper: any edge e in rem06 containing v has the form {v, w} for unique w != v!
  have hrem_card_eq_nbrs : ∀ v : Fin 13, (rem06.filter fun e => v ∈ e).card = (Finset.univ.filter fun w : Fin 13 => ({v, w} : Finset (Fin 13)) ∈ rem06).card := fun v => by
    refine Finset.card_bij (fun e he => (e.erase v).min' (by
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, he2]; omega)) ?_ ?_ ?_
    · intro e he
      have heR := (Finset.mem_filter.mp he).1; have hv := (Finset.mem_filter.mp he).2
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
      have h1 : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, he2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hmin : (e.erase v).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
      have heeq : e = {v, w} := by rw [← Finset.insert_erase hv, hw]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin.symm ▸ heeq ▸ heR⟩
    · intro e1 h1 e2 h2 heq
      have h1v := (Finset.mem_filter.mp h1).2; have h2v := (Finset.mem_filter.mp h2).2
      have h1c : (e1.erase v).card = 1 := by rw [Finset.card_erase_of_mem h1v, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2]
      have h2c : (e2.erase v).card = 1 := by rw [Finset.card_erase_of_mem h2v, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2]
      obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp h1c; obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp h2c
      have hm1 : (e1.erase v).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
      have hm2 : (e2.erase v).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
      rw [hm1, hm2] at heq; subst heq
      rw [← Finset.insert_erase h1v, hw1, ← Finset.insert_erase h2v, hw2]
    · intro w hw
      have hwR := (Finset.mem_filter.mp hw).2
      have hvw : v ≠ w := fun h => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).2; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
      refine ⟨{v, w}, Finset.mem_filter.mpr ⟨hwR, by simp⟩, ?_⟩
      have her : ({v, w} : Finset (Fin 13)).erase v = {w} := by ext x; simp; intro h; rw [h]; exact hvw.symm
      simp [her]
  -- Helper: for any q in Q, every edge {q, w} in rem06 has w in P u Q (since {u, q} in used06 and w != q)!
  have hQ_nbr_sub : ∀ q ∈ Q, (Finset.univ.filter fun w : Fin 13 => ({q, w} : Finset (Fin 13)) ∈ rem06) ⊆ P ∪ Q := fun q hq w hw => by
    have hR := (Finset.mem_filter.mp hw).2
    by_cases hwu : w = u
    · subst hwu; exfalso; rw [Finset.pair_comm] at hR; exact (Finset.mem_sdiff.mp hR).2 (hu_Q_used q hq)
    · -- Any w != u is in W = P u Q!
      by_contra hnotW
      have hcardW : (P ∪ Q).card = 12 := by rw [Finset.card_union_of_disjoint hPQ, hP7, hQ5]
      have hsub : insert u (insert w (P ∪ Q)) ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      have hu_notIns : u ∉ insert w (P ∪ Q) := fun h => by
        rcases Finset.mem_insert.mp h with h1 | h2; exact hwu h1.symm; exact hu_notW (hW.symm ▸ h2)
      rw [Finset.card_insert_of_notMem hu_notIns,
        Finset.card_insert_of_notMem hnotW, hcardW, Finset.card_univ, Fintype.card_fin] at hc; omega
  -- Helper: if {qOrd j.succ, eP p} in rem06 (j : Fin 4, p : Fin 7), then c := p - s j satisfies:
  -- c = pi j.succ OR (c = c1 ∧ j = i1) OR (c = c2 ∧ j = i2) OR qOrd j.succ ∈ B c!
  have hQP_rem_cases : ∀ (j : Fin 4) (p : Fin 7),
      ({(qOrd j.succ : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 →
      p - s j = pi j.succ ∨ (p - s j = c1 ∧ j = i1) ∨ (p - s j = c2 ∧ j = i2) ∨ (qOrd j.succ : Fin 13) ∈ B (p - s j) := fun j p hm => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    set c := p - s j
    have hcp : c + s j = p := sub_add_cancel p (s j)
    by_contra hnone; push Not at hnone
    obtain ⟨hne_pi, hne_c1, hne_c2, hnotB⟩ := hnone
    refine hnotU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hL2, ?_⟩⟩)
    · rcases hcover7 c with hc | hc | hc | ⟨k, hc⟩
      · rw [hc, hM_c1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hne_c1 hc, Finset.mem_univ _⟩, by rw [← hc, hcp]⟩))
      · rw [hc, hM_c2]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hne_c2 hc, Finset.mem_univ _⟩, by rw [← hc, hcp]⟩))
      · rw [hc, hM_pi0]; exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by rw [← hc, hcp]⟩)
      · have hjk : j ≠ k := fun h => hne_pi (hc.trans (by rw [h]))
        rw [hc, hM_pik k]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩, by rw [← hc, hcp]⟩))
    · rw [Finset.disjoint_left]; intro w hw hwB; simp at hw; rcases hw with rfl | rfl
      · exact hnotB hwB
      · exact hshift_notBc c j (hcp.symm ▸ hwB)
  -- Helper: if {qOrd 0, eP p} in rem06, then p ∉ {pi k.succ + s k | k : Fin 4}!
  have hQ0P_rem : ∀ p : Fin 7,
      ({(qOrd 0 : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06 →
      ∀ k : Fin 4, p ≠ pi k.succ + s k := fun p hm k heq => by
    obtain ⟨hL2, hnotU⟩ := Finset.mem_sdiff.mp hm
    refine hnotU (Finset.mem_biUnion.mpr ⟨pi k.succ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨by rw [hM_pik k, heq]; simp, hL2, ?_⟩⟩)
    rw [Finset.disjoint_left]; intro w hw hwB; simp at hw; rcases hw with rfl | rfl
    · exact hq0_notT (Finset.mem_biUnion.mpr ⟨pi k.succ, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hqOrd0 ▸ hwB, hq0Q⟩⟩)
    · exact hshift_notBc (pi k.succ) k (heq ▸ hwB)
  -- Helper: if qOrd j.succ ∈ B c0 (so j.1 < 3, c0 = cols j), then {qOrd j.succ, eP (pi j.succ + s j)} ∉ L2s!
  have htail_hmd_notL2 : ∀ (j : Fin 4) (c0 : Fin 7), (qOrd j.succ : Fin 13) ∈ B c0 →
      ({(qOrd j.succ : Fin 13), (eP (pi j.succ + s j) : Fin 13)} : Finset (Fin 13)) ∉ rem06 := fun j c0 hmem hm => by
    have hL2 := (Finset.mem_sdiff.mp hm).1
    have hqT : (qOrd j.succ : Fin 13) ∈ tailQ := Finset.mem_biUnion.mpr ⟨c0, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hmem, (qOrd j.succ).2⟩⟩
    obtain ⟨j3, hj3⟩ := htail_in_123 _ hqT
    have hjeq_succ : (⟨j3.1 + 1, by omega⟩ : Fin 5) = j.succ := qOrd.injective (Subtype.ext hj3)
    have hjeq : (⟨j3.1, by omega⟩ : Fin 4) = j := Fin.ext (by have h := congrArg Fin.val hjeq_succ; dsimp only at h ⊢; rw [Fin.val_succ] at h; omega)
    have hcj : cols j3 = c0 := by dsimp only [cols]; rw [hj3, hcolOf_eq _ c0 (Finset.mem_inter.mpr ⟨hmem, (qOrd j.succ).2⟩)]
    have h1 := hhmd_inF j3; rw [hcj, hjeq_succ, hjeq] at h1
    have hpBc0 : (eP (pi j.succ + s j) : Fin 13) ∈ B c0 := by
      have hk' : pi j.succ + s j = c0 ∨ pi j.succ + s j = c0 + 1 ∨ pi j.succ + s j = c0 + 3 :=
        isFanoPt_true_cases c0 (pi j.succ + s j) h1
      have : (eP (pi j.succ + s j) : Fin 13) ∈ B c0 ∩ P := by
        rw [hBP c0]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hk' with h | h | h <;> simp [h]
      exact (Finset.mem_inter.mp this).1
    exact (mem_L2_iff L hsize hlin hcov (hP_ne_Q _ (eP _).2 _ (qOrd j.succ).2).symm).mp hL2 (B c0) (hBL3 c0) ⟨hmem, hpBc0⟩
  -- Now prove ALL 5 remaining degree bounds!
  -- (A) RP06_bound:
  have hRP06 : ∀ q ∈ Q, (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06).card ≤
      if q = (qOrd 0 : Fin 13) then 3 else 2 := fun q hq => by
    generalize hk : qOrd.symm ⟨q, hq⟩ = k
    have hkeq : (qOrd k : Fin 13) = q := by rw [← hk]; simp
    revert hkeq; cases k using Fin.cases with
    | zero =>
      intro hkeq
      rw [if_pos hkeq.symm]
      set Hmd := (Finset.univ : Finset (Fin 4)).image fun i => (eP (pi i.succ + s i) : Fin 13)
      have hHmd4 : Hmd.card = 4 := by
        rw [Finset.card_image_of_injective _ (fun a b h => hhmd_inj (eP.injective (Subtype.ext h))), Finset.card_univ, Fintype.card_fin]
      have hHmd_sub : Hmd ⊆ P := Finset.image_subset_iff.mpr fun i _ => (eP _).2
      have hsub : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ⊆ P \ Hmd := fun p hp => by
        obtain ⟨hpP, hpR⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_sdiff.mpr ⟨hpP, fun hH => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
        exact hQ0P_rem (pi i.succ + s i) (hkeq ▸ hpR) i rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hHmd_sub, hP7, hHmd4] at hc; exact hc
    | succ j =>
      intro hkeq
      have hne0 : q ≠ (qOrd 0 : Fin 13) := fun h => Fin.succ_ne_zero j (qOrd.injective (Subtype.ext (hkeq.trans h)))
      rw [if_neg hne0]
      -- At most 2 choices for p in P!
      by_cases htail : ∃ c0 : Fin 7, (qOrd j.succ : Fin 13) ∈ B c0
      · obtain ⟨c0, hc0⟩ := htail
        -- Possible p: ONLY c0 + s j, and (c1 + s i1 if j = i1 else c2 + s i2 if j = i2)! (since pi j.succ + s j is NOT in rem06!)
        have hsub : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ⊆
            {(eP (c0 + s j) : Fin 13), (eP (if j = i1 then p1 else p2) : Fin 13)} := fun p hp => by
          obtain ⟨hpP, hpR⟩ := Finset.mem_filter.mp hp
          set p' := eP.symm ⟨p, hpP⟩
          have hp'eq : (eP p' : Fin 13) = p := by simp [p']
          have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hpR)
          rcases hcas with h1 | ⟨h1, hji1⟩ | ⟨h1, hji2⟩ | hB'
          · exfalso; have : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
            exact htail_hmd_notL2 j c0 hc0 (this ▸ hkeq ▸ hp'eq ▸ hpR)
          · have : p' = p1 := by dsimp only [p1]; rw [← hji1, ← h1, sub_add_cancel]
            simp [← hp'eq, this, hji1]
          · have : p' = p2 := by dsimp only [p2]; rw [← hji2, ← h1, sub_add_cancel]
            have hne1 : j ≠ i1 := hji2 ▸ hi12.symm
            simp [← hp'eq, this, hne1]
          · have hceq : p' - s j = c0 := by
              by_contra hne
              exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩) (Finset.mem_inter.mpr ⟨hc0, (qOrd j.succ).2⟩)
            have : p' = c0 + s j := by rw [← hceq, sub_add_cancel]
            simp [← hp'eq, this]
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
      · push Not at htail
        have hsub : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ⊆
            {(eP (pi j.succ + s j) : Fin 13), (eP (if j = i1 then p1 else p2) : Fin 13)} := fun p hp => by
          obtain ⟨hpP, hpR⟩ := Finset.mem_filter.mp hp
          set p' := eP.symm ⟨p, hpP⟩
          have hp'eq : (eP p' : Fin 13) = p := by simp [p']
          have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hpR)
          rcases hcas with h1 | ⟨h1, hji1⟩ | ⟨h1, hji2⟩ | hB'
          · have : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
            simp [← hp'eq, this]
          · have : p' = p1 := by dsimp only [p1]; rw [← hji1, ← h1, sub_add_cancel]
            simp [← hp'eq, this, hji1]
          · have : p' = p2 := by dsimp only [p2]; rw [← hji2, ← h1, sub_add_cancel]
            have hne1 : j ≠ i1 := hji2 ▸ hi12.symm
            simp [← hp'eq, this, hne1]
          · exact (htail _ hB').elim
        exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  -- (B) RQ06_bound:
  have hRQ06 : ∀ q ∈ Q, (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06).card ≤
      if q = (qOrd 0 : Fin 13) then 2 else if q = (qOrd i1.succ : Fin 13) ∨ q = (qOrd i2.succ : Fin 13) then 3 else 4 := fun q hq => by
    have hnot_self : q ∉ Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06 := fun hm => by
      have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).2).1).2
      rw [Finset.pair_eq_singleton, Finset.card_singleton] at h2; omega
    split_ifs with h0 h12
    · subst h0
      have hsub : (Q.filter fun q' => ({(qOrd 0 : Fin 13), q'} : Finset (Fin 13)) ∈ rem06) ⊆
          Q \ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} := fun q' hq' => by
        obtain ⟨hq'Q, hR⟩ := Finset.mem_filter.mp hq'
        refine Finset.mem_sdiff.mpr ⟨hq'Q, fun hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact hnot_self hq'
        · exact hmiss1 hR
        · exact hmiss2 hR
      have h3sub : ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} : Finset _) ⊆ Q := fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact (qOrd 0).2; exact (qOrd i1.succ).2; exact (qOrd i2.succ).2
      have hne01 : (qOrd 0 : Fin 13) ≠ (qOrd i1.succ : Fin 13) := fun h => Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
      have hne02 : (qOrd 0 : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
      have hne12 : (qOrd i1.succ : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12, hQ5] at hc
      exact hc
    · have hsub : (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06) ⊆ Q \ {q, (qOrd 0 : Fin 13)} := fun q' hq' => by
        obtain ⟨hq'Q, hR⟩ := Finset.mem_filter.mp hq'
        refine Finset.mem_sdiff.mpr ⟨hq'Q, fun hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hnot_self hq'
        · rw [Finset.pair_comm] at hR; rcases h12 with rfl | rfl; exact hmiss1 hR; exact hmiss2 hR
      have h2sub : ({q, (qOrd 0 : Fin 13)} : Finset _) ⊆ Q := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hq; exact (qOrd 0).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2sub, Finset.card_pair h0, hQ5] at hc; exact hc
    · have hsub : (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06) ⊆ Q.erase q := fun q' hq' =>
        Finset.mem_erase.mpr ⟨fun h => hnot_self (h ▸ hq'), (Finset.mem_filter.mp hq').1⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hq, hQ5] at hc; exact hc
  -- (C) rd06_Q: for every q in Q, (rem06 filter q in e).card <= 5 - dex q!
  have hrd06_Q : ∀ q ∈ Q, (rem06.filter fun e => q ∈ e).card ≤ 5 - dex q := fun q hq => by
    rw [hrem_card_eq_nbrs q]
    set Nq := Finset.univ.filter fun w : Fin 13 => ({q, w} : Finset (Fin 13)) ∈ rem06
    -- Split Nq into Nq cap P and Nq cap Q!
    have hsplit : Nq.card = (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06).card +
        (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06).card := by
      have hu : (P.filter fun p => ({q, p} : Finset (Fin 13)) ∈ rem06) ∪ (Q.filter fun q' => ({q, q'} : Finset (Fin 13)) ∈ rem06) = Nq := by
        ext w; simp only [Nq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h, fun h => by
          rcases Finset.mem_union.mp (hQ_nbr_sub q hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) with hP | hQ
          · exact Or.inl ⟨hP, h⟩
          · exact Or.inr ⟨hQ, h⟩⟩
      rw [← hu, Finset.card_union_of_disjoint (hPQ.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    -- Notice: for EVERY q in Q, BEFORE subtracting extra blocks:
    -- (P-allowed cap Q-allowed) has size AT MOST 5!
    -- Specifically, define Allowed(q) subset P u Q of size <= 5 containing Nq AND disjoint from X.erase q for EVERY X in extra containing q?
    -- Better: Allowed(q) = AllowedP(q) u AllowedQ(q) where |Allowed(q)| <= 5, Nq subset Allowed(q),
    -- AND every X in extra with q in X hits Allowed(q) in AT LEAST ONE vertex w != q (disjoint across distinct X by linearity)!
    -- Therefore |Nq| <= |Allowed(q)| - dex(q) <= 5 - dex(q)!!
    generalize hk : qOrd.symm ⟨q, hq⟩ = k
    have hkeq : (qOrd k : Fin 13) = q := by rw [← hk]; simp
    revert hkeq; cases k using Fin.cases with
    | zero =>
      intro hkeq
      -- q = q0: AllowedQ = Q \ {q0, qOrd i1.succ, qOrd i2.succ} (size 2), AllowedP = P \ Hmd (size 3)!
      set Hmd := (Finset.univ : Finset (Fin 4)).image fun i => (eP (pi i.succ + s i) : Fin 13)
      set AllQ := Q \ {(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)}
      set AllP := P \ Hmd
      have hAllQ2 : AllQ.card = 2 := by
        have h3sub : ({(qOrd 0 : Fin 13), (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} : Finset _) ⊆ Q := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact (qOrd 0).2; exact (qOrd i1.succ).2; exact (qOrd i2.succ).2
        have hne01 : (qOrd 0 : Fin 13) ≠ (qOrd i1.succ : Fin 13) := fun h => Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
        have hne02 : (qOrd 0 : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
        have hne12 : (qOrd i1.succ : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12, hQ5]
      have hAllP3 : AllP.card = 3 := by
        have hHmd4 : Hmd.card = 4 := by
          rw [Finset.card_image_of_injective _ (fun a b h => hhmd_inj (eP.injective (Subtype.ext h))), Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.image_subset_iff.mpr fun i _ => (eP _).2), hP7, hHmd4]
      set All := AllP ∪ AllQ
      have hAll5 : All.card = 5 := by
        rw [Finset.card_union_of_disjoint (hPQ.mono Finset.sdiff_subset Finset.sdiff_subset), hAllP3, hAllQ2]
      have hNq_sub : Nq ⊆ All := fun w hw => by
        have hR := (Finset.mem_filter.mp hw).2
        rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP | hwQ
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwP, fun hH => ?_⟩)
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH; exact hQ0P_rem _ (hkeq ▸ hR) i rfl
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ, fun hm => ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h0 | h1 | h2
          · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
            rw [h0, hkeq, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
          · rw [← hkeq, h1] at hR; exact hmiss1 hR
          · rw [← hkeq, h2] at hR; exact hmiss2 hR
      -- Every X in extra with q0 in X hits AllQ (by h_avoid_i12!) in a vertex NOT in Nq, disjoint across X!
      set E0 := extra.filter fun X => q ∈ X
      have hpick : ∀ X ∈ E0, ∃ w ∈ All \ Nq, w ∈ X := fun X hX => by
        have hXex := (Finset.mem_filter.mp hX).1; have hqX := (Finset.mem_filter.mp hX).2
        have hnot := h_avoid_i12 X hXex (hqOrd0.symm ▸ hkeq ▸ hqX)
        rw [Finset.not_subset] at hnot
        obtain ⟨w, hwXQ, hw_not⟩ := hnot
        have hwX := (Finset.mem_inter.mp hwXQ).1; have hwQ := (Finset.mem_inter.mp hwXQ).2
        have hwne : w ≠ q := fun h => hw_not (by rw [h, ← hkeq, hqOrd0]; simp)
        refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ, fun hm => hw_not (hqOrd0 ▸ hm)⟩), fun hwNq => ?_⟩, hwX⟩
        exact (mem_L2_iff L hsize hlin hcov hwne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX, hwX⟩
      let f : Finset (Fin 13) → Fin 13 := fun X => if h : X ∈ E0 then Classical.choose (hpick X h) else q
      have hinj : E0.card ≤ (All \ Nq).card := Finset.card_le_card_of_injOn f (fun X hX => by rw [Finset.mem_coe] at hX ⊢; dsimp only [f]; rw [dif_pos hX]; exact (Classical.choose_spec (hpick X hX)).1)
        (fun X1 h1 X2 h2 heq => by
          rw [Finset.mem_coe] at h1 h2
          dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
          set w := Classical.choose (hpick X1 h1)
          have hwAll : w ∈ All := (Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
          have hwne : w ≠ q := fun h => by
            rw [h] at hwAll; rcases Finset.mem_union.mp hwAll with hP | hQ
            · exact hP_ne_Q _ (Finset.mem_sdiff.mp hP).1 q hq rfl
            · exact (Finset.mem_sdiff.mp hQ).2 (by rw [← hkeq]; simp)
          by_contra hne
          have h2s : ({q, w} : Finset _) ⊆ X1 ∩ X2 := fun z hz => by
            simp at hz; rw [Finset.mem_inter]; rcases hz with rfl | rfl
            · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
            · exact ⟨(Classical.choose_spec (hpick X1 h1)).2, heq ▸ (Classical.choose_spec (hpick X2 h2)).2⟩
          have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
            X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
          rw [Finset.card_pair hwne.symm] at hc; omega)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNq_sub, hAll5] at hinj
      have hle5 : Nq.card ≤ 5 := (Finset.card_le_card hNq_sub).trans (by omega)
      dsimp only [dex]; change Nq.card ≤ 5 - E0.card; omega
    | succ j =>
      intro hkeq
      -- q = qOrd j.succ! Split into j in {i1, i2} (|AllQ|=3, |AllP|<=2) vs j not in {i1, i2} (|AllQ|=4, |AllP|<=1)!
      have hne0 : q ≠ (qOrd 0 : Fin 13) := fun h => Fin.succ_ne_zero j (qOrd.injective (Subtype.ext (hkeq.trans h)))
      by_cases hj12 : j = i1 ∨ j = i2
      · -- AllQ = Q \ {q, qOrd 0} (size 3), AllP = {(eP (if tail then c0+s j else pi j.succ+s j)), (eP (if j=i1 then p1 else p2))} (size <= 2)!
        set AllQ := Q \ {q, (qOrd 0 : Fin 13)}
        have hAllQ3 : AllQ.card = 3 := by
          have h2s : ({q, (qOrd 0 : Fin 13)} : Finset _) ⊆ Q := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hq; exact (qOrd 0).2
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2s, Finset.card_pair hne0, hQ5]
        set pA : Fin 13 := if h : ∃ c0 : Fin 7, q ∈ B c0 then (eP (Classical.choose h + s j) : Fin 13) else (eP (pi j.succ + s j) : Fin 13)
        set pB : Fin 13 := (eP (if j = i1 then p1 else p2) : Fin 13)
        set AllP : Finset (Fin 13) := {pA, pB}
        have hAllP_sub : AllP ⊆ P := fun w hw => by
          simp only [AllP, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · dsimp only [pA]; split_ifs <;> exact (eP _).2
          · exact (eP _).2
        have hAllP_le2 : AllP.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        set All := AllP ∪ AllQ
        have hAll_le5 : All.card ≤ 5 := by
          calc All.card = AllP.card + AllQ.card := Finset.card_union_of_disjoint (hPQ.mono hAllP_sub Finset.sdiff_subset)
            _ ≤ 5 := by omega
        have hNq_sub : Nq ⊆ All := fun w hw => by
          have hR := (Finset.mem_filter.mp hw).2
          rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP | hwQ
          · refine Finset.mem_union_left _ ?_
            set p' := eP.symm ⟨w, hwP⟩
            have hp'eq : (eP p' : Fin 13) = w := by simp [p']
            have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hR)
            rcases hcas with h1 | ⟨h1, hji1⟩ | ⟨h1, hji2⟩ | hB'
            · have hp1' : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
              by_cases htail : ∃ c0 : Fin 7, q ∈ B c0
              · obtain ⟨c0, hc0⟩ := htail
                exact (htail_hmd_notL2 j c0 (hkeq.symm ▸ hc0) (hp1' ▸ hkeq ▸ hp'eq ▸ hR)).elim
              · simp [AllP, pA, htail, ← hp'eq, hp1']
            · have : p' = p1 := by dsimp only [p1]; rw [← hji1, ← h1, sub_add_cancel]
              simp [AllP, pB, ← hp'eq, this, hji1]
            · have : p' = p2 := by dsimp only [p2]; rw [← hji2, ← h1, sub_add_cancel]
              have hne1 : j ≠ i1 := hji2 ▸ hi12.symm
              simp [AllP, pB, ← hp'eq, this, hne1]
            · have htail : ∃ c0 : Fin 7, q ∈ B c0 := ⟨p' - s j, hkeq ▸ hB'⟩
              have hceq : p' - s j = Classical.choose htail := by
                by_contra hne
                exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩)
                  (Finset.mem_inter.mpr ⟨hkeq.symm ▸ Classical.choose_spec htail, (qOrd j.succ).2⟩)
              have : p' = Classical.choose htail + s j := by rw [← hceq, sub_add_cancel]
              simp [AllP, pA, htail, ← hp'eq, this]
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwQ, fun hm => ?_⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
            · rw [Finset.pair_comm] at hR; rcases hj12 with rfl | rfl; exact hmiss1 (hkeq ▸ hR); exact hmiss2 (hkeq ▸ hR)
        -- Every X in extra with q in X hits AllQ! (If X cap Q subset {q, q0}, then q0 in X and X cap Q subset {q0, qOrd i1.succ, qOrd i2.succ}, contradicting h_avoid_i12!)
        set Eq := extra.filter fun X => q ∈ X
        have hpick : ∀ X ∈ Eq, ∃ w ∈ All \ Nq, w ∈ X := fun X hX => by
          have hXex := (Finset.mem_filter.mp hX).1; have hqX := (Finset.mem_filter.mp hX).2
          have hex_w : ∃ w ∈ X ∩ Q, w ≠ q ∧ w ≠ (qOrd 0 : Fin 13) := by
            by_contra hno; push Not at hno
            have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hXex).2
            obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hqX, hq⟩)]; omega : 0 < ((X ∩ Q).erase q).card)
            have hyne : y ≠ q := (Finset.mem_erase.mp hy).1
            have hy0 : y = (qOrd 0 : Fin 13) := hno y (Finset.mem_of_mem_erase hy) hyne
            have hq0X : q0 ∈ X := hqOrd0 ▸ hy0 ▸ (Finset.mem_inter.mp (Finset.mem_of_mem_erase hy)).1
            refine h_avoid_i12 X hXex hq0X (fun z hz => ?_)
            by_cases hzq : z = q
            · subst hzq; rcases hj12 with rfl | rfl <;> simp [← hkeq]
            · have := hno z hz hzq; rw [this, hqOrd0]; simp
          obtain ⟨w, hwXQ, hwq, hw0⟩ := hex_w
          refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwXQ).2, by simp [hwq, hw0]⟩), fun hwNq => ?_⟩,
            (Finset.mem_inter.mp hwXQ).1⟩
          exact (mem_L2_iff L hsize hlin hcov hwq.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX, (Finset.mem_inter.mp hwXQ).1⟩
        let f : Finset (Fin 13) → Fin 13 := fun X => if h : X ∈ Eq then Classical.choose (hpick X h) else q
        have hinj : Eq.card ≤ (All \ Nq).card := Finset.card_le_card_of_injOn f (fun X hX => by rw [Finset.mem_coe] at hX ⊢; dsimp only [f]; rw [dif_pos hX]; exact (Classical.choose_spec (hpick X hX)).1)
          (fun X1 h1 X2 h2 heq => by
            rw [Finset.mem_coe] at h1 h2
            dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
            set w := Classical.choose (hpick X1 h1)
            have hwAll : w ∈ All := (Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
            have hwne : w ≠ q := fun h => by
              rw [h] at hwAll; rcases Finset.mem_union.mp hwAll with hP | hQ
              · exact hP_ne_Q _ (hAllP_sub hP) q hq rfl
              · exact (Finset.mem_sdiff.mp hQ).2 (by simp)
            by_contra hne
            have h2s : ({q, w} : Finset _) ⊆ X1 ∩ X2 := fun z hz => by
              simp at hz; rw [Finset.mem_inter]; rcases hz with rfl | rfl
              · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
              · exact ⟨(Classical.choose_spec (hpick X1 h1)).2, heq ▸ (Classical.choose_spec (hpick X2 h2)).2⟩
            have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
              X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
            rw [Finset.card_pair hwne.symm] at hc; omega)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNq_sub] at hinj
        have hle5 : Nq.card ≤ All.card := Finset.card_le_card hNq_sub
        dsimp only [dex]; change Nq.card ≤ 5 - Eq.card; omega
      · -- j not in {i1, i2}: AllQ = Q.erase q (size 4), AllP = {pA} (size 1) => |All| = 5!
        push Not at hj12
        set AllQ := Q.erase q
        have hAllQ4 : AllQ.card = 4 := by rw [Finset.card_erase_of_mem hq, hQ5]
        set pA : Fin 13 := if h : ∃ c0 : Fin 7, q ∈ B c0 then (eP (Classical.choose h + s j) : Fin 13) else (eP (pi j.succ + s j) : Fin 13)
        set AllP : Finset (Fin 13) := {pA}
        have hAllP_sub : AllP ⊆ P := fun w hw => by
          rw [Finset.mem_singleton] at hw; subst hw; dsimp only [pA]; split_ifs <;> exact (eP _).2
        set All := AllP ∪ AllQ
        have hAll5 : All.card = 5 := by
          rw [Finset.card_union_of_disjoint (hPQ.mono hAllP_sub (Finset.erase_subset _ _)), Finset.card_singleton, hAllQ4]
        have hNq_sub : Nq ⊆ All := fun w hw => by
          have hR := (Finset.mem_filter.mp hw).2
          rcases Finset.mem_union.mp (hQ_nbr_sub q hq hw) with hwP | hwQ
          · refine Finset.mem_union_left _ ?_
            set p' := eP.symm ⟨w, hwP⟩
            have hp'eq : (eP p' : Fin 13) = w := by simp [p']
            have hcas := hQP_rem_cases j p' (hkeq ▸ hp'eq ▸ hR)
            rcases hcas with h1 | ⟨_, hji1⟩ | ⟨_, hji2⟩ | hB'
            · have hp1' : p' = pi j.succ + s j := by rw [← h1, sub_add_cancel]
              by_cases htail : ∃ c0 : Fin 7, q ∈ B c0
              · obtain ⟨c0, hc0⟩ := htail
                exact (htail_hmd_notL2 j c0 (hkeq.symm ▸ hc0) (hp1' ▸ hkeq ▸ hp'eq ▸ hR)).elim
              · simp [AllP, pA, htail, ← hp'eq, hp1']
            · exact (hj12.1 hji1).elim
            · exact (hj12.2 hji2).elim
            · have htail : ∃ c0 : Fin 7, q ∈ B c0 := ⟨p' - s j, hkeq ▸ hB'⟩
              have hceq : p' - s j = Classical.choose htail := by
                by_contra hne
                exact Finset.disjoint_left.mp (hBQ _ _ hne) (Finset.mem_inter.mpr ⟨hB', (qOrd j.succ).2⟩)
                  (Finset.mem_inter.mpr ⟨hkeq.symm ▸ Classical.choose_spec htail, (qOrd j.succ).2⟩)
              have : p' = Classical.choose htail + s j := by rw [← hceq, sub_add_cancel]
              simp [AllP, pA, htail, ← hp'eq, this]
          · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => ?_, hwQ⟩)
            subst h; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
        set Eq := extra.filter fun X => q ∈ X
        have hpick : ∀ X ∈ Eq, ∃ w ∈ All \ Nq, w ∈ X := fun X hX => by
          have hXex := (Finset.mem_filter.mp hX).1; have hqX := (Finset.mem_filter.mp hX).2
          have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hXex).2
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hqX, hq⟩)]; omega : 0 < ((X ∩ Q).erase q).card)
          have hwne : w ≠ q := (Finset.mem_erase.mp hw).1
          have hwXQ := Finset.mem_of_mem_erase hw
          refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwne, (Finset.mem_inter.mp hwXQ).2⟩), fun hwNq => ?_⟩,
            (Finset.mem_inter.mp hwXQ).1⟩
          exact (mem_L2_iff L hsize hlin hcov hwne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwNq).2).1 X (Finset.mem_sdiff.mp hXex).1 ⟨hqX, (Finset.mem_inter.mp hwXQ).1⟩
        let f : Finset (Fin 13) → Fin 13 := fun X => if h : X ∈ Eq then Classical.choose (hpick X h) else q
        have hinj : Eq.card ≤ (All \ Nq).card := Finset.card_le_card_of_injOn f (fun X hX => by rw [Finset.mem_coe] at hX ⊢; dsimp only [f]; rw [dif_pos hX]; exact (Classical.choose_spec (hpick X hX)).1)
          (fun X1 h1 X2 h2 heq => by
            rw [Finset.mem_coe] at h1 h2
            dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
            set w := Classical.choose (hpick X1 h1)
            have hwAll : w ∈ All := (Finset.mem_sdiff.mp (Classical.choose_spec (hpick X1 h1)).1).1
            have hwne : w ≠ q := fun h => by
              rw [h] at hwAll; rcases Finset.mem_union.mp hwAll with hP | hQ
              · exact hP_ne_Q _ (hAllP_sub hP) q hq rfl
              · exact (Finset.mem_erase.mp hQ).1 rfl
            by_contra hne
            have h2s : ({q, w} : Finset _) ⊆ X1 ∩ X2 := fun z hz => by
              simp at hz; rw [Finset.mem_inter]; rcases hz with rfl | rfl
              · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
              · exact ⟨(Classical.choose_spec (hpick X1 h1)).2, heq ▸ (Classical.choose_spec (hpick X2 h2)).2⟩
            have hc := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1
              X2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1 hne)
            rw [Finset.card_pair hwne.symm] at hc; omega)
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNq_sub, hAll5] at hinj
        have hle5 : Nq.card ≤ 5 := (Finset.card_le_card hNq_sub).trans (by omega)
        dsimp only [dex]; change Nq.card ≤ 5 - Eq.card; omega
  -- (D) P-degree in rem06[W] and exc : Fin 13 -> Nat with sum_{p in P} exc p <= Etot!
  -- For p : Fin 7, define exc(eP p) = #{j : Fin 4 | qOrd j.succ ∈ B (p - s j)}!
  let excP (p : Fin 7) : ℕ := (Finset.univ.filter fun j : Fin 4 => (qOrd j.succ : Fin 13) ∈ B (p - s j)).card
  let exc (v : Fin 13) : ℕ := if h : v ∈ P then excP (eP.symm ⟨v, h⟩) else 0
  have hexc_sum : ∑ v ∈ P, exc v ≤ Etot := by
    have h1 : ∑ v ∈ P, exc v = ∑ p : Fin 7, excP p := by
      refine Finset.sum_bij (fun v hv => eP.symm ⟨v, hv⟩) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => congrArg Subtype.val (eP.symm.injective h))
        (fun p _ => ⟨(eP p : Fin 13), (eP p).2, by simp⟩) (fun v hv => by simp [exc, hv])
    rw [h1]
    calc ∑ p : Fin 7, excP p
        = ∑ p : Fin 7, ∑ j : Fin 4, (if (qOrd j.succ : Fin 13) ∈ B (p - s j) then 1 else 0) :=
            Finset.sum_congr rfl fun p _ => by rw [← Finset.card_filter]
      _ = ∑ j : Fin 4, ∑ p : Fin 7, (if (qOrd j.succ : Fin 13) ∈ B (p - s j) then 1 else 0) := Finset.sum_comm
      _ = ∑ j : Fin 4, (Finset.univ.filter fun c : Fin 7 => (qOrd j.succ : Fin 13) ∈ B c).card :=
            Finset.sum_congr rfl fun j _ => by
              rw [← Finset.card_filter]
              exact Finset.card_bij (fun p _ => p - s j) (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
                (fun a _ b _ h => by rw [← sub_add_cancel a (s j), h, sub_add_cancel])
                (fun c hc => ⟨c + s j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [add_sub_cancel_right]; exact (Finset.mem_filter.mp hc).2⟩, add_sub_cancel_right c (s j)⟩)
      _ ≤ ∑ j : Fin 4, (if (qOrd j.succ : Fin 13) ∈ tailQ then 1 else 0) :=
            Finset.sum_le_sum fun j _ => by
              split_ifs with hT
              · have hle1 : (Finset.univ.filter fun c : Fin 7 => (qOrd j.succ : Fin 13) ∈ B c).card ≤ 1 :=
                  Finset.card_le_one.mpr fun c1' h1 c2' h2 => by
                    by_contra hne
                    exact Finset.disjoint_left.mp (hBQ c1' c2' hne)
                      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (qOrd j.succ).2⟩)
                      (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h2).2, (qOrd j.succ).2⟩)
                exact hle1
              · have hemp : (Finset.univ.filter fun c : Fin 7 => (qOrd j.succ : Fin 13) ∈ B c) = ∅ :=
                  Finset.eq_empty_iff_forall_notMem.mpr fun c hc =>
                    hT (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hc).2, (qOrd j.succ).2⟩⟩)
                rw [hemp, Finset.card_empty]
      _ ≤ tailQ.card := by
            rw [← Finset.card_filter]
            exact Finset.card_le_card_of_injOn (fun j => (qOrd j.succ : Fin 13))
              (fun j hj => by rw [Finset.mem_coe] at hj ⊢; exact (Finset.mem_filter.mp hj).2)
              (fun a _ b _ h => Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
      _ = Etot := htail_card
  have hP_remW : ∀ p : Fin 7, (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card ≤
      (if p = p1 ∨ p = p2 then 2 else 1) + exc (eP p) := fun p => by
    have hexc_eq : exc (eP p) = excP p := by simp [exc]
    rw [hexc_eq]
    -- Every edge e in rem06 containing eP p and avoiding u must be {q, eP p} for some q in Q!
    have hcard_eq : (rem06.filter fun e => (eP p : Fin 13) ∈ e ∧ u ∉ e).card =
        (Finset.univ.filter fun k : Fin 5 => ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06).card := by
      refine Finset.card_bij (fun e he => qOrd.symm ⟨(e.erase (eP p : Fin 13)).min' (by
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2.1, h2]; omega), by
        have hR := (Finset.mem_filter.mp he).1; have hp_in := (Finset.mem_filter.mp he).2.1; have hu_not := (Finset.mem_filter.mp he).2.2
        have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
        have h1c : (e.erase (eP p : Fin 13)).card = 1 := by rw [Finset.card_erase_of_mem hp_in, h2]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
        have hmin : (e.erase (eP p : Fin 13)).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
        rw [hmin]
        have heeq : e = {w, (eP p : Fin 13)} := by rw [← Finset.insert_erase hp_in, hw, Finset.pair_comm]
        have hwu : w ≠ u := fun h => hu_not (by rw [heeq, h]; simp)
        have hwW : w ∈ P ∪ Q := by
          by_contra hnotW
          have hcardW : (P ∪ Q).card = 12 := by rw [Finset.card_union_of_disjoint hPQ, hP7, hQ5]
          have hc := Finset.card_le_card (Finset.subset_univ (insert u (insert w (P ∪ Q))))
          have hu_notIns : u ∉ insert w (P ∪ Q) := fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2; exact hwu h1.symm; exact hu_notW (hW.symm ▸ h2)
          rw [Finset.card_insert_of_notMem hu_notIns,
            Finset.card_insert_of_notMem hnotW, hcardW, Finset.card_univ, Fintype.card_fin] at hc; omega
        rcases Finset.mem_union.mp hwW with hwP | hwQ
        · exact (not_mem_L2_of_mem_P L hsize hlin hcov hBL3 hBP hwP (eP p).2 (heeq ▸ (Finset.mem_sdiff.mp hR).1)).elim
        · exact hwQ⟩) ?_ ?_ ?_
      · intro e he
        have hR := (Finset.mem_filter.mp he).1; have hp_in := (Finset.mem_filter.mp he).2.1
        have h1c : (e.erase (eP p : Fin 13)).card = 1 := by
          rw [Finset.card_erase_of_mem hp_in, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
        have hmin : (e.erase (eP p : Fin 13)).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
        have heeq : e = {w, (eP p : Fin 13)} := by rw [← Finset.insert_erase hp_in, hw, Finset.pair_comm]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [hmin, ← heeq] using hR
      · intro e1 h1 e2 h2 heq
        have h1p := (Finset.mem_filter.mp h1).2.1; have h2p := (Finset.mem_filter.mp h2).2.1
        have h1c : (e1.erase (eP p : Fin 13)).card = 1 := by
          rw [Finset.card_erase_of_mem h1p, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).2]
        have h2c : (e2.erase (eP p : Fin 13)).card = 1 := by
          rw [Finset.card_erase_of_mem h2p, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).2]
        obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp h1c; obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp h2c
        have hval := congrArg (fun k => (qOrd k : Fin 13)) heq
        simp only [Equiv.apply_symm_apply] at hval
        have hm1 : (e1.erase (eP p : Fin 13)).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
        have hm2 : (e2.erase (eP p : Fin 13)).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
        rw [hm1, hm2] at hval; subst hval
        rw [← Finset.insert_erase h1p, hw1, ← Finset.insert_erase h2p, hw2]
      · intro k hk
        have hR := (Finset.mem_filter.mp hk).2
        refine ⟨{(qOrd k : Fin 13), (eP p : Fin 13)}, Finset.mem_filter.mpr ⟨hR, by simp, fun hu => ?_⟩, ?_⟩
        · simp at hu; rcases hu with h | h
          · exact hu_ne _ (Finset.mem_union_right _ (qOrd k).2) h
          · exact hu_ne _ (Finset.mem_union_left _ (eP p).2) h
        · have her : ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)).erase (eP p : Fin 13) = {(qOrd k : Fin 13)} := by
            ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ (hP_ne_Q _ (eP p).2 _ (qOrd k).2).symm, Or.inl h⟩⟩
          apply qOrd.injective; apply Subtype.ext; simp [her]
    rw [hcard_eq]
    -- Count k in Fin 5 with {qOrd k, eP p} in rem06!
    -- k = 0: only if p ∉ {pi j.succ + s j | j : Fin 4}!
    -- k = j.succ: by hQP_rem_cases, either p = pi j.succ + s j (UNIQUE j, MUTUALLY EXCLUSIVE with k = 0!!),
    --   OR (p = p1 ∧ j = i1) OR (p = p2 ∧ j = i2) (ONLY if p = p1 or p = p2, at most 1 since p1 != p2!),
    --   OR qOrd j.succ ∈ B (p - s j) (counted by excP p!!)!
    set S5 := Finset.univ.filter fun k : Fin 5 => ({(qOrd k : Fin 13), (eP p : Fin 13)} : Finset (Fin 13)) ∈ rem06
    set Shmd := Finset.univ.filter fun k : Fin 5 => k = 0 ∨ ∃ j : Fin 4, k = j.succ ∧ p = pi j.succ + s j
    -- Shmd ∩ S5 has card <= 1! (If 0 in S5 then no j has p = pi j.succ + s j by hQ0P_rem; if j1.succ, j2.succ in Shmd then j1 = j2 by hhmd_inj!)
    have hShmd_le1 : (S5 ∩ Shmd).card ≤ 1 := Finset.card_le_one.mpr fun k1 h1 k2 h2 => by
      have h1S := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
      have h2S := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
      have h1H := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
      have h2H := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
      rcases h1H with rfl | ⟨j1, rfl, hp1⟩ <;> rcases h2H with rfl | ⟨j2, rfl, hp2⟩
      · rfl
      · exact (hQ0P_rem p h1S j2 hp2).elim
      · exact (hQ0P_rem p h2S j1 hp1).elim
      · exact congrArg Fin.succ (hhmd_inj (hp1.symm.trans hp2))
    set Sp12 := if p = p1 then ({i1.succ} : Finset (Fin 5)) else if p = p2 then {i2.succ} else ∅
    have hSp12_le : Sp12.card ≤ if p = p1 ∨ p = p2 then 1 else 0 := by
      by_cases hp1 : p = p1
      · simp only [Sp12, if_pos hp1, if_pos (Or.inl hp1), Finset.card_singleton, le_refl]
      · by_cases hp2 : p = p2
        · simp only [Sp12, if_neg hp1, if_pos hp2, if_pos (Or.inr hp2), Finset.card_singleton, le_refl]
        · simp only [Sp12, if_neg hp1, if_neg hp2, if_neg (not_or.mpr ⟨hp1, hp2⟩), Finset.card_empty, le_refl]
    set Sexc := (Finset.univ.filter fun j : Fin 4 => (qOrd j.succ : Fin 13) ∈ B (p - s j)).image Fin.succ
    have hSexc_eq : Sexc.card = excP p := Finset.card_image_of_injective _ (Fin.succ_injective _)
    have hcov5 : S5 ⊆ (S5 ∩ Shmd) ∪ (Sp12 ∪ Sexc) := fun k hk => by
      have hkR := (Finset.mem_filter.mp hk).2
      cases k using Fin.cases with
      | zero => exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
      | succ j =>
        rcases hQP_rem_cases j p hkR with h1 | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | hB'
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨j, rfl, by rw [← h1, sub_add_cancel]⟩⟩⟩)
        · have hp1' : p = p1 := by dsimp only [p1]; rw [← h1, sub_add_cancel]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (by dsimp only [Sp12]; rw [if_pos hp1']; simp))
        · have hp2' : p = p2 := by dsimp only [p2]; rw [← h1, sub_add_cancel]
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (by dsimp only [Sp12]; rw [if_neg (hp2' ▸ hp12_raw.symm), if_pos hp2']; simp))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩, rfl⟩))
    have hc := (Finset.card_le_card hcov5).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    split_ifs at hSp12_le ⊢ <;> omega
  -- (E) Total P-degree in rem06: <= 2 + Etot!
  have hrd06_P : ∀ v ∈ P, (rem06.filter fun e => v ∈ e).card ≤ 2 + Etot := fun v hvP => by
    let p := eP.symm ⟨v, hvP⟩
    have hpeq : (eP p : Fin 13) = v := by simp [p]
    have hsplit : (rem06.filter fun e => v ∈ e).card =
        (rem06.filter fun e => v ∈ e ∧ u ∈ e).card + (rem06.filter fun e => v ∈ e ∧ u ∉ e).card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := rem06.filter fun e => v ∈ e) (p := fun e => u ∈ e)
      rw [Finset.filter_filter, Finset.filter_filter] at h1; exact h1.symm
    have hexc_le : exc v ≤ Etot := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hvP).trans hexc_sum
    have hWbound := hP_remW p; rw [hpeq] at hWbound
    by_cases hp12 : p = p1 ∨ p = p2
    · -- {u, v} is in used06, so 0 edges with u ∈ e!
      have h0 : (rem06.filter fun e => v ∈ e ∧ u ∈ e).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he
        obtain ⟨hR, hv_in, hu_in⟩ := Finset.mem_filter.mp he
        have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
        have huv : u ≠ v := hu_ne v (Finset.mem_union_left _ hvP)
        have heeq : e = {u, v} := (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hu_in; exact hv_in)
          (by rw [Finset.card_pair huv, he2])).symm
        rw [heeq] at hR
        rcases hp12 with hp1 | hp2
        · exact (Finset.mem_sdiff.mp hR).2 (hpeq ▸ hp1.symm ▸ hu_p1_used)
        · exact (Finset.mem_sdiff.mp hR).2 (hpeq ▸ hp2.symm ▸ hu_p2_used)
      rw [if_pos hp12] at hWbound; omega
    · -- At most 1 edge with u ∈ e (namely {u, v})!
      have h1 : (rem06.filter fun e => v ∈ e ∧ u ∈ e).card ≤ 1 := by
        have hsub : (rem06.filter fun e => v ∈ e ∧ u ∈ e) ⊆ {{u, v}} := fun e he => by
          obtain ⟨hR, hv_in, hu_in⟩ := Finset.mem_filter.mp he
          have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).2
          have huv : u ≠ v := hu_ne v (Finset.mem_union_left _ hvP)
          rw [Finset.mem_singleton]
          exact (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hu_in; exact hv_in)
            (by rw [Finset.card_pair huv, he2])).symm
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [if_neg hp12] at hWbound; omega
  exact ⟨hu_Q_used, hu_p1_used, hu_p2_used, hu_otherP_rem, hmiss1, hmiss2,
    fun X hX hm => hqOrd0.symm ▸ h_avoid_i12 X hX (hqOrd0 ▸ hm), hrd06_Q, hrd06_P, ⟨exc, hexc_sum, hP_remW⟩, hRP06, hRQ06⟩

-- Helper: convert color_of_match_absorb_fournier degree expression to (rem.filter (v in e)).card!
private lemma card_sdiff_filter_eq (L : Finset (Finset (Fin 13))) (U : Finset (Finset (Fin 13))) (v : Fin 13) :
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ U).card =
    (((L.filter fun e => e.card = 2) \ U).filter fun e => v ∈ e).card := by
  congr 1; ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto

-- Helper: a bipartite 2-core B of size <= 5 where every vertex has deg_B >= 2 must have a 4-cycle (a - b - c - d - a)!
private lemma exists_c4_of_bipartite_2core (E : Finset (Finset (Fin 13)))
    (B : Finset (Fin 13)) (hB5 : B.card ≤ 5) (hBne : B.Nonempty)
    (col : Fin 13 → Fin 2)
    (hproper : ∀ e ∈ E, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → col x ≠ col y)
    (hE2 : ∀ e ∈ E, e.card = 2)
    (hdeg2 : ∀ x ∈ B, 2 ≤ (E.filter fun e => x ∈ e ∧ e ⊆ B).card) :
    ∃ a b c d : Fin 13, a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ d ∈ B ∧
      a ≠ c ∧ b ≠ d ∧
      col a = 0 ∧ col c = 0 ∧ col b = 1 ∧ col d = 1 ∧
      ({a, b} : Finset (Fin 13)) ∈ E ∧ ({b, c} : Finset (Fin 13)) ∈ E ∧
      ({c, d} : Finset (Fin 13)) ∈ E ∧ ({d, a} : Finset (Fin 13)) ∈ E := by
  set B0 := B.filter fun x => col x = 0
  set B1 := B.filter fun x => col x = 1
  have hB01_dj : Disjoint B0 B1 := Finset.disjoint_left.mpr fun x h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hB01_u : B0 ∪ B1 = B := by
    ext x; simp only [B0, B1, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun h => by
      generalize col x = cx; fin_cases cx; exact Or.inl ⟨h, rfl⟩; exact Or.inr ⟨h, rfl⟩⟩
  have hcard01 : B0.card + B1.card = B.card := by rw [← Finset.card_union_of_disjoint hB01_dj, hB01_u]
  -- Every x in B has >= 2 neighbors in B of opposite color!
  have hnbrs : ∀ x ∈ B, 2 ≤ (B.filter fun y => ({x, y} : Finset (Fin 13)) ∈ E ∧ col y ≠ col x).card := fun x hx => by
    set Inc := E.filter fun e => x ∈ e ∧ e ⊆ B
    have hpick : ∀ e ∈ Inc, ∃ y ∈ B, e = {x, y} ∧ col y ≠ col x := fun e he => by
      obtain ⟨heE, hx_in, heB⟩ := Finset.mem_filter.mp he
      have h1 : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx_in, hE2 e heE]
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
      have hy_in : y ∈ e := Finset.mem_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
      have hyx : y ≠ x := Finset.ne_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
      exact ⟨y, heB hy_in, (Finset.insert_erase hx_in).symm.trans (by rw [hy]), hproper e heE y hy_in x hx_in hyx⟩
    let g : Finset (Fin 13) → Fin 13 := fun e => if h : e ∈ Inc then Classical.choose (hpick e h) else x
    have hc : Inc.card ≤ (B.filter fun y => ({x, y} : Finset (Fin 13)) ∈ E ∧ col y ≠ col x).card := Finset.card_le_card_of_injOn g (fun e he => by
      rw [Finset.mem_coe] at he ⊢
      dsimp only [g]; rw [dif_pos he]
      obtain ⟨hyB, heeq, hcol⟩ := Classical.choose_spec (hpick e he)
      exact Finset.mem_filter.mpr ⟨hyB, heeq ▸ (Finset.mem_filter.mp he).1, hcol⟩)
      (fun e1 h1 e2 h2 heq => by
        rw [Finset.mem_coe] at h1 h2
        dsimp only [g] at heq; rw [dif_pos h1, dif_pos h2] at heq
        have h1' := (Classical.choose_spec (hpick e1 h1)).2.1
        have h2' := (Classical.choose_spec (hpick e2 h2)).2.1
        rw [h1', h2', heq])
    exact (hdeg2 x hx).trans hc
  have hB0_nbrs : ∀ x ∈ B0, 2 ≤ (B1.filter fun y => ({x, y} : Finset (Fin 13)) ∈ E).card := fun x hx => by
    have h2 := hnbrs x (Finset.mem_filter.mp hx).1
    have hcx : col x = 0 := (Finset.mem_filter.mp hx).2
    refine h2.trans (Finset.card_le_card fun y hy => ?_)
    obtain ⟨hyB, he, hcy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyB, by generalize col y = cy at *; fin_cases cy; omega; rfl⟩, he⟩
  have hB1_nbrs : ∀ y ∈ B1, 2 ≤ (B0.filter fun x => ({x, y} : Finset (Fin 13)) ∈ E).card := fun y hy => by
    have h2 := hnbrs y (Finset.mem_filter.mp hy).1
    have hcy : col y = 1 := (Finset.mem_filter.mp hy).2
    refine h2.trans (Finset.card_le_card fun x hx => ?_)
    obtain ⟨hxB, he, hcx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxB, by generalize col x = cx at *; fin_cases cx; rfl; omega⟩, Finset.pair_comm y x ▸ he⟩
  have hB0_ge2 : 2 ≤ B0.card := by
    obtain ⟨v, hv⟩ := hBne
    generalize hcv : col v = cv
    fin_cases cv
    · have hv0 : v ∈ B0 := Finset.mem_filter.mpr ⟨hv, hcv⟩
      have h1 : 2 ≤ B1.card := (hB0_nbrs v hv0).trans (Finset.card_le_card (Finset.filter_subset _ _))
      obtain ⟨w, hw1⟩ := Finset.card_pos.mp (by omega : 0 < B1.card)
      exact (hB1_nbrs w hw1).trans (Finset.card_le_card (Finset.filter_subset _ _))
    · exact (hB1_nbrs v (Finset.mem_filter.mpr ⟨hv, hcv⟩)).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hB1_ge2 : 2 ≤ B1.card := by
    obtain ⟨v, hv0⟩ := Finset.card_pos.mp (by omega : 0 < B0.card)
    exact (hB0_nbrs v hv0).trans (Finset.card_le_card (Finset.filter_subset _ _))
  -- Since B0.card + B1.card <= 5 and both >= 2, either B0.card = 2 or B1.card = 2!
  have h2or : B0.card = 2 ∨ B1.card = 2 := by omega
  rcases h2or with h0_2 | h1_2
  · obtain ⟨a, c, hac, hB0eq⟩ := Finset.card_eq_two.mp h0_2
    obtain ⟨b, hb1, d, hd1, hbd⟩ := Finset.one_lt_card.mp (by omega : 1 < B1.card)
    have ha0 : a ∈ B0 := hB0eq ▸ (by simp : a ∈ ({a, c} : Finset (Fin 13)))
    have hc0 : c ∈ B0 := hB0eq ▸ (by simp : c ∈ ({a, c} : Finset (Fin 13)))
    have hall : ∀ y ∈ B1, ({a, y} : Finset (Fin 13)) ∈ E ∧ ({c, y} : Finset (Fin 13)) ∈ E := fun y hy => by
      have heq : B0.filter (fun x => ({x, y} : Finset (Fin 13)) ∈ E) = B0 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have := hB1_nbrs y hy; omega)
      exact ⟨by rw [← heq] at ha0; exact (Finset.mem_filter.mp ha0).2, by rw [← heq] at hc0; exact (Finset.mem_filter.mp hc0).2⟩
    exact ⟨a, b, c, d, (Finset.mem_filter.mp ha0).1, (Finset.mem_filter.mp hb1).1,
      (Finset.mem_filter.mp hc0).1, (Finset.mem_filter.mp hd1).1, hac, hbd,
      (Finset.mem_filter.mp ha0).2, (Finset.mem_filter.mp hc0).2,
      (Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hd1).2,
      (hall b hb1).1, Finset.pair_comm c b ▸ (hall b hb1).2,
      (hall d hd1).2, Finset.pair_comm a d ▸ (hall d hd1).1⟩
  · obtain ⟨b, d, hbd, hB1eq⟩ := Finset.card_eq_two.mp h1_2
    obtain ⟨a, ha0, c, hc0, hac⟩ := Finset.one_lt_card.mp (by omega : 1 < B0.card)
    have hb1 : b ∈ B1 := hB1eq ▸ (by simp : b ∈ ({b, d} : Finset (Fin 13)))
    have hd1 : d ∈ B1 := hB1eq ▸ (by simp : d ∈ ({b, d} : Finset (Fin 13)))
    have hall : ∀ x ∈ B0, ({x, b} : Finset (Fin 13)) ∈ E ∧ ({x, d} : Finset (Fin 13)) ∈ E := fun x hx => by
      have heq : B1.filter (fun y => ({x, y} : Finset (Fin 13)) ∈ E) = B1 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have := hB0_nbrs x hx; omega)
      exact ⟨by rw [← heq] at hb1; exact (Finset.mem_filter.mp hb1).2, by rw [← heq] at hd1; exact (Finset.mem_filter.mp hd1).2⟩
    exact ⟨a, b, c, d, (Finset.mem_filter.mp ha0).1, (Finset.mem_filter.mp hb1).1,
      (Finset.mem_filter.mp hc0).1, (Finset.mem_filter.mp hd1).1, hac, hbd,
      (Finset.mem_filter.mp ha0).2, (Finset.mem_filter.mp hc0).2,
      (Finset.mem_filter.mp hb1).2, (Finset.mem_filter.mp hd1).2,
      (hall a ha0).1, Finset.pair_comm c b ▸ (hall c hc0).1,
      (hall c hc0).2, Finset.pair_comm a d ▸ (hall a ha0).2⟩

-- Main Theorem for P13.H3.R1.H2.R1.H1: Fano core + extra 2-colorable => 13-edge-colorable!
set_option maxHeartbeats 16000000 in
theorem solve_H2_R1_H1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro L hsize hlin hcov h55 hle5 hW12 u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost _ h2col
  set L3s := L.filter fun b => 3 ≤ b.card
  set L2s := L.filter fun e => e.card = 2
  set K := Finset.univ.image B
  set extra := L3s \ K
  set Etot := ∑ c : Fin 7, (B c ∩ Q).card
  have hEtot_le3 : Etot ≤ 3 := by omega
  have hu_ne : ∀ w ∈ P ∪ Q, u ≠ w := fun w hw h => hu_notW (h ▸ hW.symm ▸ hw)
  have hP_ne_Q : ∀ p ∈ P, ∀ q ∈ Q, p ≠ q := fun p hp q hq h => Finset.disjoint_left.mp hPQ hp (h ▸ hq)
  have hW_all : ∀ v : Fin 13, v = u ∨ v ∈ P ∨ v ∈ Q := fun v => by
    by_cases hvu : v = u
    · exact Or.inl hvu
    · right
      have hcardW : (P ∪ Q).card = 12 := by rw [Finset.card_union_of_disjoint hPQ, hP7, hQ5]
      by_contra hnot
      have hnotPQ : v ∉ P ∪ Q := fun hm => by rcases Finset.mem_union.mp hm with h | h; exact hnot (Or.inl h); exact hnot (Or.inr h)
      have hc := Finset.card_le_card (Finset.subset_univ (insert u (insert v (P ∪ Q))))
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_union, not_or]; exact ⟨Ne.symm hvu, fun h => hu_notW (hW.symm ▸ Finset.mem_union_left _ h), fun h => hu_notW (hW.symm ▸ Finset.mem_union_right _ h)⟩),
        Finset.card_insert_of_notMem hnotPQ, hcardW, Finset.card_univ, Fintype.card_fin] at hc; omega
  -- Apply exists_fano_N06!
  obtain ⟨qOrd, i1, i2, p1, p2, N06, hi12, hp12, hN06_sub, hN06_disjB, hN06_match, hN06_disjC,
    hu_Q_used, hu_p1_used, hu_p2_used, hu_otherP_rem, hmiss1, hmiss2, havoid0, hrd06_Q, hrd06_P,
    ⟨exc, hexc_sum, hP_remW⟩, hRP06, hRQ06⟩ :=
    exists_fano_N06 L hsize hlin hcov u P Q eP B hu_notW hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost
  set used06 := Finset.univ.biUnion N06
  set rem06 := L2s \ used06
  change ∀ q ∈ Q, (rem06.filter fun e => q ∈ e).card ≤ 5 - (extra.filter fun X => q ∈ X).card at hrd06_Q
  change ∀ p ∈ P, (rem06.filter fun e => p ∈ e).card ≤ 2 + Etot at hrd06_P
  -- Exact u-degree in rem06 is 5 (ONLY {u, eP p} for p not in {p1, p2})!
  have hrem06_u_eq : (rem06.filter fun e => u ∈ e) =
      ((Finset.univ \ ({p1, p2} : Finset (Fin 7))).image fun p : Fin 7 => ({u, (eP p : Fin 13)} : Finset (Fin 13))) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨heR, hu_in⟩
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2
      have h1c : (e.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu_in, he2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
      have heeq : e = {u, w} := (Finset.insert_erase hu_in).symm.trans (by rw [hw])
      have hwu : w ≠ u := Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self w)
      rcases hW_all w with rfl | hwP | hwQ
      · exact (hwu rfl).elim
      · let p := eP.symm ⟨w, hwP⟩
        have hpeq : (eP p : Fin 13) = w := by simp [p]
        refine ⟨p, ?_, by rw [hpeq, heeq]⟩
        rintro (rfl | rfl)
        · exact (Finset.mem_sdiff.mp heR).2 (by rw [heeq, ← hpeq]; exact hu_p1_used)
        · exact (Finset.mem_sdiff.mp heR).2 (by rw [heeq, ← hpeq]; exact hu_p2_used)
      · exact ((Finset.mem_sdiff.mp heR).2 (heeq ▸ hu_Q_used w hwQ)).elim
    · rintro ⟨p, hnot, rfl⟩
      push Not at hnot
      exact ⟨hu_otherP_rem p hnot.1 hnot.2, by simp⟩
  have hrd06_u : (rem06.filter fun e => u ∈ e).card = 5 := by
    rw [hrem06_u_eq, Finset.card_image_of_injective _ (fun a b h => by
      have hm : (eP a : Fin 13) ∈ ({u, (eP b : Fin 13)} : Finset (Fin 13)) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact (hu_ne _ (Finset.mem_union_left _ (eP a).2) h1.symm).elim
      · exact eP.injective (Subtype.ext h2)),
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, Finset.card_pair hp12]
  -- Helper: any B' in K has a unique c : Fin 7 with B c = B'!
  have hK_idx : ∀ A ∈ K, ∃ c : Fin 7, B c = A := fun A hA => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hA; exact ⟨c, rfl⟩
  -- Helper: cost of each extra block is >= 2!
  have hcost_ex_ge2 : ∀ X ∈ extra, 2 ≤ X.card * (X.card - 1) / 2 - 1 := fun X hX => by
    have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2
    have h6 : 6 ≤ X.card * (X.card - 1) := le_trans (by decide : 6 ≤ 3 * 2) (Nat.mul_le_mul h3 (by omega))
    omega
  -- Helper: pairwise disjoint subset of extra has card <= 2 (since each hits >= 2 of Q, |Q|=5)!
  have hdisj_ex_le2 : ∀ F ⊆ extra, (∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → Disjoint X Y) → F.card ≤ 2 := fun F hFsub hFdj => by
    have hbi_sub : F.biUnion (fun X => X ∩ Q) ⊆ Q := Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
    have hbi_dj : (F : Set (Finset (Fin 13))).PairwiseDisjoint (fun X => X ∩ Q) := fun X hX Y hY hne =>
      (hFdj X hX Y hY hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hc := Finset.card_le_card hbi_sub
    rw [Finset.card_biUnion hbi_dj, hQ5] at hc
    have h2F : 2 * F.card ≤ ∑ X ∈ F, (X ∩ Q).card := by
      calc 2 * F.card = ∑ _X ∈ F, 2 := by simp [mul_comm]
        _ ≤ ∑ X ∈ F, (X ∩ Q).card := Finset.sum_le_sum fun X hX => (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hFsub hX)).2
    omega
  -- =========================================================================
  -- CASE 0: extra = empty (k = 7, D = 6, T_6 = empty!)
  -- =========================================================================
  by_cases hex0 : extra = ∅
  · let c7 : ↑L3s → Fin 7 := fun A =>
      Classical.choose (hK_idx A.1 (by by_contra hnot; have : A.1 ∈ extra := Finset.mem_sdiff.mpr ⟨A.2, hnot⟩; rw [hex0] at this; simp at this))
    have hc7_eq : ∀ A : ↑L3s, B (c7 A) = A.1 := fun A =>
      Classical.choose_spec (hK_idx A.1 (by by_contra hnot; have : A.1 ∈ extra := Finset.mem_sdiff.mpr ⟨A.2, hnot⟩; rw [hex0] at this; simp at this))
    refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 7 c7 N06
      (fun A₁ A₂ hne _ heq => hne (Subtype.ext ((hc7_eq A₁).symm.trans (heq ▸ hc7_eq A₂))))
      hN06_match
      (fun A e he => (hN06_disjB (c7 A) e he).symm |> fun hd => by rwa [hc7_eq A] at hd)
      ?_ ?_
    · intro v; rw [card_sdiff_filter_eq]; change 7 + (rem06.filter fun e => v ∈ e).card ≤ 13
      rcases hW_all v with rfl | hvP | hvQ
      · omega
      · have := hrd06_P v hvP; omega
      · have := hrd06_Q v hvQ; omega
    · intro S hS hSne; exfalso
      obtain ⟨v, hvS⟩ := hSne
      have hv13 := (Finset.mem_filter.mp (hS hvS)).2
      rw [card_sdiff_filter_eq] at hv13
      change 7 + (rem06.filter fun e => v ∈ e).card = 13 at hv13
      rcases hW_all v with rfl | hvP | hvQ
      · omega
      · have := hrd06_P v hvP; omega
      · have := hrd06_Q v hvQ; omega
  -- =========================================================================
  -- CASE 1: extra != empty AND pairwise disjoint (r = 1, k = 8, D = 5!)
  -- =========================================================================
  have hex_pos : 1 ≤ extra.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hex0)
  have hEtot_le2 : Etot ≤ 2 := by
    have hsum2 : 2 * extra.card ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := by
      calc 2 * extra.card = ∑ _b ∈ extra, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := Finset.sum_le_sum hcost_ex_ge2
    omega
  by_cases hex1 : ∀ X ∈ extra, ∀ Y ∈ extra, X ≠ Y → Disjoint X Y
  · set S7 := extra.biUnion id
    have hex_le2 : extra.card ≤ 2 := hdisj_ex_le2 extra Subset.rfl hex1
    have hS7P_le2 : (S7 ∩ P).card ≤ 2 := by
      have hsub : S7 ∩ P ⊆ extra.biUnion (fun X => X ∩ P) := fun v hv => by
        obtain ⟨hS, hP⟩ := Finset.mem_inter.mp hv
        obtain ⟨X, hX, hvX⟩ := Finset.mem_biUnion.mp hS
        exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_inter.mpr ⟨hvX, hP⟩⟩
      calc (S7 ∩ P).card ≤ (extra.biUnion fun X => X ∩ P).card := Finset.card_le_card hsub
        _ ≤ ∑ X ∈ extra, (X ∩ P).card := Finset.card_biUnion_le
        _ ≤ ∑ _X ∈ extra, 1 := Finset.sum_le_sum fun X hX => (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hX).1
        _ = extra.card := by simp
        _ ≤ 2 := hex_le2
    -- Pick p0 : Fin 7 avoiding {p1, p2} and S7!
    have hex_p0 : ∃ p0 : Fin 7, p0 ≠ p1 ∧ p0 ≠ p2 ∧ (eP p0 : Fin 13) ∉ S7 := by
      set BadP := ({p1, p2} : Finset (Fin 7)) ∪ (Finset.univ.filter fun p : Fin 7 => (eP p : Fin 13) ∈ S7)
      have hBad_le4 : BadP.card ≤ 4 := by
        have h1 : (Finset.univ.filter fun p : Fin 7 => (eP p : Fin 13) ∈ S7).card ≤ (S7 ∩ P).card :=
          Finset.card_le_card_of_injOn (fun p => (eP p : Fin 13))
            (fun p hp => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eP p).2⟩)
            (fun a _ b _ h => eP.injective (Subtype.ext h))
        calc BadP.card ≤ ({p1, p2} : Finset (Fin 7)).card + (Finset.univ.filter fun p : Fin 7 => (eP p : Fin 13) ∈ S7).card := Finset.card_union_le _ _
          _ ≤ 2 + 2 := by rw [Finset.card_pair hp12]; omega
      have hlt : BadP.card < (Finset.univ : Finset (Fin 7)).card := by rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨p0, _, hp0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨p0, fun h => hp0_not (Finset.mem_union_left _ (by simp [h])),
        fun h => hp0_not (Finset.mem_union_left _ (by simp [h])),
        fun h => hp0_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
    obtain ⟨p0, hp01, hp02, hp0_notS7⟩ := hex_p0
    -- Take maximal matching M7 in rem06[W] avoiding S7 u {eP p0}!
    set E7 := rem06.filter fun e => u ∉ e ∧ Disjoint e (insert (eP p0 : Fin 13) S7)
    let IsM7 (M : Finset (Finset (Fin 13))) : Prop := M ⊆ E7 ∧ ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2
    have hM7_ne : (E7.powerset.filter IsM7).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.empty_subset _, fun _ h => by simp at h⟩⟩
    obtain ⟨M7, hM7_mem, hM7_max⟩ := Finset.exists_max_image (E7.powerset.filter IsM7) Finset.card hM7_ne
    obtain ⟨hM7_sub, hM7_match⟩ := (Finset.mem_filter.mp hM7_mem).2
    -- Build c8 : ↑L3s -> Fin 8 and N8 : Fin 8 -> Finset!
    let c8 : ↑L3s → Fin 8 := fun A =>
      if hK : A.1 ∈ K then ⟨(Classical.choose (hK_idx A.1 hK)).1, by omega⟩ else ⟨7, by decide⟩
    let N8 : Fin 8 → Finset (Finset (Fin 13)) := fun col =>
      if h7 : col.1 < 7 then N06 ⟨col.1, h7⟩ else insert ({u, (eP p0 : Fin 13)} : Finset (Fin 13)) M7
    have hU8_eq : Finset.univ.biUnion N8 = used06 ∪ insert ({u, (eP p0 : Fin 13)} : Finset (Fin 13)) M7 := by
      ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, used06]
      constructor
      · rintro ⟨col, hcol⟩; dsimp only [N8] at hcol
        split_ifs at hcol with h7
        · exact Or.inl ⟨⟨col.1, h7⟩, hcol⟩
        · exact Or.inr hcol
      · rintro (⟨c, hc⟩ | h7)
        · exact ⟨⟨c.1, by omega⟩, by dsimp only [N8]; rw [dif_pos c.2]; exact hc⟩
        · exact ⟨⟨7, by decide⟩, by dsimp only [N8]; rw [dif_neg (by decide)]; exact h7⟩
    set rem8 := L2s \ Finset.univ.biUnion N8
    have hrem8_sub : rem8 ⊆ rem06 := by
      intro e he
      have h1 := (Finset.mem_sdiff.mp he).1; have h2 := (Finset.mem_sdiff.mp he).2; rw [hU8_eq] at h2
      exact Finset.mem_sdiff.mpr ⟨h1, fun hm => h2 (Finset.mem_union_left _ hm)⟩
    have hrd8_u : (rem8.filter fun e => u ∈ e).card ≤ 4 := by
      have hsub : rem8.filter (fun e => u ∈ e) ⊆ (rem06.filter fun e => u ∈ e).erase {u, (eP p0 : Fin 13)} := fun e he => by
        obtain ⟨hR8, hu_in⟩ := Finset.mem_filter.mp he
        refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_filter.mpr ⟨hrem8_sub hR8, hu_in⟩⟩
        exact (Finset.mem_sdiff.mp hR8).2 (by rw [hU8_eq, heq]; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _))
      have hmem : ({u, (eP p0 : Fin 13)} : Finset (Fin 13)) ∈ rem06.filter fun e => u ∈ e :=
        Finset.mem_filter.mpr ⟨hu_otherP_rem p0 hp01 hp02, by simp⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hmem, hrd06_u] at hc; exact hc
    have hrd8_P : ∀ v ∈ P, (rem8.filter fun e => v ∈ e).card ≤ 4 := fun v hvP =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hrem8_sub)).trans ((hrd06_P v hvP).trans (by omega))
    have hrd8_Q : ∀ q ∈ Q, (rem8.filter fun e => q ∈ e).card ≤ 5 := fun q hq =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hrem8_sub)).trans ((hrd06_Q q hq).trans (by omega))
    refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 8 c8 N8 ?_ ?_ ?_ ?_ ?_
    · -- hc8
      intro A1 A2 hne hm heq; dsimp only [c8] at heq
      split_ifs at heq with h1 h2 h2'
      · have hceq : Classical.choose (hK_idx A1.1 h1) = Classical.choose (hK_idx A2.1 h2) := Fin.ext (by simpa using congrArg Fin.val heq)
        exact hne (Subtype.ext ((Classical.choose_spec (hK_idx A1.1 h1)).symm.trans (hceq ▸ Classical.choose_spec (hK_idx A2.1 h2))))
      · have := congrArg Fin.val heq; simp at this; have := (Classical.choose (hK_idx A1.1 h1)).2; omega
      · have := congrArg Fin.val heq; simp at this; have := (Classical.choose (hK_idx A2.1 h2')).2; omega
      · obtain ⟨z, hz⟩ := hm
        exact Finset.disjoint_left.mp (hex1 A1.1 (Finset.mem_sdiff.mpr ⟨A1.2, h1⟩) A2.1 (Finset.mem_sdiff.mpr ⟨A2.2, h2'⟩) (fun h => hne (Subtype.ext h)))
          (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
    · -- hN8_match
      intro col e1 h1 e2 h2 hne; dsimp only [N8] at h1 h2
      split_ifs at h1 h2 with h7
      · exact hN06_match ⟨col.1, h7⟩ e1 h1 e2 h2 hne
      · rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · obtain ⟨_, hu_not, hdj⟩ := Finset.mem_filter.mp (hM7_sub h2M)
          exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
            simp at hw1; rcases hw1 with rfl | rfl; exact hu_not hw2; exact Finset.disjoint_left.mp hdj hw2 (Finset.mem_insert_self _ _)
        · obtain ⟨_, hu_not, hdj⟩ := Finset.mem_filter.mp (hM7_sub h1M)
          exact (Finset.disjoint_left.mpr fun w hw1 hw2 => by
            simp at hw1; rcases hw1 with rfl | rfl; exact hu_not hw2; exact Finset.disjoint_left.mp hdj hw2 (Finset.mem_insert_self _ _)).symm
        · exact hM7_match e1 h1M e2 h2M hne
    · -- hNL3
      intro A e he
      by_cases hK : A.1 ∈ K
      · dsimp only [c8, N8] at he; rw [dif_pos hK] at he; dsimp only at he; rw [dif_pos (Classical.choose (hK_idx A.1 hK)).2] at he
        exact (hN06_disjB _ e he).symm |> fun hd => by rwa [Classical.choose_spec (hK_idx A.1 hK)] at hd
      · dsimp only [c8, N8] at he; rw [dif_neg hK] at he; dsimp only at he; rw [dif_neg (by decide)] at he
        have hAex : A.1 ∈ extra := Finset.mem_sdiff.mpr ⟨A.2, hK⟩
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact Finset.disjoint_right.mpr fun w hw hwA => by
            simp at hw; rcases hw with rfl | rfl
            · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hwA⟩)
            · exact hp0_notS7 (Finset.mem_biUnion.mpr ⟨A.1, hAex, hwA⟩)
        · have hdj := (Finset.mem_filter.mp (hM7_sub heM)).2.2
          exact (hdj.mono_right (show A.1 ⊆ insert (eP p0 : Fin 13) S7 from
            fun w hw => Finset.mem_insert_of_mem (show w ∈ extra.biUnion id from Finset.mem_biUnion.mpr ⟨A.1, hAex, hw⟩))).symm
    · -- hdeg
      intro v; rw [card_sdiff_filter_eq]; change 8 + (rem8.filter fun e => v ∈ e).card ≤ 13
      rcases hW_all v with rfl | hvP | hvQ
      · omega
      · have := hrd8_P v hvP; omega
      · have := hrd8_Q v hvQ; omega
    · -- hforest: every x in T_5 is in Q, not in S7, unmatched in M7 => ZERO edges of rem8 inside B!
      intro S hS hSne
      obtain ⟨x, hxS⟩ := hSne
      refine ⟨x, hxS, ?_⟩
      have h0 : (rem8.filter fun e => x ∈ e ∧ e ⊆ S) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
        obtain ⟨heR8, hx_in, heS⟩ := Finset.mem_filter.mp he
        have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR8).1).2
        have h1c : (e.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx_in, he2]
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1c
        have hy_in : y ∈ e := Finset.mem_of_mem_erase (hy ▸ Finset.mem_singleton_self y)
        have hfree : ∀ z ∈ S, z ∈ Q ∧ z ∉ S7 ∧ ∀ e' ∈ M7, z ∉ e' := fun z hzS => by
          have hz13 := (Finset.mem_filter.mp (hS hzS)).2
          rw [card_sdiff_filter_eq] at hz13
          change 8 + (rem8.filter fun e' => z ∈ e').card = 13 at hz13
          have hzQ : z ∈ Q := by
            rcases hW_all z with rfl | hzP | hzQ
            · omega
            · have := hrd8_P z hzP; omega
            · exact hzQ
          have hrem06_le : (rem06.filter fun e' => z ∈ e').card ≤ 5 - (extra.filter fun X => z ∈ X).card := hrd06_Q z hzQ
          have hrem8_le : (rem8.filter fun e' => z ∈ e').card ≤ (rem06.filter fun e' => z ∈ e').card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hrem8_sub)
          have hnotS7 : z ∉ S7 := fun hzS7 => by
            obtain ⟨X, hXex, hzX⟩ := Finset.mem_biUnion.mp hzS7
            have h1 : 1 ≤ (extra.filter fun X => z ∈ X).card := Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨hXex, hzX⟩⟩
            omega
          have hnotM7 : ∀ e' ∈ M7, z ∉ e' := fun e' he' hz' => by
            have he'R06 : e' ∈ rem06 := (Finset.mem_filter.mp (hM7_sub he')).1
            have hsub : rem8.filter (fun e'' => z ∈ e'') ⊆ (rem06.filter fun e'' => z ∈ e'').erase e' := fun e'' he'' =>
              Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp he'').1).2
                (by rw [hU8_eq, heq]; exact Finset.mem_union_right _ (Finset.mem_insert_of_mem he')),
                Finset.mem_filter.mpr ⟨hrem8_sub (Finset.mem_filter.mp he'').1, (Finset.mem_filter.mp he'').2⟩⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨he'R06, hz'⟩)] at hc; omega
          exact ⟨hzQ, hnotS7, hnotM7⟩
        have hfx := hfree x hxS
        have hfy := hfree y (heS hy_in)
        have heeq : e = {x, y} := (Finset.insert_erase hx_in).symm.trans (by rw [hy])
        have heE7 : e ∈ E7 := Finset.mem_filter.mpr ⟨hrem8_sub heR8,
          fun hu_in => by rw [heeq] at hu_in; simp at hu_in; rcases hu_in with h | h; exact hu_ne x (Finset.mem_union_right _ hfx.1) h; exact hu_ne y (Finset.mem_union_right _ hfy.1) h,
          Finset.disjoint_left.mpr fun w hw hwS => by
            rw [heeq] at hw; simp at hw; rcases hw with hw | hw <;> rw [hw] at hwS
            · rcases Finset.mem_insert.mp hwS with h | h; exact hP_ne_Q _ (eP p0).2 x hfx.1 h.symm; exact hfx.2.1 h
            · rcases Finset.mem_insert.mp hwS with h | h; exact hP_ne_Q _ (eP p0).2 y hfy.1 h.symm; exact hfy.2.1 h⟩
        have he_notM7 : e ∉ M7 := fun hm => hfx.2.2 e hm hx_in
        have hM7'_mem : insert e M7 ∈ E7.powerset.filter IsM7 := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset heE7 hM7_sub), Finset.insert_subset heE7 hM7_sub,
            fun e1 h1 e2 h2 hne => by
              rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
              · exact (hne rfl).elim
              · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
                  rw [heeq] at hw1; simp at hw1; rcases hw1 with hw1 | hw1 <;> rw [hw1] at hw2; exact hfx.2.2 e2 h2M hw2; exact hfy.2.2 e2 h2M hw2
              · exact (Finset.disjoint_left.mpr fun w hw1 hw2 => by
                  rw [heeq] at hw1; simp at hw1; rcases hw1 with hw1 | hw1 <;> rw [hw1] at hw2; exact hfx.2.2 e1 h1M hw2; exact hfy.2.2 e1 h1M hw2).symm
              · exact hM7_match e1 h1M e2 h2M hne⟩
        have hle := hM7_max _ hM7'_mem; rw [Finset.card_insert_of_notMem he_notM7] at hle; omega
      change (rem8.filter fun e => x ∈ e ∧ e ⊆ S).card ≤ 1
      rw [h0, Finset.card_empty]; omega
  -- =========================================================================
  -- CASE 2: extra is 2-colorable and NOT 1-colorable (r = 2, k = 9, D = 4!)
  -- =========================================================================
  obtain ⟨cex, hcex⟩ := h2col
  set E0 := extra.filter fun X => ∃ h : X ∈ extra, cex ⟨X, h⟩ = 0
  set E1 := extra.filter fun X => ∃ h : X ∈ extra, cex ⟨X, h⟩ = 1
  have hE0_sub : E0 ⊆ extra := Finset.filter_subset _ _
  have hE1_sub : E1 ⊆ extra := Finset.filter_subset _ _
  have hE01_dj : Disjoint E0 E1 := Finset.disjoint_left.mpr fun X h0 h1 => by
    obtain ⟨_, hX, h0'⟩ := Finset.mem_filter.mp h0; obtain ⟨_, _, h1'⟩ := Finset.mem_filter.mp h1; rw [h0'] at h1'; simp at h1'
  have hE01_u : E0 ∪ E1 = extra := by
    ext X; simp only [E0, E1, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun h => by
      generalize hc : cex ⟨X, h⟩ = c
      fin_cases c
      · exact Or.inl ⟨h, h, hc⟩
      · exact Or.inr ⟨h, h, hc⟩⟩
  have hE0_pw : ∀ X ∈ E0, ∀ Y ∈ E0, X ≠ Y → Disjoint X Y := fun X hX Y hY hne => by
    by_contra hnd; obtain ⟨hXex, _, h0⟩ := Finset.mem_filter.mp hX; obtain ⟨hYex, _, h0'⟩ := Finset.mem_filter.mp hY
    exact hcex ⟨X, hXex⟩ ⟨Y, hYex⟩ (fun h => hne (congrArg Subtype.val h)) (Finset.not_disjoint_iff_nonempty_inter.mp hnd) (h0.trans h0'.symm)
  have hE1_pw : ∀ X ∈ E1, ∀ Y ∈ E1, X ≠ Y → Disjoint X Y := fun X hX Y hY hne => by
    by_contra hnd; obtain ⟨hXex, _, h1⟩ := Finset.mem_filter.mp hX; obtain ⟨hYex, _, h1'⟩ := Finset.mem_filter.mp hY
    exact hcex ⟨X, hXex⟩ ⟨Y, hYex⟩ (fun h => hne (congrArg Subtype.val h)) (Finset.not_disjoint_iff_nonempty_inter.mp hnd) (h1.trans h1'.symm)
  set S0 := E0.biUnion id
  set S1 := E1.biUnion id
  -- Since extra is NOT pairwise disjoint, S0 cap S1 is nonempty (so both E0, E1 are nonempty, |extra| >= 2, Etot <= 1)!
  have hS01_meet : (S0 ∩ S1).Nonempty := by
    push Not at hex1; obtain ⟨X, hX, Y, hY, hXY, hnd⟩ := hex1
    obtain ⟨z, hz⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hnd
    have hneq : cex ⟨X, hX⟩ ≠ cex ⟨Y, hY⟩ := hcex ⟨X, hX⟩ ⟨Y, hY⟩ (fun h => hXY (congrArg Subtype.val h)) ⟨z, hz⟩
    generalize hx : cex ⟨X, hX⟩ = cx; generalize hy : cex ⟨Y, hY⟩ = cy
    fin_cases cx <;> fin_cases cy
    · exact (hneq (hx.trans hy.symm)).elim
    · exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hX, hx⟩, (Finset.mem_inter.mp hz).1⟩,
        Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, hY, hy⟩, (Finset.mem_inter.mp hz).2⟩⟩⟩
    · exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, hY, hy⟩, (Finset.mem_inter.mp hz).2⟩,
        Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hX, hx⟩, (Finset.mem_inter.mp hz).1⟩⟩⟩
    · exact (hneq (hx.trans hy.symm)).elim
  have hE0_ge1 : 1 ≤ E0.card := by
    obtain ⟨z, hz⟩ := hS01_meet; obtain ⟨X, hX, _⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).1; exact Finset.card_pos.mpr ⟨X, hX⟩
  have hE1_ge1 : 1 ≤ E1.card := by
    obtain ⟨z, hz⟩ := hS01_meet; obtain ⟨X, hX, _⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).2; exact Finset.card_pos.mpr ⟨X, hX⟩
  have hE0_le2 : E0.card ≤ 2 := hdisj_ex_le2 E0 hE0_sub hE0_pw
  have hE1_le2 : E1.card ≤ 2 := hdisj_ex_le2 E1 hE1_sub hE1_pw
  have hex_ge2 : 2 ≤ extra.card := by rw [← hE01_u, Finset.card_union_of_disjoint hE01_dj]; omega
  have hEtot_le1 : Etot ≤ 1 := by
    have hsum2 : 2 * extra.card ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := by
      calc 2 * extra.card = ∑ _b ∈ extra, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ extra, (b.card * (b.card - 1) / 2 - 1) := Finset.sum_le_sum hcost_ex_ge2
    omega
  -- For j in {0, 1}: |Sj cap P| <= |Ej| <= 2, and |Sj cap P| = 2 => |Ej| = 2 => |Sj cap Q| >= 4!
  have hSP_le_E : ∀ (Ej : Finset (Finset (Fin 13))), Ej ⊆ extra → (∀ X ∈ Ej, ∀ Y ∈ Ej, X ≠ Y → Disjoint X Y) →
      (Ej.biUnion id ∩ P).card ≤ Ej.card ∧ 2 * Ej.card ≤ (Ej.biUnion id ∩ Q).card := fun Ej hsub hpw => by
    refine ⟨?_, ?_⟩
    · have hs : Ej.biUnion id ∩ P ⊆ Ej.biUnion fun X => X ∩ P := fun v hv => by
        obtain ⟨X, hX, hvX⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1
        exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_inter.mpr ⟨hvX, (Finset.mem_inter.mp hv).2⟩⟩
      calc (Ej.biUnion id ∩ P).card ≤ (Ej.biUnion fun X => X ∩ P).card := Finset.card_le_card hs
        _ ≤ ∑ X ∈ Ej, (X ∩ P).card := Finset.card_biUnion_le
        _ ≤ ∑ _X ∈ Ej, 1 := Finset.sum_le_sum fun X hX => (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hsub hX)).1
        _ = Ej.card := by simp
    · have hs : Ej.biUnion (fun X => X ∩ Q) ⊆ Ej.biUnion id ∩ Q := fun v hv => by
        obtain ⟨X, hX, hvXQ⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨X, hX, (Finset.mem_inter.mp hvXQ).1⟩, (Finset.mem_inter.mp hvXQ).2⟩
      have hdj : (Ej : Set (Finset (Fin 13))).PairwiseDisjoint (fun X => X ∩ Q) := fun X hX Y hY hne =>
        (hpw X hX Y hY hne).mono Finset.inter_subset_left Finset.inter_subset_left
      calc 2 * Ej.card = ∑ _X ∈ Ej, 2 := by simp [mul_comm]
        _ ≤ ∑ X ∈ Ej, (X ∩ Q).card := Finset.sum_le_sum fun X hX => (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hsub hX)).2
        _ = (Ej.biUnion fun X => X ∩ Q).card := (Finset.card_biUnion hdj).symm
        _ ≤ (Ej.biUnion id ∩ Q).card := Finset.card_le_card hs
  have hS0_b : (S0 ∩ P).card ≤ E0.card ∧ 2 * E0.card ≤ (S0 ∩ Q).card := hSP_le_E E0 hE0_sub hE0_pw
  have hS1_b : (S1 ∩ P).card ≤ E1.card ∧ 2 * E1.card ≤ (S1 ∩ Q).card := hSP_le_E E1 hE1_sub hE1_pw
  -- Define valid 2-color extension State = (pu0, pu1, M0, M1)!
  set rem06W := rem06.filter fun e => u ∉ e
  let IsValidState (st : (Fin 7 × Fin 7) × (Finset (Finset (Fin 13)) × Finset (Finset (Fin 13)))) : Prop :=
    let pu0 := st.1.1; let pu1 := st.1.2; let M0 := st.2.1; let M1 := st.2.2
    pu0 ≠ pu1 ∧ pu0 ≠ p1 ∧ pu0 ≠ p2 ∧ pu1 ≠ p1 ∧ pu1 ≠ p2 ∧
    (eP pu0 : Fin 13) ∉ S0 ∧ (eP pu1 : Fin 13) ∉ S1 ∧
    M0 ⊆ rem06W ∧ M1 ⊆ rem06W ∧ Disjoint M0 M1 ∧
    (∀ e ∈ M0, Disjoint e (insert (eP pu0 : Fin 13) S0)) ∧
    (∀ e ∈ M1, Disjoint e (insert (eP pu1 : Fin 13) S1)) ∧
    (∀ e1 ∈ M0, ∀ e2 ∈ M0, e1 ≠ e2 → Disjoint e1 e2) ∧
    (∀ e1 ∈ M1, ∀ e2 ∈ M1, e1 ≠ e2 → Disjoint e1 e2)
  set ValidStates := ((Finset.univ ×ˢ Finset.univ) ×ˢ (rem06W.powerset ×ˢ rem06W.powerset)).filter IsValidState
  -- Existence of a valid state (with M0 = M1 = empty)!
  have hex_st0 : ∃ st ∈ ValidStates, True := by
    -- Pick pu0 in univ \ ({p1, p2} u S0_P) (card >= 7 - 4 = 3), pu1 in univ \ ({p1, p2, pu0} u S1_P) (card >= 7 - 5 = 2)!
    set B0P := ({p1, p2} : Finset (Fin 7)) ∪ (Finset.univ.filter fun p : Fin 7 => (eP p : Fin 13) ∈ S0)
    have hB0P_le4 : B0P.card ≤ 4 := by
      have h1 : (Finset.univ.filter fun p : Fin 7 => (eP p : Fin 13) ∈ S0).card ≤ (S0 ∩ P).card :=
        Finset.card_le_card_of_injOn (fun p => (eP p : Fin 13))
          (fun p hp => by rw [Finset.mem_coe] at hp ⊢; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eP p).2⟩)
          (fun a _ b _ h => eP.injective (Subtype.ext h))
      exact (Finset.card_union_le _ _).trans (by rw [Finset.card_pair hp12]; omega)
    obtain ⟨pu0, _, hpu0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega : B0P.card < (Finset.univ : Finset (Fin 7)).card)
    set B1P := ({p1, p2, pu0} : Finset (Fin 7)) ∪ (Finset.univ.filter fun p : Fin 7 => (eP p : Fin 13) ∈ S1)
    have hB1P_le5 : B1P.card ≤ 5 := by
      have h1 : (Finset.univ.filter fun p : Fin 7 => (eP p : Fin 13) ∈ S1).card ≤ (S1 ∩ P).card :=
        Finset.card_le_card_of_injOn (fun p => (eP p : Fin 13))
          (fun p hp => by rw [Finset.mem_coe] at hp ⊢; exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hp).2, (eP p).2⟩)
          (fun a _ b _ h => eP.injective (Subtype.ext h))
      have h2 : ({p1, p2, pu0} : Finset (Fin 7)).card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
      exact (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨pu1, _, hpu1_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega : B1P.card < (Finset.univ : Finset (Fin 7)).card)
    refine ⟨((pu0, pu1), (∅, ∅)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩, trivial⟩
    · intro h; dsimp at h; exact hpu1_not (Finset.mem_union_left _ (by rw [h]; simp))
    · intro h; dsimp at h; exact hpu0_not (Finset.mem_union_left _ (by rw [h]; simp))
    · intro h; dsimp at h; exact hpu0_not (Finset.mem_union_left _ (by rw [h]; simp))
    · intro h; dsimp at h; exact hpu1_not (Finset.mem_union_left _ (by rw [h]; simp))
    · intro h; dsimp at h; exact hpu1_not (Finset.mem_union_left _ (by rw [h]; simp))
    · intro h; exact hpu0_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · intro h; exact hpu1_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  -- Define Phi(st) = 100 * sum_{q in Q} rd(q)^2 + (100 - (M0.card + M1.card))!
  let rdOf (M0 M1 : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ := ((rem06W \ (M0 ∪ M1)).filter fun e => v ∈ e).card
  let Phi (st : (Fin 7 × Fin 7) × (Finset (Finset (Fin 13)) × Finset (Finset (Fin 13)))) : ℕ :=
    100 * (∑ q ∈ Q, (rdOf st.2.1 st.2.2 q) * (rdOf st.2.1 st.2.2 q)) + (100 - (st.2.1.card + st.2.2.card))
  obtain ⟨st, hst_mem, hst_min⟩ := Finset.exists_min_image
    ValidStates Phi
    (let ⟨x, hx, _⟩ := hex_st0; ⟨x, hx⟩)
  obtain ⟨hpu01, hpu0_1, hpu0_2, hpu1_1, hpu1_2, hpu0_S0, hpu1_S1,
    hM0_sub, hM1_sub, hM01_dj, hM0_djS, hM1_djS, hM0_m, hM1_m⟩ := (Finset.mem_filter.mp hst_mem).2
  set pu0 := st.1.1; set pu1 := st.1.2; set M0 := st.2.1; set M1 := st.2.2
  set remW := rem06W \ (M0 ∪ M1)
  let rd (v : Fin 13) : ℕ := (remW.filter fun e => v ∈ e).card
  -- Notice M0.card + M1.card <= 66 < 100!
  have hM_sum_lt100 : M0.card + M1.card < 100 := by
    have hle : (M0 ∪ M1).card ≤ rem06W.card := Finset.card_le_card (Finset.union_subset hM0_sub hM1_sub)
    have h66 : rem06W.card ≤ 78 := by
      have h1 : rem06W ⊆ L2s := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have h2 : L2s.card ≤ 78 := by
        have hsub : L2s ⊆ (Finset.univ : Finset (Fin 13)).powersetCard 2 := fun e he =>
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp he).2⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide)
      exact (Finset.card_le_card h1).trans h2
    rw [Finset.card_union_of_disjoint hM01_dj] at hle; omega
  -- Helper: rd q + h_q = rd06 q <= 5 - d_q!
  let dQ (q : Fin 13) : ℕ := (if q ∈ S0 then 1 else 0) + (if q ∈ S1 then 1 else 0)
  let hQ (q : Fin 13) : ℕ := (if ∃ e ∈ M0, q ∈ e then 1 else 0) + (if ∃ e ∈ M1, q ∈ e then 1 else 0)
  have hdQ_eq : ∀ q ∈ Q, dQ q = (extra.filter fun X => q ∈ X).card := fun q _ => by
    have hsp : (extra.filter fun X => q ∈ X).card = (E0.filter fun X => q ∈ X).card + (E1.filter fun X => q ∈ X).card := by
      rw [← hE01_u, Finset.filter_union, Finset.card_union_of_disjoint (hE01_dj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have h0 : (E0.filter fun X => q ∈ X).card = if q ∈ S0 then 1 else 0 := by
      split_ifs with h
      · obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp h
        refine Finset.card_eq_one.mpr ⟨X, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hX, hqX⟩, fun Y hY => ?_⟩⟩
        by_contra hne; exact Finset.disjoint_left.mp (hE0_pw Y (Finset.mem_filter.mp hY).1 X hX hne) (Finset.mem_filter.mp hY).2 hqX
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro X hX; exact h (Finset.mem_biUnion.mpr ⟨X, (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩)
    have h1 : (E1.filter fun X => q ∈ X).card = if q ∈ S1 then 1 else 0 := by
      split_ifs with h
      · obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp h
        refine Finset.card_eq_one.mpr ⟨X, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hX, hqX⟩, fun Y hY => ?_⟩⟩
        by_contra hne; exact Finset.disjoint_left.mp (hE1_pw Y (Finset.mem_filter.mp hY).1 X hX hne) (Finset.mem_filter.mp hY).2 hqX
      · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro X hX; exact h (Finset.mem_biUnion.mpr ⟨X, (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩)
    dsimp only [dQ]; omega
  have hrd_add_hQ : ∀ q ∈ Q, rd q + hQ q ≤ 5 - dQ q := fun q hq => by
    have h06 : (rem06W.filter fun e => q ∈ e).card ≤ 5 - dQ q := by
      rw [hdQ_eq q hq]; exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hrd06_Q q hq)
    have hhit : ((M0 ∪ M1).filter fun e => q ∈ e).card = hQ q := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint (hM01_dj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hm : ∀ (M : Finset (Finset (Fin 13))), (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2) →
          (M.filter fun e => q ∈ e).card = if ∃ e ∈ M, q ∈ e then 1 else 0 := fun M hM => by
        split_ifs with h
        · obtain ⟨e, he, hqe⟩ := h
          refine Finset.card_eq_one.mpr ⟨e, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨he, hqe⟩, fun e' he' => ?_⟩⟩
          by_contra hne; exact Finset.disjoint_left.mp (hM e' (Finset.mem_filter.mp he').1 e he hne) (Finset.mem_filter.mp he').2 hqe
        · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro e he; exact h ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
      dsimp only [hQ]; rw [hm M0 hM0_m, hm M1 hM1_m]
    have hsp : rd q + ((M0 ∪ M1).filter fun e => q ∈ e).card = (rem06W.filter fun e => q ∈ e).card := by
      have hsub : (M0 ∪ M1).filter (fun e => q ∈ e) ⊆ rem06W.filter (fun e => q ∈ e) :=
        Finset.filter_subset_filter _ (Finset.union_subset hM0_sub hM1_sub)
      have heq : (rem06W.filter fun e => q ∈ e) \ ((M0 ∪ M1).filter fun e => q ∈ e) = remW.filter (fun e => q ∈ e) := by
        ext e; simp only [remW, Finset.mem_sdiff, Finset.mem_filter]; tauto
      have h1 := Finset.card_sdiff_add_card_inter (rem06W.filter fun e => q ∈ e) ((M0 ∪ M1).filter fun e => q ∈ e)
      rw [Finset.inter_eq_right.mpr hsub, heq] at h1; exact h1
    omega
  -- Helper: if q in S0 then not matched in M0 (similarly S1, M1)!
  have hQ_disj_M0 : ∀ q, q ∈ S0 → ¬ ∃ e ∈ M0, q ∈ e := fun q hq ⟨e, he, hqe⟩ =>
    Finset.disjoint_left.mp (hM0_djS e he) hqe (Finset.mem_insert_of_mem hq)
  have hQ_disj_M1 : ∀ q, q ∈ S1 → ¬ ∃ e ∈ M1, q ∈ e := fun q hq ⟨e, he, hqe⟩ =>
    Finset.disjoint_left.mp (hM1_djS e he) hqe (Finset.mem_insert_of_mem hq)
  -- Helper: local optimality of st for color 0 (and symmetrically color 1) via a unified helper!
  -- Let's state the 3 moves cleanly for color j in {0, 1} by symmetry!
  have hopt_move : ∀ (Sj : Finset (Fin 13)) (puj puj' : Fin 7) (Mj Mj' : Finset (Finset (Fin 13))),
      ((Sj = S0 ∧ puj = pu0 ∧ puj' = pu1 ∧ Mj = M0 ∧ Mj' = M1) ∨
       (Sj = S1 ∧ puj = pu1 ∧ puj' = pu0 ∧ Mj = M1 ∧ Mj' = M0)) →
      -- (1) 1-add: no {q, v} in remW with q in Q free in j and v free in j!
      (∀ q ∈ Q, ∀ v : Fin 13, ({q, v} : Finset (Fin 13)) ∈ remW →
        q ∉ Sj → (∀ e ∈ Mj, q ∉ e) →
        v ∉ Sj → v ≠ (eP puj : Fin 13) → (∀ e ∈ Mj, v ∉ e) → False) ∧
      -- (2) 1-swap: if {q, v} in remW, q in Q free in j, v not in Sj, v != eP puj, and {v, w} in Mj, then w in Q and rd w >= rd q - 1!
      (∀ q ∈ Q, ∀ v w : Fin 13, ({q, v} : Finset (Fin 13)) ∈ remW →
        q ∉ Sj → (∀ e ∈ Mj, q ∉ e) →
        v ∉ Sj → v ≠ (eP puj : Fin 13) → ({v, w} : Finset (Fin 13)) ∈ Mj →
        w ∈ Q ∧ rd q - 1 ≤ rd w) ∧
      -- (3) u-P swap: if {q, eP puj} in remW, q in Q free in j, and p' not in {p1, p2, pu0, pu1} and eP p' not in Sj,
      --     then exists w in Q with {eP p', w} in Mj and rd q - 1 ≤ rd w!
      (∀ q ∈ Q, ({q, (eP puj : Fin 13)} : Finset (Fin 13)) ∈ remW →
        q ∉ Sj → (∀ e ∈ Mj, q ∉ e) →
        ∀ p' : Fin 7, p' ≠ p1 → p' ≠ p2 → p' ≠ pu0 → p' ≠ pu1 → (eP p' : Fin 13) ∉ Sj →
        ∃ w ∈ Q, ({(eP p' : Fin 13), w} : Finset (Fin 13)) ∈ Mj ∧ rd q - 1 ≤ rd w) := by
    intro Sj puj puj' Mj Mj' hsym
    -- Helper to test a candidate (puj_new, Mj_new) against st!
    have htest : ∀ (puj_new : Fin 7) (Mj_new : Finset (Finset (Fin 13))),
        puj_new ≠ puj' → puj_new ≠ p1 → puj_new ≠ p2 → (eP puj_new : Fin 13) ∉ Sj →
        Mj_new ⊆ rem06W → Disjoint Mj_new Mj' →
        (∀ e ∈ Mj_new, Disjoint e (insert (eP puj_new : Fin 13) Sj)) →
        (∀ e1 ∈ Mj_new, ∀ e2 ∈ Mj_new, e1 ≠ e2 → Disjoint e1 e2) →
        Phi st ≤ 100 * (∑ x ∈ Q, (rdOf Mj_new Mj' x) * (rdOf Mj_new Mj' x)) + (100 - (Mj_new.card + Mj'.card)) := by
      intro puj_new Mj_new hne' hne1 hne2 hnotS hsub hdj hdjS hm
      rcases hsym with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · have hmem : ((puj_new, pu1), (Mj_new, M1)) ∈ ValidStates :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.mem_powerset.mpr hM1_sub⟩⟩,
            hne', hne1, hne2, hpu1_1, hpu1_2, hnotS, hpu1_S1, hsub, hM1_sub, hdj, hdjS, hM1_djS, hm, hM1_m⟩
        have hle := hst_min _ hmem
        dsimp only [Phi] at hle; exact hle
      · have hmem : ((pu0, puj_new), (M0, Mj_new)) ∈ ValidStates :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hM0_sub, Finset.mem_powerset.mpr hsub⟩⟩,
            hne'.symm, hpu0_1, hpu0_2, hne1, hne2, hpu0_S0, hnotS, hM0_sub, hsub, hdj.symm, hM0_djS, hdjS, hM0_m, hm⟩
        have hle := hst_min _ hmem
        have heq_rd : ∀ x, rdOf M0 Mj_new x = rdOf Mj_new M0 x := fun x => by dsimp only [rdOf]; rw [Finset.union_comm]
        have hsum_eq : ∑ x ∈ Q, rdOf M0 Mj_new x * rdOf M0 Mj_new x = ∑ x ∈ Q, rdOf Mj_new M0 x * rdOf Mj_new M0 x :=
          Finset.sum_congr rfl fun x _ => by rw [heq_rd x]
        dsimp only [Phi] at hle; rw [hsum_eq, add_comm M0.card Mj_new.card] at hle; exact hle
    have hbase : Mj ⊆ rem06W ∧ Disjoint Mj Mj' ∧ (∀ e ∈ Mj, Disjoint e (insert (eP puj : Fin 13) Sj)) ∧
        (∀ e1 ∈ Mj, ∀ e2 ∈ Mj, e1 ≠ e2 → Disjoint e1 e2) ∧
        puj ≠ puj' ∧ puj ≠ p1 ∧ puj ≠ p2 ∧ (eP puj : Fin 13) ∉ Sj ∧
        Mj ∪ Mj' = M0 ∪ M1 ∧ Mj.card + Mj'.card = M0.card + M1.card := by
      rcases hsym with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨hM0_sub, hM01_dj, hM0_djS, hM0_m, hpu01, hpu0_1, hpu0_2, hpu0_S0, rfl, rfl⟩
      · exact ⟨hM1_sub, hM01_dj.symm, hM1_djS, hM1_m, hpu01.symm, hpu1_1, hpu1_2, hpu1_S1, Finset.union_comm _ _, add_comm _ _⟩
    have hrd_eq_base : ∀ x, rd x = rdOf Mj Mj' x := fun x => by dsimp only [rd, rdOf, remW]; rw [hbase.2.2.2.2.2.2.2.2.1]
    have hPhi_st : Phi st = 100 * (∑ x ∈ Q, rd x * rd x) + (100 - (Mj.card + Mj'.card)) := by
      dsimp only [Phi]; rw [hbase.2.2.2.2.2.2.2.2.2]
    -- Helper: effect of adding e0 in remW to Mj!
    have hadd_contra : ∀ (puj_new : Fin 7) (q : Fin 13) (v : Fin 13),
        q ∈ Q → ({q, v} : Finset (Fin 13)) ∈ remW →
        puj_new ≠ puj' → puj_new ≠ p1 → puj_new ≠ p2 → (eP puj_new : Fin 13) ∉ Sj →
        (∀ e ∈ Mj, Disjoint e (insert (eP puj_new : Fin 13) Sj)) →
        q ∉ Sj → v ∉ Sj → v ≠ (eP puj_new : Fin 13) →
        (∀ e ∈ Mj, q ∉ e) → (∀ e ∈ Mj, v ∉ e) → False := by
      intro puj_new q v hq hqv hne' hne1 hne2 hnotS hMdjS' hqS hvS hvp hqM hvM
      set e0 : Finset (Fin 13) := {q, v}
      have he0_sub : e0 ∈ rem06W := (Finset.mem_sdiff.mp hqv).1
      have he0_notM : e0 ∉ Mj ∧ e0 ∉ Mj' := by
        have hnotU := (Finset.mem_sdiff.mp hqv).2; rw [← hbase.2.2.2.2.2.2.2.2.1, Finset.mem_union] at hnotU; push Not at hnotU; exact hnotU
      have hqv_ne : q ≠ v := fun h => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he0_sub).1).1).2
        dsimp only [e0] at this; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
      have hle := htest puj_new (insert e0 Mj) hne' hne1 hne2 hnotS
        (Finset.insert_subset he0_sub hbase.1)
        (Finset.disjoint_insert_left.mpr ⟨he0_notM.2, hbase.2.1⟩)
        (fun e he => by
          rcases Finset.mem_insert.mp he with rfl | heM
          · exact Finset.disjoint_left.mpr fun w hw hwS => by
              simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with hw | hw <;> rw [hw] at hwS
              · rcases Finset.mem_insert.mp hwS with h | h; exact hP_ne_Q _ (eP puj_new).2 q hq h.symm; exact hqS h
              · rcases Finset.mem_insert.mp hwS with h | h; exact hvp h; exact hvS h
          · exact hMdjS' e heM)
        (fun e1 h1 e2 h2 hne => by
          rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
          · exact (hne rfl).elim
          · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hw1; rcases hw1 with hw1 | hw1 <;> rw [hw1] at hw2; exact hqM e2 h2M hw2; exact hvM e2 h2M hw2
          · exact (Finset.disjoint_left.mpr fun w hw1 hw2 => by simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hw1; rcases hw1 with hw1 | hw1 <;> rw [hw1] at hw2; exact hqM e1 h1M hw2; exact hvM e1 h1M hw2).symm
          · exact hbase.2.2.2.1 e1 h1M e2 h2M hne)
      rw [hPhi_st, Finset.card_insert_of_notMem he0_notM.1] at hle
      -- Every x in Q has rdOf (insert e0 Mj) Mj' x <= rd x, and at q it is STRICTLY rd q - 1!
      have hrd_new_le : ∀ x ∈ Q, rdOf (insert e0 Mj) Mj' x ≤ rd x := fun x _ => by
        rw [hrd_eq_base x]; refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
        intro e he; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp he).1, fun hm => (Finset.mem_sdiff.mp he).2
          (Finset.mem_union.mpr (by rcases Finset.mem_union.mp hm with h1 | h2; exact Or.inl (Finset.mem_insert_of_mem h1); exact Or.inr h2))⟩
      have hrd_q_lt : rdOf (insert e0 Mj) Mj' q < rd q := by
        rw [hrd_eq_base q]; dsimp only [rdOf]
        have hsub : ((rem06W \ (insert e0 Mj ∪ Mj')).filter fun e => q ∈ e) ⊆ ((rem06W \ (Mj ∪ Mj')).filter fun e => q ∈ e).erase e0 := fun e he => by
          obtain ⟨hR, hq_in⟩ := Finset.mem_filter.mp he
          refine Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_sdiff.mp hR).2 (by rw [heq]; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)),
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hR).1, fun hm => (Finset.mem_sdiff.mp hR).2
              (by rcases Finset.mem_union.mp hm with h1 | h2; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h1); exact Finset.mem_union_right _ h2)⟩, hq_in⟩⟩
        have hmem : e0 ∈ (rem06W \ (Mj ∪ Mj')).filter fun e => q ∈ e := Finset.mem_filter.mpr ⟨by rw [hbase.2.2.2.2.2.2.2.2.1]; exact hqv, by simp [e0]⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hmem] at hc
        have hpos : 0 < ((rem06W \ (Mj ∪ Mj')).filter fun e => q ∈ e).card := Finset.card_pos.mpr ⟨e0, hmem⟩
        omega
      have hsum_lt : ∑ x ∈ Q, rdOf (insert e0 Mj) Mj' x * rdOf (insert e0 Mj) Mj' x < ∑ x ∈ Q, rd x * rd x := by
        refine Finset.sum_lt_sum (fun x hx => Nat.mul_le_mul (hrd_new_le x hx) (hrd_new_le x hx)) ⟨q, hq, ?_⟩
        exact Nat.mul_lt_mul_of_lt_of_lt hrd_q_lt hrd_q_lt
      omega
    -- Helper: effect of swapping e_old = {a, w} out of Mj and e_new = {q, v} in remW into Mj (requires e_old and e_new share a, or even general swap)!
    have hswap_ge : ∀ (puj_new : Fin 7) (q v a w : Fin 13),
        q ∈ Q → ({q, v} : Finset (Fin 13)) ∈ remW → ({a, w} : Finset (Fin 13)) ∈ Mj →
        puj_new ≠ puj' → puj_new ≠ p1 → puj_new ≠ p2 → (eP puj_new : Fin 13) ∉ Sj →
        (∀ e ∈ Mj.erase {a, w}, Disjoint e (insert (eP puj_new : Fin 13) Sj)) →
        q ∉ Sj → v ∉ Sj → v ≠ (eP puj_new : Fin 13) →
        (∀ e ∈ Mj.erase {a, w}, q ∉ e) → (∀ e ∈ Mj.erase {a, w}, v ∉ e) →
        (a ∈ Q → a = v) →
        w ∈ Q ∧ rd q - 1 ≤ rd w := by
      intro puj_new q v a w hq hqv haw hne' hne1 hne2 hnotS hMdjS' hqS hvS hvp hqM hvM haQ
      set e_new : Finset (Fin 13) := {q, v}
      set e_old : Finset (Fin 13) := {a, w}
      have he_new_sub : e_new ∈ rem06W := (Finset.mem_sdiff.mp hqv).1
      have he_new_notM : e_new ∉ Mj ∧ e_new ∉ Mj' := by
        have hnotU := (Finset.mem_sdiff.mp hqv).2; rw [← hbase.2.2.2.2.2.2.2.2.1, Finset.mem_union] at hnotU; push Not at hnotU; exact hnotU
      set Mj_new := insert e_new (Mj.erase e_old)
      have hcard_eq : Mj_new.card = Mj.card := by
        rw [Finset.card_insert_of_notMem (fun h => he_new_notM.1 (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem haw]
        have hpos : 0 < Mj.card := Finset.card_pos.mpr ⟨e_old, haw⟩; omega
      have hle := htest puj_new Mj_new hne' hne1 hne2 hnotS
        (Finset.insert_subset he_new_sub ((Finset.erase_subset _ _).trans hbase.1))
        (Finset.disjoint_insert_left.mpr ⟨he_new_notM.2, hbase.2.1.mono_left (Finset.erase_subset _ _)⟩)
        (fun e he => by
          rcases Finset.mem_insert.mp he with rfl | heM
          · exact Finset.disjoint_left.mpr fun x hx hxS => by
              simp only [e_new, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx <;> rw [hx] at hxS
              · rcases Finset.mem_insert.mp hxS with h | h; exact hP_ne_Q _ (eP puj_new).2 q hq h.symm; exact hqS h
              · rcases Finset.mem_insert.mp hxS with h | h; exact hvp h; exact hvS h
          · exact hMdjS' e heM)
        (fun e1 h1 e2 h2 hne => by
          rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
          · exact (hne rfl).elim
          · exact Finset.disjoint_left.mpr fun x hx1 hx2 => by simp only [e_new, Finset.mem_insert, Finset.mem_singleton] at hx1; rcases hx1 with hx1 | hx1 <;> rw [hx1] at hx2; exact hqM e2 h2M hx2; exact hvM e2 h2M hx2
          · exact (Finset.disjoint_left.mpr fun x hx1 hx2 => by simp only [e_new, Finset.mem_insert, Finset.mem_singleton] at hx1; rcases hx1 with hx1 | hx1 <;> rw [hx1] at hx2; exact hqM e1 h1M hx2; exact hvM e1 h1M hx2).symm
          · exact hbase.2.2.2.1 e1 (Finset.mem_of_mem_erase h1M) e2 (Finset.mem_of_mem_erase h2M) hne)
      rw [hPhi_st, hcard_eq] at hle
      have hsum_le : ∑ x ∈ Q, rd x * rd x ≤ ∑ x ∈ Q, rdOf Mj_new Mj' x * rdOf Mj_new Mj' x := by omega
      -- Compute rdOf Mj_new Mj' x vs rd x for EVERY x in Q!
      have he_old_in : e_old ∈ rem06W := hbase.1 haw
      have he_old_notM' : e_old ∉ Mj' := fun hm => Finset.disjoint_left.mp hbase.2.1 haw hm
      have hrem_new_eq : rem06W \ (Mj_new ∪ Mj') = insert e_old (remW.erase e_new) := by
        ext e; simp only [Mj_new, remW, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        rw [← hbase.2.2.2.2.2.2.2.2.1]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨heR, hnot⟩; push Not at hnot
          by_cases h1 : e = e_old; exact Or.inl h1
          exact Or.inr ⟨hnot.1.1, heR, fun hm => by rcases hm with hM | hM'; exact hnot.1.2 h1 hM; exact hnot.2 hM'⟩
        · rintro (rfl | ⟨hne, heR, hnot⟩)
          · refine ⟨he_old_in, fun hm => ?_⟩
            rcases hm with (h1 | ⟨h2, _⟩) | h3
            · exact he_new_notM.1 (h1 ▸ haw)
            · exact h2 rfl
            · exact he_old_notM' h3
          · refine ⟨heR, fun hm => ?_⟩
            rcases hm with (h1 | ⟨_, h2⟩) | h3
            · exact hne h1
            · exact hnot (Or.inl h2)
            · exact hnot (Or.inr h3)
      have he_old_not_remW : e_old ∉ remW := fun h => (Finset.mem_sdiff.mp h).2 (hbase.2.2.2.2.2.2.2.2.1 ▸ Finset.mem_union_left _ haw)
      have hrd_formula : ∀ x : Fin 13, rdOf Mj_new Mj' x = rd x + (if x ∈ e_old then 1 else 0) - (if x ∈ e_new then 1 else 0) := fun x => by
        dsimp only [rdOf, rd]; rw [hrem_new_eq, Finset.filter_insert]
        have h2 : (remW.erase e_new).filter (fun e => x ∈ e) = (remW.filter fun e => x ∈ e).erase e_new := by
          ext e; simp only [Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [h2]
        have hnot : e_old ∉ (remW.filter fun e => x ∈ e).erase e_new := fun hm => he_old_not_remW (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
        by_cases ho : x ∈ e_old <;> by_cases hn : x ∈ e_new
        · have hmem : e_new ∈ remW.filter fun e => x ∈ e := Finset.mem_filter.mpr ⟨hqv, hn⟩
          have hpos : 0 < (remW.filter fun e => x ∈ e).card := Finset.card_pos.mpr ⟨e_new, hmem⟩
          simp only [if_pos ho, if_pos hn]; rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hmem]; omega
        · have hnm : e_new ∉ remW.filter fun e => x ∈ e := fun hm => hn (Finset.mem_filter.mp hm).2
          simp only [if_pos ho, if_neg hn]; rw [Finset.card_insert_of_notMem hnot, Finset.erase_eq_of_notMem hnm]; omega
        · have hmem : e_new ∈ remW.filter fun e => x ∈ e := Finset.mem_filter.mpr ⟨hqv, hn⟩
          simp only [if_neg ho, if_pos hn]; rw [Finset.card_erase_of_mem hmem]; omega
        · have hnm : e_new ∉ remW.filter fun e => x ∈ e := fun hm => hn (Finset.mem_filter.mp hm).2
          simp only [if_neg ho, if_neg hn]; rw [Finset.erase_eq_of_notMem hnm]; omega
      -- Note q not in e_old? Wait: q could be w?! If q = w then q is matched in Mj, impossible if caller passes q not in any e in Mj!
      -- Actually q in e_new! Check rd q >= 1 (since e_new in remW)!
      have hrdq_pos : 1 ≤ rd q := Finset.card_pos.mpr ⟨e_new, Finset.mem_filter.mpr ⟨hqv, by simp [e_new]⟩⟩
      -- If w not in Q: then for EVERY x in Q, x in e_old => x = a => x = v => x in e_new, so rd_new x <= rd x for ALL x in Q,
      -- and at q: q != a (if q = a then q = v -> {q, v} has card 1, impossible!) and q != w (w not in Q!), so rd_new q = rd q - 1 < rd q!
      have hqv_ne : q ≠ v := fun h => by
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he_new_sub).1).1).2
        dsimp only [e_new] at this; rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
      have hqa : q ≠ a := fun h => hqv_ne (haQ (h ▸ hq) ▸ h)
      by_cases hwQ : w ∈ Q
      · refine ⟨hwQ, ?_⟩
        by_cases hqw : q = w
        · subst hqw; omega
        · -- Every x in Q \ {q, w} has rd_new x <= rd x!
          have hother : ∀ x ∈ Q, x ≠ q → x ≠ w → rdOf Mj_new Mj' x ≤ rd x := fun x hx hxq hxw => by
            rw [hrd_formula x]
            by_cases hxo : x ∈ e_old
            · simp only [e_old, Finset.mem_insert, Finset.mem_singleton] at hxo
              rcases hxo with rfl | rfl
              · have hav : x = v := haQ hx
                have hxn : x ∈ e_new := by simp [e_new, hav]
                rw [if_pos hxn]; split_ifs <;> omega
              · exact (hxw rfl).elim
            · simp [hxo]
          have hq_new : rdOf Mj_new Mj' q = rd q - 1 := by
            rw [hrd_formula q]
            have hqno : q ∉ e_old := by simp [e_old, hqa, hqw]
            have hqn : q ∈ e_new := by simp [e_new]
            simp [hqno, hqn]
          have hw_new : rdOf Mj_new Mj' w ≤ rd w + 1 := by
            rw [hrd_formula w]; split_ifs <;> omega
          -- Split sum over {q, w} and Q \ {q, w}!
          have hqw_sub : ({q, w} : Finset (Fin 13)) ⊆ Q := fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hq; exact hwQ
          have hsp1 := Finset.sum_sdiff hqw_sub (f := fun x => rd x * rd x)
          have hsp2 := Finset.sum_sdiff hqw_sub (f := fun x => rdOf Mj_new Mj' x * rdOf Mj_new Mj' x)
          have hrest_le : ∑ x ∈ Q \ {q, w}, rdOf Mj_new Mj' x * rdOf Mj_new Mj' x ≤ ∑ x ∈ Q \ {q, w}, rd x * rd x :=
            Finset.sum_le_sum fun x hx => by
              have hle' := hother x (Finset.mem_sdiff.mp hx).1 (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h]))
                (fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h]))
              exact Nat.mul_le_mul hle' hle'
          rw [Finset.sum_pair hqw] at hsp1 hsp2
          have hpair_le : rd q * rd q + rd w * rd w ≤ rdOf Mj_new Mj' q * rdOf Mj_new Mj' q + rdOf Mj_new Mj' w * rdOf Mj_new Mj' w := by omega
          rw [hq_new] at hpair_le
          have hw_sq : rdOf Mj_new Mj' w * rdOf Mj_new Mj' w ≤ (rd w + 1) * (rd w + 1) := Nat.mul_le_mul hw_new hw_new
          have hsq : rd q * rd q + rd w * rd w ≤ (rd q - 1) * (rd q - 1) + (rd w + 1) * (rd w + 1) := hpair_le.trans (Nat.add_le_add_left hw_sq _)
          -- (rd q)^2 - (rd q - 1)^2 = 2*rd q - 1 <= 2*rd w + 1 => rd q <= rd w + 1!
          have h1 : (rd q - 1) * (rd q - 1) + 2 * rd q = rd q * rd q + 1 := by
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hrdq_pos; rw [ht, Nat.add_sub_cancel_left]; ring
          nlinarith
      · exfalso
        have hall_le : ∀ x ∈ Q, rdOf Mj_new Mj' x ≤ rd x := fun x hx => by
          rw [hrd_formula x]
          by_cases hxo : x ∈ e_old
          · simp only [e_old, Finset.mem_insert, Finset.mem_singleton] at hxo
            rcases hxo with rfl | rfl
            · have hav : x = v := haQ hx
              have hxn : x ∈ e_new := by simp [e_new, hav]
              rw [if_pos hxn]; split_ifs <;> omega
            · exact (hwQ hx).elim
          · simp [hxo]
        have hq_lt : rdOf Mj_new Mj' q < rd q := by
          rw [hrd_formula q]
          have hqw : q ≠ w := fun h => hwQ (h ▸ hq)
          have hqno : q ∉ e_old := by simp [e_old, hqa, hqw]
          have hqn : q ∈ e_new := by simp [e_new]
          simp [hqno, hqn]; omega
        have hlt : ∑ x ∈ Q, rdOf Mj_new Mj' x * rdOf Mj_new Mj' x < ∑ x ∈ Q, rd x * rd x :=
          Finset.sum_lt_sum (fun x hx => Nat.mul_le_mul (hall_le x hx) (hall_le x hx)) ⟨q, hq, Nat.mul_lt_mul_of_lt_of_lt hq_lt hq_lt⟩
        omega
    -- Now assemble the 3 conjuncts of hopt_move!
    refine ⟨?_, ?_, ?_⟩
    · intro q hq v hqv hqS hqM hvS hvp hvM
      exact hadd_contra puj q v hq hqv hbase.2.2.2.2.1 hbase.2.2.2.2.2.1 hbase.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.1
        hbase.2.2.1 hqS hvS hvp hqM hvM
    · intro q hq v w hqv hqS hqM hvS hvp hvw
      exact hswap_ge puj q v v w hq hqv hvw hbase.2.2.2.2.1 hbase.2.2.2.2.2.1 hbase.2.2.2.2.2.2.1 hbase.2.2.2.2.2.2.2.1
        (fun e he => hbase.2.2.1 e (Finset.mem_of_mem_erase he)) hqS hvS hvp
        (fun e he => hqM e (Finset.mem_of_mem_erase he))
        (fun e he hv_in => Finset.disjoint_left.mp (hbase.2.2.2.1 e (Finset.mem_of_mem_erase he) {v, w} hvw (Finset.ne_of_mem_erase he)) hv_in (by simp))
        (fun _ => rfl)
    · -- u-P swap!
      intro q hq hqp hqS hqM p' hp1' hp2' hpu0' hpu1' hp'S
      have hp'ne : p' ≠ puj' := by rcases hsym with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩; exact hpu1'; exact hpu0'
      have hp'ne_j : p' ≠ puj := by rcases hsym with ⟨_, rfl, _, _, _⟩ | ⟨_, rfl, _, _, _⟩; exact hpu0'; exact hpu1'
      have hpuj_notM : ∀ e ∈ Mj, (eP puj : Fin 13) ∉ e := fun e he hm => Finset.disjoint_left.mp (hbase.2.2.1 e he) hm (Finset.mem_insert_self _ _)
      by_cases hp'M : ∃ e ∈ Mj, (eP p' : Fin 13) ∈ e
      · obtain ⟨e, heM, hp'in⟩ := hp'M
        have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hbase.1 heM)).1).1).2
        have h1c : (e.erase (eP p' : Fin 13)).card = 1 := by rw [Finset.card_erase_of_mem hp'in, he2]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
        have heeq : e = {(eP p' : Fin 13), w} := (Finset.insert_erase hp'in).symm.trans (by rw [hw])
        have hres := hswap_ge p' q (eP puj : Fin 13) (eP p' : Fin 13) w hq hqp (heeq ▸ heM)
          hp'ne hp1' hp2' hp'S
          (fun e' he' => Finset.disjoint_right.mpr fun z hz hze' => by
            rcases Finset.mem_insert.mp hz with rfl | hzS
            · exact Finset.disjoint_left.mp (hbase.2.2.2.1 e' (Finset.mem_of_mem_erase he') e heM (heeq ▸ Finset.ne_of_mem_erase he')) hze' hp'in
            · exact Finset.disjoint_left.mp (hbase.2.2.1 e' (Finset.mem_of_mem_erase he')) hze' (Finset.mem_insert_of_mem hzS))
          hqS hbase.2.2.2.2.2.2.2.1 (fun h => hp'ne_j (eP.injective (Subtype.ext h)).symm)
          (fun e' he' => hqM e' (Finset.mem_of_mem_erase he'))
          (fun e' he' => hpuj_notM e' (Finset.mem_of_mem_erase he'))
          (fun h => (hP_ne_Q _ (eP p').2 _ h rfl).elim)
        exact ⟨w, hres.1, heeq ▸ heM, hres.2⟩
      · push Not at hp'M
        exfalso
        exact hadd_contra p' q (eP puj : Fin 13) hq hqp hp'ne hp1' hp2' hp'S
          (fun e he => Finset.disjoint_right.mpr fun z hz hze => by
            rcases Finset.mem_insert.mp hz with rfl | hzS
            · exact hp'M e he hze
            · exact Finset.disjoint_left.mp (hbase.2.2.1 e he) hze (Finset.mem_insert_of_mem hzS))
          hqS hbase.2.2.2.2.2.2.2.1 (fun h => hp'ne_j (eP.injective (Subtype.ext h)).symm) hqM hpuj_notM
  have hopt0 := hopt_move S0 pu0 pu1 M0 M1 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  have hopt1 := hopt_move S1 pu1 pu0 M1 M0 (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
  -- Helper: U_P = Finset.univ \ {p1, p2, pu0, pu1} has card 3!
  set UP : Finset (Fin 7) := Finset.univ \ {p1, p2, pu0, pu1}
  have hUP3 : UP.card = 3 := by
    have hc4 : ({p1, p2, pu0, pu1} : Finset (Fin 7)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hp12, hpu0_1.symm, hpu1_1.symm]),
        Finset.card_insert_of_notMem (by simp [hpu0_2.symm, hpu1_2.symm]), Finset.card_pair hpu01]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hc4]
  -- =========================================================================
  -- CLAIM 1 (r = 2, D = 4): For every q in Q, rd q <= 4!
  -- =========================================================================
  have hrd_Q_le4 : ∀ q ∈ Q, rd q ≤ 4 := by
    intro qstar hqstar
    by_contra hgt
    have hM5 : rd qstar = 5 := by have := hrd_add_hQ qstar hqstar; omega
    have hd0 : dQ qstar = 0 := by have := hrd_add_hQ qstar hqstar; omega
    have hh0 : hQ qstar = 0 := by have := hrd_add_hQ qstar hqstar; omega
    have hq_notS0 : qstar ∉ S0 := by dsimp only [dQ] at hd0; split_ifs at hd0 <;> omega
    have hq_notS1 : qstar ∉ S1 := by dsimp only [dQ] at hd0; split_ifs at hd0 <;> omega
    have hq_notM0 : ∀ e ∈ M0, qstar ∉ e := fun e he hm => by
      have hm0 : ∃ e ∈ M0, qstar ∈ e := ⟨e, he, hm⟩
      dsimp only [hQ] at hh0; rw [if_pos hm0] at hh0; omega
    have hq_notM1 : ∀ e ∈ M1, qstar ∉ e := fun e he hm => by
      have hm1 : ∃ e ∈ M1, qstar ∈ e := ⟨e, he, hm⟩
      dsimp only [hQ] at hh0; rw [if_pos hm1] at hh0; omega
    -- Split qstar's 5 neighbors in remW into RQ (subset Q.erase qstar) and RP (subset P)!
    set RQ := Q.filter fun q' => ({qstar, q'} : Finset (Fin 13)) ∈ remW
    set RP := P.filter fun p => ({qstar, p} : Finset (Fin 13)) ∈ remW
    have hR_sum5 : RQ.card + RP.card = 5 := by
      have hcard_eq : rd qstar = (RQ ∪ RP).card := by
        refine Finset.card_bij (fun e he => (e.erase qstar).min' (by
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1).2
          rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, h2]; omega)) ?_ ?_ ?_
        · intro e he
          have heR := (Finset.mem_filter.mp he).1; have hq_in := (Finset.mem_filter.mp he).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).1).1).2
          have h1c : (e.erase qstar).card = 1 := by rw [Finset.card_erase_of_mem hq_in, h2]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
          have hmin : (e.erase qstar).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
          have heeq : e = {qstar, w} := (Finset.insert_erase hq_in).symm.trans (by rw [hw])
          rw [hmin]
          rcases hW_all w with rfl | hwP | hwQ
          · exact ((Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2 (by rw [heeq]; simp)).elim
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwP, heeq ▸ heR⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwQ, heeq ▸ heR⟩)
        · intro e1 h1 e2 h2 heq
          have h1q := (Finset.mem_filter.mp h1).2; have h2q := (Finset.mem_filter.mp h2).2
          have h1c : (e1.erase qstar).card = 1 := by rw [Finset.card_erase_of_mem h1q, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1).1).2]
          have h2c : (e2.erase qstar).card = 1 := by rw [Finset.card_erase_of_mem h2q, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1).1).2]
          obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp h1c; obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp h2c
          have hm1 : (e1.erase qstar).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
          have hm2 : (e2.erase qstar).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
          rw [hm1, hm2] at heq; subst heq; rw [← Finset.insert_erase h1q, hw1, ← Finset.insert_erase h2q, hw2]
        · intro w hw
          have hwR : ({qstar, w} : Finset (Fin 13)) ∈ remW := by
            rcases Finset.mem_union.mp hw with h | h <;> exact (Finset.mem_filter.mp h).2
          have hne : qstar ≠ w := fun h => by
            have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).1).1).2
            rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
          refine ⟨{qstar, w}, Finset.mem_filter.mpr ⟨hwR, by simp⟩, ?_⟩
          have her : ({qstar, w} : Finset (Fin 13)).erase qstar = {w} := by ext x; simp; intro h; rw [h]; exact hne.symm
          simp [her]
      rw [Finset.card_union_of_disjoint (hPQ.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hM5] at hcard_eq
      exact hcard_eq.symm
    have hRP_le3 : RP.card ≤ 3 := by
      have hsub : RP ⊆ P.filter fun p => ({qstar, p} : Finset (Fin 13)) ∈ rem06 := fun p hp =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).2).1).1⟩
      have h1 := (Finset.card_le_card hsub).trans (hRP06 qstar hqstar)
      split_ifs at h1 <;> omega
    have hRQ_sub : RQ ⊆ Q.erase qstar := fun q' hq' => Finset.mem_erase.mpr ⟨fun h => by
      subst h; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq').2).1).1).1).2
      rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega, (Finset.mem_filter.mp hq').1⟩
    -- Define H = {q in Q.erase qstar | rd q >= 4}! Every q in H has dQ q + hQ q <= 1!
    set H := (Q.erase qstar).filter fun q => 4 ≤ rd q
    have hH_dh1 : ∀ q ∈ H, dQ q + hQ q ≤ 1 := fun q hq => by
      have := hrd_add_hQ q (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
      have := (Finset.mem_filter.mp hq).2; omega
    -- RQ and H are DISJOINT! (If q in RQ cap H, dQ q + hQ q <= 1 => free in color 0 OR color 1 => contradicts 1-add!)
    have hRQ_H_dj : Disjoint RQ H := Finset.disjoint_left.mpr fun q hqRQ hqH => by
      have hdh := hH_dh1 q hqH
      have hqQ := (Finset.mem_filter.mp hqRQ).1
      have hR := (Finset.mem_filter.mp hqRQ).2
      have hq_not_pu0 : q ≠ (eP pu0 : Fin 13) := (hP_ne_Q _ (eP pu0).2 q hqQ).symm
      have hq_not_pu1 : q ≠ (eP pu1 : Fin 13) := (hP_ne_Q _ (eP pu1).2 q hqQ).symm
      by_cases h0S : q ∈ S0
      · have h1S : q ∉ S1 := by dsimp only [dQ] at hdh; rw [if_pos h0S] at hdh; split_ifs at hdh <;> omega
        have h1M : ∀ e ∈ M1, q ∉ e := fun e he hm => by
          have hm1 : ∃ e ∈ M1, q ∈ e := ⟨e, he, hm⟩
          dsimp only [dQ, hQ] at hdh; rw [if_pos h0S, if_pos hm1] at hdh; omega
        exact hopt1.1 qstar hqstar q hR hq_notS1 hq_notM1 h1S hq_not_pu1 h1M
      · by_cases h0M : ∃ e ∈ M0, q ∈ e
        · have h1S : q ∉ S1 := by dsimp only [dQ, hQ] at hdh; rw [if_pos h0M] at hdh; split_ifs at hdh <;> omega
          have h1M : ∀ e ∈ M1, q ∉ e := fun e he hm => by
            have hm1 : ∃ e ∈ M1, q ∈ e := ⟨e, he, hm⟩
            dsimp only [hQ] at hdh; rw [if_pos h0M, if_pos hm1] at hdh; omega
          exact hopt1.1 qstar hqstar q hR hq_notS1 hq_notM1 h1S hq_not_pu1 h1M
        · push Not at h0M
          exact hopt0.1 qstar hqstar q hR hq_notS0 hq_notM0 h0S hq_not_pu0 h0M
    have hH_le : H.card + RQ.card ≤ 4 := by
      have hsub : H ∪ RQ ⊆ Q.erase qstar := Finset.union_subset (Finset.filter_subset _ _) hRQ_sub
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hRQ_H_dj.symm, Finset.card_erase_of_mem hqstar, hQ5] at hc; exact hc
    -- Helper: in color j (0 or 1), count matches from H to P: m0, m1!
    set H_M0 := H.filter fun q => ∃ e ∈ M0, q ∈ e
    set H_M1 := H.filter fun q => ∃ e ∈ M1, q ∈ e
    have hHM_sum : H_M0.card + H_M1.card + (H.filter fun q => q ∈ S0).card + (H.filter fun q => q ∈ S1).card ≤ H.card := by
      have h1 : ∀ q ∈ H, (if ∃ e ∈ M0, q ∈ e then 1 else 0) + (if ∃ e ∈ M1, q ∈ e then 1 else 0) +
          (if q ∈ S0 then 1 else 0) + (if q ∈ S1 then 1 else 0) ≤ 1 := fun q hq => by
        have := hH_dh1 q hq; dsimp only [dQ, hQ] at this; omega
      have hs := Finset.sum_le_sum h1
      simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, mul_one] at hs
      omega
    -- Helper: in color j, EVERY p in RP (if p != eP puj) is in Sj cap P OR matched to some q in H_Mj!
    -- And if eP puj in RP, then EVERY p' in UP (size 3!) is in Sj cap P OR matched to some q in H_Mj!
    have hcol_P_bound : ∀ (Sj : Finset (Fin 13)) (puj : Fin 7) (Mj : Finset (Finset (Fin 13))) (HMj : Finset (Fin 13)),
        ((Sj = S0 ∧ puj = pu0 ∧ Mj = M0 ∧ HMj = H_M0) ∨ (Sj = S1 ∧ puj = pu1 ∧ Mj = M1 ∧ HMj = H_M1)) →
        RP.card ≤ (Sj ∩ P).card + HMj.card ∧
        ((eP puj : Fin 13) ∈ RP → 3 ≤ (Sj ∩ P).card + HMj.card) ∧
        (HMj.card = 0 → RQ ⊆ Sj ∧ RP ⊆ Sj ∩ P) := by
      intro Sj puj Mj HMj hsym
      have hoptj : (∀ q ∈ Q, ∀ v : Fin 13, ({q, v} : Finset (Fin 13)) ∈ remW →
          q ∉ Sj → (∀ e ∈ Mj, q ∉ e) → v ∉ Sj → v ≠ (eP puj : Fin 13) → (∀ e ∈ Mj, v ∉ e) → False) ∧
        (∀ q ∈ Q, ∀ v w : Fin 13, ({q, v} : Finset (Fin 13)) ∈ remW →
          q ∉ Sj → (∀ e ∈ Mj, q ∉ e) → v ∉ Sj → v ≠ (eP puj : Fin 13) → ({v, w} : Finset (Fin 13)) ∈ Mj →
          w ∈ Q ∧ rd q - 1 ≤ rd w) ∧
        (∀ q ∈ Q, ({q, (eP puj : Fin 13)} : Finset (Fin 13)) ∈ remW →
          q ∉ Sj → (∀ e ∈ Mj, q ∉ e) →
          ∀ p' : Fin 7, p' ≠ p1 → p' ≠ p2 → p' ≠ pu0 → p' ≠ pu1 → (eP p' : Fin 13) ∉ Sj →
          ∃ w ∈ Q, ({(eP p' : Fin 13), w} : Finset (Fin 13)) ∈ Mj ∧ rd q - 1 ≤ rd w) := by
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩; exact hopt0; exact hopt1
      have hqS : qstar ∉ Sj := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hq_notS0; exact hq_notS1
      have hqM : ∀ e ∈ Mj, qstar ∉ e := by rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hq_notM0; exact hq_notM1
      have hMj_m : ∀ e1 ∈ Mj, ∀ e2 ∈ Mj, e1 ≠ e2 → Disjoint e1 e2 := by rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hM0_m; exact hM1_m
      have hMj_sub : Mj ⊆ rem06W := by rcases hsym with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩; exact hM0_sub; exact hM1_sub
      have hHM_eq : ∀ w, w ∈ HMj ↔ w ∈ H ∧ ∃ e ∈ Mj, w ∈ e := fun w => by
        rcases hsym with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> simp [H_M0, H_M1]
      -- Helper: any S_P subset P where every p in S_P \ Sj is matched to some q in HMj has S_P.card <= (Sj cap P).card + HMj.card!
      have hmatch_le : ∀ (SP : Finset (Fin 13)), SP ⊆ P →
          (∀ p ∈ SP, p ∉ Sj → ∃ w ∈ HMj, ({p, w} : Finset (Fin 13)) ∈ Mj) →
          SP.card ≤ (Sj ∩ P).card + HMj.card := fun SP hSPsub hblk => by
        set Uncov := SP \ (Sj ∩ P)
        have hUncov_le : Uncov.card ≤ HMj.card := by
          let g : Fin 13 → Fin 13 := fun p => if h : p ∈ Uncov then
            Classical.choose (hblk p (Finset.mem_sdiff.mp h).1 (fun hS => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mpr ⟨hS, hSPsub (Finset.mem_sdiff.mp h).1⟩))) else qstar
          refine Finset.card_le_card_of_injOn g (fun p hp => by
            rw [Finset.mem_coe] at hp ⊢; dsimp only [g]; rw [dif_pos hp]
            exact (Classical.choose_spec (hblk p (Finset.mem_sdiff.mp hp).1 (fun hS => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨hS, hSPsub (Finset.mem_sdiff.mp hp).1⟩)))).1)
            (fun a ha b hb heq => by
              rw [Finset.mem_coe] at ha hb
              dsimp only [g] at heq; rw [dif_pos ha, dif_pos hb] at heq
              have ha' : a ∉ Sj := fun hS => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mpr ⟨hS, hSPsub (Finset.mem_sdiff.mp ha).1⟩)
              have hb' : b ∉ Sj := fun hS => (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mpr ⟨hS, hSPsub (Finset.mem_sdiff.mp hb).1⟩)
              set w := Classical.choose (hblk a (Finset.mem_sdiff.mp ha).1 ha')
              have hwHM : w ∈ HMj := (Classical.choose_spec (hblk a (Finset.mem_sdiff.mp ha).1 ha')).1
              have h1 : ({a, w} : Finset (Fin 13)) ∈ Mj := (Classical.choose_spec (hblk a (Finset.mem_sdiff.mp ha).1 ha')).2
              have h2 : ({b, w} : Finset (Fin 13)) ∈ Mj := by rw [heq]; exact (Classical.choose_spec (hblk b (Finset.mem_sdiff.mp hb).1 hb')).2
              have he_eq : ({a, w} : Finset (Fin 13)) = {b, w} := by
                by_contra hne
                exact Finset.disjoint_left.mp (hMj_m _ h1 _ h2 hne)
                  (by simp : w ∈ ({a, w} : Finset (Fin 13))) (by simp : w ∈ ({b, w} : Finset (Fin 13)))
              have ha_in : a ∈ ({b, w} : Finset (Fin 13)) := he_eq ▸ (by simp : a ∈ ({a, w} : Finset (Fin 13)))
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
              rcases ha_in with hab | haw
              · exact hab
              · exact (hP_ne_Q a (hSPsub (Finset.mem_sdiff.mp ha).1) w (Finset.mem_of_mem_erase (Finset.mem_filter.mp ((hHM_eq w).mp hwHM).1).1) haw).elim)
        have hcov : SP ⊆ (Sj ∩ P) ∪ Uncov := fun p hp => by by_cases h : p ∈ Sj ∩ P; exact Finset.mem_union_left _ h; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
        exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hUncov_le _))
      have hUP_blk : (eP puj : Fin 13) ∈ RP → 3 ≤ (Sj ∩ P).card + HMj.card := fun hpuRP => by
        have hR := (Finset.mem_filter.mp hpuRP).2
        have h3 : (UP.image fun p => (eP p : Fin 13)).card = 3 := by
          rw [Finset.card_image_of_injective _ (fun a b h => eP.injective (Subtype.ext h)), hUP3]
        rw [← h3]
        refine hmatch_le (UP.image fun p => (eP p : Fin 13)) (Finset.image_subset_iff.mpr fun p _ => (eP p).2) (fun p hp hpS => ?_)
        obtain ⟨p', hp'UP, rfl⟩ := Finset.mem_image.mp hp
        have hnot := (Finset.mem_sdiff.mp hp'UP).2; simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; push Not at hnot
        obtain ⟨w, hwQ, hwM, hwrd⟩ := hoptj.2.2 qstar hqstar hR hqS hqM p' hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2 hpS
        have hwne : w ≠ qstar := fun h => hqM _ hwM (by rw [h]; simp)
        exact ⟨w, (hHM_eq w).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwQ⟩, by omega⟩, _, hwM, by simp⟩, hwM⟩
      have hRP_blk : ∀ p ∈ RP, p ≠ (eP puj : Fin 13) → p ∉ Sj → ∃ w ∈ HMj, ({p, w} : Finset (Fin 13)) ∈ Mj := fun p hp hne hpS => by
        have hR := (Finset.mem_filter.mp hp).2
        by_cases hpM : ∃ e ∈ Mj, p ∈ e
        · obtain ⟨e, heM, hp_in⟩ := hpM
          have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hMj_sub heM)).1).1).2
          have h1c : (e.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp_in, he2]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
          have heeq : e = {p, w} := (Finset.insert_erase hp_in).symm.trans (by rw [hw])
          obtain ⟨hwQ, hwrd⟩ := hoptj.2.1 qstar hqstar p w hR hqS hqM hpS hne (heeq ▸ heM)
          have hwne : w ≠ qstar := fun h => hqM e heM (by rw [heeq, h]; simp)
          exact ⟨w, (hHM_eq w).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwQ⟩, by omega⟩, e, heM, by rw [heeq]; simp⟩, heeq ▸ heM⟩
        · push Not at hpM; exact (hoptj.1 qstar hqstar p hR hqS hqM hpS hne hpM).elim
      refine ⟨?_, hUP_blk, ?_⟩
      · by_cases hpuRP : (eP puj : Fin 13) ∈ RP
        · exact hRP_le3.trans (hUP_blk hpuRP)
        · exact hmatch_le RP (Finset.filter_subset _ _) (fun p hp hpS => hRP_blk p hp (fun h => hpuRP (h ▸ hp)) hpS)
      · intro hHM0
        have hnoHM : ∀ w, w ∉ HMj := fun w hm => by rw [Finset.card_eq_zero.mp hHM0] at hm; simp at hm
        have hSjP_le2 : (Sj ∩ P).card ≤ 2 := by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; omega; omega
        have hpu_notRP : (eP puj : Fin 13) ∉ RP := fun h => by have := hUP_blk h; omega
        refine ⟨fun q' hq' => ?_, fun p hp => ?_⟩
        · by_contra hnotS
          have hR := (Finset.mem_filter.mp hq').2; have hq'Q := (Finset.mem_filter.mp hq').1
          have hne_pu : q' ≠ (eP puj : Fin 13) := (hP_ne_Q _ (eP puj).2 q' hq'Q).symm
          by_cases hq'M : ∃ e ∈ Mj, q' ∈ e
          · obtain ⟨e, heM, hq'_in⟩ := hq'M
            have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hMj_sub heM)).1).1).2
            have h1c : (e.erase q').card = 1 := by rw [Finset.card_erase_of_mem hq'_in, he2]
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1c
            have heeq : e = {q', w} := (Finset.insert_erase hq'_in).symm.trans (by rw [hw])
            obtain ⟨hwQ, hwrd⟩ := hoptj.2.1 qstar hqstar q' w hR hqS hqM hnotS hne_pu (heeq ▸ heM)
            have hwne : w ≠ qstar := fun h => hqM e heM (by rw [heeq, h]; simp)
            exact hnoHM w ((hHM_eq w).mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwQ⟩, by omega⟩, e, heM, by rw [heeq]; simp⟩)
          · push Not at hq'M; exact hoptj.1 qstar hqstar q' hR hqS hqM hnotS hne_pu hq'M
        · by_contra hnotSP
          have hpP := (Finset.mem_filter.mp hp).1
          have hpS : p ∉ Sj := fun h => hnotSP (Finset.mem_inter.mpr ⟨h, hpP⟩)
          obtain ⟨w, hw, _⟩ := hRP_blk p hp (fun h => hpu_notRP (h ▸ hp)) hpS
          exact hnoHM w hw
    have hb0 := hcol_P_bound S0 pu0 M0 H_M0 (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    have hb1 := hcol_P_bound S1 pu1 M1 H_M1 (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    -- Helper: if |Sj cap P| = 2, then |Ej| = 2 and Sj cap (Q \ {qstar}) = Q \ {qstar} (so H subset Sj!!)!
    have hSP2_covQ : ∀ (Ej : Finset (Finset (Fin 13))) (Sj : Finset (Fin 13)),
        ((Ej = E0 ∧ Sj = S0) ∨ (Ej = E1 ∧ Sj = S1)) →
        (Sj ∩ P).card = 2 → Q.erase qstar ⊆ Sj ∧ Ej.card = 2 := by
      intro Ej Sj hsym h2
      have hEj2 : Ej.card = 2 := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have h4 : 4 ≤ (Sj ∩ Q).card := by rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hqnot : qstar ∉ Sj := by rcases hsym with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hq_notS0; exact hq_notS1
      have hsub : Sj ∩ Q ⊆ Q.erase qstar := fun q hq => Finset.mem_erase.mpr ⟨fun h => hqnot (h ▸ (Finset.mem_inter.mp hq).1), (Finset.mem_inter.mp hq).2⟩
      have heq : Sj ∩ Q = Q.erase qstar := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hqstar, hQ5]; omega)
      exact ⟨fun q hq => (Finset.mem_inter.mp (heq.symm ▸ hq)).1, hEj2⟩
    -- Helper: BOTH S0 and S1 covering Q.erase qstar and sharing a P-vertex p0 with E0.card = E1.card = 2 is IMPOSSIBLE by linearity!
    have hno_both_cov4 : ∀ p ∈ P, p ∈ S0 → p ∈ S1 → Q.erase qstar ⊆ S0 → Q.erase qstar ⊆ S1 → False := fun p hpP hp0 hp1 hcov0 hcov1 => by
      -- Since p in S0, some X0 in E0 contains p; since p in S1, some X1 in E1 contains p!
      -- Every block in E0 u E1 avoids qstar and has |X cap Q| >= 2, and |Q.erase qstar| = 4!
      -- Also X0 != X1 (E0, E1 disjoint!) and p in X0 cap X1 => X0 cap X1 cap Q = empty (by linearity!)!
      -- Therefore X0 cap Q (size >= 2) and X1 cap Q (size >= 2) are DISJOINT subsets of Q.erase qstar (size 4),
      -- so X0 cap Q and X1 cap Q PARTITION Q.erase qstar (each size 2)!
      -- Now E0 has a 2nd block X0' (since hcov0 covers Q.erase qstar \ X0, size 2!), so X0' cap Q = Q.erase qstar \ (X0 cap Q) = X1 cap Q (size 2)!
      -- Thus X0' and X1 share 2 vertices of Q (and X0' != X1 since E0, E1 disjoint!) -> VIOLATES LINEARITY!
      obtain ⟨X0, hX0E0, hpX0⟩ := Finset.mem_biUnion.mp hp0
      obtain ⟨X1, hX1E1, hpX1⟩ := Finset.mem_biUnion.mp hp1
      have hX01_ne : X0 ≠ X1 := fun h => Finset.disjoint_left.mp hE01_dj hX0E0 (h ▸ hX1E1)
      have hX01_djQ : Disjoint (X0 ∩ Q) (X1 ∩ Q) := Finset.disjoint_left.mpr fun q h1 h2 => by
        have h2s : ({p, q} : Finset _) ⊆ X0 ∩ X1 := fun w hw => by simp at hw; rw [Finset.mem_inter]; rcases hw with rfl | rfl; exact ⟨hpX0, hpX1⟩; exact ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
        have hc := (Finset.card_le_card h2s).trans (hlin X0 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE0_sub hX0E0)).1).1
          X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE1_sub hX1E1)).1).1 hX01_ne)
        rw [Finset.card_pair (hP_ne_Q p hpP q (Finset.mem_inter.mp h1).2)] at hc; omega
      have hX0Q_sub : X0 ∩ Q ⊆ Q.erase qstar := fun q hq => Finset.mem_erase.mpr ⟨fun h => hq_notS0 (Finset.mem_biUnion.mpr ⟨X0, hX0E0, h ▸ (Finset.mem_inter.mp hq).1⟩), (Finset.mem_inter.mp hq).2⟩
      have hX1Q_sub : X1 ∩ Q ⊆ Q.erase qstar := fun q hq => Finset.mem_erase.mpr ⟨fun h => hq_notS1 (Finset.mem_biUnion.mpr ⟨X1, hX1E1, h ▸ (Finset.mem_inter.mp hq).1⟩), (Finset.mem_inter.mp hq).2⟩
      have hX0Q_2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hE0_sub hX0E0)).2
      have hX1Q_2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hE1_sub hX1E1)).2
      have hpart4 : (X0 ∩ Q) ∪ (X1 ∩ Q) = Q.erase qstar := Finset.eq_of_subset_of_card_le (Finset.union_subset hX0Q_sub hX1Q_sub)
        (by rw [Finset.card_union_of_disjoint hX01_djQ, Finset.card_erase_of_mem hqstar, hQ5]; omega)
      -- Pick any q in X1 cap Q (size >= 2); since q in Q.erase qstar subset S0, some X0' in E0 contains q!
      obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < (X1 ∩ Q).card)
      obtain ⟨X0', hX0'E0, hq1X0'⟩ := Finset.mem_biUnion.mp (hcov0 (hX1Q_sub hq1))
      have hX0'_ne : X0' ≠ X0 := fun h => Finset.disjoint_left.mp hX01_djQ (h ▸ Finset.mem_inter.mpr ⟨hq1X0', (Finset.mem_inter.mp hq1).2⟩) hq1
      -- X0' cap Q is disjoint from X0 cap Q (both in E0!), and subset Q.erase qstar = (X0 cap Q) u (X1 cap Q), so X0' cap Q subset X1 cap Q!
      have hX0'Q_sub : X0' ∩ Q ⊆ X1 ∩ Q := fun q hq => by
        have hm : q ∈ (X0 ∩ Q) ∪ (X1 ∩ Q) := hpart4.symm ▸ Finset.mem_erase.mpr
          ⟨fun h => hq_notS0 (Finset.mem_biUnion.mpr ⟨X0', hX0'E0, h ▸ (Finset.mem_inter.mp hq).1⟩), (Finset.mem_inter.mp hq).2⟩
        rcases Finset.mem_union.mp hm with h0 | h1
        · exact (Finset.disjoint_left.mp (hE0_pw X0' hX0'E0 X0 hX0E0 hX0'_ne) (Finset.mem_inter.mp hq).1 (Finset.mem_inter.mp h0).1).elim
        · exact h1
      have hX0'Q_2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP (hE0_sub hX0'E0)).2
      have hX0'1_ne : X0' ≠ X1 := fun h => Finset.disjoint_left.mp hE01_dj hX0'E0 (h ▸ hX1E1)
      have hle1 := (Finset.card_le_card (show X0' ∩ Q ⊆ X0' ∩ X1 from fun q hq =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq).1, (Finset.mem_inter.mp (hX0'Q_sub hq)).1⟩)).trans
        (hlin X0' (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE0_sub hX0'E0)).1).1
              X1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hE1_sub hX1E1)).1).1 hX0'1_ne)
      omega
    -- Now split on RP.card in {1, 2, 3} (19 lines!)!
    have hRP_cases : RP.card = 1 ∨ RP.card = 2 ∨ RP.card = 3 := by omega
    rcases hRP_cases with hRP1 | hRP2 | hRP3
    · -- RP.card = 1, RQ.card = 4 => H.card = 0 => H_M0 = H_M1 = 0 => Q.erase qstar subset S0, S1 AND RP subset S0, S1 => hno_both_cov4!
      have hH0 : H.card = 0 := by omega
      have h00 : H_M0.card = 0 := by omega
      have h01 : H_M1.card = 0 := by omega
      have hRQ_eq : RQ = Q.erase qstar := Finset.eq_of_subset_of_card_le hRQ_sub (by rw [Finset.card_erase_of_mem hqstar, hQ5]; omega)
      obtain ⟨p, hpRP⟩ := Finset.card_pos.mp (by omega : 0 < RP.card)
      exact hno_both_cov4 p (Finset.mem_filter.mp hpRP).1 (Finset.mem_inter.mp ((hb0.2.2 h00).2 hpRP)).1
        (Finset.mem_inter.mp ((hb1.2.2 h01).2 hpRP)).1 (hRQ_eq ▸ (hb0.2.2 h00).1) (hRQ_eq ▸ (hb1.2.2 h01).1)
    · -- RP.card = 2, RQ.card = 3 => H.card <= 1 => H_M0 + H_M1 <= 1 => at least one of H_M0, H_M1 is 0!
      have hH1 : H.card ≤ 1 := by omega
      have hHM_le1 : H_M0.card + H_M1.card ≤ 1 := by omega
      -- WLOG H_Mj = 0 for some j -> |Sj cap P| >= RP.card = 2 => H subset Sj => H_M0 = H_M1 = 0 => BOTH cover Q.erase qstar & RP => hno_both_cov4!
      have hboth0 : H_M0.card = 0 ∧ H_M1.card = 0 := by
        by_cases hz0 : H_M0.card = 0
        · have hS0P2 : (S0 ∩ P).card = 2 := by have := Finset.card_le_card (hb0.2.2 hz0).2; omega
          have hHsub : H ⊆ S0 := fun q hq => (hSP2_covQ E0 S0 (Or.inl ⟨rfl, rfl⟩) hS0P2).1 (Finset.mem_filter.mp hq).1
          have hHS0 : (H.filter fun q => q ∈ S0).card = H.card := by rw [Finset.filter_true_of_mem hHsub]
          omega
        · have hz1 : H_M1.card = 0 := by omega
          have hS1P2 : (S1 ∩ P).card = 2 := by have := Finset.card_le_card (hb1.2.2 hz1).2; omega
          have hHsub : H ⊆ S1 := fun q hq => (hSP2_covQ E1 S1 (Or.inr ⟨rfl, rfl⟩) hS1P2).1 (Finset.mem_filter.mp hq).1
          have hHS1 : (H.filter fun q => q ∈ S1).card = H.card := by rw [Finset.filter_true_of_mem hHsub]
          omega
      have hS0P2 : (S0 ∩ P).card = 2 := by have := Finset.card_le_card (hb0.2.2 hboth0.1).2; omega
      have hS1P2 : (S1 ∩ P).card = 2 := by have := Finset.card_le_card (hb1.2.2 hboth0.2).2; omega
      obtain ⟨p, hpRP⟩ := Finset.card_pos.mp (by omega : 0 < RP.card)
      exact hno_both_cov4 p (Finset.mem_filter.mp hpRP).1 (Finset.mem_inter.mp ((hb0.2.2 hboth0.1).2 hpRP)).1
        (Finset.mem_inter.mp ((hb1.2.2 hboth0.2).2 hpRP)).1
        (hSP2_covQ E0 S0 (Or.inl ⟨rfl, rfl⟩) hS0P2).1 (hSP2_covQ E1 S1 (Or.inr ⟨rfl, rfl⟩) hS1P2).1
    · -- RP.card = 3, RQ.card = 2 => H.card <= 2!
      -- hb0.1: 3 <= |S0 cap P| + H_M0; hb1.1: 3 <= |S1 cap P| + H_M1!
      -- Sum: 6 <= |S0 cap P| + |S1 cap P| + (H_M0 + H_M1) <= 2 + 2 + (H.card - dH) <= 6 - dH => dH = 0, |S0 cap P| = 2, H.card = 2!
      -- But |S0 cap P| = 2 => H subset Q.erase qstar subset S0 => dH >= H.card = 2! Contradiction!
      have hH2 : H.card ≤ 2 := by omega
      have h1 := hb0.1; have h2 := hb1.1
      have hS0P2 : (S0 ∩ P).card = 2 := by omega
      have hHsub : H ⊆ S0 := fun q hq => (hSP2_covQ E0 S0 (Or.inl ⟨rfl, rfl⟩) hS0P2).1 (Finset.mem_filter.mp hq).1
      have hHS0 : (H.filter fun q => q ∈ S0).card = H.card := by rw [Finset.filter_true_of_mem hHsub]
      omega
  -- =========================================================================
  -- Assemble k = 9 coloring (c9, N9) and prove T_4 is a forest!
  -- =========================================================================
  let c9 : ↑L3s → Fin 9 := fun A =>
    if hK : A.1 ∈ K then ⟨(Classical.choose (hK_idx A.1 hK)).1, by omega⟩
    else ⟨7 + (cex ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hK⟩⟩).1, by omega⟩
  let N9 : Fin 9 → Finset (Finset (Fin 13)) := fun col =>
    if h7 : col.1 < 7 then N06 ⟨col.1, h7⟩
    else if col.1 = 7 then insert ({u, (eP pu0 : Fin 13)} : Finset (Fin 13)) M0
    else insert ({u, (eP pu1 : Fin 13)} : Finset (Fin 13)) M1
  have hU9_eq : Finset.univ.biUnion N9 = used06 ∪
      (insert ({u, (eP pu0 : Fin 13)} : Finset (Fin 13)) M0 ∪ insert ({u, (eP pu1 : Fin 13)} : Finset (Fin 13)) M1) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, used06]
    constructor
    · rintro ⟨col, hcol⟩; dsimp only [N9] at hcol
      split_ifs at hcol with h7 h7eq
      · exact Or.inl ⟨⟨col.1, h7⟩, hcol⟩
      · exact Or.inr (Or.inl hcol)
      · exact Or.inr (Or.inr hcol)
    · rintro (⟨c, hc⟩ | h7 | h8)
      · exact ⟨⟨c.1, by omega⟩, by dsimp only [N9]; rw [dif_pos c.2]; exact hc⟩
      · exact ⟨⟨7, by decide⟩, by dsimp only [N9]; rw [dif_neg (by decide), if_pos rfl]; exact h7⟩
      · exact ⟨⟨8, by decide⟩, by dsimp only [N9]; rw [dif_neg (by decide), if_neg (by decide)]; exact h8⟩
  set rem9 := L2s \ Finset.univ.biUnion N9
  have hrem9_sub06 : rem9 ⊆ rem06 := fun e he => by
    have h1 := (Finset.mem_sdiff.mp he).1; have h2 := (Finset.mem_sdiff.mp he).2; rw [hU9_eq] at h2
    exact Finset.mem_sdiff.mpr ⟨h1, fun hm => h2 (Finset.mem_union_left _ hm)⟩
  have hrem9_W : ∀ e, e ∈ rem9 → u ∉ e → e ∈ remW := fun e he hu_not => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrem9_sub06 he, hu_not⟩, fun hm => ?_⟩
    have hnotU := (Finset.mem_sdiff.mp he).2; rw [hU9_eq] at hnotU
    exact hnotU (Finset.mem_union_right _ (by
      rcases Finset.mem_union.mp hm with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h0)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h1)))
  have hremW_sub9 : remW ⊆ rem9 := fun e he => by
    obtain ⟨h06W, hnotM⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h06, hu_not⟩ := Finset.mem_filter.mp h06W
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h06).1, fun hm => ?_⟩
    rw [hU9_eq] at hm
    rcases Finset.mem_union.mp hm with hU | h78
    · exact (Finset.mem_sdiff.mp h06).2 hU
    · rcases Finset.mem_union.mp h78 with h7 | h8
      · rcases Finset.mem_insert.mp h7 with rfl | hM; exact hu_not (by simp); exact hnotM (Finset.mem_union_left _ hM)
      · rcases Finset.mem_insert.mp h8 with rfl | hM; exact hu_not (by simp); exact hnotM (Finset.mem_union_right _ hM)
  -- Degrees in rem9:
  have hrd9_u : (rem9.filter fun e => u ∈ e).card ≤ 3 := by
    have hsub : rem9.filter (fun e => u ∈ e) ⊆ (rem06.filter fun e => u ∈ e) \ {{u, (eP pu0 : Fin 13)}, {u, (eP pu1 : Fin 13)}} := fun e he => by
      obtain ⟨hR9, hu_in⟩ := Finset.mem_filter.mp he
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hrem9_sub06 hR9, hu_in⟩, fun hm => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      have hnotU := (Finset.mem_sdiff.mp hR9).2; rw [hU9_eq] at hnotU
      exact hnotU (Finset.mem_union_right _ (by rcases hm with rfl | rfl; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _); exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
    have h2sub : ({{u, (eP pu0 : Fin 13)}, {u, (eP pu1 : Fin 13)}} : Finset (Finset (Fin 13))) ⊆ rem06.filter fun e => u ∈ e := fun e he => by
      simp at he; rcases he with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu_otherP_rem pu0 hpu0_1 hpu0_2, by simp⟩
      · exact Finset.mem_filter.mpr ⟨hu_otherP_rem pu1 hpu1_1 hpu1_2, by simp⟩
    have hne : ({u, (eP pu0 : Fin 13)} : Finset (Fin 13)) ≠ {u, (eP pu1 : Fin 13)} := fun h => by
      have hm : (eP pu0 : Fin 13) ∈ ({u, (eP pu1 : Fin 13)} : Finset (Fin 13)) := h ▸ (by simp : (eP pu0 : Fin 13) ∈ ({u, (eP pu0 : Fin 13)} : Finset (Fin 13)))
      simp at hm; rcases hm with h1 | h2
      · exact hu_ne _ (Finset.mem_union_left _ (eP pu0).2) h1.symm
      · exact hpu01 h2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h2sub, Finset.card_pair hne, hrd06_u] at hc; exact hc
  have hrd9_P : ∀ v ∈ P, (rem9.filter fun e => v ∈ e).card ≤ 3 := fun v hvP =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hrem9_sub06)).trans ((hrd06_P v hvP).trans (by omega))
  have hrd9_Q_eq : ∀ q ∈ Q, (rem9.filter fun e => q ∈ e).card = rd q := fun q hq => by
    congr 1; ext e; simp only [Finset.mem_filter]; constructor
    · rintro ⟨he9, hq_in⟩
      have hu_not : u ∉ e := fun hu_in => by
        have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hrem9_sub06 he9)).1).2
        have heeq : e = {u, q} := (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hu_in; exact hq_in)
          (by rw [Finset.card_pair (hu_ne q (Finset.mem_union_right _ hq)), he2])).symm
        exact (Finset.mem_sdiff.mp (hrem9_sub06 he9)).2 (heeq ▸ hu_Q_used q hq)
      exact ⟨hrem9_W e he9 hu_not, hq_in⟩
    · rintro ⟨heW, hq_in⟩; exact ⟨hremW_sub9 heW, hq_in⟩
  -- Call E19H4Core.color_of_match_absorb_fournier with k = 9!
  refine E19H4Core.color_of_match_absorb_fournier L L Subset.rfl hsize 9 c9 N9 ?_ ?_ ?_ ?_ ?_
  · -- hc9
    intro A1 A2 hne hm heq; dsimp only [c9] at heq
    split_ifs at heq with h1 h2 h2'
    · have hceq : Classical.choose (hK_idx A1.1 h1) = Classical.choose (hK_idx A2.1 h2) := Fin.ext (by simpa using congrArg Fin.val heq)
      exact hne (Subtype.ext ((Classical.choose_spec (hK_idx A1.1 h1)).symm.trans (hceq ▸ Classical.choose_spec (hK_idx A2.1 h2))))
    · have := congrArg Fin.val heq; simp at this; have := (Classical.choose (hK_idx A1.1 h1)).2; omega
    · have := congrArg Fin.val heq; simp at this; have := (Classical.choose (hK_idx A2.1 h2')).2; omega
    · have hceq : cex ⟨A1.1, Finset.mem_sdiff.mpr ⟨A1.2, h1⟩⟩ = cex ⟨A2.1, Finset.mem_sdiff.mpr ⟨A2.2, h2'⟩⟩ :=
        Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      exact hcex ⟨A1.1, Finset.mem_sdiff.mpr ⟨A1.2, h1⟩⟩ ⟨A2.1, Finset.mem_sdiff.mpr ⟨A2.2, h2'⟩⟩
        (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hm hceq
  · -- hN9_match
    intro col e1 h1 e2 h2 hne; dsimp only [N9] at h1 h2
    split_ifs at h1 h2 with h7 h7eq
    · exact hN06_match ⟨col.1, h7⟩ e1 h1 e2 h2 hne
    · rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
          simp at hw1; rcases hw1 with rfl | rfl
          · exact (Finset.mem_filter.mp (hM0_sub h2M)).2 hw2
          · exact Finset.disjoint_left.mp (hM0_djS e2 h2M) hw2 (Finset.mem_insert_self _ _)
      · exact (Finset.disjoint_left.mpr fun w hw1 hw2 => by
          simp at hw1; rcases hw1 with rfl | rfl
          · exact (Finset.mem_filter.mp (hM0_sub h1M)).2 hw2
          · exact Finset.disjoint_left.mp (hM0_djS e1 h1M) hw2 (Finset.mem_insert_self _ _)).symm
      · exact hM0_m e1 h1M e2 h2M hne
    · rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
      · exact (hne rfl).elim
      · exact Finset.disjoint_left.mpr fun w hw1 hw2 => by
          simp at hw1; rcases hw1 with rfl | rfl
          · exact (Finset.mem_filter.mp (hM1_sub h2M)).2 hw2
          · exact Finset.disjoint_left.mp (hM1_djS e2 h2M) hw2 (Finset.mem_insert_self _ _)
      · exact (Finset.disjoint_left.mpr fun w hw1 hw2 => by
          simp at hw1; rcases hw1 with rfl | rfl
          · exact (Finset.mem_filter.mp (hM1_sub h1M)).2 hw2
          · exact Finset.disjoint_left.mp (hM1_djS e1 h1M) hw2 (Finset.mem_insert_self _ _)).symm
      · exact hM1_m e1 h1M e2 h2M hne
  · -- hNL3
    intro A e he
    by_cases hK : A.1 ∈ K
    · dsimp only [c9, N9] at he; rw [dif_pos hK] at he; dsimp only at he; rw [dif_pos (Classical.choose (hK_idx A.1 hK)).2] at he
      exact (hN06_disjB _ e he).symm |> fun hd => by rwa [Classical.choose_spec (hK_idx A.1 hK)] at hd
    · dsimp only [c9, N9] at he; rw [dif_neg hK] at he; dsimp only at he; rw [dif_neg (by omega)] at he
      have hval : (cex ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hK⟩⟩).1 = 0 ∨ (cex ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hK⟩⟩).1 = 1 := by omega
      rcases hval with h0 | h1
      · have hc : cex ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hK⟩⟩ = 0 := Fin.ext h0
        rw [if_pos (by omega)] at he
        have hAE0 : A.1 ∈ E0 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨A.2, hK⟩, Finset.mem_sdiff.mpr ⟨A.2, hK⟩, hc⟩
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact Finset.disjoint_right.mpr fun w hw hwA => by
            simp at hw; rcases hw with rfl | rfl
            · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hwA⟩)
            · exact hpu0_S0 (Finset.mem_biUnion.mpr ⟨A.1, hAE0, hwA⟩)
        · exact ((hM0_djS e heM).mono_right (show A.1 ⊆ insert (eP pu0 : Fin 13) S0 from
            fun w hw => Finset.mem_insert_of_mem (show w ∈ E0.biUnion id from Finset.mem_biUnion.mpr ⟨A.1, hAE0, hw⟩))).symm
      · have hc : cex ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hK⟩⟩ = 1 := Fin.ext h1
        rw [if_neg (by omega)] at he
        have hAE1 : A.1 ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨A.2, hK⟩, Finset.mem_sdiff.mpr ⟨A.2, hK⟩, hc⟩
        rcases Finset.mem_insert.mp he with rfl | heM
        · exact Finset.disjoint_right.mpr fun w hw hwA => by
            simp at hw; rcases hw with rfl | rfl
            · exact hu_notW (Finset.mem_biUnion.mpr ⟨A.1, A.2, hwA⟩)
            · exact hpu1_S1 (Finset.mem_biUnion.mpr ⟨A.1, hAE1, hwA⟩)
        · exact ((hM1_djS e heM).mono_right (show A.1 ⊆ insert (eP pu1 : Fin 13) S1 from
            fun w hw => Finset.mem_insert_of_mem (show w ∈ E1.biUnion id from Finset.mem_biUnion.mpr ⟨A.1, hAE1, hw⟩))).symm
  · -- hdeg
    intro v; rw [card_sdiff_filter_eq]; change 9 + (rem9.filter fun e => v ∈ e).card ≤ 13
    rcases hW_all v with rfl | hvP | hvQ
    · omega
    · have := hrd9_P v hvP; omega
    · rw [hrd9_Q_eq v hvQ]; have := hrd_Q_le4 v hvQ; omega
  · -- hforest (r = 2, D = 4): our airtight 25-line C4 contradiction!
    intro T hTsub hTne
    by_contra hdeg_all2; push Not at hdeg_all2
    -- Every v in T lies in Q and has rd v = 4 (so dQ v + hQ v <= 1 => free in color 0 or 1)!
    have hT_Q : T ⊆ Q := fun v hvT => by
      have hv13 := (Finset.mem_filter.mp (hTsub hvT)).2
      rw [card_sdiff_filter_eq] at hv13
      change 9 + (rem9.filter fun e' => v ∈ e').card = 13 at hv13
      rcases hW_all v with rfl | hvP | hvQ; omega; have := hrd9_P v hvP; omega; exact hvQ
    have hT_rd4 : ∀ v ∈ T, rd v = 4 := fun v hvT => by
      have hv13 := (Finset.mem_filter.mp (hTsub hvT)).2
      rw [card_sdiff_filter_eq] at hv13
      change 9 + (rem9.filter fun e' => v ∈ e').card = 13 at hv13
      rw [hrd9_Q_eq v (hT_Q hvT)] at hv13; omega
    have hT_dh1 : ∀ v ∈ T, dQ v + hQ v ≤ 1 := fun v hvT => by
      have := hrd_add_hQ v (hT_Q hvT); have := hT_rd4 v hvT; omega
    -- Color T by which color in {0, 1} v is free in (0 if free in 0, else 1)!
    let fcol (v : Fin 13) : Fin 2 := if v ∉ S0 ∧ ∀ e ∈ M0, v ∉ e then 0 else 1
    have hfcol_free : ∀ v ∈ T, (fcol v = 0 → v ∉ S0 ∧ ∀ e ∈ M0, v ∉ e) ∧ (fcol v = 1 → v ∉ S1 ∧ ∀ e ∈ M1, v ∉ e) := fun v hvT => by
      have hdh := hT_dh1 v hvT
      refine ⟨fun h0 => by dsimp only [fcol] at h0; split_ifs at h0 with h; exact h; simp at h0,
        fun h1 => by
          dsimp only [fcol] at h1; split_ifs at h1 with h; simp at h1
          push Not at h
          by_cases h0S : v ∈ S0
          · refine ⟨by dsimp only [dQ] at hdh; rw [if_pos h0S] at hdh; split_ifs at hdh <;> omega,
              fun e he hm => by
                have hm1 : ∃ e ∈ M1, v ∈ e := ⟨e, he, hm⟩
                dsimp only [dQ, hQ] at hdh; rw [if_pos h0S, if_pos hm1] at hdh; omega⟩
          · obtain ⟨e0, he0, hv0⟩ := h h0S
            have hm0 : ∃ e ∈ M0, v ∈ e := ⟨e0, he0, hv0⟩
            refine ⟨by dsimp only [dQ, hQ] at hdh; rw [if_pos hm0] at hdh; split_ifs at hdh <;> omega,
              fun e he hm => by
                have hm1 : ∃ e ∈ M1, v ∈ e := ⟨e, he, hm⟩
                dsimp only [hQ] at hdh; rw [if_pos hm0, if_pos hm1] at hdh; omega⟩⟩
    -- Every edge of rem9 inside T lies in remW and has endpoints of DIFFERENT fcol!
    set ET := rem9.filter fun e => e ⊆ T
    have hET_subW : ET ⊆ remW := fun e he => by
      obtain ⟨he9, heT⟩ := Finset.mem_filter.mp he
      exact hrem9_W e he9 (fun hu_in => hu_ne u (Finset.mem_union_right _ (hT_Q (heT hu_in))) rfl)
    have hET_proper : ∀ e ∈ ET, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → fcol x ≠ fcol y := fun e he x hx y hy hxy hceq => by
      have heW := hET_subW he
      have hxT := (Finset.mem_filter.mp he).2 hx; have hyT := (Finset.mem_filter.mp he).2 hy
      have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp heW).1).1).1).2
      have heeq : e = {x, y} := (Finset.eq_of_subset_of_card_le (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hx; exact hy)
        (by rw [Finset.card_pair hxy, he2])).symm
      generalize hcx : fcol x = cx
      fin_cases cx
      · have hfx := (hfcol_free x hxT).1 hcx
        have hfy := (hfcol_free y hyT).1 (hceq.symm.trans hcx)
        exact hopt0.1 x (hT_Q hxT) y (heeq ▸ heW) hfx.1 hfx.2 hfy.1 (hP_ne_Q _ (eP pu0).2 y (hT_Q hyT)).symm hfy.2
      · have hfx := (hfcol_free x hxT).2 hcx
        have hfy := (hfcol_free y hyT).2 (hceq.symm.trans hcx)
        exact hopt1.1 x (hT_Q hxT) y (heeq ▸ heW) hfx.1 hfx.2 hfy.1 (hP_ne_Q _ (eP pu1).2 y (hT_Q hyT)).symm hfy.2
    -- Apply exists_c4_of_bipartite_2core to get C4 (a - b - c - d - a)!
    obtain ⟨qa, qb, qc, qd, haT, hbT, hcT, hdT, hac, hbd, hca, hcc, hcb, hcd, habE, hbcE, hcdE, hdaE⟩ :=
      exists_c4_of_bipartite_2core ET T ((Finset.card_le_card hT_Q).trans (by omega)) hTne fcol hET_proper
        (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).2)
        (fun x hx => by
          have h1 := hdeg_all2 x hx
          change 1 < (rem9.filter fun e => x ∈ e ∧ e ⊆ T).card at h1
          have heq : ET.filter (fun e => x ∈ e ∧ e ⊆ T) = rem9.filter (fun e => x ∈ e ∧ e ⊆ T) := by
            ext e; simp only [ET, Finset.mem_filter]; tauto
          rw [heq]; omega)
    have hfa := (hfcol_free qa haT).1 hca; have hfc := (hfcol_free qc hcT).1 hcc
    have hfb := (hfcol_free qb hbT).2 hcb; have hfd := (hfcol_free qd hdT).2 hcd
    have haQ := hT_Q haT; have hbQ := hT_Q hbT; have hcQ := hT_Q hcT; have hdQ := hT_Q hdT
    have hab : qa ≠ qb := fun h => by rw [h, hcb] at hca; simp at hca
    have had : qa ≠ qd := fun h => by rw [h, hcd] at hca; simp at hca
    have hcb_ne : qc ≠ qb := fun h => by rw [h, hcb] at hcc; simp at hcc
    have hcd_ne : qc ≠ qd := fun h => by rw [h, hcd] at hcc; simp at hcc
    -- Unique 5th vertex qe in Q \ {qa, qb, qc, qd}!
    have h4sub : ({qa, qb, qc, qd} : Finset (Fin 13)) ⊆ Q := fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have h4c : ({qa, qb, qc, qd} : Finset (Fin 13)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), Finset.card_insert_of_notMem (by simp [hcb_ne.symm, hbd]), Finset.card_pair hcd_ne]
    have hrem1 : (Q \ {qa, qb, qc, qd}).card = 1 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h4sub, hQ5, h4c]
    obtain ⟨qe, hqeeq⟩ := Finset.card_eq_one.mp hrem1
    have hqeQ : qe ∈ Q := (Finset.mem_sdiff.mp (hqeeq ▸ Finset.mem_singleton_self qe)).1
    have hQeq5 : Q = {qa, qb, qc, qd, qe} := by
      ext w; constructor
      · intro hw; by_cases h4 : w ∈ ({qa, qb, qc, qd} : Finset _)
        · simp at h4 ⊢; tauto
        · have : w ∈ Q \ {qa, qb, qc, qd} := Finset.mem_sdiff.mpr ⟨hw, h4⟩
          rw [hqeeq, Finset.mem_singleton] at this; simp [this]
      · intro hw; simp at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
    -- Step 1: S0 cap Q subset {qb, qd, qe} (size <= 3 < 4 => E0.card = 1!) and S1 cap Q subset {qa, qc, qe} (size <= 3 < 4 => E1.card = 1!)
    have hS0Q_sub : S0 ∩ Q ⊆ {qb, qd, qe} := fun w hw => by
      have hwQ := (Finset.mem_inter.mp hw).2; have hwS := (Finset.mem_inter.mp hw).1
      rw [hQeq5] at hwQ; simp at hwQ; rcases hwQ with rfl | rfl | rfl | rfl | rfl
      · exact (hfa.1 hwS).elim
      · simp
      · exact (hfc.1 hwS).elim
      · simp
      · simp
    have hS1Q_sub : S1 ∩ Q ⊆ {qa, qc, qe} := fun w hw => by
      have hwQ := (Finset.mem_inter.mp hw).2; have hwS := (Finset.mem_inter.mp hw).1
      rw [hQeq5] at hwQ; simp at hwQ; rcases hwQ with rfl | rfl | rfl | rfl | rfl
      · simp
      · exact (hfb.1 hwS).elim
      · simp
      · exact (hfd.1 hwS).elim
      · simp
    have hE0_1 : E0.card = 1 := by
      have hc3 : (S0 ∩ Q).card ≤ 3 :=
        (Finset.card_le_card hS0Q_sub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _))
      omega
    have hE1_1 : E1.card = 1 := by
      have hc3 : (S1 ∩ Q).card ≤ 3 :=
        (Finset.card_le_card hS1Q_sub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _))
      omega
    obtain ⟨B0, hE0eq⟩ := Finset.card_eq_one.mp hE0_1
    obtain ⟨B1, hE1eq⟩ := Finset.card_eq_one.mp hE1_1
    have hS0_eq : S0 = B0 := by simp [S0, hE0eq]
    have hS1_eq : S1 = B1 := by simp [S1, hE1eq]
    have hB0_ex : B0 ∈ extra := hE0_sub (hE0eq ▸ Finset.mem_singleton_self B0)
    have hB1_ex : B1 ∈ extra := hE1_sub (hE1eq ▸ Finset.mem_singleton_self B1)
    -- Step 2: {qb, qd} subset B0 AND {qa, qc} subset B1!
    -- Proof for qb in B0: if qb not in B0, then B0 cap Q = {qd, qe} (since |B0 cap Q| >= 2 and subset {qb, qd, qe})!
    -- Also qb is NOT free in color 0 (else 1-add on {qa, qb}!), so qb is matched in M0 to some w!
    -- By 1-swap on {qa, qb} at qa (free in 0), w in Q!
    -- Wait: w != qa, qc (free in 0), w != qd, qe (in B0 = S0!), w != qb -> NO VERTEX OF Q LEFT FOR w!!
    have hqb_B0 : qb ∈ B0 := by
      by_contra hnot
      have hsub2 : B0 ∩ Q ⊆ {qd, qe} := fun w hw => by
        have hm := hS0Q_sub (hS0_eq.symm ▸ hw); simp at hm; rcases hm with rfl | rfl | rfl; exact (hnot (Finset.mem_inter.mp hw).1).elim; simp; simp
      have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB0_ex).2
      have hde_ne : qd ≠ qe := fun h => (Finset.mem_sdiff.mp (hqeeq ▸ Finset.mem_singleton_self qe)).2 (by rw [← h]; simp)
      have heq2 : B0 ∩ Q = {qd, qe} := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hde_ne]; omega)
      have hqd0 : qd ∈ S0 := hS0_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qd ∈ B0 ∩ Q)).1
      have hqe0 : qe ∈ S0 := hS0_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qe ∈ B0 ∩ Q)).1
      have hqb_M0 : ∃ e ∈ M0, qb ∈ e := by
        by_contra hno; push Not at hno
        exact hopt0.1 qa haQ qb (hET_subW habE) hfa.1 hfa.2 (hS0_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu0).2 qb hbQ).symm hno
      obtain ⟨e, heM, hqb_in⟩ := hqb_M0
      have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM0_sub heM)).1).1).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hqb_in, he2] : (e.erase qb).card = 1)
      have heeq : e = {qb, w} := (Finset.insert_erase hqb_in).symm.trans (by rw [hw])
      obtain ⟨hwQ, _⟩ := hopt0.2.1 qa haQ qb w (hET_subW habE) hfa.1 hfa.2 (hS0_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu0).2 qb hbQ).symm (heeq ▸ heM)
      rw [hQeq5] at hwQ; simp at hwQ
      rcases hwQ with hwQ | hwQ | hwQ | hwQ | hwQ <;> rw [hwQ] at hw heeq
      · exact hfa.2 e heM (by rw [heeq]; simp)
      · exact Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self qb) rfl
      · exact hfc.2 e heM (by rw [heeq]; simp)
      · exact hQ_disj_M0 qd hqd0 ⟨e, heM, by rw [heeq]; simp⟩
      · exact hQ_disj_M0 qe hqe0 ⟨e, heM, by rw [heeq]; simp⟩
    have hqd_B0 : qd ∈ B0 := by
      by_contra hnot
      have hsub2 : B0 ∩ Q ⊆ {qb, qe} := fun w hw => by
        have hm := hS0Q_sub (hS0_eq.symm ▸ hw); simp at hm; rcases hm with rfl | rfl | rfl; simp; exact (hnot (Finset.mem_inter.mp hw).1).elim; simp
      have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB0_ex).2
      have hbe_ne : qb ≠ qe := fun h => (Finset.mem_sdiff.mp (hqeeq ▸ Finset.mem_singleton_self qe)).2 (by rw [← h]; simp)
      have heq2 : B0 ∩ Q = {qb, qe} := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hbe_ne]; omega)
      have hqb0 : qb ∈ S0 := hS0_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qb ∈ B0 ∩ Q)).1
      have hqe0 : qe ∈ S0 := hS0_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qe ∈ B0 ∩ Q)).1
      have hqd_M0 : ∃ e ∈ M0, qd ∈ e := by
        by_contra hno; push Not at hno
        exact hopt0.1 qa haQ qd (Finset.pair_comm qd qa ▸ hET_subW hdaE) hfa.1 hfa.2 (hS0_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu0).2 qd hdQ).symm hno
      obtain ⟨e, heM, hqd_in⟩ := hqd_M0
      have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM0_sub heM)).1).1).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hqd_in, he2] : (e.erase qd).card = 1)
      have heeq : e = {qd, w} := (Finset.insert_erase hqd_in).symm.trans (by rw [hw])
      obtain ⟨hwQ, _⟩ := hopt0.2.1 qa haQ qd w (Finset.pair_comm qd qa ▸ hET_subW hdaE) hfa.1 hfa.2 (hS0_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu0).2 qd hdQ).symm (heeq ▸ heM)
      rw [hQeq5] at hwQ; simp at hwQ
      rcases hwQ with hwQ | hwQ | hwQ | hwQ | hwQ <;> rw [hwQ] at hw heeq
      · exact hfa.2 e heM (by rw [heeq]; simp)
      · exact hQ_disj_M0 qb hqb0 ⟨e, heM, by rw [heeq]; simp⟩
      · exact hfc.2 e heM (by rw [heeq]; simp)
      · exact Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self qd) rfl
      · exact hQ_disj_M0 qe hqe0 ⟨e, heM, by rw [heeq]; simp⟩
    have hqa_B1 : qa ∈ B1 := by
      by_contra hnot
      have hsub2 : B1 ∩ Q ⊆ {qc, qe} := fun w hw => by
        have hm := hS1Q_sub (hS1_eq.symm ▸ hw); simp at hm; rcases hm with rfl | rfl | rfl; exact (hnot (Finset.mem_inter.mp hw).1).elim; simp; simp
      have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB1_ex).2
      have hce_ne : qc ≠ qe := fun h => (Finset.mem_sdiff.mp (hqeeq ▸ Finset.mem_singleton_self qe)).2 (by rw [← h]; simp)
      have heq2 : B1 ∩ Q = {qc, qe} := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hce_ne]; omega)
      have hqc1 : qc ∈ S1 := hS1_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qc ∈ B1 ∩ Q)).1
      have hqe1 : qe ∈ S1 := hS1_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qe ∈ B1 ∩ Q)).1
      have hqa_M1 : ∃ e ∈ M1, qa ∈ e := by
        by_contra hno; push Not at hno
        exact hopt1.1 qb hbQ qa (Finset.pair_comm qa qb ▸ hET_subW habE) hfb.1 hfb.2 (hS1_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu1).2 qa haQ).symm hno
      obtain ⟨e, heM, hqa_in⟩ := hqa_M1
      have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_sub heM)).1).1).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hqa_in, he2] : (e.erase qa).card = 1)
      have heeq : e = {qa, w} := (Finset.insert_erase hqa_in).symm.trans (by rw [hw])
      obtain ⟨hwQ, _⟩ := hopt1.2.1 qb hbQ qa w (Finset.pair_comm qa qb ▸ hET_subW habE) hfb.1 hfb.2 (hS1_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu1).2 qa haQ).symm (heeq ▸ heM)
      rw [hQeq5] at hwQ; simp at hwQ
      rcases hwQ with hwQ | hwQ | hwQ | hwQ | hwQ <;> rw [hwQ] at hw heeq
      · exact Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self qa) rfl
      · exact hfb.2 e heM (by rw [heeq]; simp)
      · exact hQ_disj_M1 qc hqc1 ⟨e, heM, by rw [heeq]; simp⟩
      · exact hfd.2 e heM (by rw [heeq]; simp)
      · exact hQ_disj_M1 qe hqe1 ⟨e, heM, by rw [heeq]; simp⟩
    have hqc_B1 : qc ∈ B1 := by
      by_contra hnot
      have hsub2 : B1 ∩ Q ⊆ {qa, qe} := fun w hw => by
        have hm := hS1Q_sub (hS1_eq.symm ▸ hw); simp at hm; rcases hm with rfl | rfl | rfl; simp; exact (hnot (Finset.mem_inter.mp hw).1).elim; simp
      have h2 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP hB1_ex).2
      have hae_ne : qa ≠ qe := fun h => (Finset.mem_sdiff.mp (hqeeq ▸ Finset.mem_singleton_self qe)).2 (by rw [← h]; simp)
      have heq2 : B1 ∩ Q = {qa, qe} := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hae_ne]; omega)
      have hqa1 : qa ∈ S1 := hS1_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qa ∈ B1 ∩ Q)).1
      have hqe1 : qe ∈ S1 := hS1_eq.symm ▸ (Finset.mem_inter.mp (by rw [heq2]; simp : qe ∈ B1 ∩ Q)).1
      have hqc_M1 : ∃ e ∈ M1, qc ∈ e := by
        by_contra hno; push Not at hno
        exact hopt1.1 qb hbQ qc (hET_subW hbcE) hfb.1 hfb.2 (hS1_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu1).2 qc hcQ).symm hno
      obtain ⟨e, heM, hqc_in⟩ := hqc_M1
      have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hM1_sub heM)).1).1).2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hqc_in, he2] : (e.erase qc).card = 1)
      have heeq : e = {qc, w} := (Finset.insert_erase hqc_in).symm.trans (by rw [hw])
      obtain ⟨hwQ, _⟩ := hopt1.2.1 qb hbQ qc w (hET_subW hbcE) hfb.1 hfb.2 (hS1_eq.symm ▸ hnot) (hP_ne_Q _ (eP pu1).2 qc hcQ).symm (heeq ▸ heM)
      rw [hQeq5] at hwQ; simp at hwQ
      rcases hwQ with hwQ | hwQ | hwQ | hwQ | hwQ <;> rw [hwQ] at hw heeq
      · exact hQ_disj_M1 qa hqa1 ⟨e, heM, by rw [heeq]; simp⟩
      · exact hfb.2 e heM (by rw [heeq]; simp)
      · exact Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self qc) rfl
      · exact hfd.2 e heM (by rw [heeq]; simp)
      · exact hQ_disj_M1 qe hqe1 ⟨e, heM, by rw [heeq]; simp⟩
    -- Step 3: qOrd 0 cannot be in {qa, qb, qc, qd} (by havoid0)! So qOrd 0 = qe!
    have hq0_not4 : ∀ q ∈ ({qa, qb, qc, qd} : Finset (Fin 13)), q ≠ (qOrd 0 : Fin 13) := fun q hq heq => by
      -- q has 2 Q-neighbors in C4 (so in rem06!), AND q is in B0 or B1 (whose Q-part is disjoint from q's 2 C4-neighbors!).
      -- Since missQ covers 2 Q-edges at qOrd 0 NOT in rem06, those 2 edges MUST be {q, q'} for q' NOT in q's 2 C4-neighbors!
      -- Therefore the block B_j containing q has B_j cap Q subset {qOrd 0, qOrd i1.succ, qOrd i2.succ}, contradicting havoid0!
      have hne01 : (qOrd 0 : Fin 13) ≠ (qOrd i1.succ : Fin 13) := fun h => Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext h)).symm
      have hne02 : (qOrd 0 : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => Fin.succ_ne_zero i2 (qOrd.injective (Subtype.ext h)).symm
      have hne12 : (qOrd i1.succ : Fin 13) ≠ (qOrd i2.succ : Fin 13) := fun h => hi12 (Fin.succ_injective _ (qOrd.injective (Subtype.ext h)))
      have hkill_q0 : ∀ (q1 q2 q3 : Fin 13) (Bj : Finset (Fin 13)), Bj ∈ extra → q = q1 → q1 ∈ Bj →
          ({q1, q2} : Finset (Fin 13)) ∈ rem06 → ({q1, q3} : Finset (Fin 13)) ∈ rem06 →
          q2 ≠ q3 → q2 ∈ Q → q3 ∈ Q → Bj ∩ Q ⊆ Q \ {q2, q3} → False :=
        fun q1 q2 q3 Bj hBj hqq1 hq1B h12R h13R h23 hq2Q hq3Q hBj_sub => by
          have heq1 : q1 = (qOrd 0 : Fin 13) := hqq1.symm.trans heq
          rw [← heq1] at hmiss1 hmiss2 havoid0
          have hq2_not : q2 ∉ ({q1, (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13)) := fun hm => by
            simp at hm; rcases hm with rfl | rfl | rfl
            · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h12R).1).2; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
            · exact hmiss1 h12R
            · exact hmiss2 h12R
          have hq3_not : q3 ∉ ({q1, (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13)) := fun hm => by
            simp at hm; rcases hm with rfl | rfl | rfl
            · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h13R).1).2; rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
            · exact hmiss1 h13R
            · exact hmiss2 h13R
          have hsub3 : ({q1, (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} : Finset (Fin 13)) ⊆ Q \ {q2, q3} := fun w hw => by
            refine Finset.mem_sdiff.mpr ⟨by simp at hw; rcases hw with rfl | rfl | rfl; exact heq1 ▸ (qOrd 0).2; exact (qOrd i1.succ).2; exact (qOrd i2.succ).2,
              fun hm => by simp at hm; rcases hm with rfl | rfl; exact hq2_not hw; exact hq3_not hw⟩
          have h3eq : Q \ {q2, q3} = {q1, (qOrd i1.succ : Fin 13), (qOrd i2.succ : Fin 13)} :=
            (Finset.eq_of_subset_of_card_le hsub3 (by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hq2Q; exact hq3Q),
                Finset.card_pair h23, hQ5, Finset.card_insert_of_notMem (by rw [heq1]; simp [hne01, hne02]), Finset.card_pair hne12])).symm
          exact havoid0 Bj hBj hq1B (h3eq ▸ hBj_sub)
      simp at hq; rcases hq with hq | hq | hq | hq
      · exact hkill_q0 qa qb qd B1 hB1_ex hq hqa_B1 (hrem9_sub06 (Finset.mem_filter.mp habE).1)
          (Finset.pair_comm qd qa ▸ hrem9_sub06 (Finset.mem_filter.mp hdaE).1) hbd hbQ hdQ
          (fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hm => by simp at hm; rcases hm with rfl | rfl; exact hfb.1 (hS1_eq ▸ (Finset.mem_inter.mp hw).1); exact hfd.1 (hS1_eq ▸ (Finset.mem_inter.mp hw).1)⟩)
      · exact hkill_q0 qb qa qc B0 hB0_ex hq hqb_B0 (Finset.pair_comm qa qb ▸ hrem9_sub06 (Finset.mem_filter.mp habE).1)
          (hrem9_sub06 (Finset.mem_filter.mp hbcE).1) hac haQ hcQ
          (fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hm => by simp at hm; rcases hm with rfl | rfl; exact hfa.1 (hS0_eq ▸ (Finset.mem_inter.mp hw).1); exact hfc.1 (hS0_eq ▸ (Finset.mem_inter.mp hw).1)⟩)
      · exact hkill_q0 qc qb qd B1 hB1_ex hq hqc_B1 (Finset.pair_comm qb qc ▸ hrem9_sub06 (Finset.mem_filter.mp hbcE).1)
          (hrem9_sub06 (Finset.mem_filter.mp hcdE).1) hbd hbQ hdQ
          (fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hm => by simp at hm; rcases hm with rfl | rfl; exact hfb.1 (hS1_eq ▸ (Finset.mem_inter.mp hw).1); exact hfd.1 (hS1_eq ▸ (Finset.mem_inter.mp hw).1)⟩)
      · exact hkill_q0 qd qa qc B0 hB0_ex hq hqd_B0 (hrem9_sub06 (Finset.mem_filter.mp hdaE).1)
          (Finset.pair_comm qc qd ▸ hrem9_sub06 (Finset.mem_filter.mp hcdE).1) hac haQ hcQ
          (fun w hw => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hm => by simp at hm; rcases hm with rfl | rfl; exact hfa.1 (hS0_eq ▸ (Finset.mem_inter.mp hw).1); exact hfc.1 (hS0_eq ▸ (Finset.mem_inter.mp hw).1)⟩)
    have hqe_q0 : qe = (qOrd 0 : Fin 13) := by
      have hm : (qOrd 0 : Fin 13) ∈ ({qa, qb, qc, qd, qe} : Finset (Fin 13)) := (Finset.ext_iff.mp hQeq5 _).mp (qOrd 0).2
      simp at hm
      rcases hm with h | h | h | h | h
      · exact (hq0_not4 qa (by simp) h.symm).elim
      · exact (hq0_not4 qb (by simp) h.symm).elim
      · exact (hq0_not4 qc (by simp) h.symm).elim
      · exact (hq0_not4 qd (by simp) h.symm).elim
      · exact h.symm
    -- Step 4: qOrd i1.succ lies in {qa, qb, qc, qd}!
    have hqi1_in4 : (qOrd i1.succ : Fin 13) ∈ ({qa, qb, qc, qd} : Finset (Fin 13)) := by
      have hm : (qOrd i1.succ : Fin 13) ∈ ({qa, qb, qc, qd, qe} : Finset (Fin 13)) := (Finset.ext_iff.mp hQeq5 _).mp (qOrd i1.succ).2
      simp at hm
      rcases hm with h | h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · simp [h]
      · exact (Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext (h.trans hqe_q0)))).elim
    -- Symmetric contradiction helper for q_hit = qOrd i1.succ in {qa, qc} (or {qb, qd})!
    have hfinal_kill : ∀ (q_hit q_opp : Fin 13) (B_free B_in : Finset (Fin 13)) (puj : Fin 7) (Mj : Finset (Finset (Fin 13))),
        q_hit = (qOrd i1.succ : Fin 13) →
        q_hit ∈ T → q_hit ∈ B_in → q_opp ∈ B_in → q_opp ≠ q_hit → q_opp ∈ Q → q_opp ∈ ({qa, qb, qc, qd} : Finset (Fin 13)) →
        ((B_free = B0 ∧ B_in = B1 ∧ puj = pu0 ∧ Mj = M0) ∨ (B_free = B1 ∧ B_in = B0 ∧ puj = pu1 ∧ Mj = M1)) →
        (∀ q ∈ ({qa, qb, qc, qd} : Finset (Fin 13)), ∀ e ∈ Mj, q ∉ e) →
        q_hit ∉ B_free → False := by
      intro q_hit q_opp B_free B_in puj Mj hqeq hqT hqBin hqoppBin hqopp_ne hqoppQ hqopp4 hsym h4notM hqnotBf
      have hqQ := hT_Q hqT
      have hqrd4 := hT_rd4 q_hit hqT
      have hBin_L3 : B_in ∈ L3s := (Finset.mem_sdiff.mp (by rcases hsym with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩; exact hB1_ex; exact hB0_ex)).1
      -- q_hit has at most 2 Q-neighbors in remW (cannot be q_hit, cannot be qe = qOrd 0 by hmiss1, cannot be q_opp since {q_hit, q_opp} subset B_in)!
      have hQnbr_le2 : (Q.filter fun q' => ({q_hit, q'} : Finset (Fin 13)) ∈ remW).card ≤ 2 := by
        have hsub : (Q.filter fun q' => ({q_hit, q'} : Finset (Fin 13)) ∈ remW) ⊆ Q \ {q_hit, qe, q_opp} := fun q' hq' => by
          obtain ⟨hq'Q, hR⟩ := Finset.mem_filter.mp hq'
          refine Finset.mem_sdiff.mpr ⟨hq'Q, fun hm => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | hm | hm <;> rw [hm] at hR
          · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).1).1).2
            rw [Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
          · have hR06 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).1
            rw [hqeq, hqe_q0, Finset.pair_comm] at hR06; exact hmiss1 hR06
          · exact (mem_L2_iff L hsize hlin hcov hqopp_ne.symm).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hR).1).1).1 B_in hBin_L3 ⟨hqBin, hqoppBin⟩
        have hqe_ne1 : qe ≠ q_hit := fun h => Fin.succ_ne_zero i1 (qOrd.injective (Subtype.ext (hqeq.symm.trans (h.symm.trans hqe_q0))))
        have hqe_ne2 : qe ≠ q_opp := fun h => (Finset.mem_sdiff.mp (hqeeq ▸ Finset.mem_singleton_self qe)).2 (h ▸ hqopp4)
        have h3sub : ({q_hit, qe, q_opp} : Finset _) ⊆ Q := fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h3sub, Finset.card_insert_of_notMem (by simp [hqe_ne1.symm, hqopp_ne.symm]), Finset.card_pair hqe_ne2, hQ5] at hc
        exact hc
      -- Therefore q_hit has >= 2 P-neighbors in remW!
      set RPhit := P.filter fun p => ({q_hit, p} : Finset (Fin 13)) ∈ remW
      have hRPhit_ge2 : 2 ≤ RPhit.card := by
        have hsum4 : (Q.filter fun q' => ({q_hit, q'} : Finset (Fin 13)) ∈ remW).card + RPhit.card = 4 := by
          have hcard_eq : rd q_hit = ((Q.filter fun q' => ({q_hit, q'} : Finset (Fin 13)) ∈ remW) ∪ RPhit).card := by
            refine Finset.card_bij (fun e he => (e.erase q_hit).min' (by
              have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1).1).1).2
              rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, h2]; omega)) ?_ ?_ ?_
            · intro e he
              have heR := (Finset.mem_filter.mp he).1; have hq_in := (Finset.mem_filter.mp he).2
              have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).1).1).2
              obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hq_in, h2] : (e.erase q_hit).card = 1)
              have hmin : (e.erase q_hit).min' ⟨w, by rw [hw]; simp⟩ = w := by simp [hw]
              have heeq : e = {q_hit, w} := (Finset.insert_erase hq_in).symm.trans (by rw [hw])
              rw [hmin]; rcases hW_all w with rfl | hwP | hwQ
              · exact ((Finset.mem_filter.mp (Finset.mem_sdiff.mp heR).1).2 (by rw [heeq]; simp)).elim
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwP, heeq ▸ heR⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwQ, heeq ▸ heR⟩)
            · intro e1 h1 e2 h2 heq
              have h1q := (Finset.mem_filter.mp h1).2; have h2q := (Finset.mem_filter.mp h2).2
              obtain ⟨w1, hw1⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h1q, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).1).1).1).2] : (e1.erase q_hit).card = 1)
              obtain ⟨w2, hw2⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h2q, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).1).1).1).2] : (e2.erase q_hit).card = 1)
              have hm1 : (e1.erase q_hit).min' ⟨w1, by rw [hw1]; simp⟩ = w1 := by simp [hw1]
              have hm2 : (e2.erase q_hit).min' ⟨w2, by rw [hw2]; simp⟩ = w2 := by simp [hw2]
              rw [hm1, hm2] at heq; subst heq; rw [← Finset.insert_erase h1q, hw1, ← Finset.insert_erase h2q, hw2]
            · intro w hw
              have hwR : ({q_hit, w} : Finset (Fin 13)) ∈ remW := by rcases Finset.mem_union.mp hw with h | h <;> exact (Finset.mem_filter.mp h).2
              have hne : q_hit ≠ w := fun h => by
                have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).1).1).2
                rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this; omega
              refine ⟨{q_hit, w}, Finset.mem_filter.mpr ⟨hwR, by simp⟩, ?_⟩
              have her : ({q_hit, w} : Finset (Fin 13)).erase q_hit = {w} := by ext x; simp; intro h; rw [h]; exact hne.symm
              simp [her]
          rw [Finset.card_union_of_disjoint (hPQ.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hqrd4] at hcard_eq; exact hcard_eq.symm
        omega
      -- In color j (Mj, B_free): Mj has at most 1 edge incident to Q (ONLY qe, since all 4 of {qa,qb,qc,qd} are NOT in Mj!),
      -- AND |B_free cap P| <= 1!
      have hBfP_le1 : (B_free ∩ P).card ≤ 1 := (extra_inter_P_le1 L hlin hW hPQ hBL3 hBP
        (by rcases hsym with ⟨rfl, _, _, _⟩ | ⟨rfl, _, _, _⟩; exact hB0_ex; exact hB1_ex)).1
      have hoptj : (∀ q ∈ Q, ∀ v : Fin 13, ({q, v} : Finset (Fin 13)) ∈ remW →
          q ∉ B_free → (∀ e ∈ Mj, q ∉ e) → v ∉ B_free → v ≠ (eP puj : Fin 13) → (∀ e ∈ Mj, v ∉ e) → False) ∧
        (∀ q ∈ Q, ∀ v w : Fin 13, ({q, v} : Finset (Fin 13)) ∈ remW →
          q ∉ B_free → (∀ e ∈ Mj, q ∉ e) → v ∉ B_free → v ≠ (eP puj : Fin 13) → ({v, w} : Finset (Fin 13)) ∈ Mj →
          w ∈ Q ∧ rd q - 1 ≤ rd w) ∧
        (∀ q ∈ Q, ({q, (eP puj : Fin 13)} : Finset (Fin 13)) ∈ remW →
          q ∉ B_free → (∀ e ∈ Mj, q ∉ e) →
          ∀ p' : Fin 7, p' ≠ p1 → p' ≠ p2 → p' ≠ pu0 → p' ≠ pu1 → (eP p' : Fin 13) ∉ B_free →
          ∃ w ∈ Q, ({(eP p' : Fin 13), w} : Finset (Fin 13)) ∈ Mj ∧ rd q - 1 ≤ rd w) := by
        rcases hsym with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        · simpa [hS0_eq] using hopt0
        · simpa [hS1_eq] using hopt1
      have hMj_m : ∀ e1 ∈ Mj, ∀ e2 ∈ Mj, e1 ≠ e2 → Disjoint e1 e2 := by rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hM0_m; exact hM1_m
      have hMj_sub : Mj ⊆ rem06W := by rcases hsym with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩; exact hM0_sub; exact hM1_sub
      have hMj_djB : ∀ e ∈ Mj, Disjoint e (insert (eP puj : Fin 13) B_free) := by
        rcases hsym with ⟨rfl, _, rfl, rfl⟩ | ⟨rfl, _, rfl, rfl⟩
        · simpa [hS0_eq] using hM0_djS
        · simpa [hS1_eq] using hM1_djS
      have hqhit_notM : ∀ e ∈ Mj, q_hit ∉ e := h4notM q_hit (hqeq ▸ hqi1_in4)
      -- At most 1 vertex of P is matched to Q in Mj (only to qe)!
      set PMj := P.filter fun p => ({p, qe} : Finset (Fin 13)) ∈ Mj
      have hPMj_le1 : PMj.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hne
        have hene : ({a, qe} : Finset (Fin 13)) ≠ {b, qe} := fun h => by
          have hm : a ∈ ({b, qe} : Finset (Fin 13)) := h ▸ (by simp : a ∈ ({a, qe} : Finset (Fin 13))); simp at hm
          rcases hm with rfl | rfl; exact hne rfl; exact hP_ne_Q a (Finset.mem_filter.mp ha).1 a hqeQ rfl
        exact Finset.disjoint_left.mp (hMj_m _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 hene)
          (by simp : qe ∈ ({a, qe} : Finset (Fin 13))) (by simp : qe ∈ ({b, qe} : Finset (Fin 13)))
      -- 1) eP puj NOT in RPhit (since UP has size 3 > |B_free cap P| + |PMj| <= 2)!
      have hpuj_not : (eP puj : Fin 13) ∉ RPhit := fun hpuR => by
        have hUP_sub : UP.image (fun p => (eP p : Fin 13)) ⊆ (B_free ∩ P) ∪ PMj := fun p hp => by
          obtain ⟨p', hp'UP, rfl⟩ := Finset.mem_image.mp hp
          by_cases hB : (eP p' : Fin 13) ∈ B_free
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hB, (eP p').2⟩)
          · apply Finset.mem_union_right
            have hnot := (Finset.mem_sdiff.mp hp'UP).2; simp only [Finset.mem_insert, Finset.mem_singleton] at hnot; push Not at hnot
            obtain ⟨w, hwQ, hwM, _⟩ := hoptj.2.2 q_hit hqQ (Finset.mem_filter.mp hpuR).2 hqnotBf hqhit_notM p' hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2 hB
            have hwe : w = qe := by
              rw [hQeq5] at hwQ; simp at hwQ; rcases hwQ with hw | hw | hw | hw | hw
              · exact (h4notM qa (by simp) _ hwM (by rw [← hw]; simp)).elim
              · exact (h4notM qb (by simp) _ hwM (by rw [← hw]; simp)).elim
              · exact (h4notM qc (by simp) _ hwM (by rw [← hw]; simp)).elim
              · exact (h4notM qd (by simp) _ hwM (by rw [← hw]; simp)).elim
              · exact hw
            exact Finset.mem_filter.mpr ⟨(eP p').2, hwe ▸ hwM⟩
        have hc := (Finset.card_le_card hUP_sub).trans (Finset.card_union_le _ _)
        rw [Finset.card_image_of_injective _ (fun a b h => eP.injective (Subtype.ext h)), hUP3] at hc; omega
      -- 2) Every p in RPhit lies in (B_free cap P) u PMj!
      have hRP_sub : RPhit ⊆ (B_free ∩ P) ∪ PMj := fun p hp => by
        have hpP := (Finset.mem_filter.mp hp).1; have hR := (Finset.mem_filter.mp hp).2
        by_cases hB : p ∈ B_free
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hB, hpP⟩)
        · apply Finset.mem_union_right
          have hne_pu : p ≠ (eP puj : Fin 13) := fun h => hpuj_not (h ▸ hp)
          by_cases hpM : ∃ e ∈ Mj, p ∈ e
          · obtain ⟨e, heM, hp_in⟩ := hpM
            have he2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hMj_sub heM)).1).1).2
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hp_in, he2] : (e.erase p).card = 1)
            have heeq : e = {p, w} := (Finset.insert_erase hp_in).symm.trans (by rw [hw])
            obtain ⟨hwQ, _⟩ := hoptj.2.1 q_hit hqQ p w hR hqnotBf hqhit_notM hB hne_pu (heeq ▸ heM)
            have hwe : w = qe := by
              rw [hQeq5] at hwQ; simp at hwQ; rcases hwQ with hw | hw | hw | hw | hw
              · exact (h4notM qa (by simp) e heM (by rw [heeq, ← hw]; simp)).elim
              · exact (h4notM qb (by simp) e heM (by rw [heeq, ← hw]; simp)).elim
              · exact (h4notM qc (by simp) e heM (by rw [heeq, ← hw]; simp)).elim
              · exact (h4notM qd (by simp) e heM (by rw [heeq, ← hw]; simp)).elim
              · exact hw
            exact Finset.mem_filter.mpr ⟨hpP, hwe ▸ heeq ▸ heM⟩
          · push Not at hpM; exact (hoptj.1 q_hit hqQ p hR hqnotBf hqhit_notM hB hne_pu hpM).elim
      -- Since |RPhit| >= 2 and |B_free cap P| <= 1 and |PMj| <= 1, BOTH have card 1!
      have hcards : (B_free ∩ P).card = 1 ∧ PMj.card = 1 := by
        have hc := (Finset.card_le_card hRP_sub).trans (Finset.card_union_le _ _); omega
      obtain ⟨px, hpxeq⟩ := Finset.card_eq_one.mp hcards.1
      obtain ⟨py, hpyeq⟩ := Finset.card_eq_one.mp hcards.2
      have hpx_in : px ∈ B_free ∩ P := hpxeq ▸ Finset.mem_singleton_self px
      have hpy_in : py ∈ PMj := hpyeq ▸ Finset.mem_singleton_self py
      -- qe is NOT in B_free (since {py, qe} in Mj)!
      have hqe_notBf : qe ∉ B_free := fun h => Finset.disjoint_left.mp (hMj_djB _ (Finset.mem_filter.mp hpy_in).2) (by simp) (Finset.mem_insert_of_mem h)
      -- Therefore B_free cap Q is DISJOINT from B_in cap Q (B_free cap Q subset {qb, qd} and B_in cap Q subset {qa, qc, qe} or vice versa)!
      -- Since B_free cap B_in is NONEMPTY (hS01_meet!), their intersection MUST be {px}, so px in B_in!
      -- AND px in RPhit (since RPhit = {px, py}!) => {q_hit, px} in L2s, contradicting {q_hit, px} subset B_in!!
      have hpx_RP : px ∈ RPhit := by
        have hdj : Disjoint (B_free ∩ P) PMj := Finset.disjoint_left.mpr fun w h1 h2 =>
          Finset.disjoint_left.mp (hMj_djB _ (Finset.mem_filter.mp h2).2) (by simp) (Finset.mem_insert_of_mem (Finset.mem_inter.mp h1).1)
        have heq : RPhit = (B_free ∩ P) ∪ PMj := Finset.eq_of_subset_of_card_le hRP_sub (by rw [Finset.card_union_of_disjoint hdj, hcards.1, hcards.2]; omega)
        rw [heq]; exact Finset.mem_union_left _ hpx_in
      obtain ⟨z, hz⟩ := hS01_meet
      have hz_both : z ∈ B_free ∧ z ∈ B_in := by
        rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
        · exact ⟨hS0_eq ▸ (Finset.mem_inter.mp hz).1, hS1_eq ▸ (Finset.mem_inter.mp hz).2⟩
        · exact ⟨hS1_eq ▸ (Finset.mem_inter.mp hz).2, hS0_eq ▸ (Finset.mem_inter.mp hz).1⟩
      have hz_eq_px : z = px := by
        have hzW : z ∈ P ∪ Q := hW ▸ Finset.mem_biUnion.mpr ⟨B_in, hBin_L3, hz_both.2⟩
        rcases Finset.mem_union.mp hzW with hzP | hzQ
        · have : z ∈ B_free ∩ P := Finset.mem_inter.mpr ⟨hz_both.1, hzP⟩
          rw [hpxeq, Finset.mem_singleton] at this; exact this
        · exfalso
          rcases hsym with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
          · have h0 := hS0Q_sub (hS0_eq.symm ▸ Finset.mem_inter.mpr ⟨hz_both.1, hzQ⟩)
            have h1 := hS1Q_sub (hS1_eq.symm ▸ Finset.mem_inter.mpr ⟨hz_both.2, hzQ⟩)
            simp at h0 h1; rcases h0 with h0 | h0 | h0 <;> rw [h0] at h1 hz_both
            · rcases h1 with h | h | h; exact hab h.symm; exact hcb_ne h.symm; exact hqe_notBf (h ▸ hz_both.1)
            · rcases h1 with h | h | h; exact had h.symm; exact hcd_ne h.symm; exact hqe_notBf (h ▸ hz_both.1)
            · exact hqe_notBf hz_both.1
          · have h1 := hS1Q_sub (hS1_eq.symm ▸ Finset.mem_inter.mpr ⟨hz_both.1, hzQ⟩)
            have h0 := hS0Q_sub (hS0_eq.symm ▸ Finset.mem_inter.mpr ⟨hz_both.2, hzQ⟩)
            simp at h0 h1; rcases h1 with h1 | h1 | h1 <;> rw [h1] at h0 hz_both
            · rcases h0 with h | h | h; exact hab h; exact had h; exact hqe_notBf (h ▸ hz_both.1)
            · rcases h0 with h | h | h; exact hcb_ne h; exact hcd_ne h; exact hqe_notBf (h ▸ hz_both.1)
            · exact hqe_notBf hz_both.1
      have hpx_Bin : px ∈ B_in := hz_eq_px ▸ hz_both.2
      exact (mem_L2_iff L hsize hlin hcov (hP_ne_Q px (Finset.mem_inter.mp hpx_in).2 q_hit hqQ).symm).mp
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpx_RP).2).1).1).1
        B_in hBin_L3 ⟨hqBin, hpx_Bin⟩
    -- Note ALL 4 of {qa, qb, qc, qd} are NOT matched in M0 and NOT matched in M1!
    have h4notM0 : ∀ q ∈ ({qa, qb, qc, qd} : Finset (Fin 13)), ∀ e ∈ M0, q ∉ e := fun q hq e he hqe => by
      simp at hq; rcases hq with hq | hq | hq | hq <;> rw [hq] at hqe
      · exact hfa.2 e he hqe
      · exact hQ_disj_M0 qb (hS0_eq.symm ▸ hqb_B0) ⟨e, he, hqe⟩
      · exact hfc.2 e he hqe
      · exact hQ_disj_M0 qd (hS0_eq.symm ▸ hqd_B0) ⟨e, he, hqe⟩
    have h4notM1 : ∀ q ∈ ({qa, qb, qc, qd} : Finset (Fin 13)), ∀ e ∈ M1, q ∉ e := fun q hq e he hqe => by
      simp at hq; rcases hq with hq | hq | hq | hq <;> rw [hq] at hqe
      · exact hQ_disj_M1 qa (hS1_eq.symm ▸ hqa_B1) ⟨e, he, hqe⟩
      · exact hfb.2 e he hqe
      · exact hQ_disj_M1 qc (hS1_eq.symm ▸ hqc_B1) ⟨e, he, hqe⟩
      · exact hfd.2 e he hqe
    simp at hqi1_in4; rcases hqi1_in4 with h | h | h | h
    · exact hfinal_kill qa qc B0 B1 pu0 M0 h.symm haT hqa_B1 hqc_B1 hac.symm hcQ (by simp) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h4notM0 (hS0_eq ▸ hfa.1)
    · exact hfinal_kill qb qd B1 B0 pu1 M1 h.symm hbT hqb_B0 hqd_B0 hbd.symm hdQ (by simp) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h4notM1 (hS1_eq ▸ hfb.1)
    · exact hfinal_kill qc qa B0 B1 pu0 M0 h.symm hcT hqc_B1 hqa_B1 hac haQ (by simp) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) h4notM0 (hS0_eq ▸ hfc.1)
    · exact hfinal_kill qd qb B1 B0 pu1 M1 h.symm hdT hqd_B0 hqb_B0 hbd hbQ (by simp) (Or.inr ⟨rfl, rfl, rfl, rfl⟩) h4notM1 (hS1_eq ▸ hfd.1)

end E19N13H3H2H1Proof

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 :=
  E19N13H3H2H1Proof.solve_H2_R1_H1
