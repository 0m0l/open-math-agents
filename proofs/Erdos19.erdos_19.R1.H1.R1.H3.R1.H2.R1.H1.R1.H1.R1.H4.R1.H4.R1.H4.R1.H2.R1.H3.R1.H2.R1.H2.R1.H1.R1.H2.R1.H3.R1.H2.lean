import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace E19K7

open Finset
open scoped Classical

abbrev Block13 := Finset (Fin 13)

lemma deg_eq_12_le4 (L : Finset Block13)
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

def colorSupp {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k) (c : Fin k) : Block13 :=
  (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1

lemma colorSupp_card_eq_sum {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin k) :
    (colorSupp c3 c).card = ∑ A ∈ L3.attach.filter (fun A => c3 A = c), A.1.card := by
  dsimp only [colorSupp]
  refine card_biUnion fun A hA B hB hne => ?_
  have hAc := (mem_filter.mp hA).2
  have hBc := (mem_filter.mp hB).2
  refine disjoint_iff_inter_eq_empty.mpr ?_
  by_contra hneI
  exact hc3 A B hne (nonempty_iff_ne_empty.mpr hneI) (hAc.trans hBc.symm)

lemma card_class_le_two_of_ind3free {L3 : Finset Block13} {k : ℕ} (c3 : ↑L3 → Fin k)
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

lemma non6col_singleton_hits_all {L3 : Finset Block13}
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

lemma sum_deg_sub_one_eq_block_deg {L3 : Finset Block13}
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

def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allN n f

def anyN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f n || anyN n f

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f n + sumN n f

lemma allN_true_iff (n : ℕ) (f : ℕ → Bool) :
    allN n f = true ↔ ∀ i : ℕ, i < n → f i = true := by
  induction n with
  | zero => simp [allN]
  | succ k ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hk
    · intro h; exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

lemma sumN_eq_sum_fin (n : ℕ) (f : ℕ → ℕ) :
    sumN n f = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp [sumN]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [sumN, ih, Fin.val_castSucc, Fin.val_last, Nat.add_comm]

def k7K3 (wc : ℕ) : ℕ :=
  if Nat.beq wc 6 || Nat.beq wc 7 then 2 else if Nat.beq wc 3 then 1 else 0

def k7ScVal (d2 d3 inSl nd wc : ℕ) (isK4 : Bool) (fSing bef : ℕ) : ℕ :=
  let av := if Nat.ble 6 wc || isK4 then d2 + d3 - wc else d2 + inSl + fSing - wc
  av - (if Nat.ble (nd - 1) bef then nd - 1 else bef)

def k7NumT (kind : ℕ) : ℕ :=
  if Nat.beq kind 0 then 15 else if Nat.beq kind 1 then 12 else 11

def k7TD2 (kind t : ℕ) : ℕ :=
  if Nat.beq kind 0 then
    match t with
    | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 9 | 4 => 9 | 5 => 9 | 6 => 8 | 7 => 8
    | 8 => 7 | 9 => 7 | 10 => 10 | 11 => 8 | 12 => 7 | 13 => 7 | _ => 6
  else if Nat.beq kind 1 then
    match t with
    | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 9 | 4 => 9 | 5 => 8 | 6 => 8 | 7 => 7
    | 8 => 10 | 9 => 8 | 10 => 7 | _ => 6
  else
    match t with
    | 0 => 12 | 1 => 10 | 2 => 10 | 3 => 9 | 4 => 9 | 5 => 8 | 6 => 8 | 7 => 7
    | 8 => 9 | 9 => 7 | _ => 6

def k7TD3 (kind t : ℕ) : ℕ :=
  if Nat.beq kind 0 then
    match t with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2
    | 8 => 2 | 9 => 2 | 10 => 1 | 11 => 2 | 12 => 2 | 13 => 2 | _ => 3
  else if Nat.beq kind 1 then
    match t with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2
    | 8 => 1 | 9 => 2 | 10 => 2 | _ => 3
  else
    match t with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 2
    | 8 => 1 | 9 => 2 | _ => 2

def k7TD4 (kind t : ℕ) : ℕ :=
  if Nat.beq kind 0 then
    match t with
    | 3 => 1 | 4 => 1 | 5 => 1 | 8 => 1 | 9 => 1 | 12 => 1 | 13 => 1 | _ => 0
  else if Nat.beq kind 1 then
    match t with
    | 3 => 1 | 4 => 1 | 7 => 1 | 10 => 1 | _ => 0
  else
    match t with
    | 3 => 1 | 4 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 2 | _ => 0

def k7TInSl (kind t : ℕ) : ℕ :=
  if Nat.beq kind 0 then (if Nat.ble 10 t then 1 else 0)
  else (if Nat.ble 8 t then 1 else 0)

def k7TNd (kind t : ℕ) : ℕ :=
  if Nat.beq kind 0 then
    match t with
    | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 3 | 6 => 2 | 7 => 1
    | 8 => 1 | 9 => 1 | 10 => 5 | 11 => 3 | 12 => 2 | 13 => 2 | _ => 1
  else if Nat.beq kind 1 then
    match t with
    | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 1
    | 8 => 5 | 9 => 3 | 10 => 2 | _ => 1
  else
    match t with
    | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 3 | 4 => 2 | 5 => 2 | 6 => 1 | 7 => 1
    | 8 => 4 | 9 => 2 | _ => 1

def k7TFKind (kind t : ℕ) : ℕ :=
  if Nat.beq kind 0 then
    match t with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 5 | 4 => 5 | 5 => 6 | 6 => 2 | 7 => 2
    | 8 => 7 | 9 => 8 | 10 => 0 | 11 => 1 | 12 => 5 | 13 => 6 | _ => 2
  else if Nat.beq kind 1 then
    match t with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 2 | 6 => 2 | 7 => 4
    | 8 => 0 | 9 => 1 | 10 => 3 | _ => 2
  else
    match t with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 2 | 6 => 2 | 7 => 4
    | 8 => 0 | 9 => 1 | _ => 3

def k7IsOut (kind t : ℕ) : Bool := Nat.beq (k7TD4 kind t) 0

def k7CbMask (kind cb1 cb2 t c : ℕ) : Bool :=
  let fk := k7TFKind kind t
  if Nat.beq kind 0 then
    (Nat.beq c 0 && (Nat.beq fk 5 || Nat.beq fk 7)) ||
    (Nat.beq c 1 && (Nat.beq fk 6 || Nat.beq fk 8))
  else
    (Nat.beq cb1 cb2 || Nat.beq kind 2) && Nat.beq c cb1 && (Nat.beq fk 3 || Nat.beq fk 4)

def k7TActive (M : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : Bool :=
  anyN 6 fun c => !Nat.beq (M t c 12) 0

def k7CheckMonLeD (nT D : ℕ) (M : ℕ → ℕ → ℕ → ℕ) : Bool :=
  Nat.blt 0 D &&
  allN nT fun t => allN 6 fun c =>
    Nat.beq (M t c 0) 0 &&
    allN 12 (fun b => Nat.ble (M t c b) (M t c (b + 1))) &&
    Nat.ble (M t c 12) D

lemma k7CheckMonLeD_sound (nT D : ℕ) (M : ℕ → ℕ → ℕ → ℕ)
    (hok : k7CheckMonLeD nT D M = true) :
    0 < D ∧
    (∀ t < nT, ∀ c < 6, M t c 0 = 0) ∧
    (∀ t < nT, ∀ c < 6, ∀ b1 b2, b1 ≤ b2 → b2 ≤ 12 → M t c b1 ≤ M t c b2) ∧
    (∀ t < nT, ∀ c < 6, ∀ b ≤ 12, M t c b ≤ D) := by
  dsimp only [k7CheckMonLeD] at hok
  rw [Bool.and_eq_true] at hok
  have hD : 0 < D := (Iff.of_eq Nat.blt_eq).mp hok.1
  have hall := (allN_true_iff _ _).mp hok.2
  have hstep : ∀ t < nT, ∀ c < 6,
      M t c 0 = 0 ∧ (∀ b < 12, M t c b ≤ M t c (b + 1)) ∧ M t c 12 ≤ D := fun t ht c hc => by
    have h1 := (allN_true_iff _ _).mp (hall t ht) c hc
    simp only [Bool.and_eq_true] at h1
    exact ⟨Nat.eq_of_beq_eq_true h1.1.1,
      fun b hb => Nat.le_of_ble_eq_true ((allN_true_iff _ _).mp h1.1.2 b hb),
      Nat.le_of_ble_eq_true h1.2⟩
  have hmon : ∀ t < nT, ∀ c < 6, ∀ b1 b2, b1 ≤ b2 → b2 ≤ 12 → M t c b1 ≤ M t c b2 := by
    intro t ht c hc b1 b2 h12 h2
    induction b2 with
    | zero =>
      have hb0 : b1 = 0 := by omega
      rw [hb0]
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans ((hstep t ht c hc).2.1 k (by omega))
  exact ⟨hD, fun t ht c hc => (hstep t ht c hc).1, hmon,
    fun t ht c hc b hb => (hmon t ht c hc b 12 hb le_rfl).trans (hstep t ht c hc).2.2⟩

def k7DemRow (D : ℕ) (w : ℕ → ℕ) (k4Mask : ℕ → Bool) (M : ℕ → ℕ → ℕ → ℕ)
    (t d2 d3 inSl nd f1 f2 : ℕ) : Bool :=
  let fSing := (if Nat.blt f1 6 && Nat.ble (w f1) 4 then 1 else 0) +
               (if Nat.blt f2 6 && Nat.ble (w f2) 4 then 1 else 0)
  let tot := sumN 6 fun c =>
    if Nat.beq c f1 || Nat.beq c f2 then 0
    else
      let bef := sumN c fun c2 => if Nat.beq c2 f1 || Nat.beq c2 f2 then 0 else 1
      let sc := k7ScVal d2 d3 inSl nd (w c) (k4Mask c) fSing bef
      M t c (if Nat.blt 12 sc then 12 else sc)
  Nat.ble (nd * D) tot

def k7IsNon4 (w : ℕ → ℕ) (c : ℕ) : Bool := !Nat.beq (w c) 4 && !Nat.beq (w c) 8

def k7IsCb (cb1 cb2 c : ℕ) : Bool := Nat.beq c cb1 || Nat.beq c cb2

def k7CheckDem (kind D : ℕ) (w : ℕ → ℕ) (k4Mask : ℕ → Bool) (cb1 cb2 : ℕ)
    (M : ℕ → ℕ → ℕ → ℕ) : Bool :=
  allN (k7NumT kind) fun t =>
    if !k7TActive M t then true else
    let d2 := k7TD2 kind t; let d3 := k7TD3 kind t
    let inSl := k7TInSl kind t; let nd := k7TNd kind t
    let fk := k7TFKind kind t
    let chk := k7DemRow D w k4Mask M t d2 d3 inSl nd
    if Nat.beq fk 0 then chk 6 6
    else if Nat.beq fk 1 then allN 6 fun c => if k7IsNon4 w c then chk c 6 else true
    else if Nat.beq fk 2 then allN 6 fun c1 => if !k7IsNon4 w c1 then true else
      allN 6 fun c2 => if Nat.ble c2 c1 || !k7IsNon4 w c2 then true else chk c1 c2
    else if Nat.beq fk 3 then allN 6 fun c => if k7IsCb cb1 cb2 c then chk c 6 else true
    else if Nat.beq fk 4 then allN 6 fun cb => if !k7IsCb cb1 cb2 cb then true else
      allN 6 fun c => if Nat.beq c cb || !k7IsNon4 w c then true else chk cb c
    else if Nat.beq fk 5 then chk 0 6
    else if Nat.beq fk 6 then chk 1 6
    else if Nat.beq fk 7 then allN 6 fun c => if Nat.beq c 0 || !k7IsNon4 w c then true else chk 0 c
    else allN 6 fun c => if Nat.beq c 1 || !k7IsNon4 w c then true else chk 1 c

lemma k7_strengthened_pair_count (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (T : Block13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let H := Finset.univ \ T
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    6 * L3.card + 12 + ∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1) ≤
      H.card * (H.card - 1) + 2 * ∑ v ∈ T, (2 * d3 v + d4 v) := by
  intro L3 H d3 d4
  have hb4 : ∀ b ∈ L3, b.card = 3 ∨ b.card = 4 := fun b hb => by
    have hbL := (mem_filter.mp hb).1; have h3 := (mem_filter.mp hb).2
    by_cases h1 : b = b₁; · exact Or.inr (h1 ▸ hb1c)
    · by_cases h2 : b = b₂; · exact Or.inr (h2 ▸ hb2c)
      · have := hb3 b hbL h1 h2; omega
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hpt : ∀ b ∈ L3, b.card * (b.card - 1) + (b ∩ T).card * ((b ∩ T).card - 1) =
      (b ∩ H).card * ((b ∩ H).card - 1) + 2 * (b ∩ T).card * (b.card - 1) := fun b hb => by
    have hsplit : (b ∩ T).card + (b ∩ H).card = b.card := by
      have hd : Disjoint (b ∩ T) (b ∩ H) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and, H]; tauto
    rcases hb4 b hb with h3 | h4
    · rw [h3] at hsplit ⊢
      have hH : (b ∩ H).card = 3 - (b ∩ T).card := by omega
      rw [hH]; have : (b ∩ T).card ≤ 3 := by omega
      interval_cases h : (b ∩ T).card <;> omega
    · rw [h4] at hsplit ⊢
      have hH : (b ∩ H).card = 4 - (b ∩ T).card := by omega
      rw [hH]; have : (b ∩ T).card ≤ 4 := by omega
      interval_cases h : (b ∩ T).card <;> omega
  have hsum_bb : ∑ b ∈ L3, b.card * (b.card - 1) = 6 * L3.card + 12 := by
    have h1 : ∀ b ∈ L3, b.card * (b.card - 1) = 6 + (if b = b₁ then 6 else 0) + (if b = b₂ then 6 else 0) :=
      fun b hb => by
        by_cases h1 : b = b₁; · subst h1; rw [hb1c, if_pos rfl, if_neg hb12]
        · by_cases h2 : b = b₂; · subst h2; rw [hb2c, if_neg h1, if_pos rfl]
          · have h3 : b.card = 3 := by have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 h1 h2; omega
            rw [h3, if_neg h1, if_neg h2]
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]
    simp [hb1L3, hb2L3]; omega
  have hsum_H : ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
    let P (S : Block13) : Finset (Fin 13 × Fin 13) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hPcard : ∀ S : Block13, (P S).card = S.card * (S.card - 1) := fun S => by
      have h1 : (S ×ˢ S).card = (P S).card + ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card :=
        (card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)).symm
      have hdiag : ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card = S.card := by
        refine card_bij (fun p _ => p.1) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
          (fun p1 h1 p2 h2 heq => by
            have e1 : p1.1 = p1.2 := not_ne_iff.mp (mem_filter.mp h1).2
            have e2 : p2.1 = p2.2 := not_ne_iff.mp (mem_filter.mp h2).2
            exact Prod.ext heq (e1.symm.trans (heq.trans e2)))
          (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
      rw [card_product, hdiag] at h1
      cases h : S.card with
      | zero => rw [h] at h1; omega
      | succ k => rw [h] at h1; simp only [Nat.add_sub_cancel]; nlinarith
    have hdisj : (L3 : Set Block13).PairwiseDisjoint (fun b => P (b ∩ H)) := by
      intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
      have hne := (mem_filter.mp hp1).2
      have hsub : ({p.1, p.2} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).1).1,
          (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).1).1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).2).1,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).2).1⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair hne] at hle; omega
    have hsubH : L3.biUnion (fun b => P (b ∩ H)) ⊆ P H :=
      biUnion_subset.mpr fun b _ p hp =>
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
          (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).2).2⟩, (mem_filter.mp hp).2⟩
    calc ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)
        = ∑ b ∈ L3, (P (b ∩ H)).card := sum_congr rfl fun b _ => (hPcard _).symm
      _ = (L3.biUnion fun b => P (b ∩ H)).card := (card_biUnion hdisj).symm
      _ ≤ (P H).card := card_le_card hsubH
      _ = H.card * (H.card - 1) := hPcard H
  have hsum_T : ∑ b ∈ L3, (b ∩ T).card * (b.card - 1) = ∑ v ∈ T, (2 * d3 v + d4 v) := by
    calc ∑ b ∈ L3, (b ∩ T).card * (b.card - 1)
        = ∑ b ∈ L3, ∑ v ∈ T, (if v ∈ b then b.card - 1 else 0) := sum_congr rfl fun b _ => by
            rw [← sum_filter, sum_const, smul_eq_mul]; congr 2; ext x; simp only [mem_inter, mem_filter]; tauto
      _ = ∑ v ∈ T, ∑ b ∈ L3, (if v ∈ b then b.card - 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ T, (2 * d3 v + d4 v) := sum_congr rfl fun v _ => by
            have h1 : ∀ b ∈ L3, (if v ∈ b then b.card - 1 else 0) =
                (if v ∈ b then 2 else 0) + (if v ∈ b ∧ b.card = 4 then 1 else 0) := fun b hb => by
              rcases hb4 b hb with h3 | h4
              · by_cases hvb : v ∈ b <;> simp [h3, hvb]
              · by_cases hvb : v ∈ b <;> simp [h4, hvb]
            rw [sum_congr rfl h1, sum_add_distrib, ← sum_filter, ← sum_filter]
            simp only [sum_const, smul_eq_mul, mul_one]
            have heq4 : (L3.filter fun b => v ∈ b ∧ b.card = 4) =
                (L.filter fun b => b.card = 4).filter fun b => v ∈ b := by
              ext b; simp only [L3, mem_filter]; constructor
              · rintro ⟨⟨hbL, _⟩, hvb, h4⟩; exact ⟨⟨hbL, h4⟩, hvb⟩
              · rintro ⟨⟨hbL, h4⟩, hvb⟩; exact ⟨⟨hbL, by omega⟩, hvb, h4⟩
            rw [heq4]; dsimp only [d3, d4]; omega
  have htot : (∑ b ∈ L3, b.card * (b.card - 1)) + (∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1)) =
      (∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)) + 2 * ∑ b ∈ L3, (b ∩ T).card * (b.card - 1) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun b hb => by have := hpt b hb; rw [Nat.mul_assoc] at this; exact this
  rw [hsum_bb, hsum_T] at htot; omega

lemma k7_H_bounds (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (T : Block13) (d_max : ℕ)
    (hH_d2 : ∀ v : Fin 13, v ∉ T → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ d_max) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let H := Finset.univ \ T
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    let d3T := ∑ v ∈ T, d3 v
    let d4T := ∑ v ∈ T, d4 v
    d4T ≤ 8 ∧ d3T ≤ 3 * L3.card + 2 ∧
    let d3H := 3 * L3.card + 2 - d3T
    let d4H := 8 - d4T
    d3H ≤ 5 * H.card ∧
    2 * d3H ≤ 2 * L3.card + H.card * (H.card - 1) ∧
    d4H ≤ H.card + 1 ∧
    (12 - d_max) * H.card ≤ 2 * d3H + d4H := by
  intro L3 H d3 d4 d3T d4T
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; exact h1 ▸ hb1c.le
    by_cases h2 : b = b₂; exact h2 ▸ hb2c.le
    exact (hb3 b hb h1 h2).trans (by omega)
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hL4_eq : L.filter (fun b => b.card = 4) = {b₁, b₂} := by
    ext b; simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨hbL, hc4⟩; by_contra hne; push Not at hne; have := hb3 b hbL hne.1 hne.2; omega
    · rintro (rfl | rfl); exact ⟨hb1L, hb1c⟩; exact ⟨hb2L, hb2c⟩
  have hdisj : Disjoint T H := disjoint_sdiff_self_right
  have hun : T ∪ H = Finset.univ := union_sdiff_of_subset (subset_univ T)
  have hsum_d3_all : ∑ v : Fin 13, d3 v = 3 * L3.card + 2 := by
    calc ∑ v : Fin 13, d3 v = ∑ v : Fin 13, ∑ b ∈ L3, (if v ∈ b then 1 else 0) :=
          sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ b ∈ L3, ∑ v : Fin 13, (if v ∈ b then 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
      _ = ∑ b ∈ L3, (3 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0)) := sum_congr rfl fun b hb => by
          by_cases h1 : b = b₁; subst h1; rw [hb1c, if_pos rfl, if_neg hb12]
          by_cases h2 : b = b₂; subst h2; rw [hb2c, if_neg h1, if_pos rfl]
          have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 h1 h2
          rw [if_neg h1, if_neg h2]; omega
      _ = 3 * L3.card + 2 := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]
          simp [hb1L3, hb2L3]; omega
  have hsum_d4_all : ∑ v : Fin 13, d4 v = 8 := by
    have hpt : ∀ v : Fin 13, d4 v = (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := fun v => by
      dsimp only [d4]; rw [hL4_eq]
      by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁, b₂} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
          rintro (rfl | rfl); exact h1; exact h2
        rw [heq, card_pair hb12, if_pos h1, if_pos h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; rfl; exact absurd hvb h2, fun h => ⟨Or.inl h, h ▸ h1⟩⟩
        rw [heq, card_singleton, if_pos h1, if_neg h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₂} := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; exact absurd hvb h1; rfl, fun h => ⟨Or.inr h, h ▸ h2⟩⟩
        rw [heq, card_singleton, if_neg h1, if_pos h2]
      · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = ∅ := by
          ext b; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
          rintro (rfl | rfl); exact h1; exact h2
        rw [heq, card_empty, if_neg h1, if_neg h2]
    rw [sum_congr rfl fun v _ => hpt v, sum_add_distrib]
    have hc : ∀ b : Block13, (∑ v : Fin 13, if v ∈ b then 1 else 0) = b.card := fun b => by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
    rw [hc b₁, hc b₂, hb1c, hb2c]
  have hd3_split : d3T + ∑ v ∈ H, d3 v = 3 * L3.card + 2 := by
    rw [← sum_union hdisj, hun]; exact hsum_d3_all
  have hd4_split : d4T + ∑ v ∈ H, d4 v = 8 := by
    rw [← sum_union hdisj, hun]; exact hsum_d4_all
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · have hle : ∑ v ∈ H, d3 v ≤ 5 * H.card :=
      (sum_le_sum fun v _ => hle5 v).trans (by rw [sum_const, smul_eq_mul, mul_comm])
    omega
  ·
    have hsum_bH : ∑ v ∈ H, d3 v = ∑ b ∈ L3, (b ∩ H).card := by
      calc ∑ v ∈ H, d3 v = ∑ v ∈ H, ∑ b ∈ L3, (if v ∈ b then 1 else 0) :=
            sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = ∑ b ∈ L3, ∑ v ∈ H, (if v ∈ b then 1 else 0) := Finset.sum_comm
        _ = ∑ b ∈ L3, (b ∩ H).card := sum_congr rfl fun b _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, and_comm]
    have h2a : ∀ a : ℕ, 2 * a ≤ 2 + a * (a - 1) := fun a => by
      rcases a with _ | _ | _ | k <;> (simp [Nat.mul_succ, Nat.succ_mul]; try nlinarith)
    have hpairH : ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
      let P (S : Block13) : Finset (Fin 13 × Fin 13) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
      have hPcard : ∀ S : Block13, (P S).card = S.card * (S.card - 1) := fun S => by
        have h1 := (card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)).symm
        have hdiag : ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card = S.card := by
          refine card_bij (fun p _ => p.1) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
            (fun p1 h1 p2 h2 heq => Prod.ext heq ((not_ne_iff.mp (mem_filter.mp h1).2).symm.trans (heq.trans (not_ne_iff.mp (mem_filter.mp h2).2))))
            (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
        rw [card_product, hdiag] at h1
        change S.card * S.card = (P S).card + S.card at h1
        cases h : S.card with | zero => rw [h] at h1; omega | succ k => rw [h] at h1; simp only [Nat.add_sub_cancel]; nlinarith
      have hdisjP : (L3 : Set Block13).PairwiseDisjoint (fun b => P (b ∩ H)) := by
        intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
        have hne := (mem_filter.mp hp1).2
        have hsub : ({p.1, p.2} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).1).1,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).1).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).2).1,
              (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).2).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
        rw [card_pair hne] at hle; omega
      have hsubH : L3.biUnion (fun b => P (b ∩ H)) ⊆ P H :=
        biUnion_subset.mpr fun b _ p hp =>
          mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).2).2⟩, (mem_filter.mp hp).2⟩
      calc ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)
          = ∑ b ∈ L3, (P (b ∩ H)).card := sum_congr rfl fun b _ => (hPcard _).symm
        _ = (L3.biUnion fun b => P (b ∩ H)).card := (card_biUnion hdisjP).symm
        _ ≤ (P H).card := card_le_card hsubH
        _ = H.card * (H.card - 1) := hPcard H
    have hcalc : 2 * ∑ v ∈ H, d3 v ≤ 2 * L3.card + H.card * (H.card - 1) := by
      rw [hsum_bH, mul_sum]
      calc ∑ b ∈ L3, 2 * (b ∩ H).card
          ≤ ∑ b ∈ L3, (2 + (b ∩ H).card * ((b ∩ H).card - 1)) := sum_le_sum fun b _ => h2a _
        _ = 2 * L3.card + ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * L3.card + H.card * (H.card - 1) := Nat.add_le_add_left hpairH _
    omega
  ·
    have h1 : ∑ v ∈ H, d4 v = (b₁ ∩ H).card + (b₂ ∩ H).card := by
      have hpt : ∀ v : Fin 13, d4 v = (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := fun v => by
        dsimp only [d4]; rw [hL4_eq]
        by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁, b₂} := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
            rintro (rfl | rfl); exact h1; exact h2
          rw [heq, card_pair hb12, if_pos h1, if_pos h2]
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁} := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; rfl; exact absurd hvb h2, fun h => ⟨Or.inl h, h ▸ h1⟩⟩
          rw [heq, card_singleton, if_pos h1, if_neg h2]
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₂} := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; exact absurd hvb h1; rfl, fun h => ⟨Or.inr h, h ▸ h2⟩⟩
          rw [heq, card_singleton, if_neg h1, if_pos h2]
        · have heq : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = ∅ := by
            ext b; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
            rintro (rfl | rfl); exact h1; exact h2
          rw [heq, card_empty, if_neg h1, if_neg h2]
      rw [sum_congr rfl fun v _ => hpt v, sum_add_distrib]
      have hc : ∀ b : Block13, (∑ v ∈ H, if v ∈ b then 1 else 0) = (b ∩ H).card := fun b => by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, and_comm]
      rw [hc b₁, hc b₂]
    have hu := card_union_add_card_inter (b₁ ∩ H) (b₂ ∩ H)
    have hsub1 : (b₁ ∩ H) ∪ (b₂ ∩ H) ⊆ H := union_subset inter_subset_right inter_subset_right
    have hsub2 : (b₁ ∩ H) ∩ (b₂ ∩ H) ⊆ b₁ ∩ b₂ := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩
    have hc1 := card_le_card hsub1
    have hc2 := (card_le_card hsub2).trans (hlin b₁ hb1L b₂ hb2L hb12)
    omega
  · have hpt : ∀ v ∈ H, 12 - d_max ≤ 2 * d3 v + d4 v := fun v hv => by
      have h12 := deg_eq_12_le4 L hsize hlin hcov hb4 v
      have hd2 := hH_d2 v (mem_sdiff.mp hv).2
      dsimp only [d3, d4, L3] at *; omega
    have hsum := (sum_le_sum hpt).trans_eq (by rw [sum_add_distrib, ← mul_sum])
    rw [sum_const, smul_eq_mul, mul_comm] at hsum
    omega

lemma k7_k3_out_cap (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle2 : ∀ c : Fin 7, ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c).card ≤ 2)
    (c : Fin 7) :
    let Out : Block13 := Finset.univ \ (b₁ ∪ b₂)
    k7K3 (colorSupp c3 c).card ≤ (Out ∩ colorSupp c3 c).card := by
  intro Out
  let L3 := L.filter fun b => 3 ≤ b.card
  let Sc := colorSupp c3 c
  let cls := L3.attach.filter fun X => c3 X = c
  have h3_out : ∀ B ∈ L3, B ≠ b₁ → B ≠ b₂ → 1 ≤ (Out ∩ B).card := fun B hBL3 hne1 hne2 => by
    have hB3 : B.card = 3 := by have := (mem_filter.mp hBL3).2; have := hb3 B (mem_filter.mp hBL3).1 hne1 hne2; omega
    have h1 := hlin B (mem_filter.mp hBL3).1 b₁ hb1L hne1
    have h2 := hlin B (mem_filter.mp hBL3).1 b₂ hb2L hne2
    have hpart : (Out ∩ B).card + ((b₁ ∪ b₂) ∩ B).card = B.card := by
      have hd : Disjoint (Out ∩ B) ((b₁ ∪ b₂) ∩ B) := disjoint_left.mpr fun x h1' h2' =>
        (mem_sdiff.mp (mem_inter.mp h1').1).2 (mem_inter.mp h2').1
      rw [← card_union_of_disjoint hd]; congr 1; ext x; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hub : ((b₁ ∪ b₂) ∩ B).card ≤ (B ∩ b₁).card + (B ∩ b₂).card := by
      have hsub : (b₁ ∪ b₂) ∩ B ⊆ (B ∩ b₁) ∪ (B ∩ b₂) := fun x hx => by
        rcases mem_union.mp (mem_inter.mp hx).1 with h | h
        · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).2, h⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hx).2, h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    omega
  have h3_disj_out : ∀ B ∈ L3, B ≠ b₁ → B ≠ b₂ → (Disjoint B b₁ ∨ Disjoint B b₂) → 2 ≤ (Out ∩ B).card :=
    fun B hBL3 hne1 hne2 hdj => by
    have hB3 : B.card = 3 := by have := (mem_filter.mp hBL3).2; have := hb3 B (mem_filter.mp hBL3).1 hne1 hne2; omega
    have hpart : (Out ∩ B).card + ((b₁ ∪ b₂) ∩ B).card = B.card := by
      have hd : Disjoint (Out ∩ B) ((b₁ ∪ b₂) ∩ B) := disjoint_left.mpr fun x h1' h2' =>
        (mem_sdiff.mp (mem_inter.mp h1').1).2 (mem_inter.mp h2').1
      rw [← card_union_of_disjoint hd]; congr 1; ext x; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hle1 : ((b₁ ∪ b₂) ∩ B).card ≤ 1 := by
      rcases hdj with hd1 | hd2
      · have hsub : (b₁ ∪ b₂) ∩ B ⊆ B ∩ b₂ := fun x hx => by
          rcases mem_union.mp (mem_inter.mp hx).1 with h1' | h2'
          · exact absurd h1' (disjoint_left.mp hd1 (mem_inter.mp hx).2)
          · exact mem_inter.mpr ⟨(mem_inter.mp hx).2, h2'⟩
        exact (card_le_card hsub).trans (hlin B (mem_filter.mp hBL3).1 b₂ hb2L hne2)
      · have hsub : (b₁ ∪ b₂) ∩ B ⊆ B ∩ b₁ := fun x hx => by
          rcases mem_union.mp (mem_inter.mp hx).1 with h1' | h2'
          · exact mem_inter.mpr ⟨(mem_inter.mp hx).2, h1'⟩
          · exact absurd h2' (disjoint_left.mp hd2 (mem_inter.mp hx).2)
        exact (card_le_card hsub).trans (hlin B (mem_filter.mp hBL3).1 b₁ hb1L hne1)
    omega
  have hsum_c := colorSupp_card_eq_sum c3 hc3 c
  dsimp only [k7K3]
  by_cases h67 : (Nat.beq Sc.card 6 || Nat.beq Sc.card 7) = true
  · rw [if_pos h67]
    have hSc67 : Sc.card = 6 ∨ Sc.card = 7 := by
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at h67; exact h67
    have hcls2 : cls.card = 2 := by
      have hle : cls.card ≤ 2 := hle2 c
      rcases Nat.eq_zero_or_pos cls.card with h0 | hpos
      · have hE : cls = ∅ := card_eq_zero.mp h0
        have : Sc.card = 0 := by rw [hsum_c]; dsimp only [cls] at hE; rw [hE]; simp
        omega
      · by_contra hne2
        have h1 : cls.card = 1 := by omega
        obtain ⟨A, hA⟩ := card_eq_one.mp h1
        have hSc_c : Sc.card = A.1.card := by rw [hsum_c]; dsimp only [cls] at hA; rw [hA]; simp
        have hA4 : A.1.card ≤ 4 := by
          by_cases e1 : A.1 = b₁; exact e1 ▸ hb1c.le
          by_cases e2 : A.1 = b₂; exact e2 ▸ hb2c.le
          exact (hb3 A.1 (mem_filter.mp A.2).1 e1 e2).trans (by omega)
        omega
    obtain ⟨A, B, hAB, hcls_eq⟩ := card_eq_two.mp hcls2
    have hAc : c3 A = c := (mem_filter.mp (show A ∈ cls by rw [hcls_eq]; simp)).2
    have hBc : c3 B = c := (mem_filter.mp (show B ∈ cls by rw [hcls_eq]; simp)).2
    have hdisjAB : Disjoint A.1 B.1 := disjoint_iff_inter_eq_empty.mpr (by
      by_contra hne; exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne) (hAc.trans hBc.symm))
    have hSc_eq : Sc = A.1 ∪ B.1 := by
      dsimp only [Sc, colorSupp]; change cls.biUnion (fun X => X.1) = A.1 ∪ B.1
      rw [hcls_eq, biUnion_insert, singleton_biUnion]
    have hSc_sum : Sc.card = A.1.card + B.1.card := by
      rw [hSc_eq, card_union_of_disjoint hdisjAB]
    have hA_ge3 : 3 ≤ A.1.card := (mem_filter.mp A.2).2
    have hB_ge3 : 3 ≤ B.1.card := (mem_filter.mp B.2).2
    have hA_le4 : A.1.card ≤ 4 := by
      by_cases e1 : A.1 = b₁; exact e1 ▸ hb1c.le
      by_cases e2 : A.1 = b₂; exact e2 ▸ hb2c.le
      exact (hb3 A.1 (mem_filter.mp A.2).1 e1 e2).trans (by omega)
    have hB_le4 : B.1.card ≤ 4 := by
      by_cases e1 : B.1 = b₁; exact e1 ▸ hb1c.le
      by_cases e2 : B.1 = b₂; exact e2 ▸ hb2c.le
      exact (hb3 B.1 (mem_filter.mp B.2).1 e1 e2).trans (by omega)
    rcases hSc67 with h6 | h7
    · have hA3 : A.1.card = 3 := by omega
      have hB3 : B.1.card = 3 := by omega
      have hAne1 : A.1 ≠ b₁ := fun h => by rw [h, hb1c] at hA3; omega
      have hAne2 : A.1 ≠ b₂ := fun h => by rw [h, hb2c] at hA3; omega
      have hBne1 : B.1 ≠ b₁ := fun h => by rw [h, hb1c] at hB3; omega
      have hBne2 : B.1 ≠ b₂ := fun h => by rw [h, hb2c] at hB3; omega
      have h1 := h3_out A.1 A.2 hAne1 hAne2
      have h2 := h3_out B.1 B.2 hBne1 hBne2
      have heq : Out ∩ Sc = (Out ∩ A.1) ∪ (Out ∩ B.1) := by rw [hSc_eq, inter_union_distrib_left]
      have hd : Disjoint (Out ∩ A.1) (Out ∩ B.1) := disjoint_left.mpr fun x h1' h2' =>
        disjoint_left.mp hdisjAB (mem_inter.mp h1').2 (mem_inter.mp h2').2
      rw [heq, card_union_of_disjoint hd]; omega
    · by_cases hA4 : A.1.card = 4
      · have hB3 : B.1.card = 3 := by omega
        have hBne1 : B.1 ≠ b₁ := fun h => by rw [h, hb1c] at hB3; omega
        have hBne2 : B.1 ≠ b₂ := fun h => by rw [h, hb2c] at hB3; omega
        have hA12 : A.1 = b₁ ∨ A.1 = b₂ := by
          by_contra hnot; push Not at hnot; have := hb3 A.1 (mem_filter.mp A.2).1 hnot.1 hnot.2; omega
        have h2 := h3_disj_out B.1 B.2 hBne1 hBne2 (by rcases hA12 with h | h; exact Or.inl (h ▸ hdisjAB.symm); exact Or.inr (h ▸ hdisjAB.symm))
        change 2 ≤ (Out ∩ Sc).card
        rw [hSc_eq]
        exact h2.trans (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_right _ (mem_inter.mp hx).2⟩)
      · have hA3 : A.1.card = 3 := by omega
        have hB4 : B.1.card = 4 := by omega
        have hAne1 : A.1 ≠ b₁ := fun h => by rw [h, hb1c] at hA3; omega
        have hAne2 : A.1 ≠ b₂ := fun h => by rw [h, hb2c] at hA3; omega
        have hB12 : B.1 = b₁ ∨ B.1 = b₂ := by
          by_contra hnot; push Not at hnot; have := hb3 B.1 (mem_filter.mp B.2).1 hnot.1 hnot.2; omega
        have h2 := h3_disj_out A.1 A.2 hAne1 hAne2 (by rcases hB12 with h | h; exact Or.inl (h ▸ hdisjAB); exact Or.inr (h ▸ hdisjAB))
        change 2 ≤ (Out ∩ Sc).card
        rw [hSc_eq]
        exact h2.trans (card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩)
  · rw [if_neg h67]
    by_cases h3 : Nat.beq Sc.card 3 = true
    · rw [if_pos h3]
      have hSc3 : Sc.card = 3 := Nat.eq_of_beq_eq_true h3
      have hcls1 : cls.card = 1 := by
        have hle : cls.card ≤ 2 := hle2 c
        rcases Nat.eq_zero_or_pos cls.card with h0 | hpos
        · have hE : cls = ∅ := card_eq_zero.mp h0
          have : Sc.card = 0 := by rw [hsum_c]; dsimp only [cls] at hE; rw [hE]; simp
          omega
        · by_contra hne1
          have h2 : cls.card = 2 := by omega
          obtain ⟨A, B, hAB, hcls_eq⟩ := card_eq_two.mp h2
          have : Sc.card = A.1.card + B.1.card := by rw [hsum_c]; dsimp only [cls] at hcls_eq; rw [hcls_eq, sum_pair hAB]
          have := (mem_filter.mp A.2).2; have := (mem_filter.mp B.2).2; omega
      obtain ⟨A, hA⟩ := card_eq_one.mp hcls1
      have hSc_eq : Sc = A.1 := by
        dsimp only [Sc, colorSupp]; change cls.biUnion (fun X => X.1) = A.1; rw [hA, singleton_biUnion]
      have hA3 : A.1.card = 3 := hSc_eq ▸ hSc3
      have hAne1 : A.1 ≠ b₁ := fun h => by rw [h, hb1c] at hA3; omega
      have hAne2 : A.1 ≠ b₂ := fun h => by rw [h, hb2c] at hA3; omega
      change 1 ≤ (Out ∩ Sc).card
      rw [hSc_eq]; exact h3_out A.1 A.2 hAne1 hAne2
    · rw [if_neg h3]; exact Nat.zero_le _

noncomputable def k7Av (L : Finset Block13) {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7) (k4Mask : Fin 6 → Bool)
    (v : Fin 13) (i : Fin 6) : ℕ :=
  let Sc := colorSupp c3 (cAct i)
  if 6 ≤ Sc.card ∨ k4Mask i = true then
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      (L3.filter fun b => v ∈ b).card - Sc.card
  else
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      (if v ∈ colorSupp c3 c_last then 1 else 0) +
      (Finset.univ.filter fun j : Fin 6 =>
        v ∈ colorSupp c3 (cAct j) ∧ (colorSupp c3 (cAct j)).card ≤ 4).card - Sc.card

noncomputable def k7Score (L : Finset Block13) {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7) (k4Mask : Fin 6 → Bool)
    (need : Fin 13 → ℕ) (v : Fin 13) (i : Fin 6) : ℕ :=
  k7Av L c3 c_last cAct k4Mask v i -
    min (need v - 1) (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ colorSupp c3 (cAct j)).card

structure NRow where
  pos : List ℕ
  neg : List ℕ
  rPos : ℕ
  rNeg : ℕ

def dotNatAux : ℕ → List ℕ → (ℕ → ℕ) → ℕ
  | _, [], _ => 0
  | k, c :: rest, n => Nat.add (Nat.mul c (n k)) (dotNatAux (Nat.add k 1) rest n)

def dotNat (a : List ℕ) (n : ℕ → ℕ) : ℕ := dotNatAux 0 a n

def nVecZero : ℕ → List ℕ
  | 0 => []
  | k + 1 => 0 :: nVecZero k

def nVecUnit : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | t + 1, v => 0 :: nVecUnit t v

def nVecScale (s : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => Nat.mul s x :: nVecScale s xs

def nVecAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Nat.add x y :: nVecAdd xs ys

def nAddScaled (y : ℕ) : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | _, [] => []
  | x :: xs, a :: acc => Nat.add a (Nat.mul y x) :: nAddScaled y xs acc

def nGetRow : ℕ → List NRow → NRow
  | _, [] => ⟨[], [], 0, 0⟩
  | 0, r :: _ => r
  | k + 1, _ :: rs => nGetRow k rs

def ysInBounds (len : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (idx, _) :: rest => Nat.blt idx len && ysInBounds len rest

def nCombAcc (cs : List NRow) : List (ℕ × ℕ) → List ℕ × List ℕ × ℕ × ℕ → List ℕ × List ℕ × ℕ × ℕ
  | [], st => st
  | (idx, y) :: rest, (ap, an, rp, rn) =>
    let r := nGetRow idx cs
    nCombAcc cs rest
      (nAddScaled y r.pos ap, nAddScaled y r.neg an,
       Nat.add rp (Nat.mul y r.rPos), Nat.add rn (Nat.mul y r.rNeg))

def nAllLe : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.ble a b && nAllLe as bs
  | _, _ => false

def nCheckRem (t : ℕ) (isOut : ℕ → Bool) (wb : ℕ → ℕ) (lt lo g : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | p :: ps, q :: qs =>
    let wt := Nat.mul g (wb t)
    let rem := if isOut t then Nat.sub (Nat.sub wt lt) lo else Nat.sub wt lt
    Nat.ble (Nat.add rem q) p && nCheckRem (Nat.add t 1) isOut wb lt lo g ps qs
  | _, _ => false

def k7LeafOk (m : ℕ) (isOut : ℕ → Bool) (wb : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (cs : List NRow) (csLen : ℕ) (lt lo g : ℕ) (ys : List (ℕ × ℕ)) : Bool :=
  ysInBounds csLen ys &&
  let z := nVecZero m
  let (ap, an, rp, rn) := nCombAcc cs ys (z, z, 0, 0)
  if Nat.beq g 0 then
    nAllLe an ap && Nat.ble (Nat.add rp 1) rn
  else
    nCheckRem 0 isOut wb lt lo g ap an &&
    Nat.ble (Nat.add (Nat.add (Nat.mul lt capTot) (Nat.mul lo capOut)) rp) (Nat.add (Nat.mul g rhs) rn)

def LinOk (m : ℕ) (cs : List NRow) (n : ℕ → ℕ) : Prop :=
  ∀ r ∈ cs, r.pos.length ≤ m ∧ r.neg.length ≤ m ∧ dotNat r.pos n + r.rNeg ≤ dotNat r.neg n + r.rPos

lemma nVecZero_len (m : ℕ) : (nVecZero m).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [nVecZero, ih]

lemma dotNatAux_zero (k m : ℕ) (n : ℕ → ℕ) : dotNatAux k (nVecZero m) n = 0 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp [nVecZero, dotNatAux, ih]

lemma nVecUnit_len (t v : ℕ) : (nVecUnit t v).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [nVecUnit, ih]

lemma dotNatAux_unit (k t v : ℕ) (n : ℕ → ℕ) :
    dotNatAux k (nVecUnit t v) n = v * n (k + t) := by
  induction t generalizing k with
  | zero => simp [nVecUnit, dotNatAux]
  | succ t ih =>
    simp only [nVecUnit, dotNatAux, Nat.mul_eq, Nat.add_eq, Nat.zero_mul, Nat.zero_add]
    rw [ih (k + 1), show k + 1 + t = k + (t + 1) by omega]

lemma dotNat_unit (t v : ℕ) (n : ℕ → ℕ) : dotNat (nVecUnit t v) n = v * n t := by
  simpa [dotNat] using dotNatAux_unit 0 t v n

lemma nVecScale_len (s : ℕ) (xs : List ℕ) : (nVecScale s xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [nVecScale, ih]

lemma dotNatAux_scale (k s : ℕ) (xs : List ℕ) (n : ℕ → ℕ) :
    dotNatAux k (nVecScale s xs) n = s * dotNatAux k xs n := by
  induction xs generalizing k with
  | nil => simp [nVecScale, dotNatAux]
  | cons x xs ih =>
    simp only [nVecScale, dotNatAux, ih (k + 1)]
    change s * x * n k + s * dotNatAux (k + 1) xs n = s * (x * n k + dotNatAux (k + 1) xs n)
    ring

lemma dotNat_scale (s : ℕ) (xs : List ℕ) (n : ℕ → ℕ) :
    dotNat (nVecScale s xs) n = s * dotNat xs n := dotNatAux_scale 0 s xs n

lemma nVecAdd_len (xs ys : List ℕ) : (nVecAdd xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [nVecAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nVecAdd]
    | cons y ys => simp [nVecAdd, ih ys, Nat.succ_max_succ]

lemma dotNatAux_add (k : ℕ) (xs ys : List ℕ) (n : ℕ → ℕ) :
    dotNatAux k (nVecAdd xs ys) n = dotNatAux k xs n + dotNatAux k ys n := by
  induction xs generalizing k ys with
  | nil => simp [nVecAdd, dotNatAux]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nVecAdd, dotNatAux]
    | cons y ys =>
      simp only [nVecAdd, dotNatAux, ih (k + 1) ys]
      change (x + y) * n k + (dotNatAux (k + 1) xs n + dotNatAux (k + 1) ys n) =
        x * n k + dotNatAux (k + 1) xs n + (y * n k + dotNatAux (k + 1) ys n)
      ring

lemma dotNat_add (xs ys : List ℕ) (n : ℕ → ℕ) :
    dotNat (nVecAdd xs ys) n = dotNat xs n + dotNat ys n := dotNatAux_add 0 xs ys n

lemma nAddScaled_len (y : ℕ) (xs acc : List ℕ) : (nAddScaled y xs acc).length = acc.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    cases acc with
    | nil => rfl
    | cons a acc => simp [nAddScaled, ih acc]

lemma dotNatAux_addScaled (k y : ℕ) (xs acc : List ℕ) (hlen : xs.length ≤ acc.length) (n : ℕ → ℕ) :
    dotNatAux k (nAddScaled y xs acc) n = dotNatAux k acc n + y * dotNatAux k xs n := by
  induction xs generalizing k acc with
  | nil => simp [nAddScaled, dotNatAux]
  | cons x xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons a acc =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
      simp only [nAddScaled, dotNatAux, ih (k + 1) acc hlen]
      change (a + y * x) * n k + (dotNatAux (k + 1) acc n + y * dotNatAux (k + 1) xs n) =
        a * n k + dotNatAux (k + 1) acc n + y * (x * n k + dotNatAux (k + 1) xs n)
      ring

lemma dotNat_addScaled (y : ℕ) (xs acc : List ℕ) (hlen : xs.length ≤ acc.length) (n : ℕ → ℕ) :
    dotNat (nAddScaled y xs acc) n = dotNat acc n + y * dotNat xs n :=
  dotNatAux_addScaled 0 y xs acc hlen n

lemma nGetRow_mem (cs : List NRow) (idx : ℕ) (h : idx < cs.length) : nGetRow idx cs ∈ cs := by
  induction cs generalizing idx with
  | nil => simp at h
  | cons r rs ih =>
    cases idx with
    | zero => simp [nGetRow]
    | succ k => exact List.mem_cons_of_mem r (ih k (by simp at h; omega))

lemma nCombAcc_sound (m : ℕ) (cs : List NRow) (n : ℕ → ℕ) (hcs : LinOk m cs n)
    (ys : List (ℕ × ℕ)) (hin : ysInBounds cs.length ys = true)
    (ap an : List ℕ) (rp rn : ℕ)
    (hap : ap.length = m) (han : an.length = m)
    (hinv : dotNat ap n + rn ≤ dotNat an n + rp) :
    let res := nCombAcc cs ys (ap, an, rp, rn)
    res.1.length = m ∧ res.2.1.length = m ∧ dotNat res.1 n + res.2.2.2 ≤ dotNat res.2.1 n + res.2.2.1 := by
  induction ys generalizing ap an rp rn with
  | nil => exact ⟨hap, han, hinv⟩
  | cons p rest ih =>
    simp only [ysInBounds, Bool.and_eq_true] at hin
    have hidx : p.1 < cs.length := (Iff.of_eq Nat.blt_eq).mp hin.1
    obtain ⟨hplen, hnlen, hr⟩ := hcs _ (nGetRow_mem cs p.1 hidx)
    dsimp only [nCombAcc]
    refine ih hin.2 _ _ _ _ (by rw [nAddScaled_len, hap]) (by rw [nAddScaled_len, han]) ?_
    rw [dotNat_addScaled p.2 _ ap (hap ▸ hplen), dotNat_addScaled p.2 _ an (han ▸ hnlen)]
    have hmul : p.2 * dotNat (nGetRow p.1 cs).pos n + p.2 * (nGetRow p.1 cs).rNeg ≤
        p.2 * dotNat (nGetRow p.1 cs).neg n + p.2 * (nGetRow p.1 cs).rPos := by
      have := Nat.mul_le_mul_left p.2 hr; simp only [Nat.mul_add] at this; exact this
    change dotNat ap n + p.2 * dotNat (nGetRow p.1 cs).pos n + (rn + p.2 * (nGetRow p.1 cs).rNeg) ≤
      dotNat an n + p.2 * dotNat (nGetRow p.1 cs).neg n + (rp + p.2 * (nGetRow p.1 cs).rPos)
    omega

lemma nAllLe_sound (k : ℕ) (as bs : List ℕ) (n : ℕ → ℕ) (h : nAllLe as bs = true) :
    dotNatAux k as n ≤ dotNatAux k bs n := by
  induction as generalizing k bs with
  | nil =>
    cases bs with
    | nil => exact le_rfl
    | cons _ _ => simp [nAllLe] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [nAllLe] at h
    | cons b bs =>
      simp only [nAllLe, Bool.and_eq_true] at h
      have hab : a ≤ b := Nat.le_of_ble_eq_true h.1
      have hrest := ih (k + 1) bs h.2
      simp only [dotNatAux]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) hrest

lemma nCheckRem_sound (isOut : ℕ → Bool) (wb : ℕ → ℕ) (lt lo g : ℕ) (n : ℕ → ℕ) :
    ∀ (k : ℕ) (ps qs : List ℕ), ps.length = qs.length →
    nCheckRem k isOut wb lt lo g ps qs = true →
    (∑ i : Fin ps.length, n (k + i.1) * (if isOut (k + i.1) = true then g * wb (k + i.1) - lt - lo else g * wb (k + i.1) - lt)) +
      dotNatAux k qs n ≤ dotNatAux k ps n := by
  intro k ps
  induction ps generalizing k with
  | nil =>
    intro qs hlen _
    cases qs with
    | nil => simp [dotNatAux]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro qs hlen hok
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [nCheckRem, Bool.and_eq_true] at hok
      have h0 : (if isOut k = true then g * wb k - lt - lo else g * wb k - lt) + q ≤ p := by
        have hle := Nat.le_of_ble_eq_true hok.1
        simpa only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using hle
      have hrest := ih (k + 1) qs hlen hok.2
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero, dotNatAux]
      have hshift : (∑ i : Fin ps.length, n (k + (i.1 + 1)) *
          (if isOut (k + (i.1 + 1)) = true then g * wb (k + (i.1 + 1)) - lt - lo else g * wb (k + (i.1 + 1)) - lt)) =
          ∑ i : Fin ps.length, n (k + 1 + i.1) *
          (if isOut (k + 1 + i.1) = true then g * wb (k + 1 + i.1) - lt - lo else g * wb (k + 1 + i.1) - lt) :=
        sum_congr rfl fun i _ => by rw [show k + (i.1 + 1) = k + 1 + i.1 by omega]
      rw [hshift]
      have hhead : n k * (if isOut k = true then g * wb k - lt - lo else g * wb k - lt) + q * n k ≤ p * n k := by
        have := Nat.mul_le_mul_right (n k) h0
        simp only [Nat.add_mul] at this
        rw [Nat.mul_comm (n k)]
        exact this
      simp only [Nat.add_eq, Nat.mul_eq]
      by_cases hi : isOut k = true <;> simp only [hi, ite_true, ite_false] at hhead ⊢ <;> omega

lemma k7LeafOk_sound (m : ℕ) (isOut : ℕ → Bool) (wb : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (cs : List NRow) (lt lo g : ℕ) (ys : List (ℕ × ℕ))
    (hok : k7LeafOk m isOut wb capTot capOut rhs cs cs.length lt lo g ys = true)
    (n : ℕ → ℕ) (hcs : LinOk m cs n)
    (S : Block13) (vType : Fin 13 → Fin m)
    (hScard : S.card ≤ capTot)
    (hSout : (S.filter fun v => isOut (vType v).1 = true).card ≤ capOut)
    (hcnt : ∀ t : Fin m, (S.filter fun v => vType v = t).card ≤ n t.1) :
    ∑ v ∈ S, wb (vType v).1 ≤ rhs := by
  dsimp only [k7LeafOk] at hok
  rw [Bool.and_eq_true] at hok
  have hcomb := nCombAcc_sound m cs n hcs ys hok.1 (nVecZero m) (nVecZero m) 0 0
    (nVecZero_len m) (nVecZero_len m) (by simp [dotNat, dotNatAux_zero])
  set res := nCombAcc cs ys (nVecZero m, nVecZero m, 0, 0)
  obtain ⟨hap, han, hle_comb⟩ := hcomb
  have hok2 := hok.2
  by_cases hg0 : g = 0
  · have hbeq : Nat.beq g 0 = true := (Iff.of_eq Nat.beq_eq).mpr hg0
    rw [if_pos hbeq, Bool.and_eq_true] at hok2
    have hnn := nAllLe_sound 0 res.2.1 res.1 n hok2.1
    have hrn : res.2.2.1 + 1 ≤ res.2.2.2 := Nat.le_of_ble_eq_true hok2.2
    change dotNat res.2.1 n ≤ dotNat res.1 n at hnn
    omega
  · have hbeq : Nat.beq g 0 = false := by cases h : Nat.beq g 0; rfl; exact absurd ((Iff.of_eq Nat.beq_eq).mp h) hg0
    rw [if_neg (by rw [hbeq]; exact Bool.false_ne_true), Bool.and_eq_true] at hok2
    have hrem_sum := nCheckRem_sound isOut wb lt lo g n 0 res.1 res.2.1 (hap.trans han.symm) hok2.1
    have hrhs : lt * capTot + lo * capOut + res.2.2.1 ≤ g * rhs + res.2.2.2 := by
      have hle := Nat.le_of_ble_eq_true hok2.2
      simpa only [Nat.add_eq, Nat.mul_eq] using hle
    let rem (t : Fin m) : ℕ := if isOut t.1 = true then g * wb t.1 - lt - lo else g * wb t.1 - lt
    have hrem_m : (∑ t : Fin m, n t.1 * rem t) + dotNat res.2.1 n ≤ dotNat res.1 n := by
      have hbij : (∑ t : Fin m, n t.1 * rem t) =
          ∑ i : Fin res.1.length, n (0 + i.1) * (if isOut (0 + i.1) = true then g * wb (0 + i.1) - lt - lo else g * wb (0 + i.1) - lt) :=
        sum_bij (fun t _ => ⟨t.1, hap.symm ▸ t.2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.1, hap ▸ i.2⟩, mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => by simp [rem])
      rw [hbij]; exact hrem_sum
    have hsum_by_type : ∑ v ∈ S, rem (vType v) ≤ ∑ t : Fin m, n t.1 * rem t := by
      have hpart : ∑ v ∈ S, rem (vType v) = ∑ t : Fin m, ∑ v ∈ S.filter (fun v => vType v = t), rem (vType v) := by
        rw [← sum_biUnion]
        · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 =>
            hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hpart]
      refine sum_le_sum fun t _ => ?_
      calc ∑ v ∈ S.filter (fun v => vType v = t), rem (vType v)
          = ∑ _v ∈ S.filter (fun v => vType v = t), rem t := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
        _ = (S.filter fun v => vType v = t).card * rem t := by rw [sum_const, smul_eq_mul]
        _ ≤ n t.1 * rem t := Nat.mul_le_mul_right _ (hcnt t)
    have hpt : ∀ v ∈ S, g * wb (vType v).1 ≤ lt + (if isOut (vType v).1 = true then lo else 0) + rem (vType v) := fun v _ => by
      dsimp only [rem]; split_ifs <;> omega
    have hnat : g * ∑ v ∈ S, wb (vType v).1 ≤ lt * capTot + lo * capOut + ∑ t : Fin m, n t.1 * rem t := by
      have h1 : g * ∑ v ∈ S, wb (vType v).1 ≤
          lt * S.card + lo * (S.filter fun v => isOut (vType v).1 = true).card + ∑ v ∈ S, rem (vType v) := by
        rw [mul_sum]
        calc ∑ v ∈ S, g * wb (vType v).1
            ≤ ∑ v ∈ S, (lt + (if isOut (vType v).1 = true then lo else 0) + rem (vType v)) := sum_le_sum hpt
          _ = (∑ _v ∈ S, lt) + (∑ v ∈ S, if isOut (vType v).1 = true then lo else 0) + ∑ v ∈ S, rem (vType v) := by
              rw [sum_add_distrib, sum_add_distrib]
          _ = lt * S.card + lo * (S.filter fun v => isOut (vType v).1 = true).card + ∑ v ∈ S, rem (vType v) := by
              rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; ring
      have h4 : lt * S.card ≤ lt * capTot := Nat.mul_le_mul_left _ hScard
      have h5 : lo * (S.filter fun v => isOut (vType v).1 = true).card ≤ lo * capOut := Nat.mul_le_mul_left _ hSout
      omega
    have hfin : g * ∑ v ∈ S, wb (vType v).1 ≤ g * rhs := by omega
    exact Nat.le_of_mul_le_mul_left hfin (Nat.pos_of_ne_zero hg0)

lemma nat_quad_tangent (x k : ℕ) : 2 * k * x ≤ x * (x - 1) + k * (k + 1) := by
  rcases x with _ | x'
  · simp
  · simp only [Nat.add_sub_cancel]
    have hZ : (2 * (k : ℤ)) * ((x' + 1 : ℕ) : ℤ) ≤
        (((x' + 1) * x' + k * (k + 1) : ℕ) : ℤ) := by
      push_cast; nlinarith [sq_nonneg ((x' : ℤ) - (k : ℤ))]
    exact_mod_cast hZ

lemma nat_quad_secant (a b h : ℕ) (ha : a ≤ h) (hb : h ≤ b) :
    h * (h - 1) + a * b ≤ (a + b - 1) * h := by
  rcases h with _ | h'
  · have : a = 0 := by omega
    subst this; simp
  · have hab : 1 ≤ a + b := by omega
    simp only [Nat.add_sub_cancel]
    have hZ : (((h' + 1) * h' + a * b : ℕ) : ℤ) ≤ (((a + b - 1) * (h' + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hab]; push_cast
      have haZ : (a : ℤ) ≤ (h' : ℤ) + 1 := by exact_mod_cast ha
      have hbZ : (h' : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast hb
      nlinarith
    exact_mod_cast hZ

inductive CapCert
  | leaf (lt lo g : ℕ) (ys : List (ℕ × ℕ))
  | splitVar (t v : ℕ) (cLe cGe : CapCert)
  | secH7 (a b k1 k2 k3 : ℕ) (cLt cMid cGt : CapCert)
  | secH8 (a b k1 k2 k3 : ℕ) (cLt cMid cGt : CapCert)
  | secOH (a b : ℕ) (cLt cMid cGt : CapCert)

def k7VecT7 (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0]
  else if Nat.beq kind 1 then [1,1,1,1,1,1,1,1,1,1,1,0]
  else [1,1,1,1,1,1,1,1,1,1,0]

def k7VecD3_7 (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [0,1,1,1,1,1,2,2,2,2,1,2,2,2,0]
  else if Nat.beq kind 1 then [0,1,1,1,1,2,2,2,1,2,2,0]
  else [0,1,1,1,1,2,2,2,1,2,0]

def k7VecD4_7 (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [0,0,0,1,1,1,0,0,1,1,0,0,1,1,0]
  else if Nat.beq kind 1 then [0,0,0,1,1,0,0,1,0,0,1,0]
  else [0,0,0,1,1,0,0,1,1,1,0]

def k7VecT8 (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [1,1,1,1,1,1,1,1,0,0,1,1,0,0,0]
  else if Nat.beq kind 1 then [1,1,1,1,1,1,1,0,1,1,0,0]
  else [1,1,1,1,1,1,1,0,1,0,0]

def k7VecD3_8 (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [0,1,1,1,1,1,2,2,0,0,1,2,0,0,0]
  else if Nat.beq kind 1 then [0,1,1,1,1,2,2,0,1,2,0,0]
  else [0,1,1,1,1,2,2,0,1,0,0]

def k7VecD4_8 (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [0,0,0,1,1,1,0,0,0,0,0,0,0,0,0]
  else if Nat.beq kind 1 then [0,0,0,1,1,0,0,0,0,0,0,0]
  else [0,0,0,1,1,0,0,0,1,0,0]

def k7VecOutT (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [1,1,1,0,0,0,1,1,0,0,1,1,0,0,0]
  else if Nat.beq kind 1 then [1,1,1,0,0,1,1,0,1,1,0,0]
  else [1,1,1,0,0,1,1,0,0,0,0]

def k7VecOut3 (kind : ℕ) : List ℕ :=
  if Nat.beq kind 0 then [0,1,1,0,0,0,2,2,0,0,1,2,0,0,0]
  else if Nat.beq kind 1 then [0,1,1,0,0,2,2,0,1,2,0,0]
  else [0,1,1,0,0,2,2,0,0,0,0]

def k7Pen7Tan (kind k1 k2 k3 : ℕ) : List ℕ × ℕ :=
  if Nat.beq kind 0 then
    let p0 : List ℕ := [0,0,0,0,0,0,0,0,0,0,1,1,1,1,0]
    let p1 : List ℕ := [0,0,0,1,1,0,0,0,1,0,0,0,1,0,0]
    let p2 : List ℕ := [0,0,0,0,0,1,0,0,0,1,0,0,0,1,0]
    (nVecAdd (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) p1)) (nVecScale (Nat.mul 2 k3) p2),
     Nat.add (Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul k2 (Nat.add k2 1))) (Nat.mul k3 (Nat.add k3 1)))
  else if Nat.beq kind 1 then
    let p0 : List ℕ := [0,0,0,0,0,0,0,0,1,1,1,0]
    let d4 := k7VecD4_7 1
    (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) d4),
     Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul 2 (Nat.mul k2 (Nat.add k2 1))))
  else
    let p0 : List ℕ := [0,0,0,0,0,0,0,0,1,1,0]
    let p1 : List ℕ := [0,0,0,1,1,0,0,1,0,0,0]
    (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) p1),
     Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul k2 (Nat.add k2 1)))

def k7Pen8Tan (kind k1 k2 k3 : ℕ) : List ℕ × ℕ :=
  if Nat.beq kind 0 then
    let p0 : List ℕ := [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0]
    let p1 : List ℕ := [0,0,0,1,1,0,0,0,0,0,0,0,0,0,0]
    let p2 : List ℕ := [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]
    (nVecAdd (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) p1)) (nVecScale (Nat.mul 2 k3) p2),
     Nat.add (Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul k2 (Nat.add k2 1))) (Nat.mul k3 (Nat.add k3 1)))
  else if Nat.beq kind 1 then
    let p0 : List ℕ := [0,0,0,0,0,0,0,0,1,1,0,0]
    let d4 := k7VecD4_8 1
    (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) d4),
     Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul 2 (Nat.mul k2 (Nat.add k2 1))))
  else
    let p0 : List ℕ := [0,0,0,0,0,0,0,0,1,0,0]
    let p1 : List ℕ := [0,0,0,1,1,0,0,0,0,0,0]
    (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) p1),
     Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul k2 (Nat.add k2 1)))

def k7SecH7Rows (kind L3 a b k1 k2 k3 : ℕ) : List NRow :=
  let vT := k7VecT7 kind
  let vD3 := k7VecD3_7 kind
  let vD4 := k7VecD4_7 kind
  let s := Nat.sub (Nat.add a b) 1
  let ab := Nat.mul a b
  let (pVec, pC) := k7Pen7Tan kind k1 k2 k3
  [ ⟨vT, [], 13, a⟩,
    ⟨[], vT, b, 13⟩,
    ⟨nVecScale s vT, nVecScale 2 vD3, Nat.add (Nat.mul 2 L3) (Nat.mul 13 s), Nat.add (Nat.mul 2 (Nat.add (Nat.mul 3 L3) 2)) ab⟩,
    ⟨nVecAdd (nVecScale s vT) pVec, nVecAdd (nVecScale 4 vD3) (nVecScale 2 vD4),
      Nat.add (Nat.mul 13 s) pC, Nat.add (Nat.add (Nat.mul 6 L3) 12) ab⟩ ]

def k7SecH8Rows (kind L3 a b k1 k2 k3 : ℕ) : List NRow :=
  let vT := k7VecT8 kind
  let vD3 := k7VecD3_8 kind
  let vD4 := k7VecD4_8 kind
  let s := Nat.sub (Nat.add a b) 1
  let ab := Nat.mul a b
  let (pVec, pC) := k7Pen8Tan kind k1 k2 k3
  [ ⟨vT, [], 13, a⟩,
    ⟨[], vT, b, 13⟩,
    ⟨nVecScale s vT, nVecScale 2 vD3, Nat.add (Nat.mul 2 L3) (Nat.mul 13 s), Nat.add (Nat.mul 2 (Nat.add (Nat.mul 3 L3) 2)) ab⟩,
    ⟨nVecAdd (nVecScale s vT) pVec, nVecAdd (nVecScale 4 vD3) (nVecScale 2 vD4),
      Nat.add (Nat.mul 13 s) pC, Nat.add (Nat.add (Nat.mul 6 L3) 12) ab⟩ ]

def k7SecOHRows (kind L3 outCap minOutD3 a b : ℕ) : List NRow :=
  let vO := k7VecOutT kind
  let v3 := k7VecOut3 kind
  let s := Nat.sub (Nat.add a b) 1
  let ab := Nat.mul a b
  [ ⟨vO, [], outCap, a⟩,
    ⟨[], vO, b, outCap⟩,
    ⟨nVecScale s vO, nVecScale 2 v3, Nat.add (Nat.mul 2 (Nat.sub L3 2)) (Nat.mul outCap s), Nat.add (Nat.mul 2 minOutD3) ab⟩ ]

def k7CapCertOk (kind L3 outCap minOutD3 m : ℕ) (isOut : ℕ → Bool) (wb : ℕ → ℕ)
    (capTot capOut rhs : ℕ) (cs : List NRow) (csLen : ℕ) : CapCert → Bool
  | CapCert.leaf lt lo g ys => k7LeafOk m isOut wb capTot capOut rhs cs csLen lt lo g ys
  | CapCert.splitVar t v cLe cGe =>
      Nat.blt t m &&
      let u := nVecUnit t 1
      k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨u, [], v, 0⟩]) (Nat.add csLen 1) cLe &&
      k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨[], u, 0, Nat.add v 1⟩]) (Nat.add csLen 1) cGe
  | CapCert.secH7 a b k1 k2 k3 cLt cMid cGt =>
      let vT := k7VecT7 kind
      (Nat.beq a 0 || k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨[], vT, a, 14⟩]) (Nat.add csLen 1) cLt) &&
      k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ k7SecH7Rows kind L3 a b k1 k2 k3) (Nat.add csLen 4) cMid &&
      (Nat.ble 13 b || k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨vT, [], 13, Nat.add b 1⟩]) (Nat.add csLen 1) cGt)
  | CapCert.secH8 a b k1 k2 k3 cLt cMid cGt =>
      let vT := k7VecT8 kind
      (Nat.beq a 0 || k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨[], vT, a, 14⟩]) (Nat.add csLen 1) cLt) &&
      k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ k7SecH8Rows kind L3 a b k1 k2 k3) (Nat.add csLen 4) cMid &&
      (Nat.ble 13 b || k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨vT, [], 13, Nat.add b 1⟩]) (Nat.add csLen 1) cGt)
  | CapCert.secOH a b cLt cMid cGt =>
      let vO := k7VecOutT kind
      (Nat.beq a 0 || k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨[], vO, a, Nat.add outCap 1⟩]) (Nat.add csLen 1) cLt) &&
      k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ k7SecOHRows kind L3 outCap minOutD3 a b) (Nat.add csLen 3) cMid &&
      (Nat.ble outCap b || k7CapCertOk kind L3 outCap minOutD3 m isOut wb capTot capOut rhs (cs ++ [⟨vO, [], outCap, Nat.add b 1⟩]) (Nat.add csLen 1) cGt)

structure QuadOk (kind L3 outCap minOutD3 : ℕ) (n : ℕ → ℕ) : Prop where
  hT7_le : dotNat (k7VecT7 kind) n ≤ 13
  hT8_le : dotNat (k7VecT8 kind) n ≤ 13
  houtT_le : dotNat (k7VecOutT kind) n ≤ outCap
  hH7_deg : let H7 := 13 - dotNat (k7VecT7 kind) n
    2 * (3 * L3 + 2) ≤ 2 * dotNat (k7VecD3_7 kind) n + 2 * L3 + H7 * (H7 - 1)
  hH7_pair : ∀ k1 k2 k3 : ℕ,
    let H7 := 13 - dotNat (k7VecT7 kind) n
    let (pVec, pC) := k7Pen7Tan kind k1 k2 k3
    6 * L3 + 12 + dotNat pVec n ≤
      H7 * (H7 - 1) + 4 * dotNat (k7VecD3_7 kind) n + 2 * dotNat (k7VecD4_7 kind) n + pC
  hH8_deg : let H8 := 13 - dotNat (k7VecT8 kind) n
    2 * (3 * L3 + 2) ≤ 2 * dotNat (k7VecD3_8 kind) n + 2 * L3 + H8 * (H8 - 1)
  hH8_pair : ∀ k1 k2 k3 : ℕ,
    let H8 := 13 - dotNat (k7VecT8 kind) n
    let (pVec, pC) := k7Pen8Tan kind k1 k2 k3
    6 * L3 + 12 + dotNat pVec n ≤
      H8 * (H8 - 1) + 4 * dotNat (k7VecD3_8 kind) n + 2 * dotNat (k7VecD4_8 kind) n + pC
  hOH_deg : let outH := outCap - dotNat (k7VecOutT kind) n
    2 * minOutD3 ≤ 2 * dotNat (k7VecOut3 kind) n + 2 * (L3 - 2) + outH * (outH - 1)

private lemma k7_vec_lens (kind : ℕ) :
    let m := if Nat.beq kind 0 then 15 else if Nat.beq kind 1 then 12 else 11
    (k7VecT7 kind).length = m ∧ (k7VecD3_7 kind).length = m ∧ (k7VecD4_7 kind).length = m ∧
    (k7VecT8 kind).length = m ∧ (k7VecD3_8 kind).length = m ∧ (k7VecD4_8 kind).length = m ∧
    (k7VecOutT kind).length = m ∧ (k7VecOut3 kind).length = m ∧
    (∀ k1 k2 k3, (k7Pen7Tan kind k1 k2 k3).1.length = m) ∧
    (∀ k1 k2 k3, (k7Pen8Tan kind k1 k2 k3).1.length = m) := by
  dsimp only [k7VecT7, k7VecD3_7, k7VecD4_7, k7VecT8, k7VecD3_8, k7VecD4_8, k7VecOutT, k7VecOut3,
    k7Pen7Tan, k7Pen8Tan]
  by_cases h0 : Nat.beq kind 0 = true
  · simp [h0, nVecAdd_len, nVecScale_len]
  · by_cases h1 : Nat.beq kind 1 = true
    · simp [h0, h1, nVecAdd_len, nVecScale_len]
    · simp [h0, h1, nVecAdd_len, nVecScale_len]

set_option maxHeartbeats 2000000 in
lemma k7CapCertOk_sound (kind L3 outCap minOutD3 : ℕ)
    (isOut : ℕ → Bool) (wb : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (n : ℕ → ℕ) (hq : QuadOk kind L3 outCap minOutD3 n)
    (S : Block13) (vType : Fin 13 → Fin (if Nat.beq kind 0 then 15 else if Nat.beq kind 1 then 12 else 11))
    (hScard : S.card ≤ capTot)
    (hSout : (S.filter fun v => isOut (vType v).1 = true).card ≤ capOut)
    (hcnt : ∀ t, (S.filter fun v => vType v = t).card ≤ n t.1)
    (cert : CapCert) (cs : List NRow)
    (hcs : LinOk (if Nat.beq kind 0 then 15 else if Nat.beq kind 1 then 12 else 11) cs n)
    (hok : k7CapCertOk kind L3 outCap minOutD3
      (if Nat.beq kind 0 then 15 else if Nat.beq kind 1 then 12 else 11)
      isOut wb capTot capOut rhs cs cs.length cert = true) :
    ∑ v ∈ S, wb (vType v).1 ≤ rhs := by
  let m := if Nat.beq kind 0 then 15 else if Nat.beq kind 1 then 12 else 11
  have hmlens := k7_vec_lens kind
  dsimp only at hmlens
  obtain ⟨hlT7, hlD37, hlD47, hlT8, hlD38, hlD48, hlOT, hlO3, hlP7, hlP8⟩ := hmlens
  change (k7VecT7 kind).length = m at hlT7
  change (k7VecD3_7 kind).length = m at hlD37
  change (k7VecD4_7 kind).length = m at hlD47
  change (k7VecT8 kind).length = m at hlT8
  change (k7VecD3_8 kind).length = m at hlD38
  change (k7VecD4_8 kind).length = m at hlD48
  change (k7VecOutT kind).length = m at hlOT
  change (k7VecOut3 kind).length = m at hlO3
  change ∀ k1 k2 k3, (k7Pen7Tan kind k1 k2 k3).1.length = m at hlP7
  change ∀ k1 k2 k3, (k7Pen8Tan kind k1 k2 k3).1.length = m at hlP8
  have hLinApp : ∀ cs1 cs2, LinOk m cs1 n → LinOk m cs2 n → LinOk m (cs1 ++ cs2) n := by
    intro cs1 cs2 h1 h2 r hr; rcases List.mem_append.mp hr with h | h; exact h1 r h; exact h2 r h
  induction cert generalizing cs with
  | leaf lt lo g ys =>
    exact k7LeafOk_sound m isOut wb capTot capOut rhs cs lt lo g ys hok n hcs S vType hScard hSout hcnt
  | splitVar t v cLe cGe ihLe ihGe =>
    dsimp only [k7CapCertOk] at hok
    simp only [Bool.and_eq_true] at hok
    have ht : t < m := (Iff.of_eq Nat.blt_eq).mp hok.1
    by_cases hle : n t ≤ v
    · refine ihLe (cs ++ [⟨nVecUnit t 1, [], v, 0⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hok.2.1)
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨by rw [nVecUnit_len]; omega, by simp, by rw [dotNat_unit]; change 1 * n t + 0 ≤ 0 + v; omega⟩
    · refine ihGe (cs ++ [⟨[], nVecUnit t 1, 0, Nat.add v 1⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hok.2.2)
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨by simp, by rw [nVecUnit_len]; omega, by rw [dotNat_unit]; change 0 + (v + 1) ≤ 1 * n t + 0; omega⟩
  | secH7 a b k1 k2 k3 cLt cMid cGt ihLt ihMid ihGt =>
    dsimp only [k7CapCertOk] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    set H7 : ℕ := 13 - dotNat (k7VecT7 kind) n
    have hT7_le := hq.hT7_le
    by_cases hlt : H7 < a
    · have ha0 : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; have := (Iff.of_eq Nat.beq_eq).mp h; omega
      have hokL := hok.1.1.resolve_left (by rw [ha0]; exact Bool.false_ne_true)
      refine ihLt (cs ++ [⟨[], k7VecT7 kind, a, 14⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hokL)
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨by simp, hlT7.le, by change 0 + 14 ≤ dotNat (k7VecT7 kind) n + a; omega⟩
    · by_cases hgt : b < H7
      · have hb13 : Nat.ble 13 b = false := by
          cases h : Nat.ble 13 b; rfl; have := Nat.le_of_ble_eq_true h; omega
        have hokG := hok.2.resolve_left (by rw [hb13]; exact Bool.false_ne_true)
        refine ihGt (cs ++ [⟨k7VecT7 kind, [], 13, Nat.add b 1⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hokG)
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact ⟨hlT7.le, by simp, by change dotNat (k7VecT7 kind) n + (b + 1) ≤ 0 + 13; omega⟩
      · have hsec := nat_quad_secant a b H7 (by omega) (by omega)
        have hmul_sub : (a + b - 1) * H7 + (a + b - 1) * dotNat (k7VecT7 kind) n = 13 * (a + b - 1) := by
          rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
        have hdeg := hq.hH7_deg
        have hpair := hq.hH7_pair k1 k2 k3
        refine ihMid (cs ++ k7SecH7Rows kind L3 a b k1 k2 k3) (hLinApp _ _ hcs ?_)
          (by simpa [List.length_append, k7SecH7Rows] using hok.1.2)
        intro r hr
        dsimp only [k7SecH7Rows] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨hlT7.le, by simp, by change dotNat (k7VecT7 kind) n + a ≤ 0 + 13; omega⟩
        · exact ⟨by simp, hlT7.le, by change 0 + 13 ≤ dotNat (k7VecT7 kind) n + b; omega⟩
        · refine ⟨by rw [nVecScale_len, hlT7], by rw [nVecScale_len, hlD37], ?_⟩
          simp only [dotNat_scale]
          change (a + b - 1) * dotNat (k7VecT7 kind) n + (2 * (3 * L3 + 2) + a * b) ≤
            2 * dotNat (k7VecD3_7 kind) n + (2 * L3 + 13 * (a + b - 1))
          dsimp only at hdeg; change _ ≤ _ + H7 * (H7 - 1) at hdeg; omega
        · refine ⟨by rw [nVecAdd_len, nVecScale_len, hlT7, hlP7 k1 k2 k3]; simp,
            by rw [nVecAdd_len, nVecScale_len, nVecScale_len, hlD37, hlD47]; simp, ?_⟩
          simp only [dotNat_add, dotNat_scale]
          change (a + b - 1) * dotNat (k7VecT7 kind) n + dotNat (k7Pen7Tan kind k1 k2 k3).1 n +
            (6 * L3 + 12 + a * b) ≤
            4 * dotNat (k7VecD3_7 kind) n + 2 * dotNat (k7VecD4_7 kind) n +
            (13 * (a + b - 1) + (k7Pen7Tan kind k1 k2 k3).2)
          dsimp only at hpair; change _ ≤ H7 * (H7 - 1) + _ + _ + _ at hpair; omega
  | secH8 a b k1 k2 k3 cLt cMid cGt ihLt ihMid ihGt =>
    dsimp only [k7CapCertOk] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    set H8 : ℕ := 13 - dotNat (k7VecT8 kind) n
    have hT8_le := hq.hT8_le
    by_cases hlt : H8 < a
    · have ha0 : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; have := (Iff.of_eq Nat.beq_eq).mp h; omega
      have hokL := hok.1.1.resolve_left (by rw [ha0]; exact Bool.false_ne_true)
      refine ihLt (cs ++ [⟨[], k7VecT8 kind, a, 14⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hokL)
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨by simp, hlT8.le, by change 0 + 14 ≤ dotNat (k7VecT8 kind) n + a; omega⟩
    · by_cases hgt : b < H8
      · have hb13 : Nat.ble 13 b = false := by
          cases h : Nat.ble 13 b; rfl; have := Nat.le_of_ble_eq_true h; omega
        have hokG := hok.2.resolve_left (by rw [hb13]; exact Bool.false_ne_true)
        refine ihGt (cs ++ [⟨k7VecT8 kind, [], 13, Nat.add b 1⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hokG)
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact ⟨hlT8.le, by simp, by change dotNat (k7VecT8 kind) n + (b + 1) ≤ 0 + 13; omega⟩
      · have hsec := nat_quad_secant a b H8 (by omega) (by omega)
        have hmul_sub : (a + b - 1) * H8 + (a + b - 1) * dotNat (k7VecT8 kind) n = 13 * (a + b - 1) := by
          rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
        have hdeg := hq.hH8_deg
        have hpair := hq.hH8_pair k1 k2 k3
        refine ihMid (cs ++ k7SecH8Rows kind L3 a b k1 k2 k3) (hLinApp _ _ hcs ?_)
          (by simpa [List.length_append, k7SecH8Rows] using hok.1.2)
        intro r hr
        dsimp only [k7SecH8Rows] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact ⟨hlT8.le, by simp, by change dotNat (k7VecT8 kind) n + a ≤ 0 + 13; omega⟩
        · exact ⟨by simp, hlT8.le, by change 0 + 13 ≤ dotNat (k7VecT8 kind) n + b; omega⟩
        · refine ⟨by rw [nVecScale_len, hlT8], by rw [nVecScale_len, hlD38], ?_⟩
          simp only [dotNat_scale]
          change (a + b - 1) * dotNat (k7VecT8 kind) n + (2 * (3 * L3 + 2) + a * b) ≤
            2 * dotNat (k7VecD3_8 kind) n + (2 * L3 + 13 * (a + b - 1))
          dsimp only at hdeg; change _ ≤ _ + H8 * (H8 - 1) at hdeg; omega
        · refine ⟨by rw [nVecAdd_len, nVecScale_len, hlT8, hlP8 k1 k2 k3]; simp,
            by rw [nVecAdd_len, nVecScale_len, nVecScale_len, hlD38, hlD48]; simp, ?_⟩
          simp only [dotNat_add, dotNat_scale]
          change (a + b - 1) * dotNat (k7VecT8 kind) n + dotNat (k7Pen8Tan kind k1 k2 k3).1 n +
            (6 * L3 + 12 + a * b) ≤
            4 * dotNat (k7VecD3_8 kind) n + 2 * dotNat (k7VecD4_8 kind) n +
            (13 * (a + b - 1) + (k7Pen8Tan kind k1 k2 k3).2)
          dsimp only at hpair; change _ ≤ H8 * (H8 - 1) + _ + _ + _ at hpair; omega
  | secOH a b cLt cMid cGt ihLt ihMid ihGt =>
    dsimp only [k7CapCertOk] at hok
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    set outH : ℕ := outCap - dotNat (k7VecOutT kind) n
    have hout_le := hq.houtT_le
    by_cases hlt : outH < a
    · have ha0 : Nat.beq a 0 = false := by cases h : Nat.beq a 0; rfl; have := (Iff.of_eq Nat.beq_eq).mp h; omega
      have hokL := hok.1.1.resolve_left (by rw [ha0]; exact Bool.false_ne_true)
      refine ihLt (cs ++ [⟨[], k7VecOutT kind, a, Nat.add outCap 1⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hokL)
      intro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨by simp, hlOT.le, by change 0 + (outCap + 1) ≤ dotNat (k7VecOutT kind) n + a; omega⟩
    · by_cases hgt : b < outH
      · have hbo : Nat.ble outCap b = false := by
          cases h : Nat.ble outCap b; rfl; have := Nat.le_of_ble_eq_true h; omega
        have hokG := hok.2.resolve_left (by rw [hbo]; exact Bool.false_ne_true)
        refine ihGt (cs ++ [⟨k7VecOutT kind, [], outCap, Nat.add b 1⟩]) (hLinApp _ _ hcs ?_) (by simpa [List.length_append] using hokG)
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact ⟨hlOT.le, by simp, by change dotNat (k7VecOutT kind) n + (b + 1) ≤ 0 + outCap; omega⟩
      · have hsec := nat_quad_secant a b outH (by omega) (by omega)
        have hmul_sub : (a + b - 1) * outH + (a + b - 1) * dotNat (k7VecOutT kind) n = outCap * (a + b - 1) := by
          rw [← Nat.mul_add, Nat.mul_comm]; congr 1; omega
        have hdeg := hq.hOH_deg
        refine ihMid (cs ++ k7SecOHRows kind L3 outCap minOutD3 a b) (hLinApp _ _ hcs ?_)
          (by simpa [List.length_append, k7SecOHRows] using hok.1.2)
        intro r hr
        dsimp only [k7SecOHRows] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨hlOT.le, by simp, by change dotNat (k7VecOutT kind) n + a ≤ 0 + outCap; omega⟩
        · exact ⟨by simp, hlOT.le, by change 0 + outCap ≤ dotNat (k7VecOutT kind) n + b; omega⟩
        · refine ⟨by rw [nVecScale_len, hlOT], by rw [nVecScale_len, hlO3], ?_⟩
          simp only [dotNat_scale]
          change (a + b - 1) * dotNat (k7VecOutT kind) n + (2 * minOutD3 + a * b) ≤
            2 * dotNat (k7VecOut3 kind) n + (2 * (L3 - 2) + outCap * (a + b - 1))
          dsimp only at hdeg; change _ ≤ _ + outH * (outH - 1) at hdeg; omega

lemma k7DemRow_sound (D : ℕ) (w : ℕ → ℕ) (k4Mask : ℕ → Bool) (M : ℕ → ℕ → ℕ → ℕ)
    (t d2 d3 inSl nd f1 f2 : ℕ)
    (hrow : k7DemRow D w k4Mask M t d2 d3 inSl nd f1 f2 = true)
    (L : Finset Block13)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7)
    (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (v : Fin 13)
    (hd2 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = d2)
    (hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = d3)
    (hinSl : (if v ∈ colorSupp c3 c_last then 1 else 0) = inSl)
    (hnd : ∀ _ : Unit, True)
    (hf12_ne : f1 < 6 → f2 < 6 → f1 ≠ f2)
    (hforb : ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i.1 = f1 ∨ i.1 = f2) :
    let Scm (i : Fin 6) : Block13 := colorSupp c3 (cAct i)
    let av (i : Fin 6) : ℕ :=
      if 6 ≤ (Scm i).card ∨ k4Mask i.1 = true then
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
          ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card - (Scm i).card
      else
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
          (if v ∈ colorSupp c3 c_last then 1 else 0) +
          (Finset.univ.filter fun j : Fin 6 => v ∈ Scm j ∧ (Scm j).card ≤ 4).card - (Scm i).card
    let sc (i : Fin 6) : ℕ :=
      av i - min (nd - 1) (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card
    nd * D ≤ ∑ i : Fin 6, if v ∈ Scm i then 0 else M t i.1 (min 12 (sc i)) := by
  intro Scm av sc
  dsimp only [k7DemRow] at hrow
  have hle := Nat.le_of_ble_eq_true hrow
  rw [sumN_eq_sum_fin] at hle
  have hfSing : (Finset.univ.filter fun j : Fin 6 => v ∈ Scm j ∧ (Scm j).card ≤ 4).card =
      (if Nat.blt f1 6 && Nat.ble (w f1) 4 then 1 else 0) +
      (if Nat.blt f2 6 && Nat.ble (w f2) 4 then 1 else 0) := by
    have hsum : (Finset.univ.filter fun j : Fin 6 => v ∈ Scm j ∧ (Scm j).card ≤ 4).card =
        ∑ j : Fin 6, if (j.1 = f1 ∨ j.1 = f2) ∧ w j.1 ≤ 4 then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext j; simp only [mem_filter, mem_univ, true_and, Scm, hw j, hforb j]
    rw [hsum]
    have hpt : ∀ j : Fin 6, (if (j.1 = f1 ∨ j.1 = f2) ∧ w j.1 ≤ 4 then 1 else 0) =
        (if j.1 = f1 ∧ w j.1 ≤ 4 then 1 else 0) + (if j.1 = f2 ∧ w j.1 ≤ 4 then 1 else 0) := fun j => by
      by_cases h1 : j.1 = f1 <;> by_cases h2 : j.1 = f2
      · exfalso; exact hf12_ne (h1 ▸ j.2) (h2 ▸ j.2) (h1.symm.trans h2)
      · split_ifs <;> omega
      · split_ifs <;> omega
      · split_ifs <;> omega
    rw [sum_congr rfl (fun j _ => hpt j), sum_add_distrib]
    have hone : ∀ f : ℕ, (∑ j : Fin 6, if j.1 = f ∧ w j.1 ≤ 4 then 1 else 0) =
        if Nat.blt f 6 && Nat.ble (w f) 4 then 1 else 0 := fun f => by
      by_cases hf6 : f < 6
      · have hblt : Nat.blt f 6 = true := (Iff.of_eq Nat.blt_eq).mpr hf6
        rw [hblt, Bool.true_and]
        let jf : Fin 6 := ⟨f, hf6⟩
        rw [← add_sum_erase _ _ (mem_univ jf)]
        have h0 : ∑ j ∈ Finset.univ.erase jf, (if j.1 = f ∧ w j.1 ≤ 4 then 1 else 0) = 0 :=
          sum_eq_zero fun j hj => by
            have hne : j.1 ≠ f := fun h => (mem_erase.mp hj).1 (Fin.ext h)
            simp [hne]
        rw [h0, add_zero]
        by_cases hwf : w f ≤ 4
        · have hble : Nat.ble (w f) 4 = true := (Iff.of_eq Nat.ble_eq).mpr hwf
          rw [if_pos ⟨rfl, hwf⟩, hble, if_pos rfl]
        · have hble : Nat.ble (w f) 4 = false := by
            cases h : Nat.ble (w f) 4; rfl; exact absurd (Nat.le_of_ble_eq_true h) hwf
          rw [if_neg (fun h => hwf h.2), hble, if_neg Bool.false_ne_true]
      · have hblt : Nat.blt f 6 = false := by
          cases h : Nat.blt f 6; rfl; exact absurd ((Iff.of_eq Nat.blt_eq).mp h) hf6
        rw [hblt, Bool.false_and, if_neg Bool.false_ne_true]
        exact sum_eq_zero fun j _ => by have := j.2; rw [if_neg]; omega
    rw [hone f1, hone f2]
  refine hle.trans_eq (sum_congr rfl fun i _ => ?_)
  have hbeq : (Nat.beq i.1 f1 || Nat.beq i.1 f2) = true ↔ v ∈ Scm i := by
    rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]; exact (hforb i).symm
  by_cases hvi : v ∈ Scm i
  · rw [if_pos hvi, if_pos (hbeq.mpr hvi)]
  · rw [if_neg hvi, if_neg (fun h => hvi (hbeq.mp h))]
    have hbef : sumN i.1 (fun c2 => if Nat.beq c2 f1 || Nat.beq c2 f2 then 0 else 1) =
        (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card := by
      rw [sumN_eq_sum_fin]
      have hcard : (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card =
          ∑ j : Fin i.1, if (Nat.beq j.1 f1 || Nat.beq j.1 f2) = true then 0 else 1 := by
        have heq_f : (Finset.univ.filter fun j : Fin i.1 => ¬ (Nat.beq j.1 f1 || Nat.beq j.1 f2) = true).card =
            (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card := by
          refine card_bij (fun j _ => ⟨j.1, lt_trans j.2 i.2⟩)
            (fun j hj => by
              have hnot := (mem_filter.mp hj).2
              refine mem_filter.mpr ⟨mem_univ _, j.2, fun hmem => hnot ?_⟩
              rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]; exact (hforb ⟨j.1, lt_trans j.2 i.2⟩).mp hmem)
            (fun j1 _ j2 _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
            (fun j hj => by
              have hlt := (mem_filter.mp hj).2.1; have hnot := (mem_filter.mp hj).2.2
              refine ⟨⟨j.1, hlt⟩, mem_filter.mpr ⟨mem_univ _, fun hor => hnot ?_⟩, Fin.ext rfl⟩
              rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hor; exact (hforb j).mpr hor)
        rw [← heq_f]
        have hsum_ite : ∀ (S : Finset (Fin i.1)) (p : Fin i.1 → Prop),
            (∑ j ∈ S, if p j then 0 else 1) = (S.filter fun j => ¬ p j).card := fun S p => by
          rw [← sum_filter_add_sum_filter_not S p]
          have h0 : ∑ j ∈ S.filter p, (if p j then 0 else 1) = 0 :=
            sum_eq_zero fun j hj => if_pos (mem_filter.mp hj).2
          have h1 : ∑ j ∈ S.filter (fun j => ¬ p j), (if p j then 0 else 1) = (S.filter fun j => ¬ p j).card := by
            rw [sum_congr rfl fun j hj => if_neg (mem_filter.mp hj).2, sum_const, smul_eq_mul, mul_one]
          rw [h0, zero_add, h1]
        convert (hsum_ite Finset.univ (fun j : Fin i.1 => (Nat.beq j.1 f1 || Nat.beq j.1 f2) = true)).symm using 2
        · ext j; simp
        · split_ifs <;> rfl
      rw [hcard]
    have hsc_eq : k7ScVal d2 d3 inSl nd (w i.1) (k4Mask i.1)
        ((if Nat.blt f1 6 && Nat.ble (w f1) 4 then 1 else 0) +
         (if Nat.blt f2 6 && Nat.ble (w f2) 4 then 1 else 0))
        (sumN i.1 fun c2 => if Nat.beq c2 f1 || Nat.beq c2 f2 then 0 else 1) = sc i := by
      rw [hbef, ← hfSing]
      dsimp only [k7ScVal, sc, av]
      rw [hd2, hd3, hinSl, hw i]
      have hav_eq : (if (Nat.ble 6 (w i.1) || k4Mask i.1) = true then d2 + d3 - w i.1
          else d2 + inSl + (Finset.univ.filter fun j : Fin 6 => v ∈ Scm j ∧ (Scm j).card ≤ 4).card - w i.1) =
          (if 6 ≤ w i.1 ∨ k4Mask i.1 = true then d2 + d3 - w i.1
          else d2 + inSl + (Finset.univ.filter fun j : Fin 6 => v ∈ Scm j ∧ (Scm j).card ≤ 4).card - w i.1) := by
        congr 1; rw [Bool.or_eq_true, Iff.of_eq Nat.ble_eq]
      have hmin_eq : (if Nat.ble (nd - 1) (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card = true
          then nd - 1 else (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card) =
          min (nd - 1) (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card := by
        by_cases hm : nd - 1 ≤ (Finset.univ.filter fun j : Fin 6 => j.1 < i.1 ∧ v ∉ Scm j).card
        · rw [if_pos ((Iff.of_eq Nat.ble_eq).mpr hm), min_eq_left hm]
        · rw [if_neg (fun h => hm ((Iff.of_eq Nat.ble_eq).mp h)), min_eq_right (by omega)]
      rw [hav_eq, hmin_eq]
    rw [hsc_eq]
    congr 1
    by_cases h12 : 12 < sc i
    · rw [if_pos ((Iff.of_eq Nat.blt_eq).mpr h12), min_eq_left h12.le]
    · rw [if_neg (fun h => h12 ((Iff.of_eq Nat.blt_eq).mp h)), min_eq_right (by omega)]

def k7BaseRows (kind L3 outCap minOutD3 cap1 cap2 reqSl : ℕ) (useB9 : Bool)
    (sc : ℕ) (hasSplit : Bool) (k1 k2 k3 : ℕ) : List NRow :=
  let T7 := k7VecT7 kind; let d3_7 := k7VecD3_7 kind; let d4_7 := k7VecD4_7 kind
  let T8 := k7VecT8 kind; let d3_8 := k7VecD3_8 kind; let d4_8 := k7VecD4_8 kind
  let outT := k7VecOutT kind; let out3 := k7VecOut3 kind
  let cCommon : List NRow :=
    [ ⟨T7, [], 13, 0⟩,
      ⟨d3_7, [], Nat.add (Nat.mul 3 L3) 2, 0⟩,
      ⟨d4_7, [], 8, 0⟩,
      ⟨nVecAdd (nVecScale 2 d3_7) d4_7, nVecScale 6 T7, Nat.mul 6 L3, 66⟩,
      ⟨nVecScale 5 T7, d3_7, 63, Nat.mul 3 L3⟩,
      ⟨T7, d4_7, 6, 0⟩,
      ⟨nVecAdd (nVecScale 2 d3_8) d4_8, nVecScale 5 T8, Nat.mul 6 L3, 53⟩,
      ⟨nVecScale 5 T8, d3_8, 63, Nat.mul 3 L3⟩,
      ⟨T8, d4_8, 6, 0⟩,
      ⟨outT, [], outCap, 0⟩,
      ⟨nVecScale 5 outT, out3, Nat.mul 5 outCap, minOutD3⟩ ]
  let cKind : List NRow :=
    if Nat.beq kind 2 then
      [ ⟨[0,0,0,1,1,0,0,0,0,0,0], [], cap1, 0⟩,
        ⟨[0,0,0,1,1,0,0,1,0,0,0], [], 4, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,1,1,1], [], 4, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,1], [], 1, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,4,3,3], [], 16, reqSl⟩,
        ⟨[0,0,0,0,0,0,0,0,1,0,0], [], (16 - reqSl) / 4, 0⟩ ]
    else if Nat.beq kind 1 then
      [ ⟨[0,0,0,1,1,0,0,0,0,0,0,0], [], cap1, 0⟩,
        ⟨[0,0,0,1,1,0,0,1,0,0,1,0], [], 8, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,1,1,1,1], [], 3, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,1,0], [], 2, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,4,3,3,2], [], 12, reqSl⟩,
        ⟨[1,1,1,0,0,1,1,0,1,1,0,1], [], outCap, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,1,0,0,0], [], (12 - reqSl) / 4, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,1,1,1,0], [], (12 - reqSl) / 3, 0⟩ ]
    else
      let wlogRow : NRow :=
        if Nat.beq sc 2 then ⟨[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0], [0,0,0,1,1,0,0,0,0,0,0,0,0,0,0], 0, 0⟩
        else if useB9 && Nat.beq sc 1 then ⟨[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0], [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0], 0, 0⟩
        else ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0], 0, 0⟩
      [ ⟨[0,0,0,1,1,0,0,0,0,0,0,0,0,0,0], [], cap1, 0⟩,
        ⟨[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0], [], cap2, 0⟩,
        ⟨[0,0,0,1,1,0,0,0,1,0,0,0,1,0,0], [], 4, 0⟩,
        ⟨[0,0,0,0,0,1,0,0,0,1,0,0,0,1,0], [], 4, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,1,1,1,1,1], [], 3, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0], [], 1, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0], [], 1, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,4,3,3,3,2], [], 12, reqSl⟩,
        ⟨[1,1,1,0,0,0,1,1,0,0,1,1,0,0,1], [], outCap, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0], [], (12 - reqSl) / 4, 0⟩,
        ⟨[0,0,0,0,0,0,0,0,0,0,1,1,1,1,0], [], (12 - reqSl) / 3, 0⟩,
        wlogRow ]
  let fix (t val : ℕ) : List NRow :=
    let u := nVecUnit t 1
    if Nat.beq val 0 then [⟨u, [], 0, 0⟩]
    else [⟨u, [], val, 0⟩, ⟨[], u, 0, val⟩]
  let cSc : List NRow :=
    if Nat.beq kind 0 then
      fix 0 (if Nat.beq sc 0 then 1 else 0) ++
      fix 2 (if Nat.beq sc 1 then 1 else 0) ++
      fix 4 (if Nat.beq sc 2 then 1 else 0) ++
      fix 7 (if Nat.beq sc 3 then 1 else 0) ++
      (if Nat.ble 2 sc then fix 1 0 else []) ++
      (if Nat.ble 3 sc then fix 3 0 ++ fix 5 0 else []) ++
      (if Nat.ble 4 sc then fix 6 0 else [])
    else
      fix 0 (if Nat.beq sc 0 then 1 else 0) ++
      fix 2 (if Nat.beq sc 1 then 1 else 0) ++
      fix 4 (if Nat.beq sc 2 then 1 else 0) ++
      fix 6 (if Nat.beq sc 3 then 1 else 0) ++
      (if Nat.ble 2 sc then fix 1 0 else []) ++
      (if Nat.ble 3 sc then fix 3 0 else []) ++
      (if Nat.ble 4 sc then fix 5 0 else [])
  let cSplit : List NRow :=
    if !hasSplit then [] else
    fix 1 k1 ++
    if Nat.beq kind 1 || Nat.beq kind 2 then fix 8 k2 ++ fix 9 k3
    else if useB9 then
      let veq : List ℕ := [0,0,0,1,1,0,0,0,0,0,0,0,0,0,0]
      [⟨veq, [], k2, 0⟩, ⟨[], veq, 0, k2⟩] ++ fix 5 k3
    else fix 10 k2 ++ fix 11 k3
  cCommon ++ cKind ++ cSc ++ cSplit

def k7CheckCellCap (kind L3 outCap minOutD3 cap1 cap2 reqSl cb1 cb2 D : ℕ)
    (useB9 : Bool) (sc : ℕ) (hasSplit : Bool) (k1 k2 k3 : ℕ)
    (w : ℕ → ℕ) (M : ℕ → ℕ → ℕ → ℕ) (certFn : ℕ → ℕ → CapCert) : Bool :=
  let m := k7NumT kind
  let cs0 := k7BaseRows kind L3 outCap minOutD3 cap1 cap2 reqSl useB9 sc hasSplit k1 k2 k3
  let cs0Len := cs0.length
  let wbInact (t : ℕ) : ℕ := if k7TActive M t then 0 else 1
  (if allN m (fun t => Nat.beq (wbInact t) 0) then true else
    k7CapCertOk kind L3 outCap minOutD3 m (k7IsOut kind) wbInact 13 13 0 cs0 cs0Len (certFn 6 0)) &&
  allN 6 fun c =>
    let wc := w c
    let capTot := 13 - wc
    let capOut := outCap - k7K3 wc
    allN (capTot - 1) fun b0 =>
      let b := b0 + 1
      let wb (t : ℕ) : ℕ := if k7CbMask kind cb1 cb2 t c then 0 else M t c b
      if allN m (fun t => Nat.beq (wb t) 0) then true else
      if Nat.blt 1 b && allN m (fun t => Nat.beq (M t c b) (M t c b0)) then true else
      k7CapCertOk kind L3 outCap minOutD3 m (k7IsOut kind) wb capTot capOut (D * b) cs0 cs0Len (certFn c b)


private def K7Flow (L : Finset Block13)
    (c3 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7) (k4Mask : Fin 6 → Bool) : Prop :=
  ∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ),
    0 < D ∧ s ∉ colorSupp c3 c_last ∧
    (L.filter fun e => e.card = 2 ∧ s ∈ e).card - need s ≤ 7 ∧
    (∀ v : Fin 13, v ≠ s → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6) ∧
    (∀ v ∈ colorSupp c3 c_last, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 5) ∧
    (∀ v i, x v i ≤ D) ∧
    (∀ v i, v ∈ colorSupp c3 (cAct i) → x v i = 0) ∧
    (∀ v, need v * D ≤ ∑ i : Fin 6, x v i) ∧
    ∀ i : Fin 6, ∀ b : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct k4Mask need v i ≤ b), x v i ≤ b * D

private lemma close_of_k7_int_frac (L : Finset Block13)
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (_hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (_hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hb4 : ∀ b ∈ L, b.card ≤ 4)
    (_hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (_hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (_hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7)
    (_hc_last_1 : ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (_hcAct_inj : Function.Injective cAct) (_hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (k4Mask : Fin 6 → Bool) (_hk4 : True)
    (s : Fin 13) (hs_not_last : s ∉ colorSupp c3 c_last)
    (need : Fin 13 → ℕ)
    (hnd_s : (L.filter fun e => e.card = 2 ∧ s ∈ e).card - need s ≤ 7)
    (hnd_other : ∀ v : Fin 13, v ≠ s → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (hnd_last : ∀ v ∈ colorSupp c3 c_last, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 5)
    (D : ℕ) (hD : 0 < D) (x : Fin 13 → Fin 6 → ℕ)
    (hx_le : ∀ v i, x v i ≤ D)
    (hx_zero : ∀ v i, v ∈ colorSupp c3 (cAct i) → x v i = 0)
    (hx_dem : ∀ v, need v * D ≤ ∑ i : Fin 6, x v i)
    (hx_cap : ∀ i : Fin 6, ∀ b : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct k4Mask need v i ≤ b), x v i ≤ b * D) :
    K7Flow L c3 c_last cAct k4Mask :=
  ⟨s, need, D, x, hD, hs_not_last, hnd_s, hnd_other, hnd_last, hx_le, hx_zero, hx_dem, hx_cap⟩


set_option maxHeartbeats 2000000 in
lemma k7_close_of_capcert (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7)
    (hc_last_1 : ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (k4Mask : ℕ → Bool)
    (hk4 : True)
    (kind L3 outCap minOutD3 cap1 cap2 reqSl cb1 cb2 D : ℕ)
    (useB9 : Bool) (sc_i : ℕ) (hasSplit : Bool) (k1 k2 k3 : ℕ)
    (w : ℕ → ℕ) (M : ℕ → ℕ → ℕ → ℕ) (certFn : ℕ → ℕ → CapCert) (n : ℕ → ℕ)
    (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (hmon : k7CheckMonLeD (k7NumT kind) D M = true)
    (hcap : k7CheckCellCap kind L3 outCap minOutD3 cap1 cap2 reqSl cb1 cb2 D useB9 sc_i hasSplit k1 k2 k3 w M certFn = true)
    (hlinOk : LinOk (k7NumT kind) (k7BaseRows kind L3 outCap minOutD3 cap1 cap2 reqSl useB9 sc_i hasSplit k1 k2 k3) n)
    (hquadOk : QuadOk kind L3 outCap minOutD3 n)
    (s : Fin 13) (hs_not_last : s ∉ colorSupp c3 c_last)
    (T : Block13) (need : Fin 13 → ℕ) (vType : Fin 13 → Fin (k7NumT kind))
    (hnd_s : (L.filter fun e => e.card = 2 ∧ s ∈ e).card - need s ≤ 7)
    (hnd_other : ∀ v : Fin 13, v ≠ s → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (hnd_last : ∀ v ∈ colorSupp c3 c_last, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 5)
    (hT_zero : ∀ v : Fin 13, v ∉ T → need v = 0)
    (hT_cnt : ∀ t : Fin (k7NumT kind), (T.filter fun v => vType v = t).card = n t.1)
    (hT_out_cap : ∀ i : Fin 6,
      (T.filter fun v => k7IsOut kind (vType v).1 = true ∧ v ∉ colorSupp c3 (cAct i)).card ≤ outCap - k7K3 (w i.1))
    (hT_cb : ∀ v ∈ T, ∀ i : Fin 6, k7CbMask kind cb1 cb2 (vType v).1 i.1 = true → v ∈ colorSupp c3 (cAct i))
    (hT_prop : ∀ v ∈ T,
      let t := (vType v).1
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = k7TD2 kind t ∧
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = k7TD3 kind t ∧
      (if v ∈ colorSupp c3 c_last then 1 else 0) = k7TInSl kind t ∧
      need v = k7TNd kind t ∧
      ∃ f1 f2 : ℕ, (f1 < 6 → f2 < 6 → f1 ≠ f2) ∧
        (∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i.1 = f1 ∨ i.1 = f2) ∧
        (k7TActive M t = true →
          k7DemRow D w k4Mask M t (k7TD2 kind t) (k7TD3 kind t) (k7TInSl kind t) (k7TNd kind t) f1 f2 = true)) :
    K7Flow L c3 c_last cAct (fun i => k4Mask i.1) := by
  obtain ⟨hD, hM0, hMmon, hMleD⟩ := k7CheckMonLeD_sound (k7NumT kind) D M hmon
  dsimp only [k7CheckCellCap] at hcap
  rw [Bool.and_eq_true] at hcap
  have hact_ok := hcap.1
  have hcap_cols := (allN_true_iff _ _).mp hcap.2
  have hact_all : ∀ v ∈ T, k7TActive M (vType v).1 = true := by
    let wbInact (t : ℕ) : ℕ := if k7TActive M t then 0 else 1
    have hsum0 : ∑ v ∈ T, wbInact (vType v).1 ≤ 0 := by
      by_cases hall0 : allN (k7NumT kind) (fun t => Nat.beq (wbInact t) 0) = true
      · exact (sum_eq_zero fun v _ => Nat.eq_of_beq_eq_true ((allN_true_iff _ _).mp hall0 (vType v).1 (vType v).2)).le
      · rw [if_neg hall0] at hact_ok
        exact k7CapCertOk_sound kind L3 outCap minOutD3 (k7IsOut kind) wbInact 13 13 0 n hquadOk
          T vType ((card_le_univ T).trans_eq (Fintype.card_fin 13))
          ((card_le_univ _).trans_eq (Fintype.card_fin 13))
          (fun t => (hT_cnt t).le) (certFn 6 0) _ hlinOk hact_ok
    intro v hvT
    have hv0 : wbInact (vType v).1 = 0 :=
      Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) hvT).trans hsum0)
    dsimp only [wbInact] at hv0
    cases h : k7TActive M (vType v).1
    · rw [h, if_neg Bool.false_ne_true] at hv0; omega
    · rfl
  let Scm (i : Fin 6) : Block13 := colorSupp c3 (cAct i)
  let sc (v : Fin 13) (i : Fin 6) : ℕ := k7Score L c3 c_last cAct (fun j => k4Mask j.1) need v i
  let x (v : Fin 13) (i : Fin 6) : ℕ :=
    if v ∈ T ∧ v ∉ Scm i then M (vType v).1 i.1 (min 12 (sc v i)) else 0
  refine close_of_k7_int_frac L hsize hlin hcov hb4 hInd3Free hno6 c3 hc3 c_last hc_last_1
    cAct hcAct_inj hcAct_ne (fun i => k4Mask i.1) hk4 s hs_not_last need hnd_s hnd_other hnd_last
    D hD x ?_ ?_ ?_ ?_
  · intro v i; dsimp only [x]; split_ifs
    · exact hMleD (vType v).1 (vType v).2 i.1 i.2 _ (min_le_left _ _)
    · exact Nat.zero_le D
  · intro v i hvi; dsimp only [x]; rw [if_neg (fun h => h.2 hvi)]
  · intro v
    by_cases hvT : v ∈ T
    · obtain ⟨hd2, hd3, hinSl, hnd, f1, f2, hfne, hforb, hrow_fn⟩ := hT_prop v hvT
      have hact_t := hact_all v hvT
      have hdem_v := k7DemRow_sound D w k4Mask M (vType v).1
        (k7TD2 kind (vType v).1) (k7TD3 kind (vType v).1) (k7TInSl kind (vType v).1) (k7TNd kind (vType v).1)
        f1 f2 (hrow_fn hact_t) L c3 c_last cAct hw v hd2 hd3 hinSl (fun _ => trivial) hfne hforb
      rw [hnd]
      refine hdem_v.trans_eq (sum_congr rfl fun i _ => ?_)
      dsimp only [x, sc, k7Score, k7Av, Scm]
      by_cases hvi : v ∈ colorSupp c3 (cAct i)
      · rw [if_pos hvi, if_neg (fun h => h.2 hvi)]
      · rw [if_neg hvi, if_pos (show v ∈ T ∧ v ∉ colorSupp c3 (cAct i) from ⟨hvT, hvi⟩), hnd]
    · rw [hT_zero v hvT, zero_mul]; exact Nat.zero_le _
  · intro i b
    let S : Block13 := (Finset.univ.filter fun v : Fin 13 => v ∉ Scm i ∧ sc v i ≤ b) ∩ T
    have hsum_eq : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => v ∉ Scm i ∧ sc v i ≤ b), x v i =
        ∑ v ∈ S, M (vType v).1 i.1 (min 12 (sc v i)) := by
      rw [← sum_filter_add_sum_filter_not (Finset.univ.filter fun v : Fin 13 => v ∉ Scm i ∧ sc v i ≤ b) (fun v => v ∈ T)]
      have h0 : ∑ v ∈ (Finset.univ.filter fun v : Fin 13 => v ∉ Scm i ∧ sc v i ≤ b).filter (fun v => v ∉ T), x v i = 0 :=
        sum_eq_zero fun v hv => by dsimp only [x]; rw [if_neg (fun h => (mem_filter.mp hv).2 h.1)]
      rw [h0, add_zero]
      have hSeq : (Finset.univ.filter fun v : Fin 13 => v ∉ Scm i ∧ sc v i ≤ b).filter (fun v => v ∈ T) = S := by
        ext v; simp [S, mem_inter, mem_filter]
      rw [hSeq]
      exact sum_congr rfl fun v hv => by
        dsimp only [x]; rw [if_pos ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2.1⟩]
    rw [hsum_eq]
    have hScard_tot : S.card ≤ 13 - w i.1 := by
      have hsub : S ⊆ Finset.univ \ Scm i := fun v hv =>
        mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp (mem_inter.mp hv).1).2.1⟩
      have h1 := card_le_card hsub
      rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin, hw i] at h1
      exact h1
    by_cases hb0 : b = 0
    · subst hb0
      have h0 : ∑ v ∈ S, M (vType v).1 i.1 (min 12 (sc v i)) = 0 := sum_eq_zero fun v hv => by
        have hsc0 : sc v i = 0 := Nat.eq_zero_of_le_zero (mem_filter.mp (mem_inter.mp hv).1).2.2
        rw [hsc0, min_eq_right (by omega)]
        exact hM0 (vType v).1 (vType v).2 i.1 i.2
      rw [h0]; exact Nat.zero_le _
    · by_cases hbig : 13 - w i.1 ≤ b
      · calc ∑ v ∈ S, M (vType v).1 i.1 (min 12 (sc v i))
            ≤ ∑ _v ∈ S, D := sum_le_sum fun v _ => hMleD (vType v).1 (vType v).2 i.1 i.2 _ (min_le_left _ _)
          _ = S.card * D := by rw [sum_const, smul_eq_mul]
          _ ≤ b * D := Nat.mul_le_mul_right D (hScard_tot.trans hbig)
      · have hblt : b < 13 - w i.1 := by omega
        have hb12 : b ≤ 12 := by omega
        let wb (b' : ℕ) (t : ℕ) : ℕ := if k7CbMask kind cb1 cb2 t i.1 then 0 else M t i.1 b'
        have hpt : ∀ v ∈ S, M (vType v).1 i.1 (min 12 (sc v i)) ≤ wb b (vType v).1 := fun v hv => by
          have hvT : v ∈ T := (mem_inter.mp hv).2
          have hvnot : v ∉ Scm i := (mem_filter.mp (mem_inter.mp hv).1).2.1
          have hscle : sc v i ≤ b := (mem_filter.mp (mem_inter.mp hv).1).2.2
          have hcb_f : k7CbMask kind cb1 cb2 (vType v).1 i.1 = false := by
            cases h : k7CbMask kind cb1 cb2 (vType v).1 i.1; rfl
            exact absurd (hT_cb v hvT i h) hvnot
          dsimp only [wb]; rw [hcb_f, if_neg Bool.false_ne_true]
          exact hMmon (vType v).1 (vType v).2 i.1 i.2 _ b ((min_le_right _ _).trans hscle) hb12
        have hSout : (S.filter fun v => k7IsOut kind (vType v).1 = true).card ≤ outCap - k7K3 (w i.1) := by
          refine (card_le_card fun v hv => ?_).trans (hT_out_cap i)
          have hvS := (mem_filter.mp hv).1; have hout := (mem_filter.mp hv).2
          exact mem_filter.mpr ⟨(mem_inter.mp hvS).2, hout, (mem_filter.mp (mem_inter.mp hvS).1).2.1⟩
        have hScnt : ∀ t : Fin (k7NumT kind), (S.filter fun v => vType v = t).card ≤ n t.1 := fun t => by
          rw [← hT_cnt t]
          exact card_le_card fun v hv => mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩
        have hbd_all : ∀ k : ℕ, 1 ≤ k → k < 13 - w i.1 → ∑ v ∈ S, wb k (vType v).1 ≤ D * k := by
          intro k
          induction k with
          | zero => intro h1; omega
          | succ k' ih =>
            intro _ hklt
            have hcol_ok := (allN_true_iff _ _).mp (hcap_cols i.1 i.2) k' (by omega)
            by_cases hall0 : allN (k7NumT kind) (fun t => Nat.beq (wb (k' + 1) t) 0) = true
            · have h0 : ∑ v ∈ S, wb (k' + 1) (vType v).1 = 0 := sum_eq_zero fun v _ =>
                Nat.eq_of_beq_eq_true ((allN_true_iff _ _).mp hall0 (vType v).1 (vType v).2)
              rw [h0]; exact Nat.zero_le _
            · rw [if_neg hall0] at hcol_ok
              by_cases hskip : (Nat.blt 1 (k' + 1) && allN (k7NumT kind) (fun t => Nat.beq (M t i.1 (k' + 1)) (M t i.1 k'))) = true
              · rw [Bool.and_eq_true] at hskip
                have hk1 : 1 ≤ k' := by have := (Iff.of_eq Nat.blt_eq).mp hskip.1; omega
                have hsame : ∀ t < k7NumT kind, M t i.1 (k' + 1) = M t i.1 k' := fun t ht =>
                  Nat.eq_of_beq_eq_true ((allN_true_iff _ _).mp hskip.2 t ht)
                have hsum_eq' : ∑ v ∈ S, wb (k' + 1) (vType v).1 = ∑ v ∈ S, wb k' (vType v).1 :=
                  sum_congr rfl fun v _ => by dsimp only [wb]; rw [hsame (vType v).1 (vType v).2]
                rw [hsum_eq']
                exact (ih hk1 (by omega)).trans (Nat.mul_le_mul_left D (by omega))
              · rw [if_neg hskip] at hcol_ok
                exact k7CapCertOk_sound kind L3 outCap minOutD3 (k7IsOut kind) (wb (k' + 1))
                  (13 - w i.1) (outCap - k7K3 (w i.1)) (D * (k' + 1)) n hquadOk S vType hScard_tot hSout hScnt
                  (certFn i.1 (k' + 1)) _ hlinOk hcol_ok
        have hbd := hbd_all b (by omega) hblt
        calc ∑ v ∈ S, M (vType v).1 i.1 (min 12 (sc v i))
            ≤ ∑ v ∈ S, wb b (vType v).1 := sum_le_sum hpt
          _ ≤ D * b := hbd
          _ = b * D := Nat.mul_comm D b

set_option maxHeartbeats 2000000 in
lemma k7_out_d3_bounds (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle2 : ∀ c : Fin 7, ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c).card ≤ 2)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7)
    (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (OutT : Block13) (hOutT_sub : OutT ⊆ Finset.univ \ (b₁ ∪ b₂)) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let Out := Finset.univ \ (b₁ ∪ b₂)
    let outCap := if Disjoint b₁ b₂ then 5 else 6
    let nw7 := (Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (cAct i)).card = 7).card
    let minOutD3 := (L3.card - 2) + nw7
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let out3 := ∑ v ∈ OutT, d3 v
    let outH := outCap - OutT.card
    Out.card ≤ outCap ∧
    OutT.card ≤ outCap ∧
    minOutD3 ≤ out3 + 5 * outH ∧
    2 * (minOutD3 - out3) ≤ 2 * (L3.card - 2) + outH * (outH - 1) := by
  intro L3 Out outCap nw7 minOutD3 d3 out3 outH
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hOut_card : Out.card ≤ outCap := by
    dsimp only [Out, outCap]
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]
    have hu := card_union_add_card_inter b₁ b₂
    have hi := hlin b₁ hb1L b₂ hb2L hb12
    by_cases hd : Disjoint b₁ b₂
    · rw [if_pos hd]; rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at hu; omega
    · rw [if_neg hd]; omega
  have hOutT_le : OutT.card ≤ outCap := (card_le_card hOutT_sub).trans hOut_card
  let L3' : Finset Block13 := (L3.erase b₁).erase b₂
  have hL3'_card : L3'.card = L3.card - 2 := by
    dsimp only [L3']
    rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb2L3⟩), card_erase_of_mem hb1L3]; omega
  have hL3'_ge1 : ∀ B ∈ L3', 1 ≤ (B ∩ Out).card := fun B hB => by
    have hne2 := (mem_erase.mp hB).1
    have hne1 := (mem_erase.mp (mem_erase.mp hB).2).1
    have hBL3 := (mem_erase.mp (mem_erase.mp hB).2).2
    have hB3 : B.card = 3 := by have := (mem_filter.mp hBL3).2; have := hb3 B (mem_filter.mp hBL3).1 hne1 hne2; omega
    have hpart : (B ∩ Out).card + (B ∩ (b₁ ∪ b₂)).card = B.card := by
      have hd : Disjoint (B ∩ Out) (B ∩ (b₁ ∪ b₂)) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      rw [← card_union_of_disjoint hd]; congr 1; ext x; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
    have hub : (B ∩ (b₁ ∪ b₂)).card ≤ (B ∩ b₁).card + (B ∩ b₂).card := by
      rw [inter_union_distrib_left]; exact card_union_le _ _
    have h1 := hlin B (mem_filter.mp hBL3).1 b₁ hb1L hne1
    have h2 := hlin B (mem_filter.mp hBL3).1 b₂ hb2L hne2
    omega
  let I7 : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (cAct i)).card = 7
  have hex7 : ∀ i ∈ I7, ∃ B ∈ L3', ∃ hBL3 : B ∈ L3, c3 ⟨B, hBL3⟩ = cAct i ∧ 2 ≤ (B ∩ Out).card := by
    intro i hi
    have hw7 : (colorSupp c3 (cAct i)).card = 7 := (mem_filter.mp hi).2
    let cls := L3.attach.filter fun X => c3 X = cAct i
    have hsum_c := colorSupp_card_eq_sum c3 hc3 (cAct i)
    have hcls2 : cls.card = 2 := by
      have hle : cls.card ≤ 2 := hle2 (cAct i)
      rcases Nat.eq_zero_or_pos cls.card with h0 | hpos
      · have hE : cls = ∅ := card_eq_zero.mp h0
        have : (colorSupp c3 (cAct i)).card = 0 := by rw [hsum_c]; dsimp only [cls] at hE; rw [hE]; simp
        omega
      · by_contra hne2; have h1 : cls.card = 1 := by omega
        obtain ⟨A, hA⟩ := card_eq_one.mp h1
        have hSc_c : (colorSupp c3 (cAct i)).card = A.1.card := by rw [hsum_c]; dsimp only [cls] at hA; rw [hA]; simp
        have hA4 : A.1.card ≤ 4 := by
          by_cases e1 : A.1 = b₁; exact e1 ▸ hb1c.le
          by_cases e2 : A.1 = b₂; exact e2 ▸ hb2c.le
          exact (hb3 A.1 (mem_filter.mp A.2).1 e1 e2).trans (by omega)
        omega
    obtain ⟨A, B, hAB, hcls_eq⟩ := card_eq_two.mp hcls2
    have hAc : c3 A = cAct i := (mem_filter.mp (show A ∈ cls by rw [hcls_eq]; simp)).2
    have hBc : c3 B = cAct i := (mem_filter.mp (show B ∈ cls by rw [hcls_eq]; simp)).2
    have hdisjAB : Disjoint A.1 B.1 := disjoint_iff_inter_eq_empty.mpr (by
      by_contra hne; exact hc3 A B hAB (nonempty_iff_ne_empty.mpr hne) (hAc.trans hBc.symm))
    have hSc_sum : A.1.card + B.1.card = 7 := by
      have hsp := sum_pair (f := fun X : ↑L3 => X.1.card) hAB
      rw [← hsp, ← hcls_eq]; dsimp only [cls]; rw [← hsum_c, hw7]
    have hA_ge3 := (mem_filter.mp A.2).2; have hB_ge3 := (mem_filter.mp B.2).2
    have hA_le4 : A.1.card ≤ 4 := by
      by_cases e1 : A.1 = b₁; exact e1 ▸ hb1c.le; by_cases e2 : A.1 = b₂; exact e2 ▸ hb2c.le
      exact (hb3 A.1 (mem_filter.mp A.2).1 e1 e2).trans (by omega)
    have hB_le4 : B.1.card ≤ 4 := by
      by_cases e1 : B.1 = b₁; exact e1 ▸ hb1c.le; by_cases e2 : B.1 = b₂; exact e2 ▸ hb2c.le
      exact (hb3 B.1 (mem_filter.mp B.2).1 e1 e2).trans (by omega)
    have hge2_of : ∀ (X Y : ↑L3), X.1.card = 3 → Y.1.card = 4 → c3 X = cAct i → Disjoint X.1 Y.1 →
        ∃ B ∈ L3', ∃ hBL3 : B ∈ L3, c3 ⟨B, hBL3⟩ = cAct i ∧ 2 ≤ (B ∩ Out).card := by
      intro X Y hX3 hY4 hXc hdXY
      have hXne1 : X.1 ≠ b₁ := fun h => by rw [h, hb1c] at hX3; omega
      have hXne2 : X.1 ≠ b₂ := fun h => by rw [h, hb2c] at hX3; omega
      have hXL3' : X.1 ∈ L3' := mem_erase.mpr ⟨hXne2, mem_erase.mpr ⟨hXne1, X.2⟩⟩
      have hY12 : Y.1 = b₁ ∨ Y.1 = b₂ := by
        by_contra hnot; push Not at hnot; have := hb3 Y.1 (mem_filter.mp Y.2).1 hnot.1 hnot.2; omega
      have hpart : (X.1 ∩ Out).card + (X.1 ∩ (b₁ ∪ b₂)).card = 3 := by
        have hd : Disjoint (X.1 ∩ Out) (X.1 ∩ (b₁ ∪ b₂)) := disjoint_left.mpr fun x h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        rw [← card_union_of_disjoint hd, ← hX3]; congr 1; ext x; simp only [Out, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
      have hle1 : (X.1 ∩ (b₁ ∪ b₂)).card ≤ 1 := by
        rcases hY12 with hY1 | hY2
        · have hsub : X.1 ∩ (b₁ ∪ b₂) ⊆ X.1 ∩ b₂ := fun x hx => by
            rcases mem_union.mp (mem_inter.mp hx).2 with h1' | h2'
            · exact absurd (hY1.symm ▸ h1') (disjoint_left.mp hdXY (mem_inter.mp hx).1)
            · exact mem_inter.mpr ⟨(mem_inter.mp hx).1, h2'⟩
          exact (card_le_card hsub).trans (hlin X.1 (mem_filter.mp X.2).1 b₂ hb2L hXne2)
        · have hsub : X.1 ∩ (b₁ ∪ b₂) ⊆ X.1 ∩ b₁ := fun x hx => by
            rcases mem_union.mp (mem_inter.mp hx).2 with h1' | h2'
            · exact mem_inter.mpr ⟨(mem_inter.mp hx).1, h1'⟩
            · exact absurd (hY2.symm ▸ h2') (disjoint_left.mp hdXY (mem_inter.mp hx).1)
          exact (card_le_card hsub).trans (hlin X.1 (mem_filter.mp X.2).1 b₁ hb1L hXne1)
      exact ⟨X.1, hXL3', X.2, hXc, by omega⟩
    by_cases hA3 : A.1.card = 3
    · exact hge2_of A B hA3 (by omega) hAc hdisjAB
    · exact hge2_of B A (by omega) (by omega) hBc hdisjAB.symm
  let B7 : Finset Block13 := L3'.filter fun B => 2 ≤ (B ∩ Out).card
  have hnw7_le : nw7 ≤ B7.card := by
    refine card_le_card_of_injOn (fun i => if h : i ∈ I7 then (hex7 i h).choose else ∅)
      (fun i hi => by
        have hi' : i ∈ I7 := mem_coe.mp hi; simp only [dif_pos hi']
        exact mem_coe.mpr (mem_filter.mpr ⟨(hex7 i hi').choose_spec.1, (hex7 i hi').choose_spec.2.choose_spec.2⟩))
      (fun i1 h1 i2 h2 heq => by
        have h1' : i1 ∈ I7 := mem_coe.mp h1; have h2' : i2 ∈ I7 := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        have hc1 := (hex7 i1 h1').choose_spec.2.choose_spec.1
        have hc2 := (hex7 i2 h2').choose_spec.2.choose_spec.1
        have hsub : (⟨(hex7 i1 h1').choose, (hex7 i1 h1').choose_spec.2.choose⟩ : ↑L3) =
            ⟨(hex7 i2 h2').choose, (hex7 i2 h2').choose_spec.2.choose⟩ := Subtype.ext heq
        exact hcAct_inj (hc1.symm.trans ((congrArg c3 hsub).trans hc2)))
  have hsum_Out : minOutD3 ≤ ∑ v ∈ Out, d3 v := by
    have hdbl : ∑ v ∈ Out, d3 v = ∑ B ∈ L3', (B ∩ Out).card := by
      have h1 : ∀ v ∈ Out, d3 v = (L3'.filter fun B => v ∈ B).card := fun v hv => by
        dsimp only [d3]; congr 1; ext B; simp only [L3', mem_filter, mem_erase]
        have hnot12 : v ∉ b₁ ∧ v ∉ b₂ := by
          have := (mem_sdiff.mp hv).2; rw [mem_union] at this; push Not at this; exact this
        constructor
        · rintro ⟨hBL3, hvB⟩; exact ⟨⟨fun h => hnot12.2 (h ▸ hvB), fun h => hnot12.1 (h ▸ hvB), hBL3⟩, hvB⟩
        · rintro ⟨⟨_, _, hBL3⟩, hvB⟩; exact ⟨hBL3, hvB⟩
      rw [sum_congr rfl h1]
      calc ∑ v ∈ Out, (L3'.filter fun B => v ∈ B).card
          = ∑ v ∈ Out, ∑ B ∈ L3', (if v ∈ B then 1 else 0) :=
            sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = ∑ B ∈ L3', ∑ v ∈ Out, (if v ∈ B then 1 else 0) := Finset.sum_comm
        _ = ∑ B ∈ L3', (B ∩ Out).card := sum_congr rfl fun B _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, and_comm]
    rw [hdbl]
    have hsum_le : L3'.card + B7.card ≤ ∑ B ∈ L3', (B ∩ Out).card := by
      have h1 : L3'.card + B7.card = ∑ B ∈ L3', (1 + if 2 ≤ (B ∩ Out).card then 1 else 0) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [h1]
      refine sum_le_sum fun B hB => ?_
      split_ifs with h2
      · exact h2
      · have := hL3'_ge1 B hB; omega
    dsimp only [minOutD3] at hnw7_le ⊢
    omega
  let OutH : Block13 := Out \ OutT
  have hOutH_card : OutH.card ≤ outH := by
    dsimp only [OutH, outH]
    rw [card_sdiff, inter_eq_left.mpr hOutT_sub]; omega
  have hdisjO : Disjoint OutT OutH := disjoint_sdiff_self_right
  have hunO : OutT ∪ OutH = Out := union_sdiff_of_subset hOutT_sub
  have hsplitO : out3 + ∑ v ∈ OutH, d3 v = ∑ v ∈ Out, d3 v := by rw [← sum_union hdisjO, hunO]
  refine ⟨hOut_card, hOutT_le, ?_, ?_⟩
  · have hle : ∑ v ∈ OutH, d3 v ≤ 5 * OutH.card :=
      (sum_le_sum fun v _ => hle5 v).trans (by rw [sum_const, smul_eq_mul, mul_comm])
    have : 5 * OutH.card ≤ 5 * outH := Nat.mul_le_mul_left 5 hOutH_card
    omega
  ·
    have hsum_bO : ∑ v ∈ OutH, d3 v = ∑ B ∈ L3', (B ∩ OutH).card := by
      have h1 : ∀ v ∈ OutH, d3 v = (L3'.filter fun B => v ∈ B).card := fun v hv => by
        have hvO : v ∈ Out := (mem_sdiff.mp hv).1
        have hnot12 : v ∉ b₁ ∧ v ∉ b₂ := by
          have := (mem_sdiff.mp hvO).2; rw [mem_union] at this; push Not at this; exact this
        dsimp only [d3]; congr 1; ext B; simp only [L3', mem_filter, mem_erase]
        constructor
        · rintro ⟨hBL3, hvB⟩; exact ⟨⟨fun h => hnot12.2 (h ▸ hvB), fun h => hnot12.1 (h ▸ hvB), hBL3⟩, hvB⟩
        · rintro ⟨⟨_, _, hBL3⟩, hvB⟩; exact ⟨hBL3, hvB⟩
      rw [sum_congr rfl h1]
      calc ∑ v ∈ OutH, (L3'.filter fun B => v ∈ B).card
          = ∑ v ∈ OutH, ∑ B ∈ L3', (if v ∈ B then 1 else 0) :=
            sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        _ = ∑ B ∈ L3', ∑ v ∈ OutH, (if v ∈ B then 1 else 0) := Finset.sum_comm
        _ = ∑ B ∈ L3', (B ∩ OutH).card := sum_congr rfl fun B _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [mem_inter, and_comm]
    have h2a : ∀ a : ℕ, 2 * a ≤ 2 + a * (a - 1) := fun a => by
      rcases a with _ | _ | _ | k <;> simp [Nat.mul_succ, Nat.succ_mul] <;> nlinarith
    have hpairO : ∑ B ∈ L3', (B ∩ OutH).card * ((B ∩ OutH).card - 1) ≤ OutH.card * (OutH.card - 1) := by
      let P (S : Block13) : Finset (Fin 13 × Fin 13) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
      have hPcard : ∀ S : Block13, (P S).card = S.card * (S.card - 1) := fun S => by
        have h1 := (card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)).symm
        have hdiag : ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card = S.card := by
          refine card_bij (fun p _ => p.1) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
            (fun p1 h1 p2 h2 heq => Prod.ext heq ((not_ne_iff.mp (mem_filter.mp h1).2).symm.trans (heq.trans (not_ne_iff.mp (mem_filter.mp h2).2))))
            (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
        rw [card_product, hdiag] at h1
        change S.card * S.card = (P S).card + S.card at h1
        cases h : S.card with | zero => rw [h] at h1; omega | succ k => rw [h] at h1; simp only [Nat.add_sub_cancel]; nlinarith
      have hdisjP : (L3' : Set Block13).PairwiseDisjoint (fun b => P (b ∩ OutH)) := by
        intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro p hp1 hp2
        have hne := (mem_filter.mp hp1).2
        have hsub : ({p.1, p.2} : Block13) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).1).1,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).1).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).2).1,
              (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).2).1⟩))
        have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_erase.mp (mem_erase.mp ha).2).2).1
          b (mem_filter.mp (mem_erase.mp (mem_erase.mp hb).2).2).1 hab)
        rw [card_pair hne] at hle; omega
      have hsubO : L3'.biUnion (fun b => P (b ∩ OutH)) ⊆ P OutH :=
        biUnion_subset.mpr fun b _ p hp =>
          mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
            (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).2).2⟩, (mem_filter.mp hp).2⟩
      calc ∑ B ∈ L3', (B ∩ OutH).card * ((B ∩ OutH).card - 1)
          = ∑ B ∈ L3', (P (B ∩ OutH)).card := sum_congr rfl fun b _ => (hPcard _).symm
        _ = (L3'.biUnion fun b => P (b ∩ OutH)).card := (card_biUnion hdisjP).symm
        _ ≤ (P OutH).card := card_le_card hsubO
        _ = OutH.card * (OutH.card - 1) := hPcard OutH
    have hmul_mono : OutH.card * (OutH.card - 1) ≤ outH * (outH - 1) :=
      Nat.mul_le_mul hOutH_card (Nat.sub_le_sub_right hOutH_card 1)
    have hcalc : 2 * ∑ v ∈ OutH, d3 v ≤ 2 * (L3.card - 2) + outH * (outH - 1) := by
      rw [hsum_bO, mul_sum]
      calc ∑ B ∈ L3', 2 * (B ∩ OutH).card
          ≤ ∑ B ∈ L3', (2 + (B ∩ OutH).card * ((B ∩ OutH).card - 1)) := sum_le_sum fun B _ => h2a _
        _ = 2 * L3'.card + ∑ B ∈ L3', (B ∩ OutH).card * ((B ∩ OutH).card - 1) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * (L3.card - 2) + outH * (outH - 1) := by rw [hL3'_card]; exact Nat.add_le_add_left (hpairO.trans hmul_mono) _
    omega

lemma k7_deg_eq_12_n4_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0)) = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = Finset.univ.erase v := by
    ext x; simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne; obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm; exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc; exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1; have := (mem_filter.mp (mem_filter.mp h3).1).2; omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩; have := hsize b hbL; by_cases h2 : b.card = 2; exact Or.inl ⟨hbL, h2, hvb⟩; exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩); exact ⟨hbL, hvb⟩; exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    rw [sum_congr rfl fun b hb => by rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1], sum_const, smul_eq_mul]; omega
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := by
    have hpt : ∀ b ∈ B3, (b.erase v).card = 2 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0) := fun b hb => by
      have hvb := (mem_filter.mp hb).2
      have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
      have hge3 := (mem_filter.mp (mem_filter.mp hb).1).2
      rw [card_erase_of_mem hvb]
      by_cases e1 : b = b₁
      · have e2 : b ≠ b₂ := e1 ▸ hb12
        rw [if_pos e1, if_neg e2, e1, hb1c]
      · by_cases e2 : b = b₂
        · rw [if_neg e1, if_pos e2, e2, hb2c]
        · rw [if_neg e1, if_neg e2]; have := hb3 b hbL e1 e2; omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have h1 : (∑ b ∈ B3, if b = b₁ then 1 else 0) = if v ∈ b₁ then 1 else 0 := by
      by_cases hv1 : v ∈ b₁
      · have hm : b₁ ∈ B3 := mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, hv1⟩
        rw [if_pos hv1, ← add_sum_erase _ _ hm, if_pos rfl, sum_eq_zero (fun b hb => if_neg (mem_erase.mp hb).1), add_zero]
      · rw [if_neg hv1]; exact sum_eq_zero fun b hb => if_neg (fun (h : b = b₁) => hv1 (h ▸ (mem_filter.mp hb).2))
    have h2 : (∑ b ∈ B3, if b = b₂ then 1 else 0) = if v ∈ b₂ then 1 else 0 := by
      by_cases hv2 : v ∈ b₂
      · have hm : b₂ ∈ B3 := mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, hv2⟩
        rw [if_pos hv2, ← add_sum_erase _ _ hm, if_pos rfl, sum_eq_zero (fun b hb => if_neg (mem_erase.mp hb).1), add_zero]
      · rw [if_neg hv2]; exact sum_eq_zero fun b hb => if_neg (fun (h : b = b₂) => hv2 (h ▸ (mem_filter.mp hb).2))
    rw [h1, h2]
  rw [hs2, hs3] at h12; dsimp only [B2, B3] at h12; omega

lemma k7_d4_eq_ite (L : Finset Block13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) (v : Fin 13) :
    ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card =
      (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := by
  have hL4 : L.filter (fun b => b.card = 4) = {b₁, b₂} := by
    ext b; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hbL, hc4⟩; by_contra hne; push Not at hne; have := hb3 b hbL hne.1 hne.2; omega
    · rintro (rfl | rfl); exact ⟨hb1L, hb1c⟩; exact ⟨hb2L, hb2c⟩
  rw [hL4]
  by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
  · have : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁, b₂} := by
      ext b; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]; rintro (rfl | rfl); exact h1; exact h2
    rw [this, card_pair hb12, if_pos h1, if_pos h2]
  · have : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₁} := by
      ext b; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; rfl; exact absurd hvb h2, fun h => ⟨Or.inl h, h ▸ h1⟩⟩
    rw [this, card_singleton, if_pos h1, if_neg h2]
  · have : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = {b₂} := by
      ext b; simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun ⟨hb, hvb⟩ => by rcases hb with rfl | rfl; exact absurd hvb h1; rfl, fun h => ⟨Or.inr h, h ▸ h2⟩⟩
    rw [this, card_singleton, if_neg h1, if_pos h2]
  · have : ({b₁, b₂} : Finset Block13).filter (fun b => v ∈ b) = ∅ := by
      ext b; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl); exact h1; exact h2
    rw [this, card_empty, if_neg h1, if_neg h2]

lemma k7_d3_ge2_of_mem_both (L : Finset Block13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4) (v : Fin 13) (h1 : v ∈ b₁) (h2 : v ∈ b₂) :
    2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  have hsub : ({b₁, b₂} : Finset Block13) ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b :=
    insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, h1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, h2⟩))
  exact (card_pair hb12).symm.le.trans (card_le_card hsub)

lemma k7_d3_ge1_of_mem_one (L : Finset Block13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4) (v : Fin 13) (h : v ∈ b₁ ∨ v ∈ b₂) :
    1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
  rcases h with h1 | h2
  · exact card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, h1⟩⟩
  · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, h2⟩⟩

lemma k7_deg_class_ge7 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (v : Fin 13) (h7 : 7 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    let d2 := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let d3 := ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
    ¬ (v ∈ b₁ ∧ v ∈ b₂) ∧
    ((d2 = 12 ∧ d3 = 0 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨
     (d2 = 10 ∧ d3 = 1 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨
     (d2 = 9 ∧ d3 = 1 ∧ (v ∈ b₁ ∨ v ∈ b₂)) ∨
     (d2 = 8 ∧ d3 = 2 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨
     (d2 = 7 ∧ d3 = 2 ∧ (v ∈ b₁ ∨ v ∈ b₂))) := by
  have h12 := k7_deg_eq_12_n4_2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
  have hnot12 : ¬ (v ∈ b₁ ∧ v ∈ b₂) := by
    rintro ⟨h1, h2⟩
    have hd3 := k7_d3_ge2_of_mem_both L b₁ b₂ hb1L hb2L hb12 hb1c hb2c v h1 h2
    rw [if_pos h1, if_pos h2] at h12; omega
  refine ⟨hnot12, ?_⟩
  by_cases h1 : v ∈ b₁
  · have h2 : v ∉ b₂ := fun h => hnot12 ⟨h1, h⟩
    have hd3 := k7_d3_ge1_of_mem_one L b₁ b₂ hb1L hb2L hb1c hb2c v (Or.inl h1)
    rw [if_pos h1, if_neg h2] at h12
    have : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∨
           ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 := by omega
    rcases this with hd | hd
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hd, Or.inl h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hd, Or.inl h1⟩)))
  · by_cases h2 : v ∈ b₂
    · have hd3 := k7_d3_ge1_of_mem_one L b₁ b₂ hb1L hb2L hb1c hb2c v (Or.inr h2)
      rw [if_neg h1, if_pos h2] at h12
      have : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∨
             ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 := by omega
      rcases this with hd | hd
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, hd, Or.inr h2⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hd, Or.inr h2⟩)))
    · rw [if_neg h1, if_neg h2] at h12
      have : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 0 ∨
             ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∨
             ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 := by omega
      rcases this with hd | hd | hd
      · exact Or.inl ⟨by omega, hd, h1, h2⟩
      · exact Or.inr (Or.inl ⟨by omega, hd, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hd, h1, h2⟩)))

lemma k7_deg_class_sl3 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ B_last : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hBlL3 : B_last ∈ L.filter fun b => 3 ≤ b.card) (hBl1 : B_last ≠ b₁) (hBl2 : B_last ≠ b₂)
    (v : Fin 13) (hvBl : v ∈ B_last) (h6 : 6 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    let d2 := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let d3 := ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
    ¬ (v ∈ b₁ ∧ v ∈ b₂) ∧
    ((d2 = 10 ∧ d3 = 1 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨
     (d2 = 8 ∧ d3 = 2 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨
     (d2 = 7 ∧ d3 = 2 ∧ (v ∈ b₁ ∨ v ∈ b₂)) ∨
     (d2 = 6 ∧ d3 = 3 ∧ v ∉ b₁ ∧ v ∉ b₂)) := by
  have h12 := k7_deg_eq_12_n4_2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
  have hd3_ge1 : 1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card :=
    card_pos.mpr ⟨B_last, mem_filter.mpr ⟨hBlL3, hvBl⟩⟩
  have hnot12 : ¬ (v ∈ b₁ ∧ v ∈ b₂) := by
    rintro ⟨h1, h2⟩
    have hsub : ({B_last, b₁, b₂} : Finset Block13) ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨hBlL3, hvBl⟩)
        (insert_subset (mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, h1⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, h2⟩)))
    have h3 : 3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hBl1, hBl2]), card_pair hb12] at hc; exact hc
    rw [if_pos h1, if_pos h2] at h12; omega
  refine ⟨hnot12, ?_⟩
  by_cases h1 : v ∈ b₁
  · have h2 : v ∉ b₂ := fun h => hnot12 ⟨h1, h⟩
    have hsub : ({B_last, b₁} : Finset Block13) ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨hBlL3, hvBl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, by omega⟩, h1⟩))
    have hd3 : 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card :=
      (card_pair hBl1).symm.le.trans (card_le_card hsub)
    rw [if_pos h1, if_neg h2] at h12
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl h1⟩))
  · by_cases h2 : v ∈ b₂
    · have hsub : ({B_last, b₂} : Finset Block13) ⊆ (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b :=
        insert_subset (mem_filter.mpr ⟨hBlL3, hvBl⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, h2⟩))
      have hd3 : 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card :=
        (card_pair hBl2).symm.le.trans (card_le_card hsub)
      rw [if_neg h1, if_pos h2] at h12
      exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr h2⟩))
    · rw [if_neg h1, if_neg h2] at h12
      have : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∨
             ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 ∨
             ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 3 := by omega
      rcases this with hd | hd | hd
      · exact Or.inl ⟨by omega, hd, h1, h2⟩
      · exact Or.inr (Or.inl ⟨by omega, hd, h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, hd, h1, h2⟩))

lemma k7_singleton_block {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7) (c_last : Fin 7)
    (hc_last_1 : (L3.attach.filter fun X => c3 X = c_last).card = 1) :
    ∃ B_last : Block13, ∃ hBl : B_last ∈ L3,
      c3 ⟨B_last, hBl⟩ = c_last ∧ colorSupp c3 c_last = B_last := by
  obtain ⟨X, hX⟩ := card_eq_one.mp hc_last_1
  have hXm : X ∈ L3.attach.filter fun Y => c3 Y = c_last := by rw [hX]; exact mem_singleton_self X
  have hcX : c3 X = c_last := (mem_filter.mp hXm).2
  refine ⟨X.1, X.2, hcX, ?_⟩
  ext v; simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
  constructor
  · rintro ⟨Y, hYc, hvY⟩
    have hYm : Y ∈ L3.attach.filter fun Z => c3 Z = c_last := mem_filter.mpr ⟨mem_attach _ _, hYc⟩
    rw [hX, mem_singleton] at hYm; exact hYm ▸ hvY
  · intro hvX; exact ⟨X, hcX, hvX⟩

lemma k7_isNon4_of_block3 {L3 : Finset Block13}
    (hge3 : ∀ b ∈ L3, 3 ≤ b.card)
    (b₁ b₂ : Block13) (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle2 : ∀ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card ≤ 2)
    (cAct : Fin 6 → Fin 7) (w : ℕ → ℕ) (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (B : Block13) (hBL3 : B ∈ L3) (hB1 : B ≠ b₁) (hB2 : B ≠ b₂)
    (i : Fin 6) (hcB : c3 ⟨B, hBL3⟩ = cAct i) :
    k7IsNon4 w i.1 = true := by
  let cls := L3.attach.filter fun X => c3 X = cAct i
  have hB3 : B.card = 3 := by have := hge3 B hBL3; have := hb3 B hBL3 hB1 hB2; omega
  have hpw : (cls : Set ↑L3).PairwiseDisjoint (fun X => X.1) := by
    intro A hA B' hB' hne; rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'; exact hc3 A B' hne (nonempty_iff_ne_empty.mpr hne') ((mem_filter.mp hA).2.trans (mem_filter.mp hB').2.symm)
  have hsupp_card : w i.1 = ∑ X ∈ cls, X.1.card := by
    rw [← hw i]; dsimp only [colorSupp, cls]; exact card_biUnion hpw
  have hBmem : (⟨B, hBL3⟩ : ↑L3) ∈ cls := mem_filter.mpr ⟨mem_attach _ _, hcB⟩
  have hle : cls.card ≤ 2 := hle2 (cAct i)
  have hge : 1 ≤ cls.card := card_pos.mpr ⟨_, hBmem⟩
  have hw_ne : w i.1 ≠ 4 ∧ w i.1 ≠ 8 := by
    by_cases h1 : cls.card = 1
    · obtain ⟨Y, hY⟩ := card_eq_one.mp h1
      have hBY : (⟨B, hBL3⟩ : ↑L3) = Y := mem_singleton.mp (hY ▸ hBmem)
      rw [hY, sum_singleton, ← hBY, hB3] at hsupp_card; omega
    · have h2 : cls.card = 2 := by omega
      have her : (cls.erase ⟨B, hBL3⟩).card = 1 := by rw [card_erase_of_mem hBmem, h2]
      obtain ⟨Y, hY⟩ := card_eq_one.mp her
      have hYm : Y ∈ cls.erase ⟨B, hBL3⟩ := by rw [hY]; exact mem_singleton_self Y
      have hYcard : Y.1.card = 3 ∨ Y.1.card = 4 := by
        have hY3 := hge3 Y.1 Y.2
        by_cases e1 : Y.1 = b₁; exact Or.inr (e1 ▸ hb1c)
        by_cases e2 : Y.1 = b₂; exact Or.inr (e2 ▸ hb2c)
        have := hb3 Y.1 Y.2 e1 e2; exact Or.inl (by omega)
      rw [← add_sum_erase _ _ hBmem, hY, sum_singleton, hB3] at hsupp_card
      omega
  dsimp only [k7IsNon4]
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true']
  exact ⟨by cases h : Nat.beq (w i.1) 4; rfl; exact absurd ((Iff.of_eq Nat.beq_eq).mp h) hw_ne.1,
         by cases h : Nat.beq (w i.1) 8; rfl; exact absurd ((Iff.of_eq Nat.beq_eq).mp h) hw_ne.2⟩

lemma k7_forb_set_bij {L3 : Finset Block13}
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7)
    (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (v : Fin 13) :
    let Bv := L3.filter fun b => v ∈ b
    let Fv := Finset.univ.filter fun i : Fin 6 => v ∈ colorSupp c3 (cAct i)
    Fv.card = Bv.card - (if v ∈ colorSupp c3 c_last then 1 else 0) ∧
    (∀ i ∈ Fv, ∃ b ∈ Bv, ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = cAct i) ∧
    (∀ b ∈ Bv, ∀ hb : b ∈ L3, c3 ⟨b, hb⟩ ≠ c_last → ∃ i ∈ Fv, c3 ⟨b, hb⟩ = cAct i) := by
  intro Bv Fv
  have hsurj : ∀ c : Fin 7, c ≠ c_last → ∃ i : Fin 6, cAct i = c := fun c hc => by
    have himg : (Finset.univ.image cAct).card = 6 := by rw [card_image_of_injective _ hcAct_inj, card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image cAct ⊆ Finset.univ.erase c_last := fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact mem_erase.mpr ⟨hcAct_ne i, mem_univ _⟩
    have heq : Finset.univ.image cAct = Finset.univ.erase c_last :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, himg])
    have hm : c ∈ Finset.univ.image cAct := heq.symm ▸ mem_erase.mpr ⟨hc, mem_univ _⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hm; exact ⟨i, hi⟩
  have h1 : ∀ i ∈ Fv, ∃ b ∈ Bv, ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = cAct i := fun i hi => by
    have hm := (mem_filter.mp hi).2
    simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and] at hm
    obtain ⟨X, hXc, hvX⟩ := hm
    exact ⟨X.1, mem_filter.mpr ⟨X.2, hvX⟩, X.2, hXc⟩
  have h2 : ∀ b ∈ Bv, ∀ hb : b ∈ L3, c3 ⟨b, hb⟩ ≠ c_last → ∃ i ∈ Fv, c3 ⟨b, hb⟩ = cAct i := fun b hb hbL3 hne => by
    obtain ⟨i, hi⟩ := hsurj (c3 ⟨b, hbL3⟩) hne
    refine ⟨i, mem_filter.mpr ⟨mem_univ i, ?_⟩, hi.symm⟩
    simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
    exact ⟨⟨b, hbL3⟩, hi.symm, (mem_filter.mp hb).2⟩
  let Bv' : Finset Block13 := Bv.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ ≠ c_last
  have hcard_bij : Fv.card = Bv'.card := by
    refine card_bij (fun i hi => (h1 i hi).choose)
      (fun i hi => by
        obtain ⟨hbBv, hbL3, hc⟩ := (h1 i hi).choose_spec
        exact mem_filter.mpr ⟨hbBv, hbL3, hc.symm ▸ hcAct_ne i⟩)
      (fun i1 h1i i2 h2i heq => by
        obtain ⟨_, hb1, hc1⟩ := (h1 i1 h1i).choose_spec
        obtain ⟨_, hb2, hc2⟩ := (h1 i2 h2i).choose_spec
        have hsub : (⟨(h1 i1 h1i).choose, hb1⟩ : ↑L3) = ⟨(h1 i2 h2i).choose, hb2⟩ := Subtype.ext heq
        exact hcAct_inj (hc1.symm.trans ((congrArg c3 hsub).trans hc2)))
      (fun b hb => by
        have hbBv := (mem_filter.mp hb).1
        obtain ⟨hbL3, hne⟩ := (mem_filter.mp hb).2
        obtain ⟨i, hiFv, hci⟩ := h2 b hbBv hbL3 hne
        refine ⟨i, hiFv, ?_⟩
        obtain ⟨hb'Bv, hb'L3, hci'⟩ := (h1 i hiFv).choose_spec
        by_contra hne_b
        exact hc3 ⟨_, hb'L3⟩ ⟨b, hbL3⟩ (fun h => hne_b (congrArg Subtype.val h))
          ⟨v, mem_inter.mpr ⟨(mem_filter.mp hb'Bv).2, (mem_filter.mp hbBv).2⟩⟩ (hci'.trans hci.symm))
  have hBv'_card : Bv'.card = Bv.card - (if v ∈ colorSupp c3 c_last then 1 else 0) := by
    let BvL := Bv.filter fun b => ¬ (∃ hb : b ∈ L3, c3 ⟨b, hb⟩ ≠ c_last)
    have hpart := card_filter_add_card_filter_not (s := Bv) (p := fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ ≠ c_last)
    have hBvL_card : BvL.card = if v ∈ colorSupp c3 c_last then 1 else 0 := by
      by_cases hv : v ∈ colorSupp c3 c_last
      · rw [if_pos hv]
        simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and] at hv
        obtain ⟨X, hXc, hvX⟩ := hv
        have heq : BvL = {X.1} := by
          ext b; simp only [BvL, mem_filter, mem_singleton]
          constructor
          · rintro ⟨hbBv, hnot⟩
            have hbL3 := (mem_filter.mp hbBv).1
            have hbc : c3 ⟨b, hbL3⟩ = c_last := by by_contra hne; exact hnot ⟨hbL3, hne⟩
            by_contra hne_b
            exact hc3 ⟨b, hbL3⟩ X (fun h => hne_b (congrArg Subtype.val h))
              ⟨v, mem_inter.mpr ⟨(mem_filter.mp hbBv).2, hvX⟩⟩ (hbc.trans hXc.symm)
          · rintro rfl
            exact ⟨mem_filter.mpr ⟨X.2, hvX⟩, fun ⟨_, hne⟩ => hne hXc⟩
        rw [heq, card_singleton]
      · rw [if_neg hv]
        have heq : BvL = ∅ := by
          ext b; simp only [BvL, mem_filter, notMem_empty, iff_false, not_and, not_not]
          intro hbBv
          have hbL3 := (mem_filter.mp hbBv).1
          refine ⟨hbL3, fun hEq => hv ?_⟩
          simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
          exact ⟨⟨b, hbL3⟩, hEq, (mem_filter.mp hbBv).2⟩
        rw [heq, card_empty]
    change Bv'.card + BvL.card = Bv.card at hpart; omega
  exact ⟨hcard_bij.trans hBv'_card, h1, h2⟩

lemma k7_pen_lb_triple (L : Finset Block13)
    (B_last b₁ b₂ : Block13) (hBlL3 : B_last ∈ L.filter fun b => 3 ≤ b.card)
    (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂) (hBl1 : B_last ≠ b₁) (hBl2 : B_last ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (S : Block13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    (B_last ∩ S).card * ((B_last ∩ S).card - 1) +
      (b₁ ∩ S).card * ((b₁ ∩ S).card - 1) +
      (b₂ ∩ S).card * ((b₂ ∩ S).card - 1) ≤
      ∑ b ∈ L3, (b ∩ S).card * ((b ∩ S).card - 1) := by
  intro L3
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hsub : ({B_last, b₁, b₂} : Finset Block13) ⊆ L3 :=
    insert_subset hBlL3 (insert_subset hb1L3 (singleton_subset_iff.mpr hb2L3))
  have hsum3 : ∑ b ∈ ({B_last, b₁, b₂} : Finset Block13), (b ∩ S).card * ((b ∩ S).card - 1) =
      (B_last ∩ S).card * ((B_last ∩ S).card - 1) +
        (b₁ ∩ S).card * ((b₁ ∩ S).card - 1) +
        (b₂ ∩ S).card * ((b₂ ∩ S).card - 1) := by
    rw [sum_insert (by simp [hBl1, hBl2]), sum_pair hb12]; omega
  rw [← hsum3]; exact sum_le_sum_of_subset hsub

lemma k7_sl_weight_bound {L3 : Finset Block13}
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hle5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5)
    (B_last : Block13) (hBl : B_last ∈ L3)
    (reqSl : ℕ) (hreq : reqSl ≤ ((L3.erase B_last).filter fun B => (B_last ∩ B).Nonempty).card) :
    (∑ v ∈ B_last, (5 - (L3.filter fun b => v ∈ b).card)) + reqSl ≤ 4 * B_last.card := by
  have hsum_deg := sum_deg_sub_one_eq_block_deg (L3 := L3) hlin hBl
  have hadd : (∑ v ∈ B_last, (5 - (L3.filter fun b => v ∈ b).card)) +
      (∑ v ∈ B_last, ((L3.filter fun b => v ∈ b).card - 1)) = 4 * B_last.card := by
    rw [← sum_add_distrib]
    have hpt : ∀ v ∈ B_last, (5 - (L3.filter fun b => v ∈ b).card) + ((L3.filter fun b => v ∈ b).card - 1) = 4 := fun v hv => by
      have hge1 : 1 ≤ (L3.filter fun b => v ∈ b).card := card_pos.mpr ⟨B_last, mem_filter.mpr ⟨hBl, hv⟩⟩
      have hle := hle5 v; omega
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
  omega

set_option maxHeartbeats 2000000 in
lemma k7_forb_dem_of_checkDem {L3 : Finset Block13}
    (hge3 : ∀ b ∈ L3, 3 ≤ b.card)
    (b₁ b₂ : Block13) (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle2 : ∀ c : Fin 7, (L3.attach.filter fun X => c3 X = c).card ≤ 2)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7)
    (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (kind D cb1 cb2 : ℕ) (w : ℕ → ℕ) (k4Mask : ℕ → Bool) (M : ℕ → ℕ → ℕ → ℕ)
    (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (hdem : k7CheckDem kind D w k4Mask cb1 cb2 M = true)
    (hcb_b1 : kind = 0 ∨ kind = 1 → ∃ h1 : cb1 < 6, ∃ hb1L3 : b₁ ∈ L3, c3 ⟨b₁, hb1L3⟩ = cAct ⟨cb1, h1⟩)
    (hcb_b2 : (kind = 0 → ∃ h2 : cb2 < 6, ∃ hb2L3 : b₂ ∈ L3, c3 ⟨b₂, hb2L3⟩ = cAct ⟨cb2, h2⟩) ∧
              (kind = 1 → ∃ h1 : cb1 < 6, ∃ hb2L3 : b₂ ∈ L3, c3 ⟨b₂, hb2L3⟩ = cAct ⟨cb1, h1⟩ ∧ cb1 = cb2) ∧
              (kind = 2 → ∃ h1 : cb1 < 6, ∃ hb2L3 : b₂ ∈ L3, c3 ⟨b₂, hb2L3⟩ = cAct ⟨cb1, h1⟩))
    (hcb_k0 : kind = 0 → cb1 = 0 ∧ cb2 = 1)
    (hBl_b1 : kind = 2 → ∃ hb1 : b₁ ∈ L3, c3 ⟨b₁, hb1⟩ = c_last)
    (v : Fin 13) (t : Fin (k7NumT kind))
    (hd3 : (L3.filter fun b => v ∈ b).card = k7TD3 kind t.1)
    (hinSl : (if v ∈ colorSupp c3 c_last then 1 else 0) = k7TInSl kind t.1)
    (hv_b : let fk := k7TFKind kind t.1
      (fk = 0 → v ∉ b₁ ∧ v ∉ b₂ ∨ (kind = 2 ∧ v ∈ b₁ ∧ v ∉ b₂)) ∧
      (fk = 1 → (v ∉ b₁ ∧ v ∉ b₂) ∨ (kind = 2 ∧ v ∈ b₁ ∧ v ∉ b₂)) ∧
      (fk = 2 → v ∉ b₁ ∧ v ∉ b₂) ∧
      (fk = 3 → (kind = 1 ∧ (v ∈ b₁ ∨ v ∈ b₂)) ∨ (kind = 2 ∧ v ∈ b₂)) ∧
      (fk = 4 → (kind = 1 ∧ (v ∈ b₁ ∨ v ∈ b₂) ∧ ¬ (v ∈ b₁ ∧ v ∈ b₂)) ∨ (kind = 2 ∧ v ∈ b₂ ∧ v ∉ b₁)) ∧
      (fk = 5 → kind = 0 ∧ v ∈ b₁ ∧ v ∉ b₂) ∧
      (fk = 6 → kind = 0 ∧ v ∈ b₂ ∧ v ∉ b₁) ∧
      (fk = 7 → kind = 0 ∧ v ∈ b₁ ∧ v ∉ b₂) ∧
      (fk = 8 → kind = 0 ∧ v ∈ b₂ ∧ v ∉ b₁)) :
    ∃ f1 f2 : ℕ, (f1 < 6 → f2 < 6 → f1 ≠ f2) ∧
      (∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i.1 = f1 ∨ i.1 = f2) ∧
      (k7TActive M t.1 = true →
        k7DemRow D w k4Mask M t.1 (k7TD2 kind t.1) (k7TD3 kind t.1) (k7TInSl kind t.1) (k7TNd kind t.1) f1 f2 = true) := by
  let Fv := Finset.univ.filter fun i : Fin 6 => v ∈ colorSupp c3 (cAct i)
  obtain ⟨hFv_card, hFv_toB, hB_toFv⟩ := k7_forb_set_bij c3 hc3 c_last cAct hcAct_inj hcAct_ne v
  rw [hd3, hinSl] at hFv_card
  have hdem_t := (allN_true_iff _ _).mp hdem t.1 t.2
  have hnon4_of_not12 : ∀ i ∈ Fv, v ∉ b₁ → v ∉ b₂ → k7IsNon4 w i.1 = true := fun i hi hv1 hv2 => by
    obtain ⟨b, hbBv, hbL3, hcb⟩ := hFv_toB i hi
    have hvb := (mem_filter.mp hbBv).2
    exact k7_isNon4_of_block3 hge3 b₁ b₂ hb1c hb2c hb3 c3 hc3 hle2 cAct w hw b hbL3
      (fun h => hv1 (h ▸ hvb)) (fun h => hv2 (h ▸ hvb)) i hcb
  have hnon4_of_k2_not2 : ∀ i ∈ Fv, kind = 2 → v ∉ b₂ → k7IsNon4 w i.1 = true := fun i hi hk2 hv2 => by
    obtain ⟨b, hbBv, hbL3, hcb⟩ := hFv_toB i hi
    have hvb := (mem_filter.mp hbBv).2
    have hne1 : b ≠ b₁ := by
      intro heq
      obtain ⟨hb1L3, hc1⟩ := hBl_b1 hk2
      have hsub : (⟨b, hbL3⟩ : ↑L3) = ⟨b₁, hb1L3⟩ := Subtype.ext heq
      exact hcAct_ne i (hcb.symm.trans ((congrArg c3 hsub).trans hc1))
    exact k7_isNon4_of_block3 hge3 b₁ b₂ hb1c hb2c hb3 c3 hc3 hle2 cAct w hw b hbL3 hne1
      (fun h => hv2 (h ▸ hvb)) i hcb
  have hnon4_of_ne_cb : ∀ (i cb : Fin 6), i ∈ Fv → i ≠ cb →
      (v ∈ b₁ → ∃ hb1 : b₁ ∈ L3, c3 ⟨b₁, hb1⟩ = cAct cb ∨ c3 ⟨b₁, hb1⟩ = c_last) →
      (v ∈ b₂ → ∃ hb2 : b₂ ∈ L3, c3 ⟨b₂, hb2⟩ = cAct cb) →
      k7IsNon4 w i.1 = true := fun i cb hi hne h1c h2c => by
    obtain ⟨b, hbBv, hbL3, hcb⟩ := hFv_toB i hi
    have hvb := (mem_filter.mp hbBv).2
    have hne1 : b ≠ b₁ := fun h => by
      subst h; obtain ⟨_, hc1 | hc1⟩ := h1c hvb
      · exact hne (hcAct_inj (hcb.symm.trans hc1))
      · exact hcAct_ne i (hcb.symm.trans hc1)
    have hne2 : b ≠ b₂ := fun h => by
      subst h; obtain ⟨_, hc2⟩ := h2c hvb
      exact hne (hcAct_inj (hcb.symm.trans hc2))
    exact k7_isNon4_of_block3 hge3 b₁ b₂ hb1c hb2c hb3 c3 hc3 hle2 cAct w hw b hbL3 hne1 hne2 i hcb
  have hfv_card_val : Fv.card = match k7TFKind kind t.1 with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | 6 => 1 | 7 => 2 | _ => 2 := by
    rw [hFv_card]
    dsimp only [k7TD3, k7TInSl, k7TFKind]
    by_cases hk0 : Nat.beq kind 0 = true
    · simp only [hk0, ↓reduceIte]
      have hnum : k7NumT kind = 15 := by dsimp only [k7NumT]; rw [if_pos hk0]
      have ht : t.1 < 15 := hnum ▸ t.2
      interval_cases h : t.1 <;> rfl
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      by_cases hk1 : Nat.beq kind 1 = true
      · simp only [hk1, ↓reduceIte]
        have hnum : k7NumT kind = 12 := by dsimp only [k7NumT]; rw [if_neg hk0, if_pos hk1]
        have ht : t.1 < 12 := hnum ▸ t.2
        interval_cases h : t.1 <;> rfl
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
        have hnum : k7NumT kind = 11 := by dsimp only [k7NumT]; rw [if_neg hk0, if_neg hk1]
        have ht : t.1 < 11 := hnum ▸ t.2
        interval_cases h : t.1 <;> rfl
  have hfk_lt : k7TFKind kind t.1 ≤ 8 := by
    dsimp only [k7TFKind]
    by_cases hk0 : Nat.beq kind 0 = true
    · simp only [hk0, ↓reduceIte]
      have hnum : k7NumT kind = 15 := by dsimp only [k7NumT]; rw [if_pos hk0]
      have ht : t.1 < 15 := hnum ▸ t.2
      interval_cases h : t.1 <;> decide
    · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
      by_cases hk1 : Nat.beq kind 1 = true
      · simp only [hk1, ↓reduceIte]
        have hnum : k7NumT kind = 12 := by dsimp only [k7NumT]; rw [if_neg hk0, if_pos hk1]
        have ht : t.1 < 12 := hnum ▸ t.2
        interval_cases h : t.1 <;> decide
      · simp only [hk1, Bool.false_eq_true, ↓reduceIte]
        have hnum : k7NumT kind = 11 := by dsimp only [k7NumT]; rw [if_neg hk0, if_neg hk1]
        have ht : t.1 < 11 := hnum ▸ t.2
        interval_cases h : t.1 <;> decide
  generalize hfk : k7TFKind kind t.1 = fk at hfv_card_val hfk_lt hv_b
  have hdem_act : k7TActive M t.1 = true →
      (let chk := k7DemRow D w k4Mask M t.1 (k7TD2 kind t.1) (k7TD3 kind t.1) (k7TInSl kind t.1) (k7TNd kind t.1)
       if Nat.beq fk 0 then chk 6 6
       else if Nat.beq fk 1 then allN 6 fun c => if k7IsNon4 w c then chk c 6 else true
       else if Nat.beq fk 2 then allN 6 fun c1 => if !k7IsNon4 w c1 then true else
         allN 6 fun c2 => if Nat.ble c2 c1 || !k7IsNon4 w c2 then true else chk c1 c2
       else if Nat.beq fk 3 then allN 6 fun c => if k7IsCb cb1 cb2 c then chk c 6 else true
       else if Nat.beq fk 4 then allN 6 fun cb => if !k7IsCb cb1 cb2 cb then true else
         allN 6 fun c => if Nat.beq c cb || !k7IsNon4 w c then true else chk cb c
       else if Nat.beq fk 5 then chk 0 6
       else if Nat.beq fk 6 then chk 1 6
       else if Nat.beq fk 7 then allN 6 fun c => if Nat.beq c 0 || !k7IsNon4 w c then true else chk 0 c
       else allN 6 fun c => if Nat.beq c 1 || !k7IsNon4 w c then true else chk 1 c) = true := fun hact => by
    dsimp only at hdem_t; rw [hact, hfk] at hdem_t; exact hdem_t
  interval_cases fk
  ·
    have hempty : Fv = ∅ := card_eq_zero.mp hfv_card_val
    refine ⟨6, 6, fun h => by omega, fun i => by
      have hi : i ∉ Fv := hempty ▸ notMem_empty i
      simp only [Fv, mem_filter, mem_univ, true_and] at hi
      exact ⟨fun h => absurd h hi, fun h => by rcases h with h | h <;> omega⟩,
      fun hact => by simpa using hdem_act hact⟩
  ·
    obtain ⟨i0, hi0⟩ := card_eq_one.mp hfv_card_val
    have hi0m : i0 ∈ Fv := by rw [hi0]; exact mem_singleton_self i0
    have hn4 : k7IsNon4 w i0.1 = true := by
      rcases hv_b.2.1 rfl with ⟨h1, h2⟩ | ⟨hk2, _, h2⟩
      · exact hnon4_of_not12 i0 hi0m h1 h2
      · exact hnon4_of_k2_not2 i0 hi0m hk2 h2
    refine ⟨i0.1, 6, fun _ h => by omega, fun i => by
      constructor
      · intro hv
        have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hi0, mem_singleton] at hm; exact Or.inl (congrArg Fin.val hm)
      · rintro (heq | h6)
        · rw [Fin.ext heq]; exact (mem_filter.mp hi0m).2
        · have := i.2; omega,
      fun hact => by
        have h := hdem_act hact; simp only [Nat.beq_eq, ↓reduceIte] at h
        have h' := (allN_true_iff _ _).mp h i0.1 i0.2
        rw [if_pos hn4] at h'; exact h'⟩
  ·
    obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hfv_card_val
    obtain ⟨i1, i2, hlt, hp2⟩ : ∃ i1 i2 : Fin 6, i1.1 < i2.1 ∧ Fv = {i1, i2} := by
      by_cases h : a.1 < b.1
      · exact ⟨a, b, h, hpair⟩
      · exact ⟨b, a, by omega, by rw [hpair, pair_comm]⟩
    have hm1 : i1 ∈ Fv := by rw [hp2]; exact mem_insert_self _ _
    have hm2 : i2 ∈ Fv := by rw [hp2]; exact mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨hv1, hv2⟩ := hv_b.2.2.1 rfl
    have hn1 := hnon4_of_not12 i1 hm1 hv1 hv2
    have hn2 := hnon4_of_not12 i2 hm2 hv1 hv2
    refine ⟨i1.1, i2.1, fun _ _ => by omega, fun i => by
      constructor
      · intro hv
        have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hp2, mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      · rintro (h1 | h2)
        · rw [Fin.ext h1]; exact (mem_filter.mp hm1).2
        · rw [Fin.ext h2]; exact (mem_filter.mp hm2).2,
      fun hact => by
        have h := hdem_act hact; simp only [Nat.beq_eq, ↓reduceIte] at h
        have h1 := (allN_true_iff _ _).mp h i1.1 i1.2
        rw [hn1, Bool.not_true, if_neg Bool.false_ne_true] at h1
        have h2 := (allN_true_iff _ _).mp h1 i2.1 i2.2
        have hble : Nat.ble i2.1 i1.1 = false := by cases hb : Nat.ble i2.1 i1.1; rfl; have := Nat.le_of_ble_eq_true hb; omega
        rw [hble, hn2, Bool.not_true, Bool.or_self, if_neg Bool.false_ne_true] at h2
        exact h2⟩
  ·
    obtain ⟨hcb1_lt, hcb1_mem⟩ : ∃ h1 : cb1 < 6, (⟨cb1, h1⟩ : Fin 6) ∈ Fv := by
      rcases hv_b.2.2.2.1 rfl with ⟨hk1, h1 | h2⟩ | ⟨hk2, h2⟩
      · obtain ⟨h1lt, hb1L3, hc1⟩ := hcb_b1 (Or.inr hk1)
        refine ⟨h1lt, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]; exact ⟨⟨b₁, hb1L3⟩, hc1, h1⟩
      · obtain ⟨h1lt, hb2L3, hc2, _⟩ := hcb_b2.2.1 hk1
        refine ⟨h1lt, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]; exact ⟨⟨b₂, hb2L3⟩, hc2, h2⟩
      · obtain ⟨h1lt, hb2L3, hc2⟩ := hcb_b2.2.2 hk2
        refine ⟨h1lt, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]; exact ⟨⟨b₂, hb2L3⟩, hc2, h2⟩
    have hsing : Fv = {⟨cb1, hcb1_lt⟩} := by
      obtain ⟨x, hx⟩ := card_eq_one.mp hfv_card_val
      have : (⟨cb1, hcb1_lt⟩ : Fin 6) = x := mem_singleton.mp (hx ▸ hcb1_mem)
      rw [hx, this]
    refine ⟨cb1, 6, fun _ h => by omega, fun i => by
      constructor
      · intro hv; have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hsing, mem_singleton] at hm; exact Or.inl (congrArg Fin.val hm)
      · rintro (heq | h6)
        · rw [show i = ⟨cb1, hcb1_lt⟩ from Fin.ext heq]; exact (mem_filter.mp hcb1_mem).2
        · have := i.2; omega,
      fun hact => by
        have h := hdem_act hact; simp only [Nat.beq_eq, ↓reduceIte] at h
        have h' := (allN_true_iff _ _).mp h cb1 hcb1_lt
        have hiscb : k7IsCb cb1 cb2 cb1 = true := by simp [k7IsCb]
        rw [if_pos hiscb] at h'; exact h'⟩
  ·
    obtain ⟨hcb1_lt, hcb1_mem, h1c, h2c⟩ : ∃ h1 : cb1 < 6, (⟨cb1, h1⟩ : Fin 6) ∈ Fv ∧
        (v ∈ b₁ → ∃ hb1 : b₁ ∈ L3, c3 ⟨b₁, hb1⟩ = cAct ⟨cb1, h1⟩ ∨ c3 ⟨b₁, hb1⟩ = c_last) ∧
        (v ∈ b₂ → ∃ hb2 : b₂ ∈ L3, c3 ⟨b₂, hb2⟩ = cAct ⟨cb1, h1⟩) := by
      rcases hv_b.2.2.2.2.1 rfl with ⟨hk1, h12, _⟩ | ⟨hk2, h2, h1⟩
      · obtain ⟨h1lt, hb1L3, hc1⟩ := hcb_b1 (Or.inr hk1)
        obtain ⟨_, hb2L3, hc2, _⟩ := hcb_b2.2.1 hk1
        refine ⟨h1lt, mem_filter.mpr ⟨mem_univ _, ?_⟩, fun _ => ⟨hb1L3, Or.inl hc1⟩, fun _ => ⟨hb2L3, hc2⟩⟩
        simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
        rcases h12 with h1 | h2; exact ⟨⟨b₁, hb1L3⟩, hc1, h1⟩; exact ⟨⟨b₂, hb2L3⟩, hc2, h2⟩
      · obtain ⟨h1lt, hb2L3, hc2⟩ := hcb_b2.2.2 hk2
        refine ⟨h1lt, mem_filter.mpr ⟨mem_univ _, ?_⟩, fun hv1 => absurd hv1 h1, fun _ => ⟨hb2L3, hc2⟩⟩
        simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
        exact ⟨⟨b₂, hb2L3⟩, hc2, h2⟩
    have her : (Fv.erase ⟨cb1, hcb1_lt⟩).card = 1 := by rw [card_erase_of_mem hcb1_mem, hfv_card_val]; rfl
    obtain ⟨i0, hi0⟩ := card_eq_one.mp her
    have hi0er : i0 ∈ Fv.erase ⟨cb1, hcb1_lt⟩ := by rw [hi0]; exact mem_singleton_self i0
    have hi0ne : i0 ≠ ⟨cb1, hcb1_lt⟩ := (mem_erase.mp hi0er).1
    have hi0m : i0 ∈ Fv := (mem_erase.mp hi0er).2
    have hn4 := hnon4_of_ne_cb i0 ⟨cb1, hcb1_lt⟩ hi0m hi0ne h1c h2c
    have hpair : Fv = {⟨cb1, hcb1_lt⟩, i0} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; by_cases h : x = ⟨cb1, hcb1_lt⟩; exact Or.inl h
        exact Or.inr (mem_singleton.mp (hi0 ▸ mem_erase.mpr ⟨h, hx⟩))
      · rintro (rfl | rfl); exact hcb1_mem; exact hi0m
    refine ⟨cb1, i0.1, fun _ _ h => hi0ne (Fin.ext h.symm), fun i => by
      constructor
      · intro hv; have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hpair, mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      · rintro (h1 | h2)
        · rw [show i = ⟨cb1, hcb1_lt⟩ from Fin.ext h1]; exact (mem_filter.mp hcb1_mem).2
        · rw [show i = i0 from Fin.ext h2]; exact (mem_filter.mp hi0m).2,
      fun hact => by
        have h := hdem_act hact; simp only [Nat.beq_eq, ↓reduceIte] at h
        have h1 := (allN_true_iff _ _).mp h cb1 hcb1_lt
        have hiscb : k7IsCb cb1 cb2 cb1 = true := by simp [k7IsCb]
        rw [hiscb, Bool.not_true, if_neg Bool.false_ne_true] at h1
        have h2 := (allN_true_iff _ _).mp h1 i0.1 i0.2
        have hneq : Nat.beq i0.1 cb1 = false := by cases hb : Nat.beq i0.1 cb1; rfl; exact absurd (Fin.ext ((Iff.of_eq Nat.beq_eq).mp hb)) hi0ne
        rw [hneq, hn4, Bool.not_true, Bool.or_self, if_neg Bool.false_ne_true] at h2
        exact h2⟩
  ·
    obtain ⟨hk0, hv1, _⟩ := hv_b.2.2.2.2.2.1 rfl
    obtain ⟨hcb1_0, _⟩ := hcb_k0 hk0
    obtain ⟨h1lt, hb1L3, hc1⟩ := hcb_b1 (Or.inl hk0)
    have h0m : (0 : Fin 6) ∈ Fv := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨⟨b₁, hb1L3⟩, by rw [hc1]; congr 1; exact Fin.ext hcb1_0, hv1⟩
    have hsing : Fv = {0} := by
      obtain ⟨x, hx⟩ := card_eq_one.mp hfv_card_val
      have : (0 : Fin 6) = x := mem_singleton.mp (hx ▸ h0m)
      rw [hx, this]
    refine ⟨0, 6, fun _ h => by omega, fun i => by
      constructor
      · intro hv; have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hsing, mem_singleton] at hm; exact Or.inl (congrArg Fin.val hm)
      · rintro (heq | h6)
        · rw [show i = 0 from Fin.ext heq]; exact (mem_filter.mp h0m).2
        · have := i.2; omega,
      fun hact => by have h := hdem_act hact; simpa using h⟩
  ·
    obtain ⟨hk0, hv2, _⟩ := hv_b.2.2.2.2.2.2.1 rfl
    obtain ⟨_, hcb2_1⟩ := hcb_k0 hk0
    obtain ⟨h2lt, hb2L3, hc2⟩ := hcb_b2.1 hk0
    have h1m : (1 : Fin 6) ∈ Fv := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨⟨b₂, hb2L3⟩, by rw [hc2]; congr 1; exact Fin.ext hcb2_1, hv2⟩
    have hsing : Fv = {1} := by
      obtain ⟨x, hx⟩ := card_eq_one.mp hfv_card_val
      have : (1 : Fin 6) = x := mem_singleton.mp (hx ▸ h1m)
      rw [hx, this]
    refine ⟨1, 6, fun _ h => by omega, fun i => by
      constructor
      · intro hv; have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hsing, mem_singleton] at hm; exact Or.inl (congrArg Fin.val hm)
      · rintro (heq | h6)
        · rw [show i = 1 from Fin.ext heq]; exact (mem_filter.mp h1m).2
        · have := i.2; omega,
      fun hact => by have h := hdem_act hact; simpa using h⟩
  ·
    obtain ⟨hk0, hv1, hv2⟩ := hv_b.2.2.2.2.2.2.2.1 rfl
    obtain ⟨hcb1_0, _⟩ := hcb_k0 hk0
    obtain ⟨h1lt, hb1L3, hc1⟩ := hcb_b1 (Or.inl hk0)
    have hc1' : c3 ⟨b₁, hb1L3⟩ = cAct 0 := by rw [hc1]; congr 1; exact Fin.ext hcb1_0
    have h0m : (0 : Fin 6) ∈ Fv := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨⟨b₁, hb1L3⟩, hc1', hv1⟩
    have her : (Fv.erase 0).card = 1 := by rw [card_erase_of_mem h0m, hfv_card_val]; rfl
    obtain ⟨i0, hi0⟩ := card_eq_one.mp her
    have hi0er : i0 ∈ Fv.erase 0 := by rw [hi0]; exact mem_singleton_self i0
    have hi0ne : i0 ≠ 0 := (mem_erase.mp hi0er).1
    have hi0m : i0 ∈ Fv := (mem_erase.mp hi0er).2
    have hn4 := hnon4_of_ne_cb i0 0 hi0m hi0ne (fun _ => ⟨hb1L3, Or.inl hc1'⟩) (fun h => absurd h hv2)
    have hpair : Fv = {0, i0} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; by_cases h : x = 0; exact Or.inl h
        exact Or.inr (mem_singleton.mp (hi0 ▸ mem_erase.mpr ⟨h, hx⟩))
      · rintro (rfl | rfl); exact h0m; exact hi0m
    refine ⟨0, i0.1, fun _ _ h => hi0ne (Fin.ext h.symm), fun i => by
      constructor
      · intro hv; have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hpair, mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      · rintro (h1 | h2)
        · rw [show i = 0 from Fin.ext h1]; exact (mem_filter.mp h0m).2
        · rw [show i = i0 from Fin.ext h2]; exact (mem_filter.mp hi0m).2,
      fun hact => by
        have h := hdem_act hact; simp only [Nat.beq_eq, ↓reduceIte] at h
        have h1 := (allN_true_iff _ _).mp h i0.1 i0.2
        have hneq : Nat.beq i0.1 0 = false := by cases hb : Nat.beq i0.1 0; rfl; exact absurd (Fin.ext ((Iff.of_eq Nat.beq_eq).mp hb)) hi0ne
        rw [hneq, hn4, Bool.not_true, Bool.or_self, if_neg Bool.false_ne_true] at h1
        exact h1⟩
  ·
    obtain ⟨hk0, hv2, hv1⟩ := hv_b.2.2.2.2.2.2.2.2 rfl
    obtain ⟨_, hcb2_1⟩ := hcb_k0 hk0
    obtain ⟨h2lt, hb2L3, hc2⟩ := hcb_b2.1 hk0
    have hc2' : c3 ⟨b₂, hb2L3⟩ = cAct 1 := by rw [hc2]; congr 1; exact Fin.ext hcb2_1
    have h1m : (1 : Fin 6) ∈ Fv := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨⟨b₂, hb2L3⟩, hc2', hv2⟩
    have her : (Fv.erase 1).card = 1 := by rw [card_erase_of_mem h1m, hfv_card_val]; rfl
    obtain ⟨i0, hi0⟩ := card_eq_one.mp her
    have hi0er : i0 ∈ Fv.erase 1 := by rw [hi0]; exact mem_singleton_self i0
    have hi0ne : i0 ≠ 1 := (mem_erase.mp hi0er).1
    have hi0m : i0 ∈ Fv := (mem_erase.mp hi0er).2
    have hn4 := hnon4_of_ne_cb i0 1 hi0m hi0ne (fun h => absurd h hv1) (fun _ => ⟨hb2L3, hc2'⟩)
    have hpair : Fv = {1, i0} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; by_cases h : x = 1; exact Or.inl h
        exact Or.inr (mem_singleton.mp (hi0 ▸ mem_erase.mpr ⟨h, hx⟩))
      · rintro (rfl | rfl); exact h1m; exact hi0m
    refine ⟨1, i0.1, fun _ _ h => hi0ne (Fin.ext h.symm), fun i => by
      constructor
      · intro hv; have hm : i ∈ Fv := mem_filter.mpr ⟨mem_univ i, hv⟩
        rw [hpair, mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
      · rintro (h1 | h2)
        · rw [show i = 1 from Fin.ext h1]; exact (mem_filter.mp h1m).2
        · rw [show i = i0 from Fin.ext h2]; exact (mem_filter.mp hi0m).2,
      fun hact => by
        have h := hdem_act hact; simp only [Nat.beq_eq, ↓reduceIte] at h
        have h1 := (allN_true_iff _ _).mp h i0.1 i0.2
        have hneq : Nat.beq i0.1 1 = false := by cases hb : Nat.beq i0.1 1; rfl; exact absurd (Fin.ext ((Iff.of_eq Nat.beq_eq).mp hb)) hi0ne
        rw [hneq, hn4, Bool.not_true, Bool.or_self, if_neg Bool.false_ne_true] at h1
        exact h1⟩

lemma dotNat_eq_sum_T {m : ℕ} (a : List ℕ) (hlen : a.length ≤ m)
    (T : Block13) (vType : Fin 13 → Fin m) (n : ℕ → ℕ)
    (hn : ∀ t : Fin m, (T.filter fun v => vType v = t).card = n t.1) :
    dotNat a n = ∑ v ∈ T, a.getD (vType v).1 0 := by
  have h1 : ∀ (k : ℕ) (xs : List ℕ), k + xs.length ≤ m →
      dotNatAux k xs n = ∑ i : Fin xs.length, xs.getD i.1 0 * n (k + i.1) := by
    intro k xs
    induction xs generalizing k with
    | nil => intro _; simp [dotNatAux]
    | cons x xs ih =>
      intro hkl
      simp only [dotNatAux, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero]
      have h0 : (x :: xs).getD 0 0 = x := rfl
      have hs : ∀ i : Fin xs.length, (x :: xs).getD (i.1 + 1) 0 = xs.getD i.1 0 := fun _ => rfl
      rw [h0, ih (k + 1) (by simp at hkl; omega)]
      simp only [Nat.add_eq, Nat.mul_eq]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [hs i, show k + (i.1 + 1) = k + 1 + i.1 by omega]
  rw [dotNat, h1 0 a (by simpa using hlen)]
  have hsum_m : (∑ i : Fin a.length, a.getD i.1 0 * n (0 + i.1)) = ∑ t : Fin m, a.getD t.1 0 * n t.1 := by
    rw [← sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) (fun t : Fin m => t.1 < a.length)]
    have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin m => ¬ t.1 < a.length), a.getD t.1 0 * n t.1 = 0 :=
      sum_eq_zero fun t ht => by
        have hge : a.length ≤ t.1 := by have := (mem_filter.mp ht).2; omega
        have : a.getD t.1 0 = 0 := by simp [List.getD, List.getElem?_eq_none hge]
        rw [this, zero_mul]
    rw [h0, add_zero]
    exact sum_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hlen⟩)
      (fun i _ => mem_filter.mpr ⟨mem_univ _, i.2⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun t ht => ⟨⟨t.1, (mem_filter.mp ht).2⟩, mem_univ _, Fin.ext rfl⟩)
      (fun i _ => by simp)
  rw [hsum_m]
  have hpart : ∑ v ∈ T, a.getD (vType v).1 0 =
      ∑ t : Fin m, ∑ v ∈ T.filter (fun v => vType v = t), a.getD (vType v).1 0 := by
    rw [← sum_biUnion]
    · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
    · intro x _ y _ hxy; exact disjoint_left.mpr fun v h1' h2' =>
        hxy ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2').2)
  rw [hpart]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2]), sum_const, smul_eq_mul, hn t, Nat.mul_comm]

set_option maxHeartbeats 2000000 in
lemma k7_quad_common_of_sets (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hle2 : ∀ c : Fin 7, ((L.filter fun b => 3 ≤ b.card).attach.filter fun X => c3 X = c).card ≤ 2)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7)
    (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (B_last : Block13) (hBlL3 : B_last ∈ L.filter fun b => 3 ≤ b.card)
    (kind L3n outCap minOutD3 : ℕ) (n : ℕ → ℕ)
    (hL3_eq : (L.filter fun b => 3 ≤ b.card).card = L3n)
    (houtCap_ge : (if Disjoint b₁ b₂ then 5 else 6) ≤ outCap)
    (hminOut_le : minOutD3 ≤ (L3n - 2) + (Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (cAct i)).card = 7).card)
    (S7 S8 OutT : Block13)
    (hS7_d2 : ∀ v : Fin 13, v ∉ S7 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 6)
    (hS8_d2 : ∀ v : Fin 13, v ∉ S8 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (hOutT_sub : OutT ⊆ Finset.univ \ (b₁ ∪ b₂))
    (hT7 : dotNat (k7VecT7 kind) n = S7.card)
    (hD3_7 : dotNat (k7VecD3_7 kind) n = ∑ v ∈ S7, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (hD4_7 : dotNat (k7VecD4_7 kind) n = ∑ v ∈ S7, ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card)
    (hT8 : dotNat (k7VecT8 kind) n = S8.card)
    (hD3_8 : dotNat (k7VecD3_8 kind) n = ∑ v ∈ S8, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (hD4_8 : dotNat (k7VecD4_8 kind) n = ∑ v ∈ S8, ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card)
    (hOT : dotNat (k7VecOutT kind) n = OutT.card)
    (hO3 : dotNat (k7VecOut3 kind) n = ∑ v ∈ OutT, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card)
    (hpen7 : ∀ k1 k2 k3 : ℕ, let (pVec, pC) := k7Pen7Tan kind k1 k2 k3
      dotNat pVec n ≤ (∑ b ∈ L.filter fun b => 3 ≤ b.card, (b ∩ S7).card * ((b ∩ S7).card - 1)) + pC)
    (hpen8 : ∀ k1 k2 k3 : ℕ, let (pVec, pC) := k7Pen8Tan kind k1 k2 k3
      dotNat pVec n ≤ (∑ b ∈ L.filter fun b => 3 ≤ b.card, (b ∩ S8).card * ((b ∩ S8).card - 1)) + pC) :
    QuadOk kind L3n outCap minOutD3 n ∧
    (∀ r ∈ ([ ⟨k7VecT7 kind, [], 13, 0⟩,
              ⟨k7VecD3_7 kind, [], Nat.add (Nat.mul 3 L3n) 2, 0⟩,
              ⟨k7VecD4_7 kind, [], 8, 0⟩,
              ⟨nVecAdd (nVecScale 2 (k7VecD3_7 kind)) (k7VecD4_7 kind), nVecScale 6 (k7VecT7 kind), Nat.mul 6 L3n, 66⟩,
              ⟨nVecScale 5 (k7VecT7 kind), k7VecD3_7 kind, 63, Nat.mul 3 L3n⟩,
              ⟨k7VecT7 kind, k7VecD4_7 kind, 6, 0⟩,
              ⟨nVecAdd (nVecScale 2 (k7VecD3_8 kind)) (k7VecD4_8 kind), nVecScale 5 (k7VecT8 kind), Nat.mul 6 L3n, 53⟩,
              ⟨nVecScale 5 (k7VecT8 kind), k7VecD3_8 kind, 63, Nat.mul 3 L3n⟩,
              ⟨k7VecT8 kind, k7VecD4_8 kind, 6, 0⟩,
              ⟨k7VecOutT kind, [], outCap, 0⟩,
              ⟨nVecScale 5 (k7VecOutT kind), k7VecOut3 kind, Nat.mul 5 outCap, minOutD3⟩ ] : List NRow),
      r.pos.length ≤ k7NumT kind ∧ r.neg.length ≤ k7NumT kind ∧
      dotNat r.pos n + r.rNeg ≤ dotNat r.neg n + r.rPos) := by
  have hH7_c : (Finset.univ \ S7).card = 13 - S7.card := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]
  have hH8_c : (Finset.univ \ S8).card = 13 - S8.card := by
    rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]
  have hS7_le13 : S7.card ≤ 13 := (card_le_univ S7).trans_eq (Fintype.card_fin 13)
  have hS8_le13 : S8.card ≤ 13 := (card_le_univ S8).trans_eq (Fintype.card_fin 13)
  have hb7 := k7_H_bounds L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 S7 6 hS7_d2
  have hb8 := k7_H_bounds L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 S8 7 hS8_d2
  have hp7 := k7_strengthened_pair_count L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 S7
  have hp8 := k7_strengthened_pair_count L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 S8
  have ho := k7_out_d3_bounds L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5 c3 hc3 hle2 c_last cAct hcAct_inj hcAct_ne OutT hOutT_sub
  dsimp only at hb7 hb8 hp7 hp8 ho
  rw [hL3_eq, hH7_c] at hb7 hp7
  rw [hL3_eq, hH8_c] at hb8 hp8
  rw [hL3_eq] at ho
  have hsum7 : ∑ v ∈ S7, (2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) =
      2 * dotNat (k7VecD3_7 kind) n + dotNat (k7VecD4_7 kind) n := by
    rw [sum_add_distrib, ← mul_sum, hD3_7, hD4_7]
  have hsum8 : ∑ v ∈ S8, (2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) =
      2 * dotNat (k7VecD3_8 kind) n + dotNat (k7VecD4_8 kind) n := by
    rw [sum_add_distrib, ← mul_sum, hD3_8, hD4_8]
  rw [hsum7] at hp7; rw [hsum8] at hp8
  have hOH_mono : ((if Disjoint b₁ b₂ then 5 else 6) - OutT.card) *
      ((if Disjoint b₁ b₂ then 5 else 6) - OutT.card - 1) ≤ (outCap - OutT.card) * (outCap - OutT.card - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hQuad : QuadOk kind L3n outCap minOutD3 n :=
    { hT7_le := hT7.symm ▸ hS7_le13
      hT8_le := hT8.symm ▸ hS8_le13
      houtT_le := hOT.symm ▸ ho.2.1.trans houtCap_ge
      hH7_deg := by rw [hT7, hD3_7]; omega
      hH7_pair := fun k1 k2 k3 => by
        have hpk := hpen7 k1 k2 k3; dsimp only at hpk ⊢
        rw [hT7]; omega
      hH8_deg := by rw [hT8, hD3_8]; omega
      hH8_pair := fun k1 k2 k3 => by
        have hpk := hpen8 k1 k2 k3; dsimp only at hpk ⊢
        rw [hT8]; omega
      hOH_deg := by rw [hOT, hO3]; omega }
  have hlens : (k7VecT7 kind).length = k7NumT kind ∧ (k7VecD3_7 kind).length = k7NumT kind ∧
      (k7VecD4_7 kind).length = k7NumT kind ∧ (k7VecT8 kind).length = k7NumT kind ∧
      (k7VecD3_8 kind).length = k7NumT kind ∧ (k7VecD4_8 kind).length = k7NumT kind ∧
      (k7VecOutT kind).length = k7NumT kind ∧ (k7VecOut3 kind).length = k7NumT kind := by
    dsimp only [k7VecT7, k7VecD3_7, k7VecD4_7, k7VecT8, k7VecD3_8, k7VecD4_8, k7VecOutT, k7VecOut3, k7NumT]
    by_cases h0 : Nat.beq kind 0 = true
    · simp [h0]
    · by_cases h1 : Nat.beq kind 1 = true <;> simp [h0, h1]
  refine ⟨hQuad, fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hlens.1.le, by simp, by change dotNat _ n + 0 ≤ 0 + 13; rw [hT7]; omega⟩
  · exact ⟨hlens.2.1.le, by simp, by change dotNat _ n + 0 ≤ 0 + (3 * L3n + 2); rw [hD3_7]; omega⟩
  · exact ⟨hlens.2.2.1.le, by simp, by change dotNat _ n + 0 ≤ 0 + 8; rw [hD4_7]; omega⟩
  · refine ⟨by rw [nVecAdd_len, nVecScale_len, hlens.2.1, hlens.2.2.1]; simp, by rw [nVecScale_len, hlens.1], ?_⟩
    simp only [dotNat_add, dotNat_scale]; change 2 * dotNat _ n + dotNat _ n + 66 ≤ 6 * dotNat _ n + 6 * L3n
    rw [hT7, hD3_7, hD4_7]; omega
  · refine ⟨by rw [nVecScale_len, hlens.1], hlens.2.1.le, ?_⟩
    simp only [dotNat_scale]; change 5 * dotNat _ n + 3 * L3n ≤ dotNat _ n + 63
    rw [hT7, hD3_7]; omega
  · refine ⟨hlens.1.le, hlens.2.2.1.le, ?_⟩
    change dotNat _ n + 0 ≤ dotNat _ n + 6; rw [hT7, hD4_7]; omega
  · refine ⟨by rw [nVecAdd_len, nVecScale_len, hlens.2.2.2.2.1, hlens.2.2.2.2.2.1]; simp, by rw [nVecScale_len, hlens.2.2.2.1], ?_⟩
    simp only [dotNat_add, dotNat_scale]; change 2 * dotNat _ n + dotNat _ n + 53 ≤ 5 * dotNat _ n + 6 * L3n
    rw [hT8, hD3_8, hD4_8]; omega
  · refine ⟨by rw [nVecScale_len, hlens.2.2.2.1], hlens.2.2.2.2.1.le, ?_⟩
    simp only [dotNat_scale]; change 5 * dotNat _ n + 3 * L3n ≤ dotNat _ n + 63
    rw [hT8, hD3_8]; omega
  · refine ⟨hlens.2.2.2.1.le, hlens.2.2.2.2.2.1.le, ?_⟩
    change dotNat _ n + 0 ≤ dotNat _ n + 6; rw [hT8, hD4_8]; omega
  · exact ⟨hlens.2.2.2.2.2.2.1.le, by simp, by change dotNat _ n + 0 ≤ 0 + outCap; rw [hOT]; have := ho.2.1; omega⟩
  · refine ⟨by rw [nVecScale_len, hlens.2.2.2.2.2.2.1], hlens.2.2.2.2.2.2.2.le, ?_⟩
    simp only [dotNat_scale]; change 5 * dotNat _ n + minOutD3 ≤ dotNat _ n + 5 * outCap
    rw [hOT, hO3]; omega

def k7SwapCAct (cAct : Fin 6 → Fin 7) : Fin 6 → Fin 7 :=
  fun i => if i = 0 then cAct 1 else if i = 1 then cAct 0 else cAct i

lemma k7SwapCAct_props {L3 : Finset Block13} (c3 : ↑L3 → Fin 7) (c_last : Fin 7) (cAct : Fin 6 → Fin 7)
    (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (w : ℕ → ℕ) (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1) (hw01 : w 0 = w 1)
    (k4Mask : ℕ → Bool) (hk4 : True)
    (hk4_0 : k4Mask 0 = false) (hk4_1 : k4Mask 1 = false) :
    Function.Injective (k7SwapCAct cAct) ∧
    (∀ i : Fin 6, k7SwapCAct cAct i ≠ c_last) ∧
    (∀ i : Fin 6, (colorSupp c3 (k7SwapCAct cAct i)).card = w i.1) ∧
    True ∧
    k7SwapCAct cAct 0 = cAct 1 ∧ k7SwapCAct cAct 1 = cAct 0 := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro i j hij
    dsimp only [k7SwapCAct] at hij
    split_ifs at hij with hi0 hj0 hi1 hj1 hj0' hj1' <;>
      first | (subst_vars; rfl) | (have := hcAct_inj hij; simp_all)
  · intro i; dsimp only [k7SwapCAct]; split_ifs <;> exact hcAct_ne _
  · intro i; dsimp only [k7SwapCAct]; split_ifs with h0 h1
    · subst h0; rw [hw 1]; exact hw01.symm
    · subst h1; rw [hw 0]; exact hw01
    · exact hw i
  · trivial

lemma k7_pick_s_and_sc (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ B_last : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hBl_le4 : B_last.card ≤ 4) :
    let d2 (v : Fin 13) := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let U := Finset.univ \ B_last
    ∃ (s : Fin 13) (sc_i : ℕ), s ∈ U ∧ sc_i ≤ 4 ∧
      (sc_i = 0 → d2 s = 12) ∧
      (sc_i = 1 → d2 s = 10 ∧ ∀ v ∈ U, d2 v ≤ 10) ∧
      (sc_i = 2 → d2 s = 9 ∧ (∀ v ∈ U, d2 v ≤ 9) ∧ ((∃ v ∈ U, d2 v = 9 ∧ v ∈ b₁) → s ∈ b₁)) ∧
      (sc_i = 3 → d2 s = 8 ∧ ∀ v ∈ U, d2 v ≤ 8) ∧
      (sc_i = 4 → ∀ v ∈ U, d2 v ≤ 7) := by
  intro d2 U
  have hU_ne : U.Nonempty := card_pos.mp (by
    dsimp only [U]; rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega)
  have hd2_ne11 : ∀ v : Fin 13, d2 v ≠ 11 ∧ d2 v ≤ 12 := fun v => by
    have h12 := k7_deg_eq_12_n4_2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
    refine ⟨fun h11 => ?_, by dsimp only [d2]; omega⟩
    have h1 : v ∈ b₁ ∨ v ∈ b₂ := by by_contra h; push Not at h; rw [if_neg h.1, if_neg h.2] at h12; dsimp only [d2] at h11; omega
    have hd3 := k7_d3_ge1_of_mem_one L b₁ b₂ hb1L hb2L hb1c hb2c v h1
    dsimp only [d2] at h11; omega
  by_cases h12 : ∃ v ∈ U, d2 v = 12
  · obtain ⟨s, hsU, hs12⟩ := h12
    exact ⟨s, 0, hsU, by omega, fun _ => hs12, by omega, by omega, by omega, by omega⟩
  · push Not at h12
    have hle10 : ∀ v ∈ U, d2 v ≤ 10 := fun v hv => by have := hd2_ne11 v; have := h12 v hv; omega
    by_cases h10 : ∃ v ∈ U, d2 v = 10
    · obtain ⟨s, hsU, hs10⟩ := h10
      exact ⟨s, 1, hsU, by omega, by omega, fun _ => ⟨hs10, hle10⟩, by omega, by omega, by omega⟩
    · push Not at h10
      have hle9 : ∀ v ∈ U, d2 v ≤ 9 := fun v hv => by have := hle10 v hv; have := h10 v hv; omega
      by_cases h9 : ∃ v ∈ U, d2 v = 9
      · by_cases h9b1 : ∃ v ∈ U, d2 v = 9 ∧ v ∈ b₁
        · obtain ⟨s, hsU, hs9, hsb1⟩ := h9b1
          exact ⟨s, 2, hsU, by omega, by omega, by omega, fun _ => ⟨hs9, hle9, fun _ => hsb1⟩, by omega, by omega⟩
        · obtain ⟨s, hsU, hs9⟩ := h9
          exact ⟨s, 2, hsU, by omega, by omega, by omega, fun _ => ⟨hs9, hle9, fun h => absurd h h9b1⟩, by omega, by omega⟩
      · push Not at h9
        have hle8 : ∀ v ∈ U, d2 v ≤ 8 := fun v hv => by have := hle9 v hv; have := h9 v hv; omega
        by_cases h8 : ∃ v ∈ U, d2 v = 8
        · obtain ⟨s, hsU, hs8⟩ := h8
          exact ⟨s, 3, hsU, by omega, by omega, by omega, by omega, fun _ => ⟨hs8, hle8⟩, by omega⟩
        · push Not at h8
          have hle7 : ∀ v ∈ U, d2 v ≤ 7 := fun v hv => by have := hle8 v hv; have := h8 v hv; omega
          obtain ⟨s, hsU⟩ := hU_ne
          exact ⟨s, 4, hsU, by omega, by omega, by omega, by omega, by omega, fun _ => hle7⟩

def k7CheckGetTid (kind outCap cap1 cap2 reqSl : ℕ) (useB9 : Bool) (scMax : ℕ)
    (skip : ℕ → ℕ → ℕ → ℕ → Bool) (nCells : ℕ)
    (getTid : ℕ → ℕ → ℕ → ℕ → ℕ) (cmeta : ℕ → ℕ × Bool × ℕ × ℕ × ℕ) : Bool :=
  allN scMax fun sc =>
  allN (if Nat.ble 2 sc then 1 else outCap) fun k1 =>
  allN 5 fun k2 =>
  allN 5 fun k3 =>
    let okBox : Bool :=
      if useB9 then
        Nat.ble k2 cap1 && Nat.ble k3 cap2 && Nat.ble k3 k2 && (!Nat.beq sc 2 || Nat.blt 0 k2)
      else
        let lim := (if Nat.beq kind 2 then 16 else 12) - reqSl
        let maxSum := if Nat.beq kind 2 then 4 else 3
        Nat.ble (4 * k2 + 3 * k3) lim && Nat.ble (k2 + k3) maxSum &&
        (Nat.beq kind 2 || !Nat.beq sc 1 || Nat.ble (k1 + 1 + k2 + k3) outCap)
    if !okBox || skip sc k1 k2 k3 then true else
    let tid := getTid sc k1 k2 k3
    let (sc', hs, a', b', c') := cmeta tid
    Nat.blt tid nCells && Nat.beq sc' sc &&
    if hs then Nat.beq a' k1 && Nat.beq b' k2 && Nat.beq c' k3
    else Nat.beq a' 0 && Nat.beq b' 0 && Nat.beq c' 0

lemma k7CheckGetTid_sound (kind outCap cap1 cap2 reqSl : ℕ) (useB9 : Bool) (scMax : ℕ)
    (skip : ℕ → ℕ → ℕ → ℕ → Bool) (nCells : ℕ)
    (getTid : ℕ → ℕ → ℕ → ℕ → ℕ) (cmeta : ℕ → ℕ × Bool × ℕ × ℕ × ℕ)
    (hok : k7CheckGetTid kind outCap cap1 cap2 reqSl useB9 scMax skip nCells getTid cmeta = true)
    (sc k1 k2 k3 : ℕ) (hsc : sc < scMax)
    (hk1 : k1 < if Nat.ble 2 sc then 1 else outCap) (hk2 : k2 < 5) (hk3 : k3 < 5)
    (hbox : (if useB9 then
        Nat.ble k2 cap1 && Nat.ble k3 cap2 && Nat.ble k3 k2 && (!Nat.beq sc 2 || Nat.blt 0 k2)
      else
        let lim := (if Nat.beq kind 2 then 16 else 12) - reqSl
        let maxSum := if Nat.beq kind 2 then 4 else 3
        Nat.ble (4 * k2 + 3 * k3) lim && Nat.ble (k2 + k3) maxSum &&
        (Nat.beq kind 2 || !Nat.beq sc 1 || Nat.ble (k1 + 1 + k2 + k3) outCap)) = true)
    (hnskip : skip sc k1 k2 k3 = false) :
    let tid := getTid sc k1 k2 k3
    tid < nCells ∧
    (cmeta tid).1 = sc ∧
    ((cmeta tid).2.1 = false ∧ (cmeta tid).2.2.1 = 0 ∧ (cmeta tid).2.2.2.1 = 0 ∧ (cmeta tid).2.2.2.2 = 0 ∨
     (cmeta tid).2.1 = true ∧ (cmeta tid).2.2.1 = k1 ∧ (cmeta tid).2.2.2.1 = k2 ∧ (cmeta tid).2.2.2.2 = k3) := by
  dsimp only [k7CheckGetTid] at hok
  have h1 := (allN_true_iff _ _).mp hok sc hsc
  have h2 := (allN_true_iff _ _).mp h1 k1 hk1
  have h3 := (allN_true_iff _ _).mp h2 k2 hk2
  have h4 := (allN_true_iff _ _).mp h3 k3 hk3
  rw [hbox, hnskip] at h4
  simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h4
  refine ⟨(Iff.of_eq Nat.blt_eq).mp h4.1.1, Nat.eq_of_beq_eq_true h4.1.2, ?_⟩
  rcases hhs : (cmeta (getTid sc k1 k2 k3)).2.1
  · rw [hhs] at h4; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h4
    exact Or.inl ⟨rfl, Nat.eq_of_beq_eq_true h4.2.1.1, Nat.eq_of_beq_eq_true h4.2.1.2, Nat.eq_of_beq_eq_true h4.2.2⟩
  · rw [hhs] at h4; simp only [↓reduceIte, Bool.and_eq_true] at h4
    exact Or.inr ⟨rfl, Nat.eq_of_beq_eq_true h4.2.1.1, Nat.eq_of_beq_eq_true h4.2.1.2, Nat.eq_of_beq_eq_true h4.2.2⟩

lemma k7_fix_row_ok {m : ℕ} (n : ℕ → ℕ) (t val : ℕ) (ht : t < m) (hnt : n t = val)
    (r : NRow)
    (hr : r ∈ (if Nat.beq val 0 then [⟨nVecUnit t 1, [], 0, 0⟩] else [⟨nVecUnit t 1, [], val, 0⟩, ⟨[], nVecUnit t 1, 0, val⟩])) :
    r.pos.length ≤ m ∧ r.neg.length ≤ m ∧ dotNat r.pos n + r.rNeg ≤ dotNat r.neg n + r.rPos := by
  by_cases hv0 : val = 0
  · rw [if_pos ((Iff.of_eq Nat.beq_eq).mpr hv0), List.mem_singleton] at hr; subst hr
    exact ⟨by rw [nVecUnit_len]; omega, by simp, by rw [dotNat_unit]; change 1 * n t + 0 ≤ 0 + 0; omega⟩
  · rw [if_neg (by cases h : Nat.beq val 0; exact Bool.false_ne_true; exact absurd ((Iff.of_eq Nat.beq_eq).mp h) hv0)] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by rw [nVecUnit_len]; omega, by simp, by rw [dotNat_unit]; change 1 * n t + 0 ≤ 0 + val; omega⟩
    · exact ⟨by simp, by rw [nVecUnit_len]; omega, by rw [dotNat_unit]; change 0 + val ≤ 1 * n t + 0; omega⟩

private lemma k0_t7_getD (t : ℕ) (ht : t < 15) :
    (k7VecT7 0).getD t 0 = if 7 ≤ k7TD2 0 t then 1 else 0 := by interval_cases t <;> decide

private lemma k0_d37_getD (t : ℕ) (ht : t < 15) :
    (k7VecD3_7 0).getD t 0 = if 7 ≤ k7TD2 0 t then k7TD3 0 t else 0 := by interval_cases t <;> decide

private lemma k0_d47_getD (t : ℕ) (ht : t < 15) :
    (k7VecD4_7 0).getD t 0 = if 7 ≤ k7TD2 0 t then k7TD4 0 t else 0 := by interval_cases t <;> decide

private lemma k0_t8_getD (t : ℕ) (ht : t < 15) :
    (k7VecT8 0).getD t 0 = if 8 ≤ k7TD2 0 t then 1 else 0 := by interval_cases t <;> decide

private lemma k0_d38_getD (t : ℕ) (ht : t < 15) :
    (k7VecD3_8 0).getD t 0 = if 8 ≤ k7TD2 0 t then k7TD3 0 t else 0 := by interval_cases t <;> decide

private lemma k0_d48_getD (t : ℕ) (ht : t < 15) :
    (k7VecD4_8 0).getD t 0 = if 8 ≤ k7TD2 0 t then k7TD4 0 t else 0 := by interval_cases t <;> decide

private lemma k0_ot_getD (t : ℕ) (ht : t < 15) :
    (k7VecOutT 0).getD t 0 = if 7 ≤ k7TD2 0 t ∧ k7TD4 0 t = 0 then 1 else 0 := by interval_cases t <;> decide

private lemma k0_o3_getD (t : ℕ) (ht : t < 15) :
    (k7VecOut3 0).getD t 0 = if 7 ≤ k7TD2 0 t ∧ k7TD4 0 t = 0 then k7TD3 0 t else 0 := by interval_cases t <;> decide

private lemma k0_p07_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,0,0,0,0,0,0,0,1,1,1,1,0] : List ℕ).getD t 0 = if k7TInSl 0 t = 1 ∧ 7 ≤ k7TD2 0 t then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_p17_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,1,1,0,0,0,1,0,0,0,1,0,0] : List ℕ).getD t 0 = if (t = 3 ∨ t = 4 ∨ t = 8 ∨ t = 12) ∧ 7 ≤ k7TD2 0 t then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_p27_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,0,0,1,0,0,0,1,0,0,0,1,0] : List ℕ).getD t 0 = if (t = 5 ∨ t = 9 ∨ t = 13) ∧ 7 ≤ k7TD2 0 t then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_p08_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,0,0,0,0,0,0,0,1,1,0,0,0] : List ℕ).getD t 0 = if k7TInSl 0 t = 1 ∧ 8 ≤ k7TD2 0 t then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_p18_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,1,1,0,0,0,0,0,0,0,0,0,0] : List ℕ).getD t 0 = if (t = 3 ∨ t = 4 ∨ t = 8 ∨ t = 12) ∧ 8 ≤ k7TD2 0 t then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_p28_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,0,0,1,0,0,0,0,0,0,0,0,0] : List ℕ).getD t 0 = if (t = 5 ∨ t = 9 ∨ t = 13) ∧ 8 ≤ k7TD2 0 t then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_slc_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,0,0,0,0,0,0,0,1,1,1,1,1] : List ℕ).getD t 0 = if k7TInSl 0 t = 1 then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_slw_getD (t : ℕ) (ht : t < 15) :
    ([0,0,0,0,0,0,0,0,0,0,4,3,3,3,2] : List ℕ).getD t 0 = if k7TInSl 0 t = 1 then 5 - k7TD3 0 t else 0 := by
  interval_cases t <;> decide

private lemma k0_outall_getD (t : ℕ) (ht : t < 15) :
    ([1,1,1,0,0,0,1,1,0,0,1,1,0,0,1] : List ℕ).getD t 0 = if k7TD4 0 t = 0 then 1 else 0 := by
  interval_cases t <;> decide

private lemma k0_fk_props (t : ℕ) (ht : t < 15) :
    ((k7TFKind 0 t = 0 ∨ k7TFKind 0 t = 1 ∨ k7TFKind 0 t = 2) → k7TD4 0 t = 0) ∧
    k7TFKind 0 t ≠ 3 ∧ k7TFKind 0 t ≠ 4 ∧
    ((k7TFKind 0 t = 5 ∨ k7TFKind 0 t = 7) → (t = 3 ∨ t = 4 ∨ t = 8 ∨ t = 12)) ∧
    ((k7TFKind 0 t = 6 ∨ k7TFKind 0 t = 8) → (t = 5 ∨ t = 9 ∨ t = 13)) := by
  interval_cases t <;> decide

private lemma k0_cb_props (t c : ℕ) (ht : t < 15) :
    k7CbMask 0 0 1 t c = true →
      (c = 0 ∧ (t = 3 ∨ t = 4 ∨ t = 8 ∨ t = 12)) ∨ (c = 1 ∧ (t = 5 ∨ t = 9 ∨ t = 13)) := by
  intro h; dsimp only [k7CbMask] at h
  have h00 : Nat.beq 0 0 = true := rfl
  rw [h00] at h
  simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨hc0, hfk⟩ | ⟨hc1, hfk⟩
  · left; refine ⟨Nat.eq_of_beq_eq_true hc0, (k0_fk_props t ht).2.2.2.1 ?_⟩
    rcases hfk with h5 | h7
    · exact Or.inl (Nat.eq_of_beq_eq_true h5)
    · exact Or.inr (Nat.eq_of_beq_eq_true h7)
  · right; refine ⟨Nat.eq_of_beq_eq_true hc1, (k0_fk_props t ht).2.2.2.2 ?_⟩
    rcases hfk with h6 | h8
    · exact Or.inl (Nat.eq_of_beq_eq_true h6)
    · exact Or.inr (Nat.eq_of_beq_eq_true h8)

set_option maxHeartbeats 1200000 in
private lemma k7_close_kind0_ordered (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hW12 : 12 ≤ ((L.filter fun b : Block13 => 3 ≤ b.card).biUnion id).card)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b : Block13 => 3 ≤ b.card, ∃ B ∈ L.filter fun b : Block13 => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b : Block13 => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7)
    (hc_last_1 : ((L.filter fun b : Block13 => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (hc1 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₁ → c3 X = cAct 0)
    (hc2 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₂ → c3 X = cAct 1)
    (B_last : Block13) (hBlL3 : B_last ∈ L.filter fun b : Block13 => 3 ≤ b.card)
    (hcBl : c3 ⟨B_last, hBlL3⟩ = c_last) (hSuppBl : colorSupp c3 c_last = B_last)
    (hBl1 : B_last ≠ b₁) (hBl2 : B_last ≠ b₂) (hBl3 : B_last.card = 3)
    (s : Fin 13) (sc_i : ℕ) (hsU : s ∈ Finset.univ \ B_last) (hsc_le4 : sc_i ≤ 4)
    (hsc0 : sc_i = 0 → (L.filter fun e : Block13 => e.card = 2 ∧ s ∈ e).card = 12)
    (hsc1 : sc_i = 1 → (L.filter fun e : Block13 => e.card = 2 ∧ s ∈ e).card = 10 ∧
      ∀ v ∈ Finset.univ \ B_last, (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 10)
    (hsc2 : sc_i = 2 → (L.filter fun e : Block13 => e.card = 2 ∧ s ∈ e).card = 9 ∧
      (∀ v ∈ Finset.univ \ B_last, (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 9) ∧
      ((∃ v ∈ Finset.univ \ B_last, (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = 9 ∧ v ∈ b₁) → s ∈ b₁))
    (hsc3 : sc_i = 3 → (L.filter fun e : Block13 => e.card = 2 ∧ s ∈ e).card = 8 ∧
      ∀ v ∈ Finset.univ \ B_last, (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 8)
    (hsc4 : sc_i = 4 → ∀ v ∈ Finset.univ \ B_last, (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (L3n minOutD3 cap1 cap2 reqSl nCells : ℕ) (useB9 : Bool) (w : ℕ → ℕ) (k4Mask : ℕ → Bool)
    (tbl : ℕ → ℕ × (ℕ → ℕ → ℕ → ℕ)) (cert : ℕ → ℕ → ℕ → CapCert)
    (cmeta : ℕ → ℕ × Bool × ℕ × ℕ × ℕ) (getTid : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hL3_eq : (L.filter fun b : Block13 => 3 ≤ b.card).card = L3n)
    (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (hk4 : True)
    (hminOut : minOutD3 ≤ (L3n - 2) + (Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (cAct i)).card = 7).card)
    (hcap1 : (b₁.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1).card ≤ cap1)
    (hcap2 : (b₂.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1).card ≤ cap2)
    (hcap1_le4 : cap1 ≤ 4) (hcap2_le4 : cap2 ≤ 4)
    (hreqSl : reqSl ≤ (((L.filter fun b : Block13 => 3 ≤ b.card).erase B_last).filter fun B => (B_last ∩ B).Nonempty).card)
    (hreqSl_le12 : reqSl ≤ 12)
    (hwlog9 : (sc_i = 2 ∨ (useB9 = true ∧ sc_i = 1)) →
      ((Finset.univ \ B_last).filter fun v => (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = 9 ∧ v ∈ b₂).card ≤
      ((Finset.univ \ B_last).filter fun v => (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = 9 ∧ v ∈ b₁).card)
    (hwlog7 : ¬ (sc_i = 2 ∨ (useB9 = true ∧ sc_i = 1)) →
      (B_last.filter fun v => (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = 7 ∧ v ∈ b₂).card ≤
      (B_last.filter fun v => (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = 7 ∧ v ∈ b₁).card)
    (hmon : allN nCells (fun i => let (D, M) := tbl i; k7CheckMonLeD 15 D M) = true)
    (hdem : allN nCells (fun i => let (D, M) := tbl i; k7CheckDem 0 D w k4Mask 0 1 M) = true)
    (hcap : allN nCells (fun i => let (D, M) := tbl i; let (sc, hs, k1, k2, k3) := cmeta i;
      k7CheckCellCap 0 L3n 6 minOutD3 cap1 cap2 reqSl 0 1 D useB9 sc hs k1 k2 k3 w M (cert i)) = true)
    (htid : k7CheckGetTid 0 6 cap1 cap2 reqSl useB9 5 (fun _ _ _ _ => false) nCells getTid cmeta = true)
    (huseB9_sc0 : useB9 = true → ∀ k1 < 6, (cmeta (getTid 0 k1 0 0)).2.1 = false) :
    K7Flow L c3 c_last cAct (fun i => k4Mask i.1) := by
  let L3 := L.filter fun b : Block13 => 3 ≤ b.card
  let d2 (v : Fin 13) := (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) := ((L.filter fun b : Block13 => b.card = 4).filter fun b => v ∈ b).card
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hc1' : c3 ⟨b₁, hb1L3⟩ = cAct 0 := hc1 ⟨b₁, hb1L3⟩ rfl
  have hc2' : c3 ⟨b₂, hb2L3⟩ = cAct 1 := hc2 ⟨b₂, hb2L3⟩ rfl
  have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free
  have hs_not_last : s ∉ colorSupp c3 c_last := by rw [hSuppBl]; exact (mem_sdiff.mp hsU).2
  have hs_b1_of_sc2 : sc_i = 2 → s ∈ b₁ := fun hsc2_eq => by
    obtain ⟨hs9, _, hpref⟩ := hsc2 hsc2_eq
    obtain ⟨_, hcls⟩ := k7_deg_class_ge7 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 s (by omega)
    have h12 : s ∈ b₁ ∨ s ∈ b₂ := by
      rcases hcls with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · omega
      · omega
      · exact h
      · omega
      · omega
    rcases h12 with h1 | h2
    · exact h1
    · have hpos2 : 0 < ((Finset.univ \ B_last).filter fun v => d2 v = 9 ∧ v ∈ b₂).card :=
        card_pos.mpr ⟨s, mem_filter.mpr ⟨hsU, hs9, h2⟩⟩
      have hpos1 : 0 < ((Finset.univ \ B_last).filter fun v => d2 v = 9 ∧ v ∈ b₁).card :=
        lt_of_lt_of_le hpos2 (hwlog9 (Or.inl hsc2_eq))
      obtain ⟨v, hv⟩ := card_pos.mp hpos1
      have hvm := mem_filter.mp hv
      exact hpref ⟨v, hvm.1, hvm.2.1, hvm.2.2⟩
  let T : Block13 := (Finset.univ \ B_last).filter (fun v => 7 ≤ d2 v) ∪ B_last.filter (fun v => 6 ≤ d2 v)
  let need (v : Fin 13) : ℕ :=
    if v ∈ B_last then (if 6 ≤ d2 v then d2 v - 5 else 0)
    else if 7 ≤ d2 v then (if v = s ∧ sc_i ≤ 3 then d2 v - 7 else d2 v - 6)
    else 0
  let vType (v : Fin 13) : Fin 15 :=
    if v ∈ B_last then
      if d2 v = 10 then ⟨10, by omega⟩
      else if d2 v = 8 then ⟨11, by omega⟩
      else if d2 v = 7 then (if v ∈ b₁ then ⟨12, by omega⟩ else ⟨13, by omega⟩)
      else ⟨14, by omega⟩
    else
      if d2 v = 12 then ⟨0, by omega⟩
      else if d2 v = 10 then (if v = s then ⟨2, by omega⟩ else ⟨1, by omega⟩)
      else if d2 v = 9 then (if v ∈ b₁ then (if v = s then ⟨4, by omega⟩ else ⟨3, by omega⟩) else ⟨5, by omega⟩)
      else if d2 v = 8 then (if v = s then ⟨7, by omega⟩ else ⟨6, by omega⟩)
      else (if v ∈ b₁ then ⟨8, by omega⟩ else ⟨9, by omega⟩)
  let n (t : ℕ) : ℕ := if h : t < 15 then (T.filter fun v => vType v = ⟨t, h⟩).card else 0
  have hn_cnt : ∀ t : Fin 15, (T.filter fun v => vType v = t).card = n t.1 := fun t => by
    dsimp only [n]; rw [dif_pos t.2]
  have hvT_spec : ∀ v ∈ T,
      d2 v = k7TD2 0 (vType v).1 ∧
      d3 v = k7TD3 0 (vType v).1 ∧
      d4 v = k7TD4 0 (vType v).1 ∧
      (if v ∈ B_last then 1 else 0) = k7TInSl 0 (vType v).1 ∧
      need v = k7TNd 0 (vType v).1 ∧
      (v ∈ b₁ ↔ (vType v).1 = 3 ∨ (vType v).1 = 4 ∨ (vType v).1 = 8 ∨ (vType v).1 = 12) ∧
      (v ∈ b₂ ↔ (vType v).1 = 5 ∨ (vType v).1 = 9 ∨ (vType v).1 = 13) ∧
      ((vType v).1 = 0 → v = s ∧ sc_i = 0) ∧
      ((vType v).1 = 2 → v = s ∧ sc_i = 1) ∧
      ((vType v).1 = 4 → v = s ∧ sc_i = 2) ∧
      ((vType v).1 = 7 → v = s ∧ sc_i = 3) := by
    intro v hvT
    have hd4v := k7_d4_eq_ite L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
    by_cases hvBl : v ∈ B_last
    · have h6 : 6 ≤ d2 v := by
        rcases mem_union.mp hvT with h1 | h2
        · exact absurd hvBl (mem_sdiff.mp (mem_filter.mp h1).1).2
        · exact (mem_filter.mp h2).2
      obtain ⟨hnot12, hcls⟩ := k7_deg_class_sl3 L hsize hlin hcov b₁ b₂ B_last hb1L hb2L hb12 hb1c hb2c hb3 hBlL3 hBl1 hBl2 v hvBl h6
      change (d2 v = 10 ∧ d3 v = 1 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨ (d2 v = 8 ∧ d3 v = 2 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨ (d2 v = 7 ∧ d3 v = 2 ∧ (v ∈ b₁ ∨ v ∈ b₂)) ∨ (d2 v = 6 ∧ d3 v = 3 ∧ v ∉ b₁ ∧ v ∉ b₂) at hcls
      rcases hcls with ⟨h2, h3, hn1, hn2⟩ | ⟨h2, h3, hn1, hn2⟩ | ⟨h2, h3, h12⟩ | ⟨h2, h3, hn1, hn2⟩
      · have hvt : vType v = ⟨10, by omega⟩ := by dsimp only [vType]; rw [if_pos hvBl, if_pos h2]
        have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hn1, if_neg hn2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_pos hvBl, hvt]; rfl, by dsimp only [need]; rw [if_pos hvBl, if_pos (by omega), h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
          by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
          by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hvt : vType v = ⟨11, by omega⟩ := by dsimp only [vType]; rw [if_pos hvBl, if_neg (by omega), if_pos h2]
        have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hn1, if_neg hn2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_pos hvBl, hvt]; rfl, by dsimp only [need]; rw [if_pos hvBl, if_pos (by omega), h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
          by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
          by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · by_cases hv1 : v ∈ b₁
        · have hn2 : v ∉ b₂ := fun h => hnot12 ⟨hv1, h⟩
          have hvt : vType v = ⟨12, by omega⟩ := by dsimp only [vType]; rw [if_pos hvBl, if_neg (by omega), if_neg (by omega), if_pos h2, if_pos hv1]
          have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_pos hv1, if_neg hn2]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_pos hvBl, hvt]; rfl, by dsimp only [need]; rw [if_pos hvBl, if_pos (by omega), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => hv1⟩,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
        · have hv2 : v ∈ b₂ := h12.resolve_left hv1
          have hvt : vType v = ⟨13, by omega⟩ := by dsimp only [vType]; rw [if_pos hvBl, if_neg (by omega), if_neg (by omega), if_pos h2, if_neg hv1]
          have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_pos hv2]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_pos hvBl, hvt]; rfl, by dsimp only [need]; rw [if_pos hvBl, if_pos (by omega), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hv1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hv2⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hvt : vType v = ⟨14, by omega⟩ := by dsimp only [vType]; rw [if_pos hvBl, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hn1, if_neg hn2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_pos hvBl, hvt]; rfl, by dsimp only [need]; rw [if_pos hvBl, if_pos (by omega), h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
          by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
          by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
    · have hvU : v ∈ Finset.univ \ B_last := mem_sdiff.mpr ⟨mem_univ v, hvBl⟩
      have h7 : 7 ≤ d2 v := by
        rcases mem_union.mp hvT with h1 | h2
        · exact (mem_filter.mp h1).2
        · exact absurd (mem_filter.mp h2).1 hvBl
      obtain ⟨hnot12, hcls⟩ := k7_deg_class_ge7 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v h7
      change (d2 v = 12 ∧ d3 v = 0 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨ (d2 v = 10 ∧ d3 v = 1 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨ (d2 v = 9 ∧ d3 v = 1 ∧ (v ∈ b₁ ∨ v ∈ b₂)) ∨ (d2 v = 8 ∧ d3 v = 2 ∧ v ∉ b₁ ∧ v ∉ b₂) ∨ (d2 v = 7 ∧ d3 v = 2 ∧ (v ∈ b₁ ∨ v ∈ b₂)) at hcls
      have hsc_d2_0 : d2 v = 12 → v = s ∧ sc_i = 0 := fun h12 => by
        have hsc0' : sc_i = 0 := by
          by_contra hne
          rcases (show sc_i = 1 ∨ sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h | h | h | h
          · have := (hsc1 h).2 v hvU; dsimp only [d2] at h12 this; omega
          · have := (hsc2 h).2.1 v hvU; dsimp only [d2] at h12 this; omega
          · have := (hsc3 h).2 v hvU; dsimp only [d2] at h12 this; omega
          · have := hsc4 h v hvU; dsimp only [d2] at h12 this; omega
        have hs12 : d2 s = 12 := hsc0 hsc0'
        have hv0 : v ∉ L3.biUnion id := by
          intro hm; obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp hm
          have h12e := k7_deg_eq_12_n4_2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
          have hge1 : 1 ≤ d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hvb⟩⟩
          dsimp only [d2, d3, L3] at h12 hge1; omega
        have hs0 : s ∉ L3.biUnion id := by
          intro hm; obtain ⟨b, hb, hsb⟩ := mem_biUnion.mp hm
          have h12e := k7_deg_eq_12_n4_2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 s
          have hge1 : 1 ≤ d3 s := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hsb⟩⟩
          dsimp only [d2, d3, L3] at hs12 hge1; omega
        by_cases hvs : v = s
        · exact ⟨hvs, hsc0'⟩
        · exfalso
          have hsub : ({v, s} : Block13) ⊆ Finset.univ \ L3.biUnion id :=
            insert_subset (mem_sdiff.mpr ⟨mem_univ _, hv0⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hs0⟩))
          have hc := card_le_card hsub
          rw [card_pair hvs, card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin] at hc
          dsimp only [L3] at hc; omega
      rcases hcls with ⟨h2, h3, hn1, hn2⟩ | ⟨h2, h3, hn1, hn2⟩ | ⟨h2, h3, h12⟩ | ⟨h2, h3, hn1, hn2⟩ | ⟨h2, h3, h12⟩
      · obtain ⟨rfl, hsc0'⟩ := hsc_d2_0 h2
        have hvt : vType v = ⟨0, by omega⟩ := by dsimp only [vType]; rw [if_neg hvBl, if_pos h2]
        have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hn1, if_neg hn2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hvBl, hvt]; rfl,
          by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_pos ⟨rfl, by omega⟩, h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
          by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
          fun _ => ⟨rfl, hsc0'⟩, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hn1, if_neg hn2]
        by_cases hvs : v = s
        · have hsc1' : sc_i = 1 := by
            rw [hvs] at h2; by_contra hne
            rcases (show sc_i = 0 ∨ sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h | h | h | h
            · have := hsc0 h; dsimp only [d2] at h2 this; omega
            · have := (hsc2 h).1; dsimp only [d2] at h2 this; omega
            · have := (hsc3 h).1; dsimp only [d2] at h2 this; omega
            · have := hsc4 h s hsU; dsimp only [d2] at h2 this; omega
          have hvt : vType v = ⟨2, by omega⟩ := by dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_pos h2, if_pos hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hvBl, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_pos ⟨hvs, by omega⟩, h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, fun _ => ⟨hvs, hsc1'⟩, by rw [hvt]; simp, by rw [hvt]; simp⟩
        · have hvt : vType v = ⟨1, by omega⟩ := by dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_pos h2, if_neg hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hvBl, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_neg (fun h => hvs h.1), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · by_cases hv1 : v ∈ b₁
        · have hn2 : v ∉ b₂ := fun h => hnot12 ⟨hv1, h⟩
          have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_pos hv1, if_neg hn2]
          by_cases hvs : v = s
          · have hsc2' : sc_i = 2 := by
              rw [hvs] at h2; by_contra hne
              rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h | h | h | h
              · have := hsc0 h; dsimp only [d2] at h2 this; omega
              · have := (hsc1 h).1; dsimp only [d2] at h2 this; omega
              · have := (hsc3 h).1; dsimp only [d2] at h2 this; omega
              · have := hsc4 h s hsU; dsimp only [d2] at h2 this; omega
            have hvt : vType v = ⟨4, by omega⟩ := by
              dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_pos h2, if_pos hv1, if_pos hvs]
            refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hvBl, hvt]; rfl,
              by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_pos ⟨hvs, by omega⟩, h2, hvt]; rfl,
              by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hv1⟩,
              by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
              by rw [hvt]; simp, by rw [hvt]; simp, fun _ => ⟨hvs, hsc2'⟩, by rw [hvt]; simp⟩
          · have hvt : vType v = ⟨3, by omega⟩ := by
              dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_pos h2, if_pos hv1, if_neg hvs]
            refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hvBl, hvt]; rfl,
              by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_neg (fun h => hvs h.1), h2, hvt]; rfl,
              by rw [hvt]; exact ⟨fun _ => Or.inl rfl, fun _ => hv1⟩,
              by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
              by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
        · have hv2 : v ∈ b₂ := h12.resolve_left hv1
          have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_pos hv2]
          have hvs : v ≠ s := fun h => by
            subst h
            have hsc2' : sc_i = 2 := by
              by_contra hne
              rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h | h | h | h
              · have := hsc0 h; dsimp only [d2] at h2 this; omega
              · have := (hsc1 h).1; dsimp only [d2] at h2 this; omega
              · have := (hsc3 h).1; dsimp only [d2] at h2 this; omega
              · have := hsc4 h v hsU; dsimp only [d2] at h2 this; omega
            exact hv1 (hs_b1_of_sc2 hsc2')
          have hvt : vType v = ⟨5, by omega⟩ := by
            dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_pos h2, if_neg hv1]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hvBl, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_neg (fun h => hvs h.1), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hv1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; exact ⟨fun _ => Or.inl rfl, fun _ => hv2⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hn1, if_neg hn2]
        by_cases hvs : v = s
        · have hsc3' : sc_i = 3 := by
            rw [hvs] at h2; by_contra hne
            rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 2 ∨ sc_i = 4 by omega) with h | h | h | h
            · have := hsc0 h; dsimp only [d2] at h2 this; omega
            · have := (hsc1 h).1; dsimp only [d2] at h2 this; omega
            · have := (hsc2 h).1; dsimp only [d2] at h2 this; omega
            · have := hsc4 h s hsU; dsimp only [d2] at h2 this; omega
          have hvt : vType v = ⟨7, by omega⟩ := by
            dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, if_pos hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hvBl, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_pos ⟨hvs, by omega⟩, h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, fun _ => ⟨hvs, hsc3'⟩⟩
        · have hvt : vType v = ⟨6, by omega⟩ := by
            dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, if_neg hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hvBl, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_neg (fun h => hvs h.1), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hnot_s3 : ¬ (v = s ∧ sc_i ≤ 3) := by
          rintro ⟨rfl, hle3⟩
          rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 2 ∨ sc_i = 3 by omega) with h | h | h | h
          · have := hsc0 h; dsimp only [d2] at h2 this; omega
          · have := (hsc1 h).1; dsimp only [d2] at h2 this; omega
          · have := (hsc2 h).1; dsimp only [d2] at h2 this; omega
          · have := (hsc3 h).1; dsimp only [d2] at h2 this; omega
        by_cases hv1 : v ∈ b₁
        · have hn2 : v ∉ b₂ := fun h => hnot12 ⟨hv1, h⟩
          have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_pos hv1, if_neg hn2]
          have hvt : vType v = ⟨8, by omega⟩ := by
            dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hv1]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hvBl, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_neg hnot_s3, h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => hv1⟩,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
        · have hv2 : v ∈ b₂ := h12.resolve_left hv1
          have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_pos hv2]
          have hvt : vType v = ⟨9, by omega⟩ := by
            dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hv1]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hvBl, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hvBl, if_pos (by omega), if_neg hnot_s3, h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hv1, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hv2⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
  let S7 : Block13 := T.filter fun v => 7 ≤ d2 v
  let S8 : Block13 := T.filter fun v => 8 ≤ d2 v
  let OutT : Block13 := T.filter fun v => 7 ≤ d2 v ∧ d4 v = 0
  have hS7_d2 : ∀ v : Fin 13, v ∉ S7 → d2 v ≤ 6 := fun v hv => by
    by_contra h7; push Not at h7
    have hvT : v ∈ T := by
      by_cases hvBl : v ∈ B_last
      · exact mem_union_right _ (mem_filter.mpr ⟨hvBl, by omega⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvBl⟩, by omega⟩)
    exact hv (mem_filter.mpr ⟨hvT, by omega⟩)
  have hS8_d2 : ∀ v : Fin 13, v ∉ S8 → d2 v ≤ 7 := fun v hv => by
    by_contra h8; push Not at h8
    have hvT : v ∈ T := by
      by_cases hvBl : v ∈ B_last
      · exact mem_union_right _ (mem_filter.mpr ⟨hvBl, by omega⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvBl⟩, by omega⟩)
    exact hv (mem_filter.mpr ⟨hvT, by omega⟩)
  have hOutT_sub : OutT ⊆ Finset.univ \ (b₁ ∪ b₂) := fun v hv => by
    have hd4_0 := (mem_filter.mp hv).2.2
    have h4 := k7_d4_eq_ite L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
    refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
    rcases mem_union.mp hu with h1 | h2
    · rw [if_pos h1] at h4; dsimp only [d4] at hd4_0; omega
    · rw [if_pos h2] at h4; dsimp only [d4] at hd4_0; omega
  have hdot : ∀ (a : List ℕ) (hlen : a.length ≤ 15) (f : Fin 13 → ℕ),
      (∀ v ∈ T, a.getD (vType v).1 0 = f v) → dotNat a n = ∑ v ∈ T, f v := fun a hlen f hf => by
    rw [dotNat_eq_sum_T a hlen T vType n hn_cnt]; exact sum_congr rfl hf
  have hT7 : dotNat (k7VecT7 0) n = S7.card := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v then 1 else 0) (fun v hv => by rw [k0_t7_getD _ (vType v).2, (hvT_spec v hv).1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hD3_7 : dotNat (k7VecD3_7 0) n = ∑ v ∈ S7, d3 v := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v then d3 v else 0) (fun v hv => by rw [k0_d37_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.1])]
    rw [← sum_filter]
  have hD4_7 : dotNat (k7VecD4_7 0) n = ∑ v ∈ S7, d4 v := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v then d4 v else 0) (fun v hv => by rw [k0_d47_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter]
  have hT8 : dotNat (k7VecT8 0) n = S8.card := by
    rw [hdot _ (by decide) (fun v => if 8 ≤ d2 v then 1 else 0) (fun v hv => by rw [k0_t8_getD _ (vType v).2, (hvT_spec v hv).1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hD3_8 : dotNat (k7VecD3_8 0) n = ∑ v ∈ S8, d3 v := by
    rw [hdot _ (by decide) (fun v => if 8 ≤ d2 v then d3 v else 0) (fun v hv => by rw [k0_d38_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.1])]
    rw [← sum_filter]
  have hD4_8 : dotNat (k7VecD4_8 0) n = ∑ v ∈ S8, d4 v := by
    rw [hdot _ (by decide) (fun v => if 8 ≤ d2 v then d4 v else 0) (fun v hv => by rw [k0_d48_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter]
  have hOT : dotNat (k7VecOutT 0) n = OutT.card := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v ∧ d4 v = 0 then 1 else 0) (fun v hv => by rw [k0_ot_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hO3 : dotNat (k7VecOut3 0) n = ∑ v ∈ OutT, d3 v := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v ∧ d4 v = 0 then d3 v else 0) (fun v hv => by rw [k0_o3_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter]
  have hpen_helper : ∀ (S : Block13) (p0 p1 p2 : List ℕ)
      (hp0 : dotNat p0 n = (B_last ∩ S).card) (hp1 : dotNat p1 n = (b₁ ∩ S).card) (hp2 : dotNat p2 n = (b₂ ∩ S).card)
      (k1 k2 k3 : ℕ),
      dotNat (nVecAdd (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) p1)) (nVecScale (Nat.mul 2 k3) p2)) n ≤
        (∑ b ∈ L3, (b ∩ S).card * ((b ∩ S).card - 1)) +
        Nat.add (Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul k2 (Nat.add k2 1))) (Nat.mul k3 (Nat.add k3 1)) := by
    intro S p0 p1 p2 hp0 hp1 hp2 k1 k2 k3
    have ht0 := nat_quad_tangent (B_last ∩ S).card k1
    have ht1 := nat_quad_tangent (b₁ ∩ S).card k2
    have ht2 := nat_quad_tangent (b₂ ∩ S).card k3
    have htr := k7_pen_lb_triple L B_last b₁ b₂ hBlL3 hb1L hb2L hb12 hBl1 hBl2 hb1c hb2c S
    rw [dotNat_add, dotNat_add, dotNat_scale, dotNat_scale, dotNat_scale, hp0, hp1, hp2]
    dsimp only [L3] at htr ⊢
    change 2 * k1 * (B_last ∩ S).card + 2 * k2 * (b₁ ∩ S).card + 2 * k3 * (b₂ ∩ S).card ≤
      _ + (k1 * (k1 + 1) + k2 * (k2 + 1) + k3 * (k3 + 1))
    omega
  have hp0_7 : dotNat [0,0,0,0,0,0,0,0,0,0,1,1,1,1,0] n = (B_last ∩ S7).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ B_last ∧ 7 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k0_p07_getD _ (vType v).2, (hvT_spec v hv).1, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ B_last
      · simp only [h, ↓reduceIte, true_and]
      · simp only [h, ↓reduceIte, false_and]; rfl)]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg Finset.card (by ext v; simp only [S7, mem_inter, mem_filter]; exact ⟨fun ⟨hvT, hBl, h7⟩ => ⟨hBl, hvT, h7⟩, fun ⟨hBl, hvT, h7⟩ => ⟨hvT, hBl, h7⟩⟩)
  have hp1_7 : dotNat [0,0,0,1,1,0,0,0,1,0,0,0,1,0,0] n = (b₁ ∩ S7).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₁ ∧ 7 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k0_p17_getD _ (vType v).2, (hvT_spec v hv).1]
      have hiff := (hvT_spec v hv).2.2.2.2.2.1
      by_cases h1 : v ∈ b₁ ∧ 7 ≤ k7TD2 0 (vType v).1
      · rw [if_pos ⟨hiff.mp h1.1, h1.2⟩, if_pos h1]
      · rw [if_neg (fun h => h1 ⟨hiff.mpr h.1, h.2⟩), if_neg h1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg Finset.card (by ext v; simp only [S7, mem_inter, mem_filter]; exact ⟨fun ⟨hvT, h1, h7⟩ => ⟨h1, hvT, h7⟩, fun ⟨h1, hvT, h7⟩ => ⟨hvT, h1, h7⟩⟩)
  have hp2_7 : dotNat [0,0,0,0,0,1,0,0,0,1,0,0,0,1,0] n = (b₂ ∩ S7).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₂ ∧ 7 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k0_p27_getD _ (vType v).2, (hvT_spec v hv).1]
      have hiff := (hvT_spec v hv).2.2.2.2.2.2.1
      by_cases h1 : v ∈ b₂ ∧ 7 ≤ k7TD2 0 (vType v).1
      · rw [if_pos ⟨hiff.mp h1.1, h1.2⟩, if_pos h1]
      · rw [if_neg (fun h => h1 ⟨hiff.mpr h.1, h.2⟩), if_neg h1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg Finset.card (by ext v; simp only [S7, mem_inter, mem_filter]; exact ⟨fun ⟨hvT, h2, h7⟩ => ⟨h2, hvT, h7⟩, fun ⟨h2, hvT, h7⟩ => ⟨hvT, h2, h7⟩⟩)
  have hp0_8 : dotNat [0,0,0,0,0,0,0,0,0,0,1,1,0,0,0] n = (B_last ∩ S8).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ B_last ∧ 8 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k0_p08_getD _ (vType v).2, (hvT_spec v hv).1, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ B_last
      · simp only [h, ↓reduceIte, true_and]
      · simp only [h, ↓reduceIte, false_and]; rfl)]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg Finset.card (by ext v; simp only [S8, mem_inter, mem_filter]; exact ⟨fun ⟨hvT, hBl, h8⟩ => ⟨hBl, hvT, h8⟩, fun ⟨hBl, hvT, h8⟩ => ⟨hvT, hBl, h8⟩⟩)
  have hp1_8 : dotNat [0,0,0,1,1,0,0,0,0,0,0,0,0,0,0] n = (b₁ ∩ S8).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₁ ∧ 8 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k0_p18_getD _ (vType v).2, (hvT_spec v hv).1]
      have hiff := (hvT_spec v hv).2.2.2.2.2.1
      by_cases h1 : v ∈ b₁ ∧ 8 ≤ k7TD2 0 (vType v).1
      · rw [if_pos ⟨hiff.mp h1.1, h1.2⟩, if_pos h1]
      · rw [if_neg (fun h => h1 ⟨hiff.mpr h.1, h.2⟩), if_neg h1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg Finset.card (by ext v; simp only [S8, mem_inter, mem_filter]; exact ⟨fun ⟨hvT, h1, h8⟩ => ⟨h1, hvT, h8⟩, fun ⟨h1, hvT, h8⟩ => ⟨hvT, h1, h8⟩⟩)
  have hp2_8 : dotNat [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0] n = (b₂ ∩ S8).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₂ ∧ 8 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k0_p28_getD _ (vType v).2, (hvT_spec v hv).1]
      have hiff := (hvT_spec v hv).2.2.2.2.2.2.1
      by_cases h1 : v ∈ b₂ ∧ 8 ≤ k7TD2 0 (vType v).1
      · rw [if_pos ⟨hiff.mp h1.1, h1.2⟩, if_pos h1]
      · rw [if_neg (fun h => h1 ⟨hiff.mpr h.1, h.2⟩), if_neg h1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact congrArg Finset.card (by ext v; simp only [S8, mem_inter, mem_filter]; exact ⟨fun ⟨hvT, h2, h8⟩ => ⟨h2, hvT, h8⟩, fun ⟨h2, hvT, h8⟩ => ⟨hvT, h2, h8⟩⟩)
  obtain ⟨hQuad, hCommon⟩ := k7_quad_common_of_sets L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5
    c3 hc3 hle2 c_last cAct hcAct_inj hcAct_ne B_last hBlL3 0 L3n 6 minOutD3 n hL3_eq
    (by split_ifs <;> omega) hminOut S7 S8 OutT hS7_d2 hS8_d2 hOutT_sub hT7 hD3_7 hD4_7 hT8 hD3_8 hD4_8 hOT hO3
    (fun k1 k2 k3 => hpen_helper S7 _ _ _ hp0_7 hp1_7 hp2_7 k1 k2 k3)
    (fun k1 k2 k3 => hpen_helper S8 _ _ _ hp0_8 hp1_8 hp2_8 k1 k2 k3)
  have hcap_b1 := hcap1
  have hcap_b2 := hcap2
  have ho9_1_eq : n 3 + n 4 = ((Finset.univ \ B_last).filter fun v => d2 v = 9 ∧ v ∈ b₁).card := by
    have hdisj34 : Disjoint (T.filter fun v => vType v = ⟨3, by omega⟩) (T.filter fun v => vType v = ⟨4, by omega⟩) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; simp at this
    rw [← hn_cnt ⟨3, by omega⟩, ← hn_cnt ⟨4, by omega⟩, ← card_union_of_disjoint hdisj34]
    refine congrArg Finset.card ?_
    ext v; simp only [mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro (⟨hvT, h3⟩ | ⟨hvT, h4⟩)
      · have h3v : (vType v).1 = 3 := congrArg Fin.val h3
        have h2 := (hvT_spec v hvT).1; have hsl := (hvT_spec v hvT).2.2.2.1; have hb1m := (hvT_spec v hvT).2.2.2.2.2.1
        rw [h3v] at h2 hsl; exact ⟨(by by_contra h; rw [if_pos h] at hsl; cases hsl), h2, hb1m.mpr (Or.inl h3v)⟩
      · have h4v : (vType v).1 = 4 := congrArg Fin.val h4
        have h2 := (hvT_spec v hvT).1; have hsl := (hvT_spec v hvT).2.2.2.1; have hb1m := (hvT_spec v hvT).2.2.2.2.2.1
        rw [h4v] at h2 hsl; exact ⟨(by by_contra h; rw [if_pos h] at hsl; cases hsl), h2, hb1m.mpr (Or.inr (Or.inl h4v))⟩
    · rintro ⟨hvBl, h9, hv1⟩
      have hvT : v ∈ T := mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvBl⟩, by omega⟩)
      by_cases hvs : v = s
      · right; exact ⟨hvT, Fin.ext (by dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_pos h9, if_pos hv1, if_pos hvs])⟩
      · left; exact ⟨hvT, Fin.ext (by dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_pos h9, if_pos hv1, if_neg hvs])⟩
  have ho9_2_eq : n 5 = ((Finset.univ \ B_last).filter fun v => d2 v = 9 ∧ v ∈ b₂).card := by
    rw [← hn_cnt ⟨5, by omega⟩]; refine congrArg Finset.card ?_; ext v; simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hvT, h5⟩
      have h5v : (vType v).1 = 5 := congrArg Fin.val h5
      have h2 := (hvT_spec v hvT).1; have hsl := (hvT_spec v hvT).2.2.2.1; have hb2m := (hvT_spec v hvT).2.2.2.2.2.2.1
      rw [h5v] at h2 hsl; exact ⟨(by by_contra h; rw [if_pos h] at hsl; cases hsl), h2, hb2m.mpr (Or.inl h5v)⟩
    · rintro ⟨hvBl, h9, hv2⟩
      have hvT : v ∈ T := mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvBl⟩, by omega⟩)
      obtain ⟨hnot12, _⟩ := k7_deg_class_ge7 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v (by dsimp only [d2] at h9; omega)
      have hn1 : v ∉ b₁ := fun h => hnot12 ⟨h, hv2⟩
      exact ⟨hvT, Fin.ext (by dsimp only [vType]; rw [if_neg hvBl, if_neg (by omega), if_neg (by omega), if_pos h9, if_neg hn1])⟩
  have hsl7_1_eq : n 12 = (B_last.filter fun v => d2 v = 7 ∧ v ∈ b₁).card := by
    rw [← hn_cnt ⟨12, by omega⟩]; refine congrArg Finset.card ?_; ext v; simp only [mem_filter]
    constructor
    · rintro ⟨hvT, h12⟩
      have hv := congrArg Fin.val h12
      have h2 := (hvT_spec v hvT).1; have hsl := (hvT_spec v hvT).2.2.2.1; have hb1m := (hvT_spec v hvT).2.2.2.2.2.1
      rw [hv] at h2 hsl; exact ⟨(by by_contra h; rw [if_neg h] at hsl; cases hsl), h2, hb1m.mpr (Or.inr (Or.inr (Or.inr hv)))⟩
    · rintro ⟨hvBl, h7, hv1⟩
      have hvT : v ∈ T := mem_union_right _ (mem_filter.mpr ⟨hvBl, by omega⟩)
      exact ⟨hvT, Fin.ext (by dsimp only [vType]; rw [if_pos hvBl, if_neg (by omega), if_neg (by omega), if_pos h7, if_pos hv1])⟩
  have hsl7_2_eq : n 13 = (B_last.filter fun v => d2 v = 7 ∧ v ∈ b₂).card := by
    rw [← hn_cnt ⟨13, by omega⟩]; refine congrArg Finset.card ?_; ext v; simp only [mem_filter]
    constructor
    · rintro ⟨hvT, h13⟩
      have hv := congrArg Fin.val h13
      have h2 := (hvT_spec v hvT).1; have hsl := (hvT_spec v hvT).2.2.2.1; have hb2m := (hvT_spec v hvT).2.2.2.2.2.2.1
      rw [hv] at h2 hsl; exact ⟨(by by_contra h; rw [if_neg h] at hsl; cases hsl), h2, hb2m.mpr (Or.inr (Or.inr hv))⟩
    · rintro ⟨hvBl, h7, hv2⟩
      have hvT : v ∈ T := mem_union_right _ (mem_filter.mpr ⟨hvBl, by omega⟩)
      obtain ⟨hnot12, _⟩ := k7_deg_class_sl3 L hsize hlin hcov b₁ b₂ B_last hb1L hb2L hb12 hb1c hb2c hb3 hBlL3 hBl1 hBl2 v hvBl (by dsimp only [d2] at h7; omega)
      have hn1 : v ∉ b₁ := fun h => hnot12 ⟨h, hv2⟩
      exact ⟨hvT, Fin.ext (by dsimp only [vType]; rw [if_pos hvBl, if_neg (by omega), if_neg (by omega), if_pos h7, if_neg hn1])⟩
  have ho9_1_le : n 3 + n 4 ≤ cap1 := by
    rw [ho9_1_eq]
    have hsub : (Finset.univ \ B_last).filter (fun v => d2 v = 9 ∧ v ∈ b₁) ⊆ b₁.filter fun v => d3 v = 1 := fun v hv => by
      have hm := mem_filter.mp hv
      have hvT : v ∈ T := mem_union_left _ (mem_filter.mpr ⟨hm.1, by omega⟩)
      have h3 := (hvT_spec v hvT).2.1
      have h2 := (hvT_spec v hvT).1
      have hd3_1 : d3 v = 1 := by
        have ht := (vType v).2; have hd2_9 : k7TD2 0 (vType v).1 = 9 := h2.symm.trans hm.2.1
        rw [h3]; generalize ht_eq : (vType v).1 = tv at ht hd2_9 ⊢; interval_cases tv <;> first | exact absurd hd2_9 (by decide) | decide
      exact mem_filter.mpr ⟨hm.2.2, hd3_1⟩
    have hc := card_le_card hsub
    have heq1 : (b₁.filter fun v => d3 v = 1) = (b₁.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1) := by ext v; simp [d3, L3]
    have heq2 : (b₂.filter fun v => d3 v = 1) = (b₂.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1) := by ext v; simp [d3, L3]
    try rw [heq1] at hc
    try rw [heq2] at hc
    omega
  have ho9_2_le : n 5 ≤ cap2 := by
    rw [ho9_2_eq]
    have hsub : (Finset.univ \ B_last).filter (fun v => d2 v = 9 ∧ v ∈ b₂) ⊆ b₂.filter fun v => d3 v = 1 := fun v hv => by
      have hm := mem_filter.mp hv
      have hvT : v ∈ T := mem_union_left _ (mem_filter.mpr ⟨hm.1, by omega⟩)
      have h3 := (hvT_spec v hvT).2.1
      have h2 := (hvT_spec v hvT).1
      have hd3_1 : d3 v = 1 := by
        have ht := (vType v).2; have hd2_9 : k7TD2 0 (vType v).1 = 9 := h2.symm.trans hm.2.1
        rw [h3]; generalize ht_eq : (vType v).1 = tv at ht hd2_9 ⊢; interval_cases tv <;> first | exact absurd hd2_9 (by decide) | decide
      exact mem_filter.mpr ⟨hm.2.2, hd3_1⟩
    have hc := card_le_card hsub
    have heq1 : (b₁.filter fun v => d3 v = 1) = (b₁.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1) := by ext v; simp [d3, L3]
    have heq2 : (b₂.filter fun v => d3 v = 1) = (b₂.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1) := by ext v; simp [d3, L3]
    try rw [heq1] at hc
    try rw [heq2] at hc
    omega
  have hb1_le4 : n 3 + n 4 + n 8 + n 12 ≤ 4 := by
    have h1 := hp1_7; simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at h1
    have h2 : (b₁ ∩ S7).card ≤ 4 := (card_le_card inter_subset_left).trans_eq hb1c
    omega
  have hb2_le4 : n 5 + n 9 + n 13 ≤ 4 := by
    have h1 := hp2_7; simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at h1
    have h2 : (b₂ ∩ S7).card ≤ 4 := (card_le_card inter_subset_left).trans_eq hb2c
    omega
  have hsl_le3 : n 10 + n 11 + n 12 + n 13 + n 14 ≤ 3 := by
    have hsum : dotNat [0,0,0,0,0,0,0,0,0,0,1,1,1,1,1] n ≤ 3 := by
      rw [hdot _ (by decide) (fun v => if v ∈ B_last then 1 else 0) (fun v hv => by
        rw [k0_slc_getD _ (vType v).2, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ B_last
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; rfl)]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact (card_le_card fun v hv => (mem_filter.mp hv).2).trans_eq hBl3
    simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hsum; omega
  have hsl7_1_le1 : n 12 ≤ 1 := by
    rw [hsl7_1_eq]
    exact (card_le_card fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩).trans
      (hlin B_last (mem_filter.mp hBlL3).1 b₁ hb1L hBl1)
  have hsl7_2_le1 : n 13 ≤ 1 := by
    rw [hsl7_2_eq]
    exact (card_le_card fun v hv => mem_inter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.2⟩).trans
      (hlin B_last (mem_filter.mp hBlL3).1 b₂ hb2L hBl2)
  have hsl_w : 4 * n 10 + 3 * n 11 + 3 * n 12 + 3 * n 13 + 2 * n 14 + reqSl ≤ 12 := by
    have hsl := k7_sl_weight_bound (L3 := L3) (fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      hle5 B_last hBlL3 reqSl hreqSl
    rw [hBl3] at hsl
    have hsum_le : dotNat [0,0,0,0,0,0,0,0,0,0,4,3,3,3,2] n ≤ ∑ v ∈ B_last, (5 - d3 v) := by
      rw [hdot _ (by decide) (fun v => if v ∈ B_last then 5 - d3 v else 0) (fun v hv => by
        rw [k0_slw_getD _ (vType v).2, (hvT_spec v hv).2.1, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ B_last
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]; rfl)]
      rw [← sum_filter]; exact sum_le_sum_of_subset (fun v hv => (mem_filter.mp hv).2)
    simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hsum_le; dsimp only [d3] at hsum_le; omega
  have hout_all_le6 : n 0 + n 1 + n 2 + n 6 + n 7 + n 10 + n 11 + n 14 ≤ 6 := by
    have hsum : dotNat [1,1,1,0,0,0,1,1,0,0,1,1,0,0,1] n ≤ 6 := by
      rw [hdot _ (by decide) (fun v => if d4 v = 0 then 1 else 0) (fun v hv => by
        rw [k0_outall_getD _ (vType v).2, (hvT_spec v hv).2.2.1])]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hsub : T.filter (fun v => d4 v = 0) ⊆ Finset.univ \ (b₁ ∪ b₂) := fun v hv => by
        have hd40 := (mem_filter.mp hv).2; have h4 := k7_d4_eq_ite L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
        refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
        rcases mem_union.mp hu with h1 | h2
        · rw [if_pos h1] at h4; dsimp only [d4] at hd40; omega
        · rw [if_pos h2] at h4; dsimp only [d4] at hd40; omega
      have hu := card_union_add_card_inter b₁ b₂
      have hi := hlin b₁ hb1L b₂ hb2L hb12
      exact (card_le_card hsub).trans (by
        rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega)
    simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hsum; omega
  have hn_s : ∀ (t0 sc0 : ℕ) (ht0 : t0 < 15),
      (∀ v ∈ T, (vType v).1 = t0 → v = s ∧ sc_i = sc0) →
      (sc_i = sc0 → s ∈ T ∧ (vType s).1 = t0) →
      n t0 = if Nat.beq sc_i sc0 then 1 else 0 := fun t0 sc0 ht0 h1 h2 => by
    rw [← hn_cnt ⟨t0, ht0⟩]
    by_cases hsc : sc_i = sc0
    · rw [if_pos ((Iff.of_eq Nat.beq_eq).mpr hsc)]
      obtain ⟨hsT, hsv⟩ := h2 hsc
      have heq : T.filter (fun v => vType v = ⟨t0, ht0⟩) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hvT, hv⟩ => (h1 v hvT (congrArg Fin.val hv)).1, fun h => h ▸ ⟨hsT, Fin.ext hsv⟩⟩
      rw [heq, card_singleton]
    · rw [if_neg (by cases h : Nat.beq sc_i sc0; exact Bool.false_ne_true; exact absurd ((Iff.of_eq Nat.beq_eq).mp h) hsc)]
      have heq : T.filter (fun v => vType v = ⟨t0, ht0⟩) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false, not_and]
        intro hvT hv; exact hsc (h1 v hvT (congrArg Fin.val hv)).2
      rw [heq, card_empty]
  have hn0 : n 0 = if Nat.beq sc_i 0 then 1 else 0 := hn_s 0 0 (by omega)
    (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.1)
    (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := hsc0 h; dsimp only [d2] at this ⊢; omega⟩), by
      dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_pos (hsc0 h)]⟩)
  have hn2 : n 2 = if Nat.beq sc_i 1 then 1 else 0 := hn_s 2 1 (by omega)
    (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.2.1)
    (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc1 h).1; dsimp only [d2]; omega⟩), by
      dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc1 h).1; omega), if_pos (hsc1 h).1, if_pos rfl]⟩)
  have hn4 : n 4 = if Nat.beq sc_i 2 then 1 else 0 := hn_s 4 2 (by omega)
    (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.2.2.1)
    (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc2 h).1; dsimp only [d2]; omega⟩), by
      dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc2 h).1; omega),
        if_neg (by have := (hsc2 h).1; omega), if_pos (hsc2 h).1, if_pos (hs_b1_of_sc2 h), if_pos rfl]⟩)
  have hn7 : n 7 = if Nat.beq sc_i 3 then 1 else 0 := hn_s 7 3 (by omega)
    (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.2.2.2)
    (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc3 h).1; dsimp only [d2]; omega⟩), by
      dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc3 h).1; omega),
        if_neg (by have := (hsc3 h).1; omega), if_neg (by have := (hsc3 h).1; omega), if_pos (hsc3 h).1, if_pos rfl]⟩)
  have hn_zero_ge : ∀ (t0 d0 : ℕ) (ht0 : t0 < 15), (∀ v ∈ Finset.univ \ B_last, d2 v < d0) →
      (∀ v ∈ T, (vType v).1 = t0 → v ∉ B_last ∧ d2 v = d0) → n t0 = 0 := fun t0 d0 ht0 hlt hprop => by
    rw [← hn_cnt ⟨t0, ht0⟩]; refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
    obtain ⟨hnBl, hd2e⟩ := hprop v (mem_filter.mp hv).1 (congrArg Fin.val (mem_filter.mp hv).2)
    have := hlt v (mem_sdiff.mpr ⟨mem_univ _, hnBl⟩); omega
  let k2v : ℕ := if useB9 then (if sc_i = 1 ∨ sc_i = 2 then n 3 + n 4 else 0) else n 10
  let k3v : ℕ := if useB9 then (if sc_i = 1 ∨ sc_i = 2 then n 5 else 0) else n 11
  have hLinOk_gen : ∀ (hs : Bool), (hs = true → useB9 = true → sc_i = 1 ∨ sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4) →
      LinOk 15 (k7BaseRows 0 L3n 6 minOutD3 cap1 cap2 reqSl useB9 sc_i hs
        (if hs then n 1 else 0) (if hs then k2v else 0) (if hs then k3v else 0)) n := by
    intro hs hhs_ok r hr
    dsimp only [k7BaseRows] at hr
    have h02 : Nat.beq 0 2 = false := rfl
    have h01 : Nat.beq 0 1 = false := rfl
    have h00 : Nat.beq 0 0 = true := rfl
    rw [h02, h01, h00] at hr
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    rcases List.mem_append.mp hr with hr123 | hrSp
    · rcases List.mem_append.mp hr123 with hr12 | hrSc
      · rcases List.mem_append.mp hr12 with hrC | hrK
        · exact hCommon r hrC
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrK
          rcases hrK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
          ·
            by_cases hsc2_b : Nat.beq sc_i 2 = true
            · rw [if_pos hsc2_b]
              have hsc2_eq := Nat.eq_of_beq_eq_true hsc2_b
              have hw9 := hwlog9 (Or.inl hsc2_eq); rw [← ho9_1_eq, ← ho9_2_eq] at hw9
              exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
            · rw [if_neg hsc2_b]
              by_cases hu1 : (useB9 && Nat.beq sc_i 1) = true
              · rw [if_pos hu1]; rw [Bool.and_eq_true] at hu1
                have hsc1_eq := Nat.eq_of_beq_eq_true hu1.2
                have hw9 := hwlog9 (Or.inr ⟨hu1.1, hsc1_eq⟩); rw [← ho9_1_eq, ← ho9_2_eq] at hw9
                have hn4_0 : n 4 = 0 := by rw [hn4, if_neg (by rw [hsc1_eq]; decide)]
                exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
              · rw [if_neg hu1]
                have hnot : ¬ (sc_i = 2 ∨ (useB9 = true ∧ sc_i = 1)) := by
                  rintro (h2 | ⟨hu, h1⟩)
                  · exact hsc2_b ((Iff.of_eq Nat.beq_eq).mpr h2)
                  · exact hu1 (Bool.and_eq_true _ _ |>.mpr ⟨hu, (Iff.of_eq Nat.beq_eq).mpr h1⟩)
                have hw7 := hwlog7 hnot; rw [← hsl7_1_eq, ← hsl7_2_eq] at hw7
                exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
      · simp only [List.mem_append] at hrSc
        rcases hrSc with (((((h | h) | h) | h) | h) | h) | h
        · exact k7_fix_row_ok n 0 _ (by omega) hn0 r h
        · exact k7_fix_row_ok n 2 _ (by omega) hn2 r h
        · exact k7_fix_row_ok n 4 _ (by omega) hn4 r h
        · exact k7_fix_row_ok n 7 _ (by omega) hn7 r h
        · by_cases hle : Nat.ble 2 sc_i = true
          · rw [if_pos hle] at h; have h2le := Nat.le_of_ble_eq_true hle
            refine k7_fix_row_ok n 1 0 (by omega) (hn_zero_ge 1 10 (by omega) (fun v hv => by
              rcases (show sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h' | h' | h'
              · have := (hsc2 h').2.1 v hv; dsimp only [d2] at this ⊢; omega
              · have := (hsc3 h').2 v hv; dsimp only [d2] at this ⊢; omega
              · have := hsc4 h' v hv; dsimp only [d2] at this ⊢; omega)
              (fun v hvT h1 => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h1] at this; simp [k7TInSl] at this,
                by have := (hvT_spec v hvT).1; rw [h1] at this; exact this⟩)) r h
          · rw [if_neg hle] at h; simp at h
        · by_cases hle : Nat.ble 3 sc_i = true
          · rw [if_pos hle] at h; have h3le := Nat.le_of_ble_eq_true hle
            rcases List.mem_append.mp h with h3 | h5
            · refine k7_fix_row_ok n 3 0 (by omega) (hn_zero_ge 3 9 (by omega) (fun v hv => by
                rcases (show sc_i = 3 ∨ sc_i = 4 by omega) with h' | h'
                · have := (hsc3 h').2 v hv; dsimp only [d2] at this ⊢; omega
                · have := hsc4 h' v hv; dsimp only [d2] at this ⊢; omega)
                (fun v hvT h3' => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h3'] at this; simp [k7TInSl] at this,
                  by have := (hvT_spec v hvT).1; rw [h3'] at this; exact this⟩)) r h3
            · refine k7_fix_row_ok n 5 0 (by omega) (hn_zero_ge 5 9 (by omega) (fun v hv => by
                rcases (show sc_i = 3 ∨ sc_i = 4 by omega) with h' | h'
                · have := (hsc3 h').2 v hv; dsimp only [d2] at this ⊢; omega
                · have := hsc4 h' v hv; dsimp only [d2] at this ⊢; omega)
                (fun v hvT h5' => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h5'] at this; simp [k7TInSl] at this,
                  by have := (hvT_spec v hvT).1; rw [h5'] at this; exact this⟩)) r h5
          · rw [if_neg hle] at h; simp at h
        · by_cases hle : Nat.ble 4 sc_i = true
          · rw [if_pos hle] at h; have h4le := Nat.le_of_ble_eq_true hle
            refine k7_fix_row_ok n 6 0 (by omega) (hn_zero_ge 6 8 (by omega) (fun v hv => by have := hsc4 (by omega) v hv; dsimp only [d2] at this ⊢; omega)
              (fun v hvT h6 => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h6] at this; simp [k7TInSl] at this,
                by have := (hvT_spec v hvT).1; rw [h6] at this; exact this⟩)) r h
          · rw [if_neg hle] at h; simp at h
    · cases hs
      · simp at hrSp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_false, List.mem_append] at hrSp
        rcases hrSp with h1 | h23
        · exact k7_fix_row_ok n 1 (n 1) (by omega) rfl r h1
        · cases useB9
          · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at h23
            rcases h23 with h10 | h11
            · exact k7_fix_row_ok n 10 (n 10) (by omega) rfl r h10
            · exact k7_fix_row_ok n 11 (n 11) (by omega) rfl r h11
          · simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h23
            have hsc_pos := hhs_ok rfl rfl
            have hk23_eq : k2v = n 3 + n 4 ∧ k3v = n 5 := by
              rcases hsc_pos with h1 | h2 | h3 | h4
              · exact ⟨by dsimp only [k2v]; simp [h1], by dsimp only [k3v]; simp [h1]⟩
              · exact ⟨by dsimp only [k2v]; simp [h2], by dsimp only [k3v]; simp [h2]⟩
              · have hn3_0 : n 3 = 0 := hn_zero_ge 3 9 (by omega) (fun v hv => by have := (hsc3 h3).2 v hv; dsimp only [d2] at this ⊢; omega)
                  (fun v hvT h => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h] at this; simp [k7TInSl] at this,
                    by have := (hvT_spec v hvT).1; rw [h] at this; exact this⟩)
                have hn4_0 : n 4 = 0 := by rw [hn4, if_neg (by rw [h3]; decide)]
                have hn5_0 : n 5 = 0 := hn_zero_ge 5 9 (by omega) (fun v hv => by have := (hsc3 h3).2 v hv; dsimp only [d2] at this ⊢; omega)
                  (fun v hvT h => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h] at this; simp [k7TInSl] at this,
                    by have := (hvT_spec v hvT).1; rw [h] at this; exact this⟩)
                exact ⟨by dsimp only [k2v]; rw [if_pos rfl, if_neg (by omega)]; omega,
                       by dsimp only [k3v]; rw [if_pos rfl, if_neg (by omega)]; omega⟩
              · have hn3_0 : n 3 = 0 := hn_zero_ge 3 9 (by omega) (fun v hv => by have := hsc4 h4 v hv; dsimp only [d2] at this ⊢; omega)
                  (fun v hvT h => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h] at this; simp [k7TInSl] at this,
                    by have := (hvT_spec v hvT).1; rw [h] at this; exact this⟩)
                have hn4_0 : n 4 = 0 := by rw [hn4, if_neg (by rw [h4]; decide)]
                have hn5_0 : n 5 = 0 := hn_zero_ge 5 9 (by omega) (fun v hv => by have := hsc4 h4 v hv; dsimp only [d2] at this ⊢; omega)
                  (fun v hvT h => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h] at this; simp [k7TInSl] at this,
                    by have := (hvT_spec v hvT).1; rw [h] at this; exact this⟩)
                exact ⟨by dsimp only [k2v]; rw [if_pos rfl, if_neg (by omega)]; omega,
                       by dsimp only [k3v]; rw [if_pos rfl, if_neg (by omega)]; omega⟩
            rcases h23 with (rfl | rfl) | h5
            · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
            · exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
            · exact k7_fix_row_ok n 5 k3v (by omega) hk23_eq.2.symm r h5
  have hk1_lt : n 1 < if Nat.ble 2 sc_i then 1 else 6 := by
    by_cases h2 : Nat.ble 2 sc_i = true
    · rw [if_pos h2]; have h2le := Nat.le_of_ble_eq_true h2
      have hn1_0 : n 1 = 0 := hn_zero_ge 1 10 (by omega) (fun v hv => by
        rcases (show sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h' | h' | h'
        · have := (hsc2 h').2.1 v hv; dsimp only [d2] at this ⊢; omega
        · have := (hsc3 h').2 v hv; dsimp only [d2] at this ⊢; omega
        · have := hsc4 h' v hv; dsimp only [d2] at this ⊢; omega)
        (fun v hvT h => ⟨by by_contra hvBl; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hvBl, h] at this; simp [k7TInSl] at this,
          by have := (hvT_spec v hvT).1; rw [h] at this; exact this⟩)
      omega
    · rw [if_neg h2]
      have h01 : sc_i = 0 ∨ sc_i = 1 := by
        cases hb : Nat.ble 2 sc_i
        · have : ¬ 2 ≤ sc_i := fun h => by rw [(Iff.of_eq Nat.ble_eq).mpr h] at hb; exact Bool.noConfusion hb
          omega
        · exact absurd hb h2
      have hge1 : 1 ≤ n 0 + n 2 := by
        rcases h01 with h0 | h1
        · rw [hn0, if_pos ((Iff.of_eq Nat.beq_eq).mpr h0)]; omega
        · rw [hn2, if_pos ((Iff.of_eq Nat.beq_eq).mpr h1)]; omega
      omega
  have hk2_lt : k2v < 5 := by dsimp only [k2v]; split_ifs <;> omega
  have hk3_lt : k3v < 5 := by dsimp only [k3v]; split_ifs <;> omega
  have hbox : (if useB9 then
      Nat.ble k2v cap1 && Nat.ble k3v cap2 && Nat.ble k3v k2v && (!Nat.beq sc_i 2 || Nat.blt 0 k2v)
    else
      Nat.ble (4 * k2v + 3 * k3v) ((if Nat.beq 0 2 then 16 else 12) - reqSl) &&
      Nat.ble (k2v + k3v) (if Nat.beq 0 2 then 4 else 3) &&
      (Nat.beq 0 2 || !Nat.beq sc_i 1 || Nat.ble (n 1 + 1 + k2v + k3v) 6)) = true := by
    cases huse : useB9
    · have h02 : Nat.beq 0 2 = false := rfl
      rw [h02]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      have hk2e : k2v = n 10 := by dsimp only [k2v]; rw [huse]; rfl
      have hk3e : k3v = n 11 := by dsimp only [k3v]; rw [huse]; rfl
      rw [hk2e, hk3e]
      refine ⟨⟨(Iff.of_eq Nat.ble_eq).mpr (by omega), (Iff.of_eq Nat.ble_eq).mpr (by omega)⟩, ?_⟩
      by_cases h1 : sc_i = 1
      · right; apply (Iff.of_eq Nat.ble_eq).mpr
        have hn2_1 : n 2 = 1 := by rw [hn2, if_pos ((Iff.of_eq Nat.beq_eq).mpr h1)]
        omega
      · left; cases hb : Nat.beq sc_i 1; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h1
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      by_cases h12 : sc_i = 1 ∨ sc_i = 2
      · have hk2e : k2v = n 3 + n 4 := by dsimp only [k2v]; rw [huse, if_pos rfl, if_pos h12]
        have hk3e : k3v = n 5 := by dsimp only [k3v]; rw [huse, if_pos rfl, if_pos h12]
        rw [hk2e, hk3e]
        have hw9 : n 5 ≤ n 3 + n 4 := by
          have := hwlog9 (by rcases h12 with h1 | h2; exact Or.inr ⟨huse, h1⟩; exact Or.inl h2)
          rw [← ho9_1_eq, ← ho9_2_eq] at this; exact this
        refine ⟨⟨⟨(Iff.of_eq Nat.ble_eq).mpr ho9_1_le, (Iff.of_eq Nat.ble_eq).mpr ho9_2_le⟩, (Iff.of_eq Nat.ble_eq).mpr hw9⟩, ?_⟩
        by_cases h2 : sc_i = 2
        · right; apply (Iff.of_eq Nat.blt_eq).mpr
          have hn4_1 : n 4 = 1 := by rw [hn4, if_pos ((Iff.of_eq Nat.beq_eq).mpr h2)]
          omega
        · left; cases hb : Nat.beq sc_i 2; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h2
      · have hk2e : k2v = 0 := by dsimp only [k2v]; rw [huse, if_pos rfl, if_neg h12]
        have hk3e : k3v = 0 := by dsimp only [k3v]; rw [huse, if_pos rfl, if_neg h12]
        rw [hk2e, hk3e]
        refine ⟨⟨⟨(Iff.of_eq Nat.ble_eq).mpr (Nat.zero_le _), (Iff.of_eq Nat.ble_eq).mpr (Nat.zero_le _)⟩, rfl⟩, Or.inl ?_⟩
        cases hb : Nat.beq sc_i 2; rfl; exact absurd (Or.inr (Nat.eq_of_beq_eq_true hb)) h12
  obtain ⟨htid_lt, hmeta_sc, hmeta_rest⟩ := k7CheckGetTid_sound 0 6 cap1 cap2 reqSl useB9 5 (fun _ _ _ _ => false) nCells getTid cmeta
    htid sc_i (n 1) k2v k3v (by omega) hk1_lt hk2_lt hk3_lt hbox rfl
  set tid := getTid sc_i (n 1) k2v k3v
  have hmon_t := (allN_true_iff _ _).mp hmon tid htid_lt
  have hdem_t := (allN_true_iff _ _).mp hdem tid htid_lt
  have hcap_t := (allN_true_iff _ _).mp hcap tid htid_lt
  have hLin_t : LinOk 15 (k7BaseRows 0 L3n 6 minOutD3 cap1 cap2 reqSl useB9 (cmeta tid).1 (cmeta tid).2.1
      (cmeta tid).2.2.1 (cmeta tid).2.2.2.1 (cmeta tid).2.2.2.2) n := by
    rcases hmeta_rest with ⟨hhs, ha, hb, hc⟩ | ⟨hhs, ha, hb, hc⟩
    · rw [hmeta_sc, hhs, ha, hb, hc]; exact hLinOk_gen false (fun h => by cases h)
    · rw [hmeta_sc, hhs, ha, hb, hc]
      refine hLinOk_gen true (fun _ huse => ?_)
      by_cases h0 : sc_i = 0
      · exfalso
        have hk20 : k2v = 0 := by dsimp only [k2v]; rw [huse, if_pos rfl, if_neg (by omega)]
        have hk30 : k3v = 0 := by dsimp only [k3v]; rw [huse, if_pos rfl, if_neg (by omega)]
        have hn1_lt6 : n 1 < 6 := by rw [h0] at hk1_lt; exact hk1_lt
        have hfalse := huseB9_sc0 huse (n 1) hn1_lt6
        have htid_eq : tid = getTid 0 (n 1) 0 0 := by dsimp only [tid]; rw [h0, hk20, hk30]
        rw [← htid_eq, hhs] at hfalse; exact Bool.noConfusion hfalse
      · omega
  refine k7_close_of_capcert L hsize hlin hcov hb4 hInd3Free hno6 c3 hc3 c_last hc_last_1
    cAct hcAct_inj hcAct_ne k4Mask hk4 0 L3n 6 minOutD3 cap1 cap2 reqSl 0 1 (tbl tid).1 useB9
    (cmeta tid).1 (cmeta tid).2.1 (cmeta tid).2.2.1 (cmeta tid).2.2.2.1 (cmeta tid).2.2.2.2
    w (tbl tid).2 (cert tid) n hw hmon_t hcap_t hLin_t hQuad
    s hs_not_last T need vType ?_ ?_ ?_ ?_ hn_cnt ?_ ?_ ?_
  · dsimp only [need, d2]; rw [if_neg (mem_sdiff.mp hsU).2]; split_ifs with h7 hsc
    · omega
    · have h4 : sc_i = 4 := by omega
      have := hsc4 h4 s hsU; omega
    · omega
  · intro v hvs; dsimp only [need, d2]; split_ifs <;> omega
  · intro v hv; rw [hSuppBl] at hv; dsimp only [need, d2]; rw [if_pos hv]; split_ifs <;> omega
  · intro v hvT; dsimp only [need]
    by_cases hvBl : v ∈ B_last
    · rw [if_pos hvBl, if_neg (fun h6 => hvT (mem_union_right _ (mem_filter.mpr ⟨hvBl, h6⟩)))]
    · rw [if_neg hvBl, if_neg (fun h7 => hvT (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvBl⟩, h7⟩)))]
  · intro i
    have hsub : T.filter (fun v => k7IsOut 0 (vType v).1 = true ∧ v ∉ colorSupp c3 (cAct i)) ⊆
        (Finset.univ \ (b₁ ∪ b₂)) \ colorSupp c3 (cAct i) := fun v hv => by
      have hvT := (mem_filter.mp hv).1; have hout := (mem_filter.mp hv).2.1; have hnot := (mem_filter.mp hv).2.2
      have hd40 : d4 v = 0 := by
        rw [(hvT_spec v hvT).2.2.1]; dsimp only [k7IsOut] at hout; exact Nat.eq_of_beq_eq_true hout
      have h4 := k7_d4_eq_ite L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩, hnot⟩
      rcases mem_union.mp hu with h1 | h2
      · rw [if_pos h1] at h4; dsimp only [d4] at hd40; omega
      · rw [if_pos h2] at h4; dsimp only [d4] at hd40; omega
    have hk3 := k7_k3_out_cap L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 hle2 (cAct i)
    dsimp only at hk3; rw [hw i] at hk3
    have hOut6 : (Finset.univ \ (b₁ ∪ b₂) : Block13).card ≤ 6 := by
      have hu := card_union_add_card_inter b₁ b₂
      have hi := hlin b₁ hb1L b₂ hb2L hb12
      rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin]; omega
    exact (card_le_card hsub).trans (by rw [card_sdiff, inter_comm]; omega)
  · intro v hvT i hcb
    rcases k0_cb_props (vType v).1 i.1 (vType v).2 hcb with ⟨hi0, h1⟩ | ⟨hi1, h2⟩
    · have hv1 : v ∈ b₁ := (hvT_spec v hvT).2.2.2.2.2.1.mpr h1
      rw [show i = 0 from Fin.ext hi0]; simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨⟨b₁, hb1L3⟩, hc1', hv1⟩
    · have hv2 : v ∈ b₂ := (hvT_spec v hvT).2.2.2.2.2.2.1.mpr h2
      rw [show i = 1 from Fin.ext hi1]; simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨⟨b₂, hb2L3⟩, hc2', hv2⟩
  · intro v hvT
    obtain ⟨h2, h3, h4, hsl, hnd, hb1m, hb2m, _⟩ := hvT_spec v hvT
    refine ⟨h2, h3, hSuppBl.symm ▸ hsl, hnd, ?_⟩
    exact k7_forb_dem_of_checkDem (L3 := L3) (fun b hb => (mem_filter.mp hb).2)
      b₁ b₂ hb1c hb2c (fun b hb => hb3 b (mem_filter.mp hb).1) c3 hc3 hle2 c_last cAct hcAct_inj hcAct_ne
      0 (tbl tid).1 0 1 w k4Mask (tbl tid).2 hw hdem_t
      (fun _ => ⟨by omega, hb1L3, hc1'⟩)
      ⟨fun _ => ⟨by omega, hb2L3, hc2'⟩, fun h => by omega, fun h => by omega⟩
      (fun _ => ⟨rfl, rfl⟩) (fun h => by omega) v (vType v) h3 (hSuppBl.symm ▸ hsl)
      (by
        have hfk := k0_fk_props (vType v).1 (vType v).2
        have hnot12_of_d40 : k7TD4 0 (vType v).1 = 0 → v ∉ b₁ ∧ v ∉ b₂ := fun hd40 => by
          have h4' := k7_d4_eq_ite L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
          have hd40' : d4 v = 0 := h4.trans hd40
          refine ⟨fun h1 => ?_, fun h2' => ?_⟩
          · rw [if_pos h1] at h4'; dsimp only [d4] at hd40'; omega
          · rw [if_pos h2'] at h4'; dsimp only [d4] at hd40'; omega
        have hb1_not2 : (vType v).1 = 3 ∨ (vType v).1 = 4 ∨ (vType v).1 = 8 ∨ (vType v).1 = 12 → v ∈ b₁ ∧ v ∉ b₂ := fun h1t =>
          ⟨hb1m.mpr h1t, fun h2' => by
            have h2t := hb2m.mp h2'
            rcases h1t with e | e | e | e <;> rcases h2t with f | f | f <;> omega⟩
        have hb2_not1 : (vType v).1 = 5 ∨ (vType v).1 = 9 ∨ (vType v).1 = 13 → v ∈ b₂ ∧ v ∉ b₁ := fun h2t =>
          ⟨hb2m.mpr h2t, fun h1' => by
            have h1t := hb1m.mp h1'
            rcases h2t with e | e | e <;> rcases h1t with f | f | f | f <;> omega⟩
        refine ⟨fun h => Or.inl (hnot12_of_d40 (hfk.1 (Or.inl h))),
                fun h => Or.inl (hnot12_of_d40 (hfk.1 (Or.inr (Or.inl h)))),
                fun h => hnot12_of_d40 (hfk.1 (Or.inr (Or.inr h))),
                fun h => absurd h hfk.2.1,
                fun h => absurd h hfk.2.2.1,
                fun h => ⟨rfl, hb1_not2 (hfk.2.2.2.1 (Or.inl h))⟩,
                fun h => ⟨rfl, hb2_not1 (hfk.2.2.2.2 (Or.inl h))⟩,
                fun h => ⟨rfl, hb1_not2 (hfk.2.2.2.1 (Or.inr h))⟩,
                fun h => ⟨rfl, hb2_not1 (hfk.2.2.2.2 (Or.inr h))⟩⟩)

lemma k7_close_kind0 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hle5 : ∀ v : Fin 13, ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
    (hW12 : 12 ≤ ((L.filter fun b : Block13 => 3 ≤ b.card).biUnion id).card)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b : Block13 => 3 ≤ b.card, ∃ B ∈ L.filter fun b : Block13 => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b : Block13 => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7)
    (hc_last_1 : ((L.filter fun b : Block13 => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (hc1 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₁ → c3 X = cAct 0)
    (hc2 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₂ → c3 X = cAct 1)
    (L3n minOutD3 cap1 reqSl nCells : ℕ) (useB9 : Bool) (w : ℕ → ℕ) (k4Mask : ℕ → Bool)
    (tbl : ℕ → ℕ × (ℕ → ℕ → ℕ → ℕ)) (cert : ℕ → ℕ → ℕ → CapCert)
    (cmeta : ℕ → ℕ × Bool × ℕ × ℕ × ℕ) (getTid : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hL3_eq : (L.filter fun b : Block13 => 3 ≤ b.card).card = L3n)
    (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (hw01 : w 0 = w 1)
    (hk4_0 : k4Mask 0 = false) (hk4_1 : k4Mask 1 = false)
    (hk4 : True)
    (hminOut : minOutD3 ≤ (L3n - 2) + (Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (cAct i)).card = 7).card)
    (hcap1 : (b₁.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1).card ≤ cap1)
    (hcap2 : (b₂.filter fun v => ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun x => v ∈ x).card = 1).card ≤ cap1)
    (hcap1_le4 : cap1 ≤ 4)
    (hreqSl : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), c3 X = c_last →
      reqSl ≤ (((L.filter fun b : Block13 => 3 ≤ b.card).erase X.1).filter fun B => (X.1 ∩ B).Nonempty).card)
    (hreqSl_le12 : reqSl ≤ 12)
    (hmon : allN nCells (fun i => let (D, M) := tbl i; k7CheckMonLeD 15 D M) = true)
    (hdem : allN nCells (fun i => let (D, M) := tbl i; k7CheckDem 0 D w k4Mask 0 1 M) = true)
    (hcap : allN nCells (fun i => let (D, M) := tbl i; let (sc, hs, k1, k2, k3) := cmeta i;
      k7CheckCellCap 0 L3n 6 minOutD3 cap1 cap1 reqSl 0 1 D useB9 sc hs k1 k2 k3 w M (cert i)) = true)
    (htid : k7CheckGetTid 0 6 cap1 cap1 reqSl useB9 5 (fun _ _ _ _ => false) nCells getTid cmeta = true)
    (huseB9_sc0 : useB9 = true → ∀ k1 < 6, (cmeta (getTid 0 k1 0 0)).2.1 = false) :
    ∃ sw : Bool, K7Flow L c3 c_last (if sw then k7SwapCAct cAct else cAct) (fun i => k4Mask i.1) := by
  let L3 := L.filter fun b : Block13 => 3 ≤ b.card
  let d2 (v : Fin 13) := (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  obtain ⟨B_last, hBlL3, hcBl, hSuppBl⟩ := k7_singleton_block c3 c_last hc_last_1
  have hBl1 : B_last ≠ b₁ := fun h => hcAct_ne 0 ((hc1 ⟨b₁, hb1L3⟩ rfl) ▸ (congrArg c3 (Subtype.ext h.symm)).trans hcBl)
  have hBl2 : B_last ≠ b₂ := fun h => hcAct_ne 1 ((hc2 ⟨b₂, hb2L3⟩ rfl) ▸ (congrArg c3 (Subtype.ext h.symm)).trans hcBl)
  have hBl3 : B_last.card = 3 := by
    have hge3 := (mem_filter.mp hBlL3).2; have hle3 := hb3 B_last (mem_filter.mp hBlL3).1 hBl1 hBl2; omega
  obtain ⟨s, sc_i, hsU, hsc_le4, hsc0, hsc1, hsc2, hsc3, hsc4⟩ :=
    k7_pick_s_and_sc L hsize hlin hcov b₁ b₂ B_last hb1L hb2L hb12 hb1c hb2c hb3 (by omega)
  have hreqSl' := hreqSl ⟨B_last, hBlL3⟩ hcBl
  by_cases hcond : sc_i = 2 ∨ (useB9 = true ∧ sc_i = 1)
  · by_cases hord : ((Finset.univ \ B_last).filter fun v => d2 v = 9 ∧ v ∈ b₂).card ≤
        ((Finset.univ \ B_last).filter fun v => d2 v = 9 ∧ v ∈ b₁).card
    · exact ⟨false, k7_close_kind0_ordered L hsize hlin hcov hb4 hle5 hW12 hInd3Free hno6
        b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 hc2
        B_last hBlL3 hcBl hSuppBl hBl1 hBl2 hBl3 s sc_i hsU hsc_le4 hsc0 hsc1 hsc2 hsc3 hsc4
        L3n minOutD3 cap1 cap1 reqSl nCells useB9 w k4Mask tbl cert cmeta getTid
        hL3_eq hw hk4 hminOut hcap1 hcap2 hcap1_le4 hcap1_le4 hreqSl' hreqSl_le12
        (fun _ => hord) (fun h => absurd hcond h) hmon hdem hcap htid huseB9_sc0⟩
    · obtain ⟨hsinj, hsne, hsw, hsk4, hs0, hs1⟩ :=
        k7SwapCAct_props c3 c_last cAct hcAct_inj hcAct_ne w hw hw01 k4Mask hk4 hk4_0 hk4_1
      obtain ⟨s', sc_i', hsU', hsc_le4', hsc0', hsc1', hsc2', hsc3', hsc4'⟩ :=
        k7_pick_s_and_sc L hsize hlin hcov b₂ b₁ B_last hb2L hb1L hb12.symm hb2c hb1c (fun b hb h2 h1 => hb3 b hb h1 h2) (by omega)
      have hsc_eq : sc_i' = sc_i := by
        rcases hcond with rfl | ⟨_, rfl⟩
        · by_contra hne
          rcases (show sc_i' = 0 ∨ sc_i' = 1 ∨ sc_i' = 3 ∨ sc_i' = 4 by omega) with h | h | h | h
          · have := hsc0' h; have := (hsc2 rfl).2.1 s' hsU'; omega
          · have := (hsc1' h).1; have := (hsc2 rfl).2.1 s' hsU'; omega
          · have := (hsc3' h).2 s hsU; have := (hsc2 rfl).1; omega
          · have := hsc4' h s hsU; have := (hsc2 rfl).1; omega
        · by_contra hne
          rcases (show sc_i' = 0 ∨ sc_i' = 2 ∨ sc_i' = 3 ∨ sc_i' = 4 by omega) with h | h | h | h
          · have := hsc0' h; have := (hsc1 rfl).2 s' hsU'; omega
          · have := (hsc2' h).2.1 s hsU; have := (hsc1 rfl).1; omega
          · have := (hsc3' h).2 s hsU; have := (hsc1 rfl).1; omega
          · have := hsc4' h s hsU; have := (hsc1 rfl).1; omega
      have hminOut' : minOutD3 ≤ (L3n - 2) + (Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (k7SwapCAct cAct i)).card = 7).card := by
        refine hminOut.trans_eq (congrArg _ ?_)
        refine card_bij (fun i _ => if i = 0 then 1 else if i = 1 then 0 else i)
          (fun i hi => by
            have h7 := (mem_filter.mp hi).2; simp only [mem_filter, mem_univ, true_and]
            split_ifs with h0 h1
            · rw [hs1, ← h0]; exact h7
            · rw [hs0, ← h1]; exact h7
            · dsimp only [k7SwapCAct]; rw [if_neg h0, if_neg h1]; exact h7)
          (fun i _ j _ heq => by fin_cases i <;> fin_cases j <;> simp only [↓reduceIte] at heq <;> first | rfl | cases heq)
          (fun j hj => by
            have h7 := (mem_filter.mp hj).2
            refine ⟨if j = 0 then 1 else if j = 1 then 0 else j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · split_ifs with h0 h1
              · rw [← hs0, ← h0]; exact h7
              · rw [← hs1, ← h1]; exact h7
              · dsimp only [k7SwapCAct] at h7; rw [if_neg h0, if_neg h1] at h7; exact h7
            · split_ifs <;> subst_vars <;> first | rfl | contradiction)
      exact ⟨true, k7_close_kind0_ordered L hsize hlin hcov hb4 hle5 hW12 hInd3Free hno6
        b₂ b₁ hb2L hb1L hb12.symm hb2c hb1c (fun b hb h2 h1 => hb3 b hb h1 h2) c3 hc3 c_last hc_last_1
        (k7SwapCAct cAct) hsinj hsne (fun X hX => (hc2 X hX).trans hs0.symm) (fun X hX => (hc1 X hX).trans hs1.symm)
        B_last hBlL3 hcBl hSuppBl hBl2 hBl1 hBl3 s' sc_i' hsU' hsc_le4' hsc0' hsc1' hsc2' hsc3' hsc4'
        L3n minOutD3 cap1 cap1 reqSl nCells useB9 w k4Mask tbl cert cmeta getTid
        hL3_eq hsw hsk4 hminOut' hcap2 hcap1 hcap1_le4 hcap1_le4 hreqSl' hreqSl_le12
        (fun _ => by dsimp only [d2] at hord; omega) (fun h => absurd (hsc_eq ▸ hcond) h) hmon hdem hcap htid huseB9_sc0⟩
  · by_cases hord : (B_last.filter fun v => d2 v = 7 ∧ v ∈ b₂).card ≤
        (B_last.filter fun v => d2 v = 7 ∧ v ∈ b₁).card
    · exact ⟨false, k7_close_kind0_ordered L hsize hlin hcov hb4 hle5 hW12 hInd3Free hno6
        b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 hc2
        B_last hBlL3 hcBl hSuppBl hBl1 hBl2 hBl3 s sc_i hsU hsc_le4 hsc0 hsc1 hsc2 hsc3 hsc4
        L3n minOutD3 cap1 cap1 reqSl nCells useB9 w k4Mask tbl cert cmeta getTid
        hL3_eq hw hk4 hminOut hcap1 hcap2 hcap1_le4 hcap1_le4 hreqSl' hreqSl_le12
        (fun h => absurd h hcond) (fun _ => hord) hmon hdem hcap htid huseB9_sc0⟩
    · obtain ⟨hsinj, hsne, hsw, hsk4, hs0, hs1⟩ :=
        k7SwapCAct_props c3 c_last cAct hcAct_inj hcAct_ne w hw hw01 k4Mask hk4 hk4_0 hk4_1
      obtain ⟨s', sc_i', hsU', hsc_le4', hsc0', hsc1', hsc2', hsc3', hsc4'⟩ :=
        k7_pick_s_and_sc L hsize hlin hcov b₂ b₁ B_last hb2L hb1L hb12.symm hb2c hb1c (fun b hb h2 h1 => hb3 b hb h1 h2) (by omega)
      have hsc_eq : sc_i' = sc_i := by
        rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 3 ∨ sc_i = 4 by
          have : sc_i ≠ 2 := fun h => hcond (Or.inl h); omega) with rfl | rfl | rfl | rfl
        · by_contra hne
          rcases (show sc_i' = 1 ∨ sc_i' = 2 ∨ sc_i' = 3 ∨ sc_i' = 4 by omega) with h | h | h | h
          · have := (hsc1' h).2 s hsU; have := hsc0 rfl; omega
          · have := (hsc2' h).2.1 s hsU; have := hsc0 rfl; omega
          · have := (hsc3' h).2 s hsU; have := hsc0 rfl; omega
          · have := hsc4' h s hsU; have := hsc0 rfl; omega
        · by_contra hne
          rcases (show sc_i' = 0 ∨ sc_i' = 2 ∨ sc_i' = 3 ∨ sc_i' = 4 by omega) with h | h | h | h
          · have := hsc0' h; have := (hsc1 rfl).2 s' hsU'; omega
          · have := (hsc2' h).2.1 s hsU; have := (hsc1 rfl).1; omega
          · have := (hsc3' h).2 s hsU; have := (hsc1 rfl).1; omega
          · have := hsc4' h s hsU; have := (hsc1 rfl).1; omega
        · by_contra hne
          rcases (show sc_i' = 0 ∨ sc_i' = 1 ∨ sc_i' = 2 ∨ sc_i' = 4 by omega) with h | h | h | h
          · have := hsc0' h; have := (hsc3 rfl).2 s' hsU'; omega
          · have := (hsc1' h).1; have := (hsc3 rfl).2 s' hsU'; omega
          · have := (hsc2' h).1; have := (hsc3 rfl).2 s' hsU'; omega
          · have := hsc4' h s hsU; have := (hsc3 rfl).1; omega
        · by_contra hne
          rcases (show sc_i' = 0 ∨ sc_i' = 1 ∨ sc_i' = 2 ∨ sc_i' = 3 by omega) with h | h | h | h
          · have := hsc0' h; have := hsc4 rfl s' hsU'; omega
          · have := (hsc1' h).1; have := hsc4 rfl s' hsU'; omega
          · have := (hsc2' h).1; have := hsc4 rfl s' hsU'; omega
          · have := (hsc3' h).1; have := hsc4 rfl s' hsU'; omega
      have hminOut' : minOutD3 ≤ (L3n - 2) + (Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (k7SwapCAct cAct i)).card = 7).card := by
        refine hminOut.trans_eq (congrArg _ ?_)
        refine card_bij (fun i _ => if i = 0 then 1 else if i = 1 then 0 else i)
          (fun i hi => by
            have h7 := (mem_filter.mp hi).2; simp only [mem_filter, mem_univ, true_and]
            split_ifs with h0 h1
            · rw [hs1, ← h0]; exact h7
            · rw [hs0, ← h1]; exact h7
            · dsimp only [k7SwapCAct]; rw [if_neg h0, if_neg h1]; exact h7)
          (fun i _ j _ heq => by fin_cases i <;> fin_cases j <;> simp only [↓reduceIte] at heq <;> first | rfl | cases heq)
          (fun j hj => by
            have h7 := (mem_filter.mp hj).2
            refine ⟨if j = 0 then 1 else if j = 1 then 0 else j, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · split_ifs with h0 h1
              · rw [← hs0, ← h0]; exact h7
              · rw [← hs1, ← h1]; exact h7
              · dsimp only [k7SwapCAct] at h7; rw [if_neg h0, if_neg h1] at h7; exact h7
            · split_ifs <;> subst_vars <;> first | rfl | contradiction)
      exact ⟨true, k7_close_kind0_ordered L hsize hlin hcov hb4 hle5 hW12 hInd3Free hno6
        b₂ b₁ hb2L hb1L hb12.symm hb2c hb1c (fun b hb h2 h1 => hb3 b hb h1 h2) c3 hc3 c_last hc_last_1
        (k7SwapCAct cAct) hsinj hsne (fun X hX => (hc2 X hX).trans hs0.symm) (fun X hX => (hc1 X hX).trans hs1.symm)
        B_last hBlL3 hcBl hSuppBl hBl2 hBl1 hBl3 s' sc_i' hsU' hsc_le4' hsc0' hsc1' hsc2' hsc3' hsc4'
        L3n minOutD3 cap1 cap1 reqSl nCells useB9 w k4Mask tbl cert cmeta getTid
        hL3_eq hsw hsk4 hminOut' hcap2 hcap1 hcap1_le4 hcap1_le4 hreqSl' hreqSl_le12
        (fun h => absurd (hsc_eq ▸ h) hcond) (fun _ => by dsimp only [d2] at hord; omega) hmon hdem hcap htid huseB9_sc0⟩

private def mkStep (b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, v) :: rest => if Nat.blt b k then mkStep b rest else v
private def gM (rows : List (List (List (ℕ × ℕ)))) (t c b : ℕ) : ℕ := mkStep b ((rows.getD t []).getD c [])
private def mZero (_ _ _ : ℕ) : ℕ := 0
private abbrev L := CapCert.leaf
private abbrev V := CapCert.splitVar
private abbrev H := CapCert.secH7
private abbrev E := CapCert.secH8
private abbrev O := CapCert.secOH
private def Z : CapCert := CapCert.leaf 0 0 0 []
private def I (ys : List (ℕ × ℕ)) : CapCert := CapCert.leaf 0 0 0 ys
private def A (lt lo : ℕ) : CapCert := CapCert.leaf lt lo 1 []
private def F (lt lo : ℕ) (ys : List (ℕ × ℕ)) : CapCert := CapCert.leaf lt lo 1 ys
private def gC (cols : List (List CapCert)) (c b : ℕ) : CapCert := (cols.getD c []).getD (if Nat.beq b 0 then 0 else b - 1) Z

def w_P12 : ℕ → ℕ := (fun c => (if Nat.blt c 3 then (if Nat.blt c 1 then 7 else (if Nat.blt c 2 then 7 else 6)) else (if Nat.blt c 4 then 3 else (if Nat.blt c 5 then 3 else 3))))
def k4_P12 : ℕ → Bool := (fun _ => false)
noncomputable def m_P12_0 : ℕ → ℕ → ℕ → ℕ := gM [[[(5,60)],[(4,60)],[(4,36)],[(6,60)],[(5,27)],[(5,57)]],[[(4,60)],[(4,50),(3,36)],[(3,36)],[(5,54)],[(5,54),(4,46)],[(4,54)]],[],[[],[(3,14)],[(3,36)],[(4,40)],[(4,49)],[(4,41)]],[],[[(3,14)],[],[(3,36)],[(4,40)],[(4,49)],[(4,41)]],[[(3,36)],[(3,36),(2,19)],[(4,36),(3,18)],[(6,47),(5,43),(4,30)],[(6,47),(5,34),(4,25)],[(6,47),(5,32),(4,29)]],[],[[],[(2,10)],[(3,10)],[(5,20),(4,18)],[(5,20),(4,15)],[(5,20),(4,17)]],[[(2,14)],[],[(3,10)],[(4,18)],[(5,18),(4,15)],[(5,18),(4,17)]],[[(4,60)],[(3,40)],[(3,20)],[(5,60)],[(4,60)],[(4,60)]],[[(3,37)],[(2,36)],[(2,36)],[(4,37)],[(4,36)],[(4,35)]],[[],[(2,14)],[(2,16)],[(4,28)],[(4,36)],[(4,26)]],[],[[(2,16)],[(2,16)],[(3,14)],[(4,16)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_0 : ℕ → ℕ → CapCert := gC [[Z,F 14 0 [(18,1)],F 14 22 [(21,1)],H 3 12 0 0 2 (I [(4,1),(24,2),(28,3)]) (H 4 6 0 0 2 (I [(24,4),(30,1),(32,10)]) (L 0 160 10 [(10,54),(24,648),(34,7),(35,35)]) (H 7 7 0 0 1 (I [(32,1),(33,1)]) (L 0 92 4 [(24,240),(34,59),(36,23)]) (L 0 32 2 [(10,15),(24,103),(33,28)]))) (I [(3,1),(28,6)]),A 14 46],[Z,F 10 9 [(21,17)],F 14 22 [(20,4)],F 14 36 [(23,10)]],[Z,F 0 0 [(21,36)],H 3 12 0 3 0 (I [(4,1),(24,2),(28,3)]) (H 4 5 1 0 3 (I [(24,4),(30,1),(32,10)]) (F 10 8 [(21,18),(24,52),(33,52),(34,13)]) (H 6 6 0 0 3 (I [(32,1),(33,1)]) (H 6 6 0 3 1 (I [(32,1),(37,1)]) (H 6 6 1 1 1 (I [(32,1),(41,1)]) (L 16 48 6 [(18,10),(24,356),(34,73),(44,39)]) (I [(34,1),(41,1)])) (I [(34,1),(37,1)])) (H 7 7 0 0 3 (I [(33,1),(34,1)]) (H 7 7 0 3 2 (I [(33,1),(38,1)]) (H 7 7 0 1 1 (I [(33,1),(42,1)]) (H 7 7 0 3 0 (I [(33,1),(46,1)]) (H 7 7 0 2 1 (I [(33,1),(50,1)]) (H 7 7 0 0 2 (I [(33,1),(54,1)]) (V 6 1 (L 0 0 4 [(18,28),(24,228),(35,45),(45,21),(58,12)]) (F 14 0 [(24,22),(33,22),(58,18)])) (I [(35,1),(54,1)])) (I [(35,1),(50,1)])) (I [(35,1),(46,1)])) (I [(35,1),(42,1)])) (I [(35,1),(38,1)])) (F 0 0 [(18,7),(24,36),(34,36)])))) (I [(3,1),(28,6)]),H 3 12 1 0 3 (I [(4,1),(24,2),(28,3)]) (H 4 6 0 3 0 (I [(24,4),(30,1),(32,10)]) (H 4 5 0 0 3 (I [(32,1),(36,1)]) (F 16 20 [(24,40),(37,40),(38,10)]) (H 6 6 0 0 3 (I [(36,1),(37,1)]) (H 6 6 0 1 2 (I [(36,1),(41,1)]) (H 6 6 1 2 1 (I [(36,1),(45,1)]) (H 6 6 0 2 1 (I [(36,1),(49,1)]) (H 6 6 1 1 1 (I [(36,1),(53,1)]) (H 6 6 0 1 1 (I [(36,1),(57,1)]) (V 12 0 (L 20 52 2 [(24,104),(33,39),(60,13),(61,12)]) (F 16 0 [(36,20),(61,20)])) (I [(33,1),(57,1)])) (I [(33,1),(53,1)])) (I [(33,1),(49,1)])) (I [(33,1),(45,1)])) (I [(33,1),(41,1)])) (I [(33,1),(37,1)]))) (F 14 0 [(32,22)])) (I [(3,1),(28,6)])],[Z,Z,Z,H 3 12 0 3 3 (I [(4,1),(24,2),(28,3)]) (H 4 4 0 1 3 (I [(24,4),(30,1),(32,10)]) (F 0 12 [(16,3),(18,2),(21,1),(24,62),(33,15),(34,11)]) (H 5 5 0 2 3 (I [(32,1),(33,1)]) (H 5 5 0 0 2 (I [(32,1),(37,1)]) (H 5 5 0 2 0 (I [(32,1),(41,1)]) (H 5 5 0 1 0 (I [(32,1),(45,1)]) (H 5 5 0 0 1 (I [(32,1),(49,1)]) (V 14 0 (L 0 0 3 [(21,21),(24,170),(32,80),(48,5),(52,5),(53,48)]) (V 5 0 (L 0 76 7 [(18,18),(24,410),(34,175),(35,61),(44,4),(54,16)]) (V 12 0 (L 0 36 3 [(18,7),(24,186),(34,111),(35,33),(53,2),(55,9)]) (I [(18,1),(53,2),(55,3)])))) (I [(34,1),(49,1)])) (I [(34,1),(45,1)])) (I [(34,1),(41,1)])) (I [(34,1),(37,1)])) (H 6 6 0 3 3 (I [(33,1),(34,1)]) (H 6 6 0 0 3 (I [(33,1),(38,1)]) (H 6 6 0 3 0 (I [(33,1),(42,1)]) (H 6 6 0 1 1 (I [(33,1),(46,1)]) (L 0 104 10 [(18,28),(24,604),(33,43),(49,51)]) (I [(35,1),(46,1)])) (I [(35,1),(42,1)])) (I [(35,1),(38,1)])) (F 0 0 [(18,8),(24,40),(34,40)])))) (I [(3,1),(28,6)]),H 3 12 0 3 0 (I [(4,1),(24,2),(28,3)]) (H 4 5 0 0 3 (I [(24,4),(30,1),(32,10)]) (L 0 112 7 [(10,3),(21,16),(24,395),(33,20),(34,50)]) (H 6 6 0 0 2 (I [(32,1),(33,1)]) (L 0 34 4 [(18,15),(24,226),(32,105),(36,11)]) (L 0 52 4 [(10,1),(18,6),(24,165),(33,160)]))) (I [(3,1),(28,6)]),H 3 12 1 0 3 (I [(4,1),(24,2),(28,3)]) (H 4 4 1 3 0 (I [(24,4),(30,1),(32,10)]) (L 0 85 3 [(16,22),(24,93),(33,36),(34,31),(35,1)]) (H 5 5 0 3 0 (I [(32,1),(33,1)]) (F 0 27 [(16,8),(24,27),(34,30),(35,10)]) (H 6 6 0 2 0 (I [(33,1),(34,1)]) (L 0 52 4 [(12,10),(18,6),(24,4),(33,115),(37,7)]) (L 0 52 4 [(10,1),(18,6),(23,23),(34,160)])))) (I [(3,1),(28,6)])],[Z,Z,Z,H 3 12 0 3 3 (I [(4,1),(24,2),(28,3)]) (H 4 5 0 0 3 (I [(24,4),(30,1),(32,10)]) (H 4 4 0 0 2 (I [(32,1),(36,1)]) (L 0 20 2 [(18,5),(21,27),(24,166),(37,72),(38,34)]) (H 5 5 0 0 2 (I [(36,1),(37,1)]) (H 5 5 0 2 0 (I [(36,1),(41,1)]) (H 5 5 0 1 0 (I [(36,1),(45,1)]) (H 5 5 0 0 1 (I [(36,1),(49,1)]) (V 14 0 (F 0 0 [(21,11),(24,73),(33,23),(34,12),(53,15)]) (V 5 0 (L 0 86 14 [(18,62),(24,1000),(33,283),(34,130),(44,27),(54,108)]) (V 9 0 (V 8 0 (I [(18,2),(19,6),(24,12),(33,18),(34,3),(53,10),(55,6),(56,6)]) (L 0 0 10 [(18,52),(19,46),(24,822),(33,368),(34,143),(56,54)])) (L 0 0 10 [(18,52),(19,46),(24,822),(33,368),(34,143),(55,54)])))) (I [(33,1),(49,1)])) (I [(33,1),(45,1)])) (I [(33,1),(41,1)])) (I [(33,1),(37,1)]))) (H 6 6 0 3 3 (I [(32,1),(33,1)]) (H 6 6 0 0 2 (I [(32,1),(37,1)]) (H 6 6 0 3 0 (I [(32,1),(41,1)]) (H 6 6 0 1 1 (I [(32,1),(45,1)]) (L 0 92 20 [(18,104),(24,1552),(34,21),(48,143)]) (I [(34,1),(45,1)])) (I [(34,1),(41,1)])) (I [(34,1),(37,1)])) (H 7 7 0 2 3 (I [(33,1),(34,1)]) (H 7 7 0 3 0 (I [(33,1),(38,1)]) (H 7 7 0 1 1 (I [(33,1),(42,1)]) (L 0 0 2 [(18,15),(24,146),(35,10),(45,12)]) (I [(35,1),(42,1)])) (I [(35,1),(38,1)])) (L 0 0 2 [(18,15),(24,98),(34,98)])))) (I [(3,1),(28,6)]),H 3 12 0 2 3 (I [(4,1),(24,2),(28,3)]) (H 4 5 0 3 0 (I [(24,4),(30,1),(32,10)]) (L 0 28 2 [(18,1),(21,29),(24,130),(33,76),(34,29)]) (H 6 6 0 3 1 (I [(32,1),(33,1)]) (H 6 6 0 0 3 (I [(32,1),(37,1)]) (H 6 6 1 1 1 (I [(32,1),(41,1)]) (L 0 56 4 [(18,2),(24,260),(34,7),(44,29)]) (I [(34,1),(41,1)])) (I [(34,1),(37,1)])) (H 7 7 0 3 0 (I [(33,1),(34,1)]) (H 7 7 0 0 3 (I [(33,1),(38,1)]) (H 7 7 0 1 1 (I [(33,1),(42,1)]) (F 0 5 [(18,5),(24,47),(33,4),(45,5)]) (I [(35,1),(42,1)])) (I [(35,1),(38,1)])) (F 0 5 [(18,5),(24,27),(34,49)])))) (I [(3,1),(28,6)]),H 3 12 0 2 3 (I [(4,1),(24,2),(28,3)]) (H 4 4 0 3 1 (I [(24,4),(30,1),(32,10)]) (L 0 54 2 [(16,32),(24,156),(33,47),(34,29)]) (H 5 5 0 3 2 (I [(32,1),(33,1)]) (L 0 30 2 [(16,8),(24,108),(34,21),(35,17)]) (H 6 6 0 3 1 (I [(33,1),(34,1)]) (L 0 48 4 [(12,28),(18,6),(24,136),(33,119),(37,7)]) (F 0 5 [(18,5),(24,27),(34,49)])))) (I [(3,1),(28,6)])],[Z,Z,Z,H 3 12 0 3 0 (I [(4,1),(24,2),(28,3)]) (H 4 5 0 0 3 (I [(24,4),(30,1),(32,10)]) (F 0 9 [(10,1),(18,3),(24,70),(33,31),(34,12)]) (H 6 6 0 0 2 (I [(32,1),(33,1)]) (H 6 6 0 3 0 (I [(32,1),(37,1)]) (H 6 6 0 1 0 (I [(32,1),(41,1)]) (L 0 94 12 [(18,43),(24,854),(32,29),(36,25),(44,50)]) (I [(34,1),(41,1)])) (I [(34,1),(37,1)])) (H 7 7 0 0 1 (I [(33,1),(34,1)]) (H 7 7 0 2 0 (I [(33,1),(38,1)]) (H 7 7 0 1 0 (I [(33,1),(42,1)]) (F 0 7 [(18,4),(24,71),(35,7),(37,3),(45,3)]) (I [(35,1),(42,1)])) (I [(35,1),(38,1)])) (L 0 48 4 [(10,1),(18,6),(24,169),(34,164)])))) (I [(3,1),(28,6)]),H 3 12 0 0 3 (I [(4,1),(24,2),(28,3)]) (H 4 5 0 3 0 (I [(24,4),(30,1),(32,10)]) (L 0 76 6 [(18,7),(21,15),(24,114),(33,140),(34,64),(35,1)]) (H 6 6 0 2 0 (I [(32,1),(33,1)]) (H 6 6 0 0 4 (I [(32,1),(37,1)]) (H 6 6 1 0 1 (I [(32,1),(41,1)]) (H 6 6 0 1 2 (I [(32,1),(45,1)]) (L 0 26 2 [(18,2),(24,38),(32,5),(36,4),(44,3),(48,4)]) (I [(34,1),(45,1)])) (I [(34,1),(41,1)])) (I [(34,1),(37,1)])) (H 7 7 0 1 0 (I [(33,1),(34,1)]) (H 7 7 0 0 3 (I [(33,1),(38,1)]) (L 0 166 16 [(18,37),(24,288),(35,58),(37,63),(41,21)]) (I [(35,1),(38,1)])) (L 0 48 4 [(10,1),(18,6),(23,11),(34,164)])))) (I [(3,1),(28,6)]),H 3 12 1 0 3 (I [(4,1),(24,2),(28,3)]) (H 4 4 1 3 0 (I [(24,4),(30,1),(32,10)]) (L 0 170 6 [(16,32),(24,216),(33,81),(34,65),(35,2)]) (H 5 5 0 3 0 (I [(32,1),(33,1)]) (L 0 54 2 [(16,12),(24,64),(34,65),(35,21)]) (H 6 6 0 2 0 (I [(33,1),(34,1)]) (L 0 48 4 [(12,10),(18,6),(24,16),(33,119),(37,7)]) (L 0 48 4 [(10,1),(18,6),(23,11),(34,164)])))) (I [(3,1),(28,6)])],[V 13 0 (F 0 0 [(25,1),(26,1),(27,1),(28,1)]) (I [(21,1),(22,1),(28,2)])]]
noncomputable def m_P12_1 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,60)],[(3,32)],[(4,57),(3,24)],[(6,32),(5,31)],[(6,32),(5,30)],[(6,32),(5,30)]],[],[],[],[[(3,32)],[(3,32),(2,12)],[(4,32),(3,24)],[(6,52),(5,38),(4,28)],[(6,52),(5,38),(4,31)],[(6,52),(5,38),(4,29)]],[],[[],[(2,12)],[(3,12)],[(4,18)],[(5,18),(4,13)],[(5,18),(4,17)]],[[(2,12)],[],[(3,12)],[(4,18)],[(5,18),(4,13)],[(5,18),(4,17)]],[[(4,60)],[(3,37)],[(3,49)],[(5,60)],[(4,53)],[(4,41)]],[[(3,37)],[(2,37)],[(2,41)],[(4,33)],[(4,40)],[(4,33)]],[[],[(2,17)],[(2,37)],[(4,22)],[(4,22)],[(4,22)]],[[(2,17)],[],[(2,37)],[(4,22)],[(4,22)],[(4,22)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_1 : ℕ → ℕ → CapCert := gC [[Z,L 35 0 3 [(14,1),(18,5)],F 12 20 [(21,5)],L 36 60 3 [(18,5),(20,64),(24,84)]],[Z,L 24 0 2 [(18,3),(21,41)],F 12 20 [(21,5)]],[Z,F 0 0 [(21,41)],F 12 12 [(21,25)],F 12 20 [(21,25),(24,25)]],[Z,Z,Z,L 15 30 3 [(4,13),(21,15),(25,52)],L 33 60 3 [(4,7),(18,4),(20,43),(25,28)],F 0 34 [(4,6),(21,4),(25,24)]],[Z,Z,Z,L 0 54 3 [(4,13),(18,9),(20,17),(25,52)],L 30 60 3 [(4,8),(18,4),(20,21),(25,32)],F 0 34 [(4,6),(21,4),(25,24)]],[Z,Z,Z,L 1 60 5 [(4,28),(18,7),(21,4),(25,112)],L 30 60 3 [(4,8),(21,12),(25,32)],F 0 34 [(4,6),(21,4),(25,24)]],[F 0 0 [(23,1),(27,1),(28,1),(29,1),(31,1)]]]
noncomputable def m_P12_2 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,60)],[(4,60),(3,27)],[(4,27),(3,12)],[(6,41),(5,31)],[(6,41),(5,31)],[(6,40),(5,31)]],[[],[(3,45)],[(3,60)],[(4,29)],[(4,23)],[(4,23)]],[],[],[[(3,34)],[(3,27),(2,22)],[(4,27),(3,12)],[(6,53),(5,41),(4,31)],[(6,53),(5,41),(4,31)],[(6,53),(5,40),(4,31)]],[],[[],[(2,8)],[(3,12)],[(4,20)],[(5,20),(4,16)],[(5,20),(4,16)]],[[(2,8)],[],[(3,12)],[(4,20)],[(5,20),(4,16)],[(5,20),(4,16)]],[[(4,60)],[(3,27)],[(3,38)],[(5,60)],[(4,57)],[(4,58)]],[[(3,46)],[(3,27),(2,22)],[(2,40)],[(5,32),(4,31)],[(4,41)],[(4,41)]],[[],[(2,8)],[(2,40)],[(4,20)],[(4,26)],[(4,26)]],[[(2,20)],[],[(2,28)],[(4,20)],[(4,26)],[(4,26)]],[[(2,20)],[(2,20)],[(3,20)],[],[(4,20)],[(4,20)]]]
noncomputable def cc_P12_2 : ℕ → ℕ → CapCert := gC [[Z,F 8 0 [(18,6)],F 8 26 [(21,12)],F 8 26 [(18,4),(20,10),(24,26)]],[Z,A 8 14,F 8 19 [(29,37)],F 8 19 [(24,33),(29,37)]],[Z,F 0 0 [(21,40)],F 12 0 [(18,4),(21,16),(29,48)],F 12 15 [(16,12),(21,16),(29,48)]],[Z,Z,Z,H 3 11 1 2 2 (I [(4,1),(25,1),(30,1),(32,3)]) (L 0 99 9 [(25,220),(29,41),(34,20)]) (I [(3,1),(25,2),(30,3),(32,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 1 3 (I [(25,2),(30,2),(34,1),(36,9)]) (L 0 42 2 [(25,58),(30,20),(37,17),(38,19)]) (F 0 21 [(20,19),(25,10),(29,9),(36,20)])) (I [(3,1),(25,2),(30,3),(32,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 1 3 (I [(25,2),(30,2),(34,1),(36,9)]) (L 0 66 2 [(25,38),(29,4),(36,19),(38,7)]) (F 0 33 [(20,7),(25,12),(29,9),(36,20)])) (I [(3,1),(25,2),(30,3),(32,6)])],[Z,Z,Z,H 3 11 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 1 2 (I [(25,2),(30,2),(34,1),(36,9)]) (L 0 60 4 [(18,10),(21,10),(25,118),(30,26),(37,17),(38,27)]) (L 0 30 2 [(18,5),(20,27),(21,5),(25,32),(29,14),(36,32)])) (I [(3,1),(25,2),(30,3),(32,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 1 3 (I [(25,2),(30,2),(34,1),(36,9)]) (F 0 21 [(21,6),(25,20),(30,7),(36,5),(38,5)]) (F 0 21 [(20,10),(21,6),(25,10),(29,3),(36,20)])) (I [(3,1),(25,2),(30,3),(32,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (L 0 297 9 [(21,54),(25,148),(30,13),(34,20)]) (I [(3,1),(25,2),(30,3),(32,6)])],[Z,Z,Z,H 3 11 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 1 2 (I [(25,2),(30,2),(34,1),(36,9)]) (L 0 60 4 [(18,10),(21,10),(25,122),(30,30),(37,23),(38,29)]) (L 0 30 2 [(18,5),(20,29),(21,5),(25,32),(29,14),(36,32)])) (I [(3,1),(25,2),(30,3),(32,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 1 3 (I [(25,2),(30,2),(34,1),(36,9)]) (F 0 20 [(21,6),(25,21),(30,9),(36,2),(38,6)]) (F 0 20 [(20,12),(21,6),(25,9),(29,3),(36,20)])) (I [(3,1),(25,2),(30,3),(32,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (L 0 297 9 [(21,54),(25,157),(30,13),(34,20)]) (I [(3,1),(25,2),(30,3),(32,6)])],[F 0 0 [(23,1),(26,1),(27,1),(28,1),(31,1)]]]
noncomputable def m_P12_3 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,54)],[(4,54),(3,27)],[(4,27),(3,19)],[(6,34),(5,7)],[(5,46)],[(5,46)]],[[],[(3,60)],[(3,52)],[(4,20)],[(4,48)]],[],[[(3,60)],[],[(3,19)],[(4,60)],[],[(4,41)]],[[(3,27)],[(2,27)],[(4,27),(3,19)],[(6,47),(5,37),(4,29)],[(6,47),(5,37),(4,32)],[(6,47),(5,37),(4,32)]],[],[[],[],[],[(5,30),(4,15)],[(5,30),(4,15)],[(4,30)]],[[],[],[],[(5,30),(4,15)],[(5,30),(4,15)],[(4,30)]],[[(4,60)],[(3,27)],[(3,40)],[(5,60)],[(4,53)],[(4,60)]],[[(3,27)],[(2,27)],[(2,30)],[(5,48),(4,30)],[(4,48)],[(4,48)]],[[],[],[(2,21)],[(4,30)],[(4,46)],[(4,23)]],[[],[],[],[(4,21)],[(4,46)],[(4,53)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_3 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(18,15)],F 0 27 [(31,60)],F 0 27 [(20,33),(24,27),(31,60)]],[Z,A 0 27,F 0 27 [(29,60)],F 0 27 [(24,27),(29,60)]],[Z,F 0 0 [(21,30)],F 0 19 [(21,21),(29,52),(31,19)],F 8 19 [(21,13),(29,44),(31,11)]],[Z,Z,Z,H 3 10 1 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (L 0 43 5 [(18,16),(25,102),(30,2),(31,198),(37,102)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 3 10 0 1 4 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 0 1 4 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (F 0 7 [(18,4),(20,7),(25,30),(30,10),(31,30),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 3 10 1 1 3 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 1 3 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (L 0 51 3 [(18,1),(20,35),(25,39),(30,30),(31,90),(37,90)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 3 10 1 1 3 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 2 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (L 0 17 5 [(18,29),(25,143),(29,97),(32,143),(37,143)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 3 10 1 2 3 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 2 3 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (F 0 7 [(18,4),(21,4),(24,9),(29,18),(32,30),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 3 10 1 2 3 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 2 2 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (F 0 17 [(21,16),(25,1),(29,18),(32,30),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 3 10 1 1 3 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 1 3 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (L 0 3 5 [(18,36),(25,157),(30,157),(31,48),(37,157)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 3 10 1 1 4 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 1 4 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (F 0 7 [(17,4),(18,4),(21,7),(24,9),(30,30),(31,11),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 3 10 1 1 4 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 4 4 1 1 3 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (I [(25,2),(30,2),(32,2),(38,3),(39,1)]) (F 0 17 [(17,10),(21,13),(25,1),(30,30),(31,11),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)])],[F 0 0 [(23,1),(26,1),(27,1),(28,1)]]]
noncomputable def m_P12_4 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,60)],[(4,60),(3,34)],[(4,34),(3,14)],[(6,29)],[(5,43)],[(5,43)]],[[],[(3,17)],[(3,45)],[(4,52)],[(4,33)],[(4,33)]],[],[],[[(3,36)],[(3,34),(2,24)],[(4,34),(3,14)],[(6,46),(5,36),(4,26)],[(6,46),(5,36),(4,30)],[(6,46),(5,36),(4,30)]],[],[[],[(2,15)],[(3,5)],[(4,20)],[(5,20),(4,18)],[(5,20),(4,17)]],[[(2,20)],[],[(3,5)],[(4,20)],[(4,17)],[(4,18)]],[[(4,60)],[(3,34)],[(3,34)],[(5,60)],[(4,56)],[(4,56)]],[[(3,44)],[(3,34),(2,24)],[(2,34)],[(5,35),(4,26)],[(4,43)],[(4,43)]],[[],[(2,14)],[(2,5)],[(4,26)],[(4,38)],[(4,37)]],[[(2,28)],[],[],[(4,17)],[(4,38)],[(4,37)]],[[(2,16)],[(2,19)],[(3,19)],[(4,6)],[(4,19)],[(4,19)]]]
noncomputable def cc_P12_4 : ℕ → ℕ → CapCert := gC [[Z,L 32 0 3 [(14,28),(18,8)],H 3 10 1 2 2 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 2 2 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (F 0 16 [(21,8),(25,20),(30,20),(36,20)])) (I [(25,1),(30,1),(32,1)]),L 60 48 3 [(18,8),(20,40),(24,72)]],[Z,H 3 10 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 4 0 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (H 5 5 0 4 0 (I [(36,1),(37,1)]) (L 0 57 3 [(25,35),(30,65),(36,10),(40,5)]) (F 10 9 [(25,5),(30,5),(37,5)]))) (I [(25,1),(30,1),(32,1)]),A 17 17,F 17 17 [(24,26)]],[Z,F 0 0 [(21,34)],L 10 18 2 [(18,5),(21,25),(29,80)],F 5 29 [(29,40)]],[Z,Z,Z,H 3 10 1 3 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (L 0 18 5 [(18,6),(25,112),(29,148),(36,112)])) (I [(25,1),(30,1),(32,1)]),H 3 10 1 2 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 2 1 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (H 5 5 1 2 0 (I [(36,1),(37,1)]) (F 0 8 [(25,44),(36,24),(40,4)]) (F 0 0 [(18,3),(20,12),(25,36),(29,16),(37,36)]))) (I [(25,1),(30,1),(32,1)]),H 3 10 1 2 2 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 2 2 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (F 0 26 [(18,2),(20,6),(25,17),(29,32),(36,20)])) (I [(25,1),(30,1),(32,1)])],[Z,Z,Z,H 3 10 1 3 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 4 0 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (H 5 5 1 2 0 (I [(36,1),(37,1)]) (H 5 5 0 2 0 (I [(36,1),(41,1)]) (V 10 0 (L 0 41 5 [(18,27),(25,109),(29,56),(36,109),(45,22)]) (L 0 0 2 [(18,19),(25,112),(30,72),(36,47),(40,13),(45,102)])) (I [(38,1),(41,1)])) (L 0 12 2 [(18,13),(25,48),(29,18),(37,48)]))) (I [(25,1),(30,1),(32,1)]),H 3 10 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 4 1 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (F 0 16 [(18,2),(21,12),(24,7),(29,13),(36,20)])) (I [(25,1),(30,1),(32,1)]),H 3 10 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 4 0 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (F 0 26 [(21,18),(25,3),(29,13),(36,20)])) (I [(25,1),(30,1),(32,1)])],[Z,Z,Z,H 3 10 1 2 2 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 3 1 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (H 5 5 1 2 0 (I [(36,1),(37,1)]) (H 5 5 0 2 0 (I [(36,1),(41,1)]) (V 10 0 (L 0 43 5 [(18,26),(25,107),(29,58),(36,107),(45,26)]) (L 0 0 2 [(18,19),(25,108),(30,66),(36,48),(40,12),(45,96)])) (I [(38,1),(41,1)])) (L 0 12 2 [(18,13),(25,48),(29,18),(37,48)]))) (I [(25,1),(30,1),(32,1)]),H 3 10 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 4 4 1 4 1 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,2),(30,2),(37,3),(38,1)]) (F 0 16 [(18,3),(21,8),(24,7),(29,13),(36,20)])) (I [(25,1),(30,1),(32,1)]),H 3 10 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (L 0 52 2 [(21,34),(25,16),(29,16),(34,5)]) (I [(25,1),(30,1),(32,1)])],[F 0 0 [(23,1),(26,1),(27,1),(28,1),(31,1)]]]
noncomputable def m_P12_5 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,60)],[(4,60),(3,25)],[(4,25),(3,15)],[(6,40),(5,32)],[(6,40),(5,32)],[(6,40),(5,31)]],[[],[(3,38)],[(3,29)],[(4,18)],[(4,48)],[(4,47)]],[],[[(3,60)],[],[(3,60)],[(4,60)]],[[(3,25)],[(2,25)],[(4,25),(3,15)],[(6,55),(5,40),(4,32)],[(6,55),(5,40),(4,32)],[(6,55),(5,40),(4,31)]],[],[[],[],[],[(4,30)],[(4,30)],[(5,30)]],[[(2,15)],[],[(3,15)],[(4,15)],[(4,15)],[(4,15)]],[[(4,60)],[(3,50)],[(3,10)],[(5,60)],[(4,60)],[(4,60)]],[[(3,42)],[(2,25)],[(2,15)],[(5,49),(4,47)],[(5,49),(4,47)],[(5,49),(4,47)]],[[],[],[],[(4,60)],[(4,60)],[(4,60)]],[[],[],[],[(4,47)],[(4,47)],[(4,26)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_5 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(14,30),(18,15),(32,30)],H 4 9 1 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 2 2 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (L 0 20 2 [(18,5),(21,19),(25,30),(30,30),(31,90),(37,30)]) (L 0 11 3 [(18,17),(25,64),(30,64),(31,116),(37,64)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 9 1 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 2 2 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (L 12 38 2 [(21,16),(24,34),(30,54),(31,54),(38,9),(40,9)]) (L 0 30 3 [(18,17),(20,37),(24,105),(30,45),(31,135),(37,45)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,A 0 25,H 4 9 1 2 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 6 1 2 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (L 0 100 4 [(25,100),(29,2),(32,100),(42,25),(44,25)]) (H 6 6 0 2 1 (I [(41,1),(42,1)]) (V 11 0 (V 10 0 (F 15 0 [(29,13),(32,10),(41,10),(47,25)]) (I [(25,4),(30,6),(32,4),(38,3),(45,1),(47,4)])) (F 0 25 [(21,25),(29,38),(46,25)])) (I [(38,1),(42,1)]))) (L 10 0 4 [(18,25),(29,52),(32,90),(37,90)])) (I [(25,1),(30,1),(32,1),(33,1)]),F 25 0 [(20,25),(24,35),(29,13)]],[Z,F 0 0 [(21,15)],F 15 0 [(29,14),(31,45)],F 25 0 [(29,4),(31,35)]],[Z,Z,Z,H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 14 1 (V 6 3 (V 14 0 (L 0 0 2 [(21,60),(25,86),(30,76),(31,34),(37,21),(44,13),(46,30),(47,30)]) (V 13 0 (V 11 0 (L 0 0 2 [(25,210),(30,264),(32,90),(38,15),(44,45),(45,30),(46,34),(48,64),(49,64)]) (I [(18,1),(47,2),(49,3)])) (I [(18,1),(47,2),(48,3)]))) (F 0 0 [(25,84),(30,66),(32,24),(39,12),(45,15),(46,28)])) (L 0 0 6 [(18,64),(19,102),(25,372),(30,252),(31,90),(37,45),(44,45),(45,140)])) (I [(38,1),(41,1)])) (L 0 0 2 [(16,11),(18,15),(25,64),(30,28),(31,56),(37,64)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 9 1 4 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 13 0 (F 0 23 [(21,9),(25,76),(30,101),(32,25),(44,17),(45,21)]) (V 14 0 (F 0 0 [(21,20),(25,8),(30,22),(31,20),(37,40),(45,13),(46,15)]) (I [(18,1),(45,3),(46,2)]))) (I [(38,1),(41,1)])) (F 0 1 [(18,7),(25,8),(30,21),(31,21),(37,39)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 13 0 (F 0 35 [(25,95),(30,122),(32,40),(44,20),(45,27)]) (L 0 0 2 [(18,15),(25,30),(30,74),(31,10),(37,110),(45,61)])) (I [(38,1),(41,1)])) (F 0 7 [(18,4),(25,15),(30,30),(31,12),(37,48)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 14 1 (V 6 3 (V 14 0 (L 0 0 2 [(21,60),(25,86),(30,16),(32,86),(37,21),(44,13),(46,30),(47,30)]) (V 13 0 (V 11 0 (L 0 0 2 [(25,210),(30,204),(32,210),(38,15),(44,45),(45,30),(46,34),(48,64),(49,64)]) (I [(18,1),(47,2),(49,3)])) (I [(18,1),(47,2),(48,3)]))) (F 0 0 [(25,84),(30,36),(32,84),(39,12),(45,15),(46,28)])) (L 0 0 6 [(18,64),(19,102),(25,372),(30,72),(32,270),(37,45),(44,45),(45,140)])) (I [(38,1),(41,1)])) (L 0 0 2 [(16,11),(18,15),(25,64),(29,32),(32,64),(37,64)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 9 1 4 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 13 0 (F 0 23 [(21,9),(25,76),(30,71),(32,85),(44,17),(45,21)]) (V 14 0 (F 0 0 [(21,20),(25,8),(29,8),(32,40),(37,40),(45,13),(46,15)]) (I [(18,1),(45,3),(46,2)]))) (I [(38,1),(41,1)])) (F 0 1 [(18,7),(25,8),(29,9),(32,39),(37,39)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 13 0 (F 0 35 [(25,95),(30,92),(32,100),(44,20),(45,27)]) (L 0 0 2 [(18,15),(25,30),(30,14),(32,110),(37,110),(45,61)])) (I [(38,1),(41,1)])) (F 0 7 [(18,4),(25,15),(32,48),(37,48)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 11 0 (F 0 11 [(18,2),(25,100),(30,93),(32,100),(44,20),(45,10)]) (V 14 0 (F 0 0 [(21,29),(25,31),(29,16),(32,31),(37,31),(45,13),(46,15)]) (I [(18,1),(45,3),(46,2)]))) (I [(38,1),(41,1)])) (L 0 0 2 [(16,13),(18,15),(25,62),(29,32),(32,62),(37,62)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 9 1 4 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (F 0 23 [(21,9),(25,77),(30,72),(32,85),(44,17)]) (I [(38,1),(41,1)])) (F 0 1 [(18,7),(25,9),(29,8),(32,39),(37,39)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (L 0 145 5 [(25,433),(30,423),(32,488),(39,9),(44,85)]) (I [(38,1),(41,1)])) (F 0 7 [(18,4),(25,15),(30,1),(32,48),(37,48)])) (I [(25,1),(30,1),(32,1),(33,1)])],[F 0 0 [(23,1),(26,1),(27,1),(28,1)]]]
noncomputable def m_P12_6 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,60)],[(4,52)],[(3,8)],[(6,56),(5,40)],[(6,56),(5,40)],[(6,56),(5,40)]],[[],[(3,50)],[(3,49)],[(4,8)],[(4,60)],[(4,13)]],[],[[(3,50)],[],[(3,8)],[(4,60)],[(4,8)],[(4,54)]],[[(3,25)],[(2,25)],[(4,60),(3,10)],[(6,60),(5,43),(4,27)],[(6,60),(5,43),(4,25)],[(6,60),(4,43)]],[],[[],[],[(3,10)],[(5,25),(4,10)],[(4,25)],[(4,25)]],[[(2,17)],[],[(3,9)],[(4,17)],[(4,17)],[(4,17)]],[],[[],[(2,42)],[(2,18)],[(4,60)],[(4,60)],[(4,60)]],[[],[],[],[(4,60)],[(4,60)],[(4,60)]],[[],[],[],[(4,60)],[],[(4,60)]],[[(2,9)],[(2,8)],[(3,8)],[(6,35),(5,22),(4,20)],[(6,35),(5,22),(4,20)],[(6,35),(5,22),(4,12)]]]
noncomputable def cc_P12_6 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(14,34),(18,9),(32,34)],H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (L 27 0 3 [(25,112),(30,144),(32,21),(36,16)]) (I [(25,1),(30,1),(32,1),(33,1)]),F 25 0 [(24,35),(31,25)]],[Z,F 0 25 [(21,17)],H 4 8 1 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 0 2 2 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (I [(25,4),(30,6),(32,6),(38,1),(40,1)]) (F 0 0 [(18,4),(21,5),(25,25),(29,25),(32,25),(37,25)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (L 24 0 3 [(21,17),(24,13),(30,27),(32,153),(36,17)]) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,F 0 0 [(21,18)],L 24 0 3 [(4,2),(21,24),(25,8),(29,115),(32,8)],H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (F 8 0 [(25,52),(30,11),(32,52),(37,52)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 8 1 3 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 2 2 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (I [(25,2),(30,2),(32,2),(38,5),(39,1)]) (F 0 0 [(18,10),(21,3),(25,27),(30,19),(31,33),(37,27)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (F 0 0 [(18,11),(22,17),(25,3),(30,18),(37,43)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (L 0 0 2 [(18,35),(25,8),(30,104),(37,120)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 8 1 4 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 2 2 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (I [(25,2),(30,2),(32,2),(38,5),(39,1)]) (F 0 0 [(18,10),(21,5),(25,25),(29,35),(32,17),(37,25)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (F 0 0 [(18,11),(25,3),(29,17),(32,35),(37,43)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (L 0 0 2 [(18,35),(25,8),(32,104),(37,120)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (F 0 0 [(18,6),(22,11),(25,43),(30,19),(37,43)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (F 0 0 [(18,11),(22,11),(25,3),(30,19),(37,43)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 2 2 (I [(25,4),(30,6),(32,6),(36,1),(37,3)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1)]) (L 0 0 2 [(18,35),(25,8),(30,94),(32,12),(37,120)])) (I [(25,1),(30,1),(32,1),(33,1)])],[H 4 8 1 2 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 7 1 2 2 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (H 6 6 0 2 2 (I [(25,2),(30,2),(32,2),(39,1),(41,7)]) (I [(25,4),(30,6),(32,6),(42,3),(44,1)]) (H 7 7 0 2 2 (I [(41,1),(42,1)]) (V 10 0 (F 0 0 [(23,1),(26,1),(27,1),(28,1),(46,1)]) (I [(25,4),(30,6),(32,6),(38,3),(40,1),(46,6)])) (I [(38,1),(42,1)]))) (F 0 0 [(25,1),(26,1),(30,1),(32,1),(37,1)])) (I [(25,1),(30,1),(32,1),(33,1)])]]
noncomputable def m_P12_7 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,60)],[(4,60),(3,15)],[(4,15),(3,4)],[(6,51),(5,37)],[(5,51)],[(6,50),(5,17)]],[[],[(3,26)],[(3,41)],[(4,37)],[(4,32)],[(4,44)]],[],[],[[(3,41)],[(2,34)],[(4,34),(3,4)],[(5,41),(4,30)],[(5,41),(4,36)],[(5,41),(4,20)]],[],[[],[],[],[(4,60)],[],[(5,60)]],[[(2,18)],[],[(3,4)],[(4,19)],[(4,19)],[(4,19)]],[[(4,60)],[(3,60)],[],[(5,60)],[(4,60)],[(4,60)]],[[(3,60)],[],[(2,10)],[(4,60)],[(4,60)],[(4,50)]],[[],[],[],[(4,60)],[(4,60)]],[[(2,22)],[],[],[(4,49)],[(4,49)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_7 : ℕ → ℕ → CapCert := gC [[Z,L 37 0 3 [(14,17),(18,4)],H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (L 0 265 25 [(18,55),(25,1622),(30,2242),(38,121),(39,155)]) (L 0 7 3 [(18,19),(25,116),(30,116),(36,116)])) (I [(25,1),(30,1),(32,1)]),F 18 23 [(21,19),(24,19)]],[Z,H 4 9 0 3 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 0 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (L 0 30 2 [(25,114),(30,190),(36,19),(39,19)]) (F 0 15 [(25,19),(30,19),(36,19)])) (I [(25,1),(30,1),(32,1)]),H 4 9 1 3 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 6 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (L 76 0 3 [(25,78),(30,128),(39,13)]) (H 7 7 1 3 0 (I [(36,1),(37,1)]) (L 45 0 3 [(25,109),(30,128),(38,8),(40,13)]) (L 4 0 2 [(18,13),(25,38),(30,16),(37,64)]))) (I [(25,1),(30,1),(32,1)]),F 26 8 [(20,26),(24,26)]],[Z,F 0 0 [(21,10)],L 8 0 2 [(18,11),(29,74)],H 4 9 0 3 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 0 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (L 30 0 2 [(25,114),(30,138),(36,19),(39,19)]) (F 15 0 [(25,19),(29,7),(36,19)])) (I [(25,1),(30,1),(32,1)])],[Z,Z,Z,H 4 9 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 0 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (H 5 5 1 3 3 (I [(36,1),(40,1)]) (H 5 5 1 3 2 (I [(36,1),(44,1)]) (L 0 0 4 [(18,30),(25,600),(30,932),(39,71),(47,49)]) (I [(37,1),(44,1)])) (I [(37,1),(40,1)])) (H 6 6 1 4 0 (I [(36,1),(37,1)]) (H 6 6 0 3 0 (I [(36,1),(41,1)]) (L 0 0 6 [(17,16),(18,45),(21,29),(25,360),(30,302),(36,73),(44,41)]) (I [(38,1),(41,1)])) (L 0 0 2 [(13,60),(18,15),(21,15),(25,60),(30,46),(37,60)]))) (I [(25,1),(30,1),(32,1)]),H 4 9 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (H 5 5 0 3 1 (I [(36,1),(40,1)]) (I [(25,4),(30,8),(37,1),(43,1)]) (I [(37,1),(40,1)])) (H 6 6 0 4 0 (I [(36,1),(37,1)]) (L 0 7 3 [(18,19),(25,64),(30,135),(36,77),(40,13)]) (L 0 0 2 [(13,38),(18,15),(25,8),(30,46),(37,82)]))) (I [(25,1),(30,1),(32,1)]),H 4 9 1 4 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (L 0 290 50 [(18,230),(25,1662),(30,3692),(38,271),(39,405)]) (L 0 7 3 [(13,64),(18,19),(24,30),(30,69),(36,116)])) (I [(25,1),(30,1),(32,1)])],[Z,Z,Z,H 4 9 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (H 5 5 0 3 1 (I [(36,1),(40,1)]) (I [(25,4),(30,8),(37,1),(43,1)]) (I [(37,1),(40,1)])) (L 0 0 2 [(18,15),(21,3),(25,72),(30,8),(36,72)])) (I [(25,1),(30,1),(32,1)]),H 4 9 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (H 5 5 0 3 1 (I [(36,1),(40,1)]) (I [(25,4),(30,8),(37,1),(43,1)]) (I [(37,1),(40,1)])) (L 0 7 5 [(18,34),(24,50),(30,38),(36,198)])) (I [(25,1),(30,1),(32,1)])],[Z,Z,Z,H 4 9 1 3 1 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 1 3 0 (I [(25,2),(30,2),(34,1),(36,8)]) (H 5 5 1 3 2 (I [(36,1),(40,1)]) (H 5 5 0 3 1 (I [(36,1),(44,1)]) (I [(25,4),(30,8),(37,1),(47,1)]) (I [(37,1),(44,1)])) (I [(37,1),(40,1)])) (F 0 0 [(18,10),(25,20),(29,24),(36,20)])) (I [(25,1),(30,1),(32,1)]),H 4 9 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 0 3 1 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,4),(30,8),(37,1),(39,1)]) (H 6 6 0 4 0 (I [(36,1),(37,1)]) (L 0 18 2 [(18,6),(25,100),(30,106),(36,25),(40,13)]) (L 0 0 2 [(13,38),(18,15),(25,48),(30,32),(37,82)]))) (I [(25,1),(30,1),(32,1)]),H 4 9 1 4 0 (I [(4,1),(25,1),(30,1),(32,3)]) (H 5 5 0 3 1 (I [(25,2),(30,2),(34,1),(36,8)]) (I [(25,4),(30,8),(37,1),(39,1)]) (L 0 22 4 [(13,98),(18,19),(24,36),(30,64),(36,142)])) (I [(25,1),(30,1),(32,1)])],[F 0 0 [(23,1),(26,1),(27,1),(28,1),(31,1)]]]
noncomputable def m_P12_8 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(4,60)],[(4,60),(3,6)],[(4,6)],[(6,57),(5,50)],[(6,57),(5,30)],[(6,57),(5,34)]],[[],[(3,25)],[(3,43)],[(4,26)],[(4,53)],[(4,33)]],[],[[(3,60)],[],[(3,6)],[(4,60)],[],[(4,54)]],[[(3,60)],[(3,60),(2,30)],[(4,60)],[(5,30),(4,20)],[(5,30),(4,20)],[(5,30),(4,20)]],[],[],[[(2,20)],[],[],[(4,20)],[(4,20)],[(4,20)]],[],[[(3,60)],[(2,8)],[(3,12)],[(4,60)],[(5,60),(4,48)],[(5,60),(4,52)]],[],[[(2,60)],[],[(2,12)],[],[(4,48)]],[[(2,13)],[(2,6)],[(3,6)],[(6,35),(4,24)],[(6,35),(5,24),(4,14)],[(6,35),(5,24),(4,16)]]]
noncomputable def cc_P12_8 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(14,40),(17,41),(18,13),(32,40)],H 4 8 0 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 3 1 (I [(25,4),(30,8),(32,4),(36,1),(37,3)]) (I [(25,4),(30,8),(32,4),(38,3),(40,1)]) (L 0 0 2 [(18,13),(25,120),(30,120),(37,120)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 1 3 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 0 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (I [(25,4),(30,8),(32,4),(38,1),(40,1)]) (H 6 6 0 3 1 (I [(37,1),(38,1)]) (I [(25,4),(30,8),(32,4),(39,3),(41,1)]) (L 0 39 5 [(18,13),(30,261),(31,39),(38,261)]))) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,A 0 30,H 4 8 0 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 3 1 (I [(25,4),(30,8),(32,4),(36,1),(37,3)]) (I [(25,4),(30,8),(32,4),(38,3),(40,1)]) (F 6 0 [(25,54),(30,35),(32,54),(37,54)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 3 1 (I [(25,4),(30,8),(32,4),(36,1),(37,3)]) (I [(25,4),(30,8),(32,4),(38,3),(40,1)]) (F 6 0 [(30,35),(32,54),(37,54)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,F 0 0 [(17,12)],F 0 0 [(18,3),(21,3),(29,43),(31,6)],H 4 8 0 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 3 1 (I [(25,4),(30,8),(32,4),(36,1),(37,3)]) (I [(25,4),(30,8),(32,4),(38,3),(40,1)]) (F 6 0 [(25,54),(30,17),(32,54),(37,54)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 8 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (L 0 0 3 [(18,36),(25,140),(30,142),(31,40),(36,20)]) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 3 1 (I [(25,4),(30,8),(32,4),(36,1),(37,3)]) (I [(25,4),(30,8),(32,4),(38,3),(40,1)]) (F 0 0 [(18,12),(24,20),(30,4),(31,30),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 3 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (F 0 15 [(18,10),(24,7),(30,29),(31,15),(36,5)]) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 8 1 3 4 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 1 3 2 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (I [(25,2),(30,2),(32,2),(38,5),(39,1)]) (F 0 0 [(18,7),(21,7),(25,20),(29,33),(32,20),(37,20)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 3 1 (I [(25,4),(30,8),(32,4),(36,1),(37,3)]) (I [(25,4),(30,8),(32,4),(38,3),(40,1)]) (F 0 0 [(18,12),(29,23),(32,30),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 3 3 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 5 0 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (I [(25,4),(30,8),(32,4),(38,1),(40,1)]) (L 0 20 2 [(18,25),(24,54),(29,66),(32,40),(37,40)])) (I [(25,1),(30,1),(32,1),(33,1)])],[Z,Z,Z,H 4 8 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (L 0 0 3 [(18,24),(25,140),(30,121),(31,22),(36,20)]) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 6 6 0 3 1 (I [(25,4),(30,8),(32,4),(36,1),(37,3)]) (I [(25,4),(30,8),(32,4),(38,3),(40,1)]) (F 0 0 [(18,12),(24,4),(29,3),(31,24),(37,30)])) (I [(25,1),(30,1),(32,1),(33,1)]),H 4 8 0 3 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (F 0 15 [(18,10),(24,7),(30,22),(31,9),(36,5)]) (I [(25,1),(30,1),(32,1),(33,1)])],[H 4 8 1 4 1 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (H 5 6 1 3 1 (I [(25,2),(30,2),(32,2),(35,1),(37,7)]) (I [(25,4),(30,8),(32,4),(38,2),(40,1)]) (H 7 7 1 3 1 (I [(37,1),(38,1)]) (H 7 7 0 3 1 (I [(37,1),(42,1)]) (L 0 0 4 [(25,4),(26,4),(27,4),(30,8),(32,4),(39,5),(45,1)]) (I [(39,1),(42,1)])) (F 0 0 [(25,1),(26,1),(30,1),(32,1),(38,1)]))) (I [(25,1),(30,1),(32,1),(33,1)])]]
noncomputable def m_P12_9 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(4,60),(3,38)],[(4,38),(3,24)],[(5,59)],[(5,59),(4,46)],[(5,59),(4,37)]],[[(4,60)],[(4,60),(3,34)],[(4,34),(3,18)],[(6,34),(5,28)],[(6,34),(5,29)],[(6,34),(5,29)]],[],[],[],[[(3,34)],[(3,34),(2,19)],[(4,34),(3,18)],[(6,49),(4,34)],[(6,49),(5,34),(4,25)],[(6,49),(5,34),(4,27)]],[],[[],[(2,4)],[(3,19)],[(4,19)],[(4,19)],[(4,18)]],[[(2,4)],[],[(3,19)],[(4,19)],[(4,19)],[(4,18)]],[[(4,49)],[(3,37)],[(3,34)],[(5,60)],[(4,60)],[(4,60)]],[[(3,41)],[(3,34),(2,27)],[(2,34)],[(4,42)],[(5,42),(4,35)],[(5,36),(4,35)]],[[],[(2,7)],[(2,34)],[(4,27)],[(4,26)],[(4,26)]],[[(2,12)],[],[(2,30)],[(4,26)],[(4,26)],[(4,26)]],[[(2,18)],[(2,18)],[(3,18)],[(4,18)],[(4,11)],[(4,13)]]]
noncomputable def cc_P12_9 : ℕ → ℕ → CapCert := gC [[Z,F 4 0 [(18,7)],F 4 30 [(17,1),(21,7)],L 12 90 3 [(18,8),(20,13),(24,78),(28,78)]],[Z,F 4 15 [(21,8)],F 4 30 [(21,3),(28,4)],F 4 30 [(21,3),(24,26),(28,26)]],[Z,F 0 0 [(21,34)],F 19 0 [(21,15),(28,5)],F 19 15 [(16,4),(21,11),(28,4)]],[Z,Z,Z,L 0 0 6 [(4,38),(18,9),(19,90),(21,21),(25,242),(29,242)],H 3 11 1 4 1 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 0 4 (I [(25,2),(29,2),(35,1),(37,9)]) (L 0 60 4 [(18,6),(21,14),(25,90),(28,34),(38,23),(39,33)]) (L 0 30 2 [(18,3),(20,33),(21,7),(25,12),(28,50),(37,38)])) (I [(3,1),(25,2),(29,2),(33,6)]),F 4 30 [(4,5),(16,1),(21,7),(25,20),(28,5)]],[Z,Z,Z,H 3 11 1 4 0 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 0 3 (I [(25,2),(29,2),(35,1),(37,9)]) (L 0 24 4 [(18,10),(21,10),(25,166),(29,6),(38,59),(39,45)]) (L 0 0 2 [(10,4),(18,11),(20,22),(25,54),(28,38),(37,38)])) (I [(3,1),(25,2),(29,2),(33,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 0 4 (I [(25,2),(29,2),(35,1),(37,9)]) (F 0 15 [(21,8),(25,23),(28,7),(38,8),(39,9)]) (F 0 15 [(20,18),(21,8),(25,5),(28,25),(37,19)])) (I [(3,1),(25,2),(29,2),(33,6)]),F 4 30 [(4,5),(21,7),(25,20),(28,5)]],[Z,Z,Z,H 3 11 0 4 0 (I [(4,1),(25,1),(29,1),(33,3)]) (L 0 0 2 [(10,6),(18,13),(25,68),(28,6),(35,4)]) (I [(3,1),(25,2),(29,2),(33,6)]),H 3 11 1 4 1 (I [(4,1),(25,1),(29,1),(33,3)]) (F 0 16 [(20,14),(21,8),(25,9),(28,21),(35,2)]) (I [(3,1),(25,2),(29,2),(33,6)]),F 3 31 [(4,5),(21,8),(25,20),(28,5)]],[F 0 0 [(23,1),(27,1),(30,1),(32,1)]]]
noncomputable def m_P12_10 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(3,60)],[(4,60),(3,40)],[(5,40)],[(4,40)],[(4,40)]],[[(4,60)],[(4,60),(3,35)],[(4,35),(3,22)],[(6,28),(5,15)],[(5,35)],[(5,35)]],[[],[],[(3,40)],[(4,60)],[(4,40)],[(4,40)]],[],[],[[(3,36)],[(3,36),(2,27)],[(4,35),(3,22)],[(6,36),(4,31)],[(6,36),(5,31),(4,24)],[(6,36),(5,31),(4,30)]],[],[[],[],[(3,8)],[(4,26)],[(5,26),(4,19)],[(5,26),(4,15)]],[[(2,5)],[],[(3,9)],[(4,23)],[(5,23),(4,20)],[(5,23),(4,12)]],[[(4,60)],[(3,35)],[(3,25)],[(5,60)],[(4,60)],[(4,60)]],[[(3,47)],[(2,20)],[(2,25)],[(4,47)],[(4,46)],[(4,42)]],[[],[],[(2,11)],[(4,41)],[(4,52)],[(4,16)]],[[(2,25)],[],[],[(4,41)],[(4,27)],[(4,27)]],[[(2,20)],[(2,20)],[(3,20)],[],[(4,20)],[(4,20)]]]
noncomputable def cc_P12_10 : ℕ → ℕ → CapCert := gC [[Z,L 10 0 2 [(18,15)],F 5 31 [(17,9),(21,11)],F 5 31 [(18,4),(21,8),(24,24),(28,24)]],[Z,A 0 27,F 0 36 [(28,24)],F 0 36 [(24,24),(28,24)]],[Z,F 0 0 [(21,25)],F 9 13 [(21,3),(28,18),(30,31)],F 9 26 [(16,2),(28,25),(30,31)]],[Z,Z,Z,H 3 10 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 4 4 1 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (I [(25,2),(29,2),(31,2),(38,3),(39,1)]) (F 0 0 [(5,5),(21,16),(25,31),(29,31),(30,34),(37,26)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 3 10 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 4 4 1 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (I [(25,2),(29,2),(31,2),(38,3),(39,1)]) (F 0 5 [(20,13),(21,16),(25,16),(28,9),(30,34),(37,26)])) (I [(25,1),(29,1),(31,1),(33,1)]),L 0 21 2 [(4,17),(13,1),(21,31),(25,33),(29,9),(30,51)]],[Z,Z,Z,H 3 10 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (I [(25,2),(29,2),(31,2),(38,3),(39,1)]) (F 0 4 [(16,4),(18,8),(21,4),(25,20),(28,16),(30,20),(37,20)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 3 10 1 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 4 4 1 4 1 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (I [(25,2),(29,2),(31,2),(38,3),(39,1)]) (L 0 10 2 [(16,7),(18,15),(24,8),(28,18),(30,28),(37,52)])) (I [(25,1),(29,1),(31,1),(33,1)]),L 21 39 3 [(4,16),(13,9),(16,22),(21,56),(25,19),(29,4),(30,26)]],[Z,Z,Z,H 3 10 0 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 4 4 0 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (I [(25,2),(29,2),(31,2),(38,3),(39,1)]) (H 5 5 0 2 0 (I [(37,1),(38,1)]) (H 5 5 0 1 0 (I [(37,1),(42,1)]) (L 0 18 2 [(10,4),(18,11),(25,58),(28,4),(30,38),(37,27),(45,3)]) (I [(39,1),(42,1)])) (L 0 90 14 [(10,40),(18,95),(25,370),(28,100),(30,350),(38,210)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 3 10 0 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 4 4 0 4 1 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (I [(25,2),(29,2),(31,2),(38,3),(39,1)]) (L 0 22 4 [(13,2),(18,29),(24,16),(28,36),(30,56),(37,102)])) (I [(25,1),(29,1),(31,1),(33,1)]),L 0 78 6 [(4,46),(13,18),(18,21),(20,14),(25,52),(29,22),(30,38)]],[F 0 0 [(23,1),(26,1),(27,1),(32,1)]]]
noncomputable def m_P12_11 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(3,60)],[(4,60),(3,22)],[(5,49)],[(5,49),(4,47)],[(5,49),(4,24)]],[[(4,59)],[(4,59),(3,30)],[(4,30),(3,12)],[(6,40),(5,15)],[(6,40),(5,36)],[(5,40)]],[[],[(3,17)],[(3,56)],[(4,38)],[(4,60)],[(4,9)]],[],[[(3,47)],[],[(3,4)],[(4,56)],[(4,13)],[(4,60)]],[[(3,30)],[(3,30),(2,25)],[(4,30),(3,25)],[(6,40),(4,33)],[(6,40),(5,33),(4,25)],[(6,40),(4,33)]],[],[[],[],[(3,4)],[(4,28)],[(5,28),(4,4)],[(4,28)]],[[],[],[(3,4)],[(5,28),(4,14)],[(5,28),(4,24)],[(5,28),(4,22)]],[[(4,34)],[(3,34)],[(3,52)],[(5,60)],[(4,60)],[(4,60)]],[[(3,34)],[(2,34)],[(2,34)],[(4,39)],[(5,39),(4,34)],[(4,39)]],[[],[(2,5)],[(2,13)],[(4,34)],[(4,34)],[(4,34)]],[[(2,5)],[],[(2,13)],[(4,34)],[(4,34)],[(4,34)]],[[(2,28)],[(2,28)],[(3,28)],[(4,11)],[(5,11),(4,10)],[(4,11)]]]
noncomputable def cc_P12_11 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(18,14)],F 1 29 [(21,4),(32,46)],F 1 29 [(21,4),(24,29),(28,30),(32,46)]],[Z,L 0 50 2 [(18,3),(21,9)],F 1 29 [(21,4),(28,30),(30,16)],F 1 29 [(21,4),(24,29),(28,30),(30,16)]],[Z,F 0 0 [(21,34)],H 4 9 1 1 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,8)]) (L 2 42 2 [(18,6),(25,36),(29,36),(30,74),(33,30),(39,69),(40,15)]) (H 6 6 1 1 1 (I [(38,1),(39,1)]) (L 0 126 6 [(18,21),(25,76),(29,70),(30,260),(33,52),(40,15),(42,13)]) (L 0 58 4 [(18,27),(25,42),(29,12),(30,182),(33,26),(39,42)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),F 4 26 [(18,3),(20,10),(28,30),(30,52)]],[Z,Z,Z,H 4 9 0 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,8)]) (L 0 0 10 [(18,24),(19,62),(25,448),(29,448),(31,18),(32,174),(40,53),(41,3)]) (F 0 0 [(18,3),(19,5),(25,33),(29,33),(30,10),(32,28),(38,28)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 9 1 1 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,8)]) (L 0 10 2 [(18,6),(25,66),(28,2),(31,10),(32,26),(39,19),(40,15)]) (F 0 5 [(18,3),(20,15),(25,18),(28,16),(30,10),(32,28),(38,28)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 9 1 1 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (L 0 24 2 [(18,4),(20,10),(25,14),(28,4),(30,6),(32,42),(36,7)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 9 1 1 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 1 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,8)]) (L 0 2 2 [(18,9),(25,240),(29,148),(31,120),(33,214),(41,48)]) (F 0 0 [(18,5),(20,15),(25,25),(28,22),(30,35),(33,12),(38,25)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 9 1 1 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,8)]) (L 0 10 2 [(18,6),(25,24),(28,2),(30,34),(33,60),(39,19),(40,15)]) (F 0 5 [(18,3),(20,15),(24,3),(28,16),(30,32),(33,15),(38,28)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 9 1 1 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (L 0 24 2 [(18,4),(20,10),(25,14),(28,4),(30,50),(33,44),(36,7)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 9 0 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 1 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,8)]) (F 0 5 [(18,3),(25,140),(29,121),(31,131),(33,80),(41,28)]) (L 0 0 2 [(18,11),(20,10),(25,66),(29,18),(31,48),(32,54),(38,66)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 9 1 1 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,8)]) (L 0 10 2 [(18,6),(25,16),(28,2),(31,68),(32,34),(39,19),(40,15)]) (F 0 5 [(18,3),(20,15),(24,7),(28,16),(31,19),(32,32),(38,28)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 9 1 1 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (L 0 24 2 [(18,4),(20,10),(25,14),(28,4),(31,52),(32,50),(36,7)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[F 0 0 [(23,1),(26,1),(27,1)]]]
noncomputable def m_P12_12 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(4,60),(3,47)],[(4,47),(3,25)],[(5,54)],[(5,54),(4,33)],[(5,54),(4,46)]],[[(4,60)],[(4,60),(3,37)],[(4,37),(3,25)],[(6,20),(5,6)],[(5,39)],[(5,38)]],[[],[(3,7)],[(3,30)],[(4,58)],[(4,41)],[(4,44)]],[],[],[[(3,37)],[(3,37),(2,29)],[(4,37),(3,25)],[(4,29)],[(4,29)],[(5,29),(4,25)]],[],[[],[],[],[(4,30)],[(5,30)],[(4,30)]],[[(2,13)],[],[(3,13)],[(4,17)],[(4,17)],[(5,17),(4,13)]],[[(4,60)],[(3,37)],[(3,23)],[(5,60)],[(4,60)],[(4,60)]],[[(3,49)],[(2,37)],[(2,25)],[(4,41)],[(4,41)],[(4,37)]],[[],[],[],[(4,60)],[(4,60)]],[[(2,24)],[],[(2,13)],[(4,29)],[(4,29)],[(4,25)]],[[(2,25)],[(2,25)],[(3,24)],[(4,12)],[(4,12)],[(4,12)]]]
noncomputable def cc_P12_12 : ℕ → ℕ → CapCert := gC [[Z,F 13 0 [(18,6)],H 4 9 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (L 0 192 8 [(18,4),(21,84),(25,130),(29,130),(31,130),(35,13)]) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 9 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 2 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (L 30 118 4 [(21,26),(24,48),(28,48),(31,66),(38,11),(40,11)]) (F 0 24 [(18,4),(20,7),(24,23),(28,23),(31,13),(37,13)])) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,H 4 9 1 2 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (L 0 117 5 [(18,4),(25,84),(29,84),(31,112),(37,14),(40,14)]) (L 0 59 3 [(18,8),(25,28),(29,28),(31,28),(37,28)])) (I [(25,1),(29,1),(31,1),(33,1)]),F 0 37 [(28,10),(30,7)],F 7 30 [(24,23),(28,23)]],[Z,F 0 0 [(21,25)],F 13 12 [(30,17)],F 13 24 [(28,10),(30,17)]],[Z,Z,Z,H 4 9 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 0 2 0 (I [(37,1),(41,1)]) (H 5 5 1 3 2 (I [(37,1),(45,1)]) (H 5 5 0 2 1 (I [(37,1),(49,1)]) (F 0 0 [(18,4),(19,4),(25,129),(29,129),(31,117),(44,4),(52,21)]) (I [(38,1),(49,1)])) (I [(38,1),(45,1)])) (I [(38,1),(41,1)])) (H 6 6 1 4 0 (I [(37,1),(38,1)]) (L 0 0 8 [(18,48),(25,284),(29,284),(30,102),(37,193),(41,13)]) (F 0 0 [(16,12),(18,6),(25,30),(29,30),(30,28),(38,30)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 9 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (F 0 12 [(21,12),(25,85),(29,43),(31,61),(44,17)]) (I [(38,1),(41,1)])) (H 6 6 1 4 0 (I [(37,1),(38,1)]) (L 0 0 8 [(18,48),(25,236),(28,148),(30,102),(37,193),(41,13)]) (F 0 0 [(13,1),(18,6),(21,12),(25,23),(28,25),(30,28),(38,29)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 9 1 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (L 0 144 12 [(16,117),(21,191),(25,237),(28,171),(30,207),(35,13),(36,26)]) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,H 4 9 1 3 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 1 3 2 (I [(37,1),(41,1)]) (H 5 5 0 2 1 (I [(37,1),(45,1)]) (F 0 4 [(18,4),(25,125),(29,96),(31,134),(40,4),(48,21)]) (I [(38,1),(45,1)])) (I [(38,1),(41,1)])) (F 0 0 [(16,6),(18,6),(21,7),(25,29),(28,4),(30,12),(37,29)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 9 1 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (F 0 12 [(21,12),(25,58),(29,43),(31,78),(44,17)]) (I [(38,1),(41,1)])) (F 0 0 [(13,1),(16,5),(18,6),(21,7),(24,10),(28,25),(30,11),(37,29)])) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,H 4 9 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 0 2 1 (I [(37,1),(41,1)]) (V 6 2 (L 0 0 2 [(18,12),(25,82),(28,10),(31,16),(37,27),(40,6),(44,5),(45,12)]) (V 13 0 (L 0 60 5 [(25,283),(29,113),(31,123),(39,19),(40,30),(45,60),(46,60)]) (F 0 0 [(18,6),(25,42),(28,4),(30,2),(43,6),(45,5),(46,23)]))) (I [(38,1),(41,1)])) (H 6 6 1 3 0 (I [(37,1),(38,1)]) (H 6 6 0 2 0 (I [(37,1),(42,1)]) (L 0 0 8 [(18,35),(19,26),(25,340),(28,28),(31,32),(37,69),(45,35)]) (I [(39,1),(42,1)])) (F 0 0 [(18,6),(20,6),(25,30),(28,16),(30,14),(38,30)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 9 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 0 3 1 (I [(37,1),(41,1)]) (L 0 176 20 [(18,32),(25,248),(28,72),(31,148),(38,81),(39,84),(40,32),(44,33)]) (I [(38,1),(41,1)])) (L 0 0 6 [(18,36),(20,36),(24,50),(28,146),(30,80),(36,1),(37,170)])) (I [(25,1),(29,1),(31,1),(33,1)])],[F 0 0 [(23,1),(26,1),(27,1),(32,1)]]]
noncomputable def m_P12_13 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(3,60)],[(4,60),(3,34)],[(5,43)],[(5,43),(4,34)],[(4,43)]],[[(4,57)],[(4,57),(3,15)],[(3,15)],[(6,46),(5,17)],[(6,47),(5,46)],[(6,47),(5,45)]],[[],[(3,21)],[(3,13)],[(4,60)],[(4,57)],[(4,29)]],[],[[(3,60)],[],[(3,42)],[(4,22)],[],[(4,56)]],[[(3,20)],[(2,20)],[(3,20)],[(6,60),(4,40)],[(6,60),(5,40),(4,36)],[(6,60),(5,40),(4,24)]],[],[[],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]],[[(2,5)],[],[(3,19)],[(4,19)],[(4,18)],[(4,18)]],[],[[(3,30)],[],[(2,30)],[(4,60)],[(4,60)],[(5,60),(4,30)]],[[],[],[(2,6)],[(4,60)],[],[(4,54)]],[[(2,35)],[],[(2,25)],[],[(4,60)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_13 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(14,10),(17,15),(18,15),(33,10)],L 0 9 3 [(4,17),(18,18),(25,68),(29,68),(31,68),(32,112)],H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 2 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 2 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,6),(33,4),(40,3),(42,1)]) (F 0 3 [(18,6),(24,37),(28,40),(31,17),(32,43),(39,17)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[Z,L 30 15 3 [(4,5),(25,20),(29,20),(31,20),(33,20)],F 20 0 [(28,40),(30,1)],F 20 0 [(24,37),(28,40),(30,1)]],[Z,F 0 0 [(21,30)],H 4 8 1 2 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (L 364 56 28 [(21,266),(25,202),(28,330),(31,216),(32,582),(36,17),(37,7)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),L 42 3 3 [(4,5),(21,30),(25,20),(28,115),(31,20),(32,64)]],[Z,Z,Z,H 4 8 0 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 6 6 0 2 1 (I [(25,4),(29,4),(31,6),(33,4),(37,1),(38,3)]) (I [(25,4),(29,4),(31,6),(33,4),(39,3),(41,1)]) (L 0 0 2 [(18,15),(25,80),(29,80),(30,40),(33,36),(38,80)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 2 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,6),(33,4),(40,3),(42,1)]) (F 0 1 [(18,7),(25,23),(28,3),(30,21),(33,17),(39,39)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,4),(29,4),(31,6),(33,4),(39,1),(41,1)]) (H 6 6 0 2 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,6),(33,4),(40,3),(42,1)]) (F 0 9 [(18,3),(25,14),(29,17),(30,9),(33,29),(39,51)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 1 2 2 (I [(38,1),(39,1)]) (H 6 6 1 2 1 (I [(38,1),(43,1)]) (H 6 6 0 2 1 (I [(38,1),(47,1)]) (I [(25,4),(29,4),(31,6),(33,4),(40,3),(50,1)]) (I [(40,1),(47,1)])) (I [(40,1),(43,1)])) (L 0 0 2 [(18,15),(21,3),(25,72),(29,4),(30,42),(33,72),(39,72)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 2 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,6),(33,4),(40,3),(42,1)]) (L 0 0 2 [(18,15),(24,12),(28,6),(30,34),(33,80),(39,80)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,4),(29,4),(31,6),(33,4),(39,1),(41,1)]) (F 0 9 [(18,3),(25,13),(29,17),(30,6),(33,51),(38,51)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,4),(29,4),(31,6),(33,4),(39,1),(41,1)]) (H 6 6 1 3 1 (I [(38,1),(39,1)]) (L 0 0 4 [(18,30),(25,116),(28,56),(31,20),(32,108),(38,81),(42,5)]) (L 0 0 2 [(16,15),(18,15),(25,48),(28,38),(30,10),(32,64),(39,48)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 2 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,6),(33,4),(40,3),(42,1)]) (L 0 5 3 [(18,20),(24,15),(28,9),(31,28),(32,53),(39,115)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,4),(29,4),(31,6),(33,4),(39,1),(41,1)]) (L 0 57 5 [(18,9),(25,65),(29,85),(31,98),(32,37),(38,243)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[H 4 8 1 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 7 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (H 6 6 0 2 1 (I [(25,2),(29,2),(31,2),(33,2),(40,1),(42,7)]) (I [(25,4),(29,4),(31,6),(33,4),(43,3),(45,1)]) (H 7 7 0 2 1 (I [(42,1),(43,1)]) (V 10 0 (F 0 0 [(23,1),(26,1),(27,1),(47,1)]) (I [(25,4),(29,4),(31,6),(33,4),(39,3),(41,1),(47,6)])) (I [(39,1),(43,1)]))) (F 0 0 [(25,1),(26,1),(29,1),(31,1),(33,1),(38,1)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def m_P12_14 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(3,60)],[(4,60),(3,22)],[(5,49)],[(5,49),(4,36)],[(5,49),(4,35)]],[[(4,60)],[(4,60),(3,15)],[(3,15)],[(6,43),(5,11)],[(5,47)],[(5,47)]],[[],[(3,18)],[(3,21)],[(4,48)],[(4,47)],[(4,46)]],[],[],[],[],[],[[(2,30)],[],[(3,30)],[(4,30)]],[],[],[],[[(2,60)],[],[(2,45)],[],[],[(4,15)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_14 : ℕ → ℕ → CapCert := gC [[Z,H 4 8 1 3 4 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (L 0 0 6 [(17,5),(18,45),(25,140),(29,140),(31,220),(36,20)]) (I [(25,1),(29,1),(31,1),(33,1)]),Z,H 4 8 1 3 4 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (L 0 0 6 [(17,5),(18,45),(24,220),(28,220),(31,220),(36,20)]) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,L 0 0 2 [(18,15)],F 15 0 [(28,45),(30,3)],F 15 0 [(24,45),(28,45),(30,3)]],[Z,F 0 0 [(17,45)],H 4 8 1 3 4 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 3 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (F 15 0 [(17,15),(25,15),(29,8),(31,9),(37,15)])) (I [(25,1),(29,1),(31,1),(33,1)]),F 21 0 [(14,9),(17,15),(28,39)]],[Z,Z,Z,H 4 8 0 3 4 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 3 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (L 0 0 2 [(18,15),(25,60),(29,60),(30,36),(37,60)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 0 3 4 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 3 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (L 0 0 2 [(18,15),(25,38),(28,38),(30,36),(37,60)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 0 3 4 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (L 0 0 6 [(18,45),(24,118),(28,154),(30,68),(36,20)]) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,L 0 0 2 [(18,15),(28,72),(30,94)],L 0 0 2 [(18,15),(24,94),(28,98),(30,94)]],[Z,Z,Z,L 0 0 2 [(18,15),(28,70),(30,92)],L 0 0 2 [(18,15),(24,94),(28,98),(30,92)]],[H 4 8 0 3 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 6 0 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,6),(29,6),(31,10),(40,1)]) (H 7 7 0 3 0 (I [(37,1),(38,1)]) (L 0 0 2 [(25,6),(26,2),(29,6),(31,10),(39,3),(41,1)]) (F 0 0 [(25,1),(26,1),(29,1),(31,1),(38,1)]))) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def m_P12_15 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(4,56),(3,42)],[(3,46)],[(5,46)],[(4,46)],[(4,46)]],[[(4,46)],[(3,41)],[(4,46),(3,25)],[(6,34),(5,29)],[(6,34),(5,32)],[(6,34),(5,32)]],[],[],[],[[(3,42)],[(2,41)],[(4,41),(3,25)],[(4,27)],[(5,27),(4,25)],[(4,27)]],[],[[],[],[(3,8)],[(4,26)],[(5,26),(4,17)],[(5,26),(4,17)]],[[],[],[(3,8)],[(4,26)],[(5,26),(4,17)],[(5,26),(4,17)]],[[(4,60)],[(3,41)],[(3,25)],[(5,60)],[(4,57)],[(4,57)]],[[(3,60)],[],[(2,25)],[(4,60)],[(4,57)],[(4,38)]],[[],[],[(2,8)],[(4,59)],[(4,49)],[(4,4)]],[[],[],[],[(4,24)],[(4,49)],[(4,47)]],[[(2,16)],[(2,16)],[(3,16)],[(4,12)],[(4,16)],[(4,16)]]]
noncomputable def cc_P12_15 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(18,8)],L 0 0 3 [(10,26),(19,48),(21,54),(25,152),(29,152)],F 0 46 [(21,14),(28,14)]],[Z,L 0 0 3 [(10,25),(19,48),(25,148),(29,148)],F 0 41 [(28,1)],F 0 41 [(28,15)]],[Z,F 0 0 [(21,25)],F 8 17 [(28,21)],F 8 33 [(24,5),(28,5)]],[Z,Z,Z,L 0 0 6 [(4,52),(18,33),(19,6),(21,99),(25,214),(29,214)],H 3 10 1 1 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 1 4 (I [(25,2),(29,2),(35,1),(37,8)]) (I [(25,2),(29,2),(38,3),(39,1)]) (L 0 2 2 [(18,11),(21,33),(24,4),(28,38),(37,52)])) (I [(25,1),(29,1),(33,1)]),F 26 1 [(21,33),(24,7),(28,19)]],[Z,Z,Z,H 3 10 1 0 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 4 0 (I [(25,2),(29,2),(35,1),(37,8)]) (I [(25,2),(29,2),(38,3),(39,1)]) (F 0 8 [(18,4),(21,20),(25,17),(28,21),(37,17)])) (I [(25,1),(29,1),(33,1)]),H 3 10 1 1 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 1 4 (I [(25,2),(29,2),(35,1),(37,8)]) (I [(25,2),(29,2),(38,3),(39,1)]) (L 0 2 2 [(18,15),(21,15),(24,10),(28,38),(37,52)])) (I [(25,1),(29,1),(33,1)]),F 26 1 [(21,30),(24,7),(28,19)]],[Z,Z,Z,H 3 10 1 0 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 3 1 (I [(25,2),(29,2),(35,1),(37,8)]) (I [(25,2),(29,2),(38,3),(39,1)]) (F 0 10 [(18,3),(21,21),(25,17),(28,19),(37,17)])) (I [(25,1),(29,1),(33,1)]),H 3 10 1 1 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 4 4 1 1 4 (I [(25,2),(29,2),(35,1),(37,8)]) (I [(25,2),(29,2),(38,3),(39,1)]) (L 0 2 2 [(18,15),(24,10),(28,38),(37,52)])) (I [(25,1),(29,1),(33,1)]),L 43 5 5 [(4,29),(18,16),(21,57),(24,6),(28,66)]],[F 0 0 [(23,1),(27,1),(30,1),(32,1)]]]
noncomputable def m_P12_16 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(4,60),(3,43)],[(4,43),(3,38)],[(5,50)],[(5,50),(4,42)],[(5,50),(4,45)]],[[(4,60)],[(4,60),(3,42)],[(4,42),(3,22)],[(6,21),(5,8)],[(5,35)],[(5,35)]],[[],[],[(3,32)],[(4,60)],[(4,36)],[(4,52)]],[],[],[[(3,42)],[(3,42),(2,28)],[(4,42),(3,22)],[(4,28)],[(4,28)],[(5,28),(4,22)]],[],[[],[],[(3,10)],[(4,25)],[(5,25),(4,15)],[(5,25),(4,20)]],[[(2,3)],[],[(3,9)],[(4,24)],[(5,24),(4,14)],[(5,24),(4,19)]],[[(4,47)],[(3,43)],[(3,30)],[(5,60)],[(4,60)],[(4,60)]],[[(3,44)],[(2,42)],[(2,22)],[(4,45)],[(4,44)],[(5,28),(4,27)]],[[],[],[(2,10)],[(4,44)],[(4,41)],[(4,25)]],[[(2,4)],[],[(2,9)],[(4,43)],[(4,40)],[(4,24)]],[[(2,21)],[(2,21)],[(3,21)],[(4,15)],[(4,20)],[(4,4)]]]
noncomputable def cc_P12_16 : ℕ → ℕ → CapCert := gC [[Z,F 3 0 [(18,9)],F 3 0 [(10,7),(19,18),(21,2),(25,46),(29,46)],L 9 123 3 [(18,1),(20,5),(24,48),(28,48)]],[Z,L 0 0 3 [(10,7),(19,63),(21,42),(25,91),(29,91)],F 0 42 [(20,1),(28,1)],F 0 43 [(24,17),(28,17)]],[Z,F 0 0 [(21,22)],F 10 12 [(20,8),(28,16),(30,22)],F 10 32 [(28,1),(30,22)]],[Z,Z,Z,L 0 0 2 [(4,16),(13,2),(18,11),(19,8),(21,5),(25,72),(29,72),(30,54)],H 4 9 1 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (L 0 490 140 [(18,805),(21,175),(25,4298),(28,1582),(30,3402),(39,680),(40,35)]) (L 0 9 3 [(18,19),(20,20),(25,60),(28,66),(30,105),(37,75)])) (I [(25,1),(29,1),(31,1),(33,1)]),L 3 20 5 [(4,39),(13,5),(18,26),(21,17),(25,74),(28,71),(30,136)]],[Z,Z,Z,H 4 9 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 1 2 0 (I [(37,1),(41,1)]) (H 5 5 1 1 0 (I [(37,1),(45,1)]) (V 14 0 (L 0 0 120 [(10,520),(21,3000),(25,4815),(28,225),(30,1584),(39,348),(48,60),(49,2400)]) (H 5 5 0 2 0 (I [(37,1),(50,1)]) (V 13 0 (V 8 0 (V 9 1 (I [(18,1),(19,3),(30,3),(32,3),(38,3),(49,5),(55,3),(56,3)]) (L 0 408 60 [(18,396),(25,1780),(28,330),(30,380),(39,255),(56,432)])) (L 0 62 7 [(18,39),(25,206),(28,26),(30,10),(37,116),(53,18),(54,65),(55,65)])) (I [(18,1),(49,2),(54,3)])) (I [(38,1),(50,1)]))) (I [(38,1),(45,1)])) (I [(38,1),(41,1)])) (L 0 82 17 [(10,28),(18,129),(25,422),(28,210),(30,302),(37,310)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 9 0 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 3 1 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (H 5 5 0 2 2 (I [(37,1),(41,1)]) (H 5 5 0 2 1 (I [(37,1),(45,1)]) (V 11 0 (V 13 0 (V 12 0 (L 0 40 2 [(25,54),(29,24),(31,46),(38,1),(44,16),(48,1),(49,32),(50,32),(51,32)]) (L 0 8 2 [(18,16),(24,10),(28,40),(30,18),(37,47),(48,1),(51,16)])) (L 0 8 2 [(18,16),(24,10),(28,40),(30,18),(37,47),(48,1),(50,16)])) (L 0 8 2 [(18,16),(24,10),(28,40),(30,18),(37,47),(48,1),(49,16)])) (I [(38,1),(45,1)])) (I [(38,1),(41,1)])) (L 0 10 2 [(18,15),(24,10),(28,40),(30,22),(37,50)])) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,H 4 9 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (L 0 0 8 [(18,6),(19,20),(21,18),(25,434),(29,74),(31,2),(38,471),(39,125),(40,2)]) (H 6 6 1 1 0 (I [(37,1),(38,1)]) (L 0 0 2 [(18,4),(20,42),(25,56),(28,34),(30,48),(37,35),(41,3)]) (F 0 0 [(18,2),(20,30),(25,22),(28,23),(30,30),(38,22)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 9 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,8)]) (L 0 14 4 [(18,1),(25,94),(29,34),(31,14),(38,198),(39,59),(40,1)]) (L 0 6 2 [(18,1),(20,60),(24,14),(28,44),(30,54),(37,50)])) (I [(25,1),(29,1),(31,1),(33,1)])],[F 0 0 [(23,1),(26,1),(27,1),(32,1)]]]
noncomputable def m_P12_17 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(4,60),(3,59)],[(4,59),(3,33)],[(5,44)],[(5,44),(4,40)],[(5,44),(4,37)]],[[(4,37)],[(4,37),(3,15)],[(4,15),(3,8)],[(6,60),(5,15)],[(6,60),(5,53)],[(5,60)]],[[],[],[(3,1)],[(4,59)],[(4,60)],[(4,60)]],[],[[(3,35)],[],[(3,50)],[(4,60)],[(4,21)],[(4,14)]],[[(3,23)],[(2,23)],[(3,23)],[(6,52),(4,38)],[(6,60),(5,37),(4,22)],[(6,60),(4,37)]],[],[[],[(2,8)],[(3,8)],[(4,23)],[(5,22),(4,7)],[(4,22)]],[[(2,8)],[],[(3,8)],[(5,22),(4,8)],[(4,22)],[(4,22)]],[],[[(3,23)],[(2,23)],[(2,30)],[(4,53)],[(4,52)],[(4,52)]],[[],[],[(2,15)],[(4,53)],[(4,52)]],[[(2,23)],[],[],[(4,52)],[],[(4,45)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_17 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(14,16),(18,15),(33,16)],L 0 0 3 [(4,8),(17,45),(19,45),(25,77),(29,77),(31,32),(32,73)],F 23 0 [(24,14),(28,37),(32,12)]],[Z,L 0 0 3 [(4,8),(19,45),(25,77),(29,77),(31,32),(33,32)],F 8 15 [(28,36)],F 8 15 [(24,14),(28,37)]],[Z,F 0 0 [(21,30)],H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (F 1 15 [(21,7),(22,40),(25,9),(28,8),(30,31),(36,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),F 8 15 [(21,7),(28,36),(32,42)]],[Z,Z,Z,H 4 8 1 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 0 1 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,4),(29,4),(31,4),(33,4),(39,1),(41,1)]) (F 0 0 [(18,6),(19,3),(25,38),(29,38),(30,24),(32,25),(38,35)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 1 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,4),(33,4),(40,3),(42,1)]) (F 0 3 [(18,6),(25,23),(28,6),(30,24),(32,25),(39,35)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 1 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,4),(33,4),(40,3),(42,1)]) (L 0 43 5 [(18,16),(24,40),(29,40),(30,78),(32,83),(39,217)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 8 1 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 3 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 1 1 1 (I [(38,1),(39,1)]) (L 0 0 6 [(18,45),(25,308),(29,68),(30,52),(33,182),(42,44)]) (L 0 0 2 [(18,15),(21,15),(25,44),(28,36),(30,76),(33,2),(39,44)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 1 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,4),(33,4),(40,3),(42,1)]) (F 0 3 [(18,6),(24,16),(28,7),(30,26),(33,13),(39,34)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (L 0 61 5 [(18,7),(29,80),(30,61),(33,134),(38,239)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 8 1 1 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 0 1 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,4),(33,4),(40,3),(42,1)]) (F 0 5 [(18,5),(25,32),(30,28),(33,18),(39,32)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (H 6 6 1 1 1 (I [(38,1),(39,1)]) (L 0 30 2 [(25,46),(29,78),(31,16),(33,108),(40,25),(42,23)]) (F 0 5 [(18,5),(24,23),(28,7),(30,28),(33,18),(39,32)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (I [(25,2),(29,2),(31,2),(33,2),(39,5),(40,1)]) (F 0 15 [(29,16),(30,15),(33,31),(38,45)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])],[H 4 8 1 1 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 5 7 1 1 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,7)]) (H 6 6 0 1 1 (I [(25,2),(29,2),(31,2),(33,2),(40,1),(42,7)]) (I [(25,4),(29,4),(31,4),(33,4),(43,3),(45,1)]) (H 7 7 0 1 1 (I [(42,1),(43,1)]) (V 10 0 (F 0 0 [(23,1),(26,1),(27,1),(47,1)]) (I [(25,4),(29,4),(31,4),(33,4),(39,3),(41,1),(47,6)])) (I [(39,1),(43,1)]))) (F 0 0 [(25,1),(26,1),(29,1),(31,1),(33,1),(38,1)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def m_P12_18 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(3,60)],[(4,60),(3,30)],[(5,45)],[(5,45),(4,33)],[(5,45),(4,42)]],[[(4,60)],[(4,60),(3,15)],[(3,15)],[(6,45),(5,15)],[(5,45)],[(5,45)]],[[],[(3,4)],[(3,35)],[(4,57)],[(4,42)],[(4,42)]],[],[],[[(3,39)],[(2,15)],[(3,15)],[(6,51),(4,45)],[(6,51),(5,45),(4,40)],[(6,60),(5,45),(4,20)]],[],[],[[(2,20)],[],[],[(4,20)],[(4,20)],[(4,20)]],[],[[(3,39)],[(2,15)],[(2,15)],[(4,60)],[(4,60)],[(5,51),(4,30)]],[],[[(2,39)],[],[],[(4,60)],[(4,21)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_18 : ℕ → ℕ → CapCert := gC [[Z,L 7 0 3 [(14,53),(18,19)],L 0 0 3 [(4,20),(10,4),(17,57),(19,45),(25,141),(29,141),(31,80)],H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 1 2 1 (I [(37,1),(38,1)]) (L 0 38 2 [(25,34),(29,34),(31,154),(39,17),(41,19)]) (F 0 9 [(18,3),(24,21),(28,21),(31,30),(38,30)]))) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,F 0 0 [(19,15),(25,15),(29,15)],F 4 11 [(28,45)],F 4 11 [(24,45),(28,45)]],[Z,F 0 0 [(21,15)],F 0 15 [(28,15),(30,35)],F 0 15 [(28,45),(30,35)]],[Z,Z,Z,H 4 8 1 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (F 0 0 [(18,6),(19,3),(25,45),(29,45),(30,15),(37,42)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 0 2 0 (I [(37,1),(38,1)]) (H 6 6 1 2 2 (I [(37,1),(42,1)]) (L 0 0 4 [(18,30),(25,600),(29,480),(31,672),(39,180),(41,85),(45,35)]) (I [(39,1),(42,1)])) (F 0 3 [(18,6),(25,30),(30,15),(38,42)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 0 2 0 (I [(37,1),(38,1)]) (L 0 0 2 [(17,35),(18,15),(25,136),(29,136),(31,174),(37,9),(41,31)]) (L 0 27 5 [(18,24),(25,30),(29,30),(30,57),(38,228)]))) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,H 4 8 1 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 0 2 0 (I [(37,1),(38,1)]) (L 0 0 2 [(18,15),(25,280),(29,214),(31,276),(41,40)]) (L 0 5 3 [(18,20),(25,115),(29,21),(30,11),(38,115)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 1 2 0 (I [(37,1),(38,1)]) (H 6 6 0 2 1 (I [(37,1),(42,1)]) (I [(25,4),(29,4),(31,6),(39,3),(45,1)]) (I [(39,1),(42,1)])) (F 0 5 [(18,5),(30,2),(38,40)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (L 0 217 7 [(21,63),(25,82),(29,82),(30,114),(35,20)]) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,H 4 8 0 2 3 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 2 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (L 0 0 2 [(18,15),(25,40),(28,44),(30,44),(37,40)])) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 1 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 1 2 0 (I [(37,1),(38,1)]) (F 0 15 [(25,20),(29,20),(31,18),(37,15),(41,5)]) (F 0 11 [(18,2),(30,8),(38,34)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 0 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 0 2 1 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,4),(29,4),(31,6),(38,1),(40,1)]) (F 0 18 [(25,15),(29,15),(37,42)])) (I [(25,1),(29,1),(31,1),(33,1)])],[H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 6 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (H 6 6 0 2 1 (I [(25,2),(29,2),(31,2),(39,1),(41,6)]) (I [(25,4),(29,4),(31,6),(38,3),(44,1)]) (I [(38,1),(41,1)])) (H 7 7 1 2 0 (I [(37,1),(38,1)]) (H 7 7 0 3 0 (I [(37,1),(42,1)]) (H 7 7 0 2 0 (I [(37,1),(46,1)]) (V 9 0 (V 13 0 (L 0 0 2 [(25,4),(26,2),(27,2),(29,4),(31,6),(39,5),(49,1),(50,2),(51,2)]) (F 0 0 [(25,1),(26,1),(29,1),(31,1),(38,1),(51,1)])) (F 0 0 [(25,1),(26,1),(29,1),(31,1),(38,1),(50,1)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (F 0 0 [(25,1),(26,1),(29,1),(31,1),(38,1)]))) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def m_P12_19 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(4,46),(3,42)],[(4,57),(3,46)],[(5,46)],[(4,46)],[(4,46)]],[[(4,50)],[(4,50),(3,42)],[(4,42),(3,16)],[(6,36),(5,22)],[(6,36),(5,30)],[(5,36)]],[],[],[],[[(3,50)],[(2,42)],[(4,38),(3,16)],[(4,31)],[(5,31),(4,28)],[(5,31),(4,23)]],[],[[],[],[(3,6)],[(4,27)],[(5,27),(4,14)],[(5,27),(4,19)]],[[],[],[(3,6)],[(4,27)],[(5,27),(4,14)],[(5,27),(4,19)]],[[(4,50)],[(3,43)],[(3,27)],[(5,60)],[(4,60)],[(4,60)]],[[(3,49)],[(2,39)],[(2,16)],[(4,49)],[(4,41)],[(4,35)]],[[],[],[(2,6)],[(4,45)],[(4,38)],[(4,31)]],[[],[],[(2,6)],[(4,45)],[(4,38)],[(4,31)]],[[(2,22)],[(2,22)],[(3,16)],[(4,22)],[(4,14)],[(4,8)]]]
noncomputable def cc_P12_19 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(19,22),(25,22),(29,22)],L 0 0 3 [(10,28),(19,66),(25,178),(29,178)],F 0 50 [(28,10)]],[Z,L 0 0 3 [(10,20),(19,66),(25,146),(29,146)],F 0 42 [(20,1)],F 0 43 [(24,7),(28,3)]],[Z,F 0 0 [(21,16)],H 4 9 1 0 3 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 1 0 2 (I [(25,2),(29,2),(35,1),(37,8)]) (L 12 20 2 [(25,22),(28,38),(38,55),(39,11)]) (F 0 16 [(20,5),(25,6),(28,24),(37,6)])) (I [(25,1),(29,1),(33,1)]),F 6 32 [(24,4),(28,19)]],[Z,Z,Z,F 0 0 [(4,9),(18,9),(19,4),(25,40),(29,40)],H 4 9 1 1 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 0 1 3 (I [(25,2),(29,2),(35,1),(37,8)]) (H 5 5 0 1 2 (I [(37,1),(41,1)]) (H 5 5 0 3 0 (I [(37,1),(45,1)]) (V 8 1 (V 14 0 (L 0 8 2 [(21,36),(25,40),(28,8),(38,1),(39,11),(50,36)]) (F 0 22 [(18,12),(25,45),(29,21),(44,9),(49,18),(50,24)])) (V 9 1 (H 5 5 0 2 1 (I [(37,1),(51,1)]) (V 14 0 (L 0 8 2 [(21,36),(25,40),(28,8),(38,1),(39,11),(55,36)]) (F 0 22 [(18,12),(25,45),(29,21),(50,18),(54,9),(55,24)])) (I [(38,1),(51,1)])) (F 0 22 [(25,63),(29,39),(39,9),(49,18),(50,18)]))) (I [(38,1),(45,1)])) (I [(38,1),(41,1)])) (F 0 10 [(18,6),(25,15),(28,9),(37,27)])) (I [(25,1),(29,1),(33,1)]),L 42 20 5 [(4,31),(18,24),(21,18),(25,6),(28,44)]],[Z,Z,Z,H 4 9 1 0 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 1 3 0 (I [(25,2),(29,2),(35,1),(37,8)]) (V 14 0 (L 0 0 3 [(10,14),(21,72),(25,108),(28,30),(37,17),(39,5),(41,42)]) (F 0 14 [(18,8),(25,14),(28,18),(37,14),(41,16)])) (L 0 0 3 [(10,14),(18,21),(21,9),(25,98),(28,40),(37,42)])) (I [(25,1),(29,1),(33,1)]),H 4 9 1 0 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 1 0 2 (I [(25,2),(29,2),(35,1),(37,8)]) (L 0 40 6 [(18,22),(25,92),(28,4),(38,13),(39,35)]) (F 0 22 [(21,11),(25,19),(29,3),(37,27)])) (I [(25,1),(29,1),(33,1)]),L 0 28 3 [(4,27),(18,11),(25,28),(28,2)]],[Z,Z,Z,H 4 9 1 0 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 1 3 0 (I [(25,2),(29,2),(35,1),(37,8)]) (L 0 0 6 [(10,8),(18,24),(25,264),(28,12),(38,181),(39,59)]) (L 0 0 3 [(10,4),(18,12),(20,59),(25,73),(28,65),(37,57)])) (I [(25,1),(29,1),(33,1)]),H 4 9 1 0 4 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 1 0 2 (I [(25,2),(29,2),(35,1),(37,8)]) (L 0 32 6 [(18,8),(25,112),(29,52),(38,173),(39,67)]) (F 0 29 [(21,4),(25,20),(29,10),(37,27)])) (I [(25,1),(29,1),(33,1)])],[F 0 0 [(23,1),(27,1),(30,1),(32,1)]]]
noncomputable def m_P12_20 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,60)],[(4,50),(3,42)],[(4,52),(3,37)],[(5,51)],[(5,51),(4,44)],[(5,51),(4,44)]],[[(4,40)],[(3,35)],[(4,40),(3,25)],[(6,40),(5,27)],[(5,40)],[(6,40),(5,38)]],[[],[],[(3,10)],[(4,60)],[(4,60)],[(4,50)]],[],[],[[(3,30)],[(2,30)],[(3,30)],[(6,60),(4,40)],[(6,60),(5,27),(4,25)],[(6,60),(5,39),(4,25)]],[],[[],[],[(3,10)],[(4,25)],[(5,25),(4,24)],[(5,25),(4,11)]],[[],[],[(3,10)],[(4,25)],[(5,25),(4,23)],[(5,25),(4,12)]],[],[[(3,40)],[(2,35)],[(2,40)],[(4,39)],[(4,27)],[(4,39)]],[[],[],[(2,14)],[(4,40)],[(4,27)],[(4,39)]],[[],[],[(2,14)],[(4,40)],[(4,27)],[(4,39)]],[[(2,30)],[(2,30)],[(3,30)],[(4,14)],[(4,2)],[(4,14)]]]
noncomputable def cc_P12_20 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(19,30),(25,30),(29,30)],L 0 0 9 [(10,20),(18,30),(19,210),(25,290),(29,290)],F 0 40 [(28,20)]],[Z,L 0 0 9 [(10,10),(18,15),(19,240),(25,280),(29,280)],F 0 35 [(28,7)],F 0 35 [(28,15)]],[Z,F 0 0 [(21,40)],H 4 8 1 3 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (L 4 78 3 [(18,4),(25,26),(28,3),(37,26)])) (I [(25,1),(29,1),(31,1),(33,1)]),F 10 26 [(21,4),(24,4),(28,16)]],[Z,Z,Z,L 0 0 3 [(4,25),(10,11),(18,15),(19,12),(25,156),(29,156),(30,80)],H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 1 1 1 (I [(37,1),(38,1)]) (H 6 6 0 1 1 (I [(37,1),(42,1)]) (I [(25,4),(29,4),(31,4),(39,3),(45,1)]) (I [(39,1),(42,1)])) (L 0 42 5 [(18,14),(25,65),(28,55),(30,142),(38,158)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (F 0 35 [(21,15),(25,20),(29,9),(30,35),(37,25)])) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 0 1 0 (I [(37,1),(38,1)]) (H 6 6 1 1 2 (I [(37,1),(42,1)]) (H 6 6 0 1 2 (I [(37,1),(46,1)]) (I [(25,8),(29,8),(31,8),(39,6),(41,1),(49,1)]) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (L 0 0 5 [(18,4),(19,2),(25,125),(28,95),(30,177),(38,123)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 1 1 1 (I [(37,1),(38,1)]) (H 6 6 0 1 2 (I [(37,1),(42,1)]) (H 6 6 0 1 1 (I [(37,1),(46,1)]) (I [(25,4),(29,4),(31,4),(39,3),(49,1)]) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (L 0 6 5 [(18,2),(24,65),(28,120),(30,171),(38,129)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (F 0 33 [(25,20),(29,9),(30,33),(37,27)])) (I [(25,1),(29,1),(31,1),(33,1)])],[Z,Z,Z,H 4 8 1 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 0 1 0 (I [(37,1),(38,1)]) (L 0 0 2 [(17,12),(18,14),(25,102),(29,14),(31,2),(37,11),(41,13)]) (L 0 0 5 [(18,28),(19,14),(25,125),(28,95),(30,139),(38,111)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (H 6 6 1 1 1 (I [(37,1),(38,1)]) (H 6 6 0 1 2 (I [(37,1),(42,1)]) (H 6 6 0 1 1 (I [(37,1),(46,1)]) (I [(25,4),(29,4),(31,4),(39,3),(49,1)]) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (L 0 42 5 [(18,14),(25,5),(28,60),(30,97),(38,153)]))) (I [(25,1),(29,1),(31,1),(33,1)]),H 4 8 1 4 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (I [(25,2),(29,2),(31,2),(38,5),(39,1)]) (F 0 35 [(21,14),(25,20),(29,9),(30,25),(37,25)])) (I [(25,1),(29,1),(31,1),(33,1)])],[H 4 8 1 1 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 5 7 0 1 0 (I [(25,2),(29,2),(31,2),(35,1),(37,7)]) (V 10 0 (F 0 0 [(23,1),(26,1),(27,1),(32,1),(41,1)]) (I [(25,6),(29,6),(31,6),(38,1),(40,1),(41,6)])) (F 0 0 [(25,1),(26,1),(29,1),(31,1),(37,1)])) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def m_P12_21 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(4,55)],[(3,40)],[(4,53),(3,40)],[(5,53)],[(5,53),(4,47)],[(5,52),(4,47)]],[[(4,55)],[(4,60),(3,40)],[(4,40),(3,39)],[(5,9)],[(5,38)],[(5,38)]],[],[],[],[],[],[[],[],[],[(4,30)],[(4,30)],[(5,30)]],[[],[],[],[(4,30)],[(4,30)],[(5,30)]],[],[],[[],[],[],[(4,60)],[(4,30)],[(4,30)]],[[],[],[],[(4,60)],[(4,30)],[(4,30)]],[[(2,15)],[(2,15)],[(3,15)],[(6,60),(4,38)],[(5,15)],[(5,15),(4,7)]]]
noncomputable def cc_P12_21 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(19,15),(25,15),(29,15)],Z,A 0 55],[Z,F 0 0 [(19,15),(25,15),(29,15)],A 0 40,F 0 40 [(24,20)]],[Z,Z,F 0 39 [(28,1)],F 0 40 [(28,13)]],[Z,Z,Z,F 0 0 [(4,10),(18,10),(19,18),(25,58),(29,58)],H 4 8 0 0 3 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 0 1 2 (I [(25,2),(29,2),(35,1),(37,7)]) (I [(25,2),(29,2),(38,5),(39,1)]) (H 6 6 0 0 1 (I [(37,1),(38,1)]) (H 6 6 0 2 0 (I [(37,1),(42,1)]) (I [(25,14),(29,14),(39,7),(41,2),(45,1)]) (I [(39,1),(42,1)])) (F 0 9 [(18,10),(19,9),(25,39),(28,5),(38,30)]))) (I [(25,1),(29,1),(33,1)]),H 4 8 0 0 3 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 0 1 2 (I [(25,2),(29,2),(35,1),(37,7)]) (I [(25,2),(29,2),(38,5),(39,1)]) (F 0 9 [(18,10),(19,31),(25,61),(29,17),(37,30)])) (I [(25,1),(29,1),(33,1)])],[Z,Z,Z,H 4 8 0 4 0 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 0 2 0 (I [(25,2),(29,2),(35,1),(37,7)]) (I [(25,2),(29,2),(38,5),(39,1)]) (H 6 6 1 0 2 (I [(37,1),(38,1)]) (H 6 6 0 2 0 (I [(37,1),(42,1)]) (H 6 6 1 1 1 (I [(37,1),(46,1)]) (H 6 6 0 0 1 (I [(37,1),(50,1)]) (I [(25,14),(29,14),(39,7),(45,1),(53,2)]) (I [(39,1),(50,1)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (F 0 0 [(25,30),(28,17),(38,30)]))) (I [(25,1),(29,1),(33,1)]),H 4 8 1 1 3 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(35,1),(37,7)]) (I [(25,2),(29,2),(38,5),(39,1)]) (H 6 6 0 0 2 (I [(37,1),(38,1)]) (H 6 6 1 1 1 (I [(37,1),(42,1)]) (H 6 6 0 2 0 (I [(37,1),(46,1)]) (H 6 6 0 1 1 (I [(37,1),(50,1)]) (I [(25,4),(29,4),(39,3),(53,1)]) (I [(39,1),(50,1)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (F 0 15 [(25,7),(28,8),(38,30)]))) (I [(25,1),(29,1),(33,1)])],[Z,Z,Z,L 0 0 2 [(18,7),(21,39),(28,94)],H 4 8 1 1 3 (I [(4,1),(25,1),(29,1),(33,3)]) (H 5 5 1 1 2 (I [(25,2),(29,2),(35,1),(37,7)]) (I [(25,2),(29,2),(38,5),(39,1)]) (H 6 6 0 0 2 (I [(37,1),(38,1)]) (H 6 6 1 1 1 (I [(37,1),(42,1)]) (H 6 6 0 2 0 (I [(37,1),(46,1)]) (H 6 6 0 1 1 (I [(37,1),(50,1)]) (I [(25,4),(29,4),(39,3),(53,1)]) (I [(39,1),(50,1)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (F 0 15 [(25,7),(28,7),(38,30)]))) (I [(25,1),(29,1),(33,1)])],[L 0 0 3 [(10,1),(25,4),(29,4),(30,3),(32,3)]]]
noncomputable def cc_P12_22 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 3 2 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (I [(25,4),(30,8),(32,6),(34,2),(36,1)]) (I [(25,1),(30,1),(32,1),(33,1)])]]
noncomputable def cc_P12_23 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 3 3 (I [(4,1),(25,1),(30,1),(32,1),(33,3)]) (I [(25,4),(30,8),(32,8),(34,2),(36,1)]) (I [(25,1),(30,1),(32,1),(33,1)])]]
noncomputable def cc_P12_24 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 3 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 7 7 0 2 2 (I [(25,4),(29,4),(31,8),(33,6),(37,1),(38,2)]) (I [(25,4),(29,4),(31,6),(33,6),(35,5),(41,1)]) (I [(35,1),(38,1)])) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_25 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,10),(33,4),(35,2),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_26 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 3 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,8),(33,6),(35,2),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_27 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 0 3 3 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,8),(33,8),(35,1),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_28 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 6 6 0 2 1 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,6)]) (I [(25,4),(29,4),(31,6),(33,4),(39,3),(41,1)]) (H 7 7 0 2 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,6),(33,4),(35,5),(42,1)]) (I [(35,1),(39,1)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_29 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,6),(33,6),(35,2),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_30 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 3 2 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 7 7 0 3 0 (I [(25,4),(29,4),(31,8),(36,1),(37,2)]) (I [(25,6),(29,6),(31,10),(34,3),(40,1)]) (I [(34,1),(37,1)])) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def cc_P12_31 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,8),(33,4),(35,2),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_32 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 0 3 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,8),(33,6),(35,1),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_33 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_34 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 4 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (H 6 6 0 1 2 (I [(25,2),(29,2),(31,2),(33,2),(36,1),(38,6)]) (I [(25,4),(29,4),(31,4),(33,6),(39,3),(41,1)]) (H 7 7 0 1 1 (I [(38,1),(39,1)]) (I [(25,4),(29,4),(31,4),(33,4),(35,5),(42,1)]) (I [(35,1),(39,1)]))) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_35 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 2 3 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 6 6 0 3 0 (I [(25,2),(29,2),(31,2),(35,1),(37,6)]) (I [(25,6),(29,6),(31,10),(38,1),(40,1)]) (H 7 7 0 2 0 (I [(37,1),(38,1)]) (I [(25,6),(29,6),(31,8),(34,3),(41,1)]) (I [(34,1),(38,1)]))) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def cc_P12_36 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,6),(33,6),(35,2),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_37 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 0 2 2 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,6),(33,6),(35,1),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_38 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (I [(25,4),(29,4),(31,8),(34,2),(36,1)]) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def cc_P12_39 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 0 3 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,8),(33,4),(35,1),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_40 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_41 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_42 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 1 3 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (H 6 6 0 2 0 (I [(25,2),(29,2),(31,2),(35,1),(37,6)]) (I [(25,6),(29,6),(31,8),(38,1),(40,1)]) (H 7 7 0 1 0 (I [(37,1),(38,1)]) (I [(25,6),(29,6),(31,6),(34,3),(41,1)]) (I [(34,1),(38,1)]))) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def cc_P12_43 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,6),(33,4),(35,2),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_44 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 0 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (I [(25,4),(29,4),(31,6),(34,2),(36,1)]) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def cc_P12_45 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 0 2 1 (I [(4,1),(25,1),(29,1),(31,1),(33,1),(34,3)]) (I [(25,4),(29,4),(31,6),(33,4),(35,1),(37,1)]) (I [(25,1),(29,1),(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_46 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_47 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 0 3 0 (I [(4,1),(25,1),(29,1),(31,1),(33,3)]) (I [(25,32),(29,32),(31,52),(35,1),(36,5)]) (I [(25,1),(29,1),(31,1),(33,1)])]]
noncomputable def cc_P12_48 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_49 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_50 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_51 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_52 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_53 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_54 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_55 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_56 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_57 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_58 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(25,4),(29,4)]]]
noncomputable def cc_P12_59 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def cc_P12_60 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(7,1),(25,4),(29,4),(31,4),(33,4)]]]
noncomputable def m_P12_61 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[[],[(3,6)],[(3,18)],[(5,31)],[(5,40)],[(5,25)]],[],[[(3,37)],[(3,37),(2,17)],[(4,37),(3,22)],[(6,45),(5,34),(4,28)],[(6,45),(5,34),(4,29)],[(6,46),(5,33),(4,26)]],[],[[],[(2,6)],[(3,18)],[(4,18)],[(4,18)],[(4,18)]],[[(2,6)],[],[(3,18)],[(4,18)],[(4,18)],[(4,18)]],[[(4,60)],[(3,37)],[(3,37)],[(5,60)],[(4,47)],[(4,59)]],[[(3,37)],[(2,36)],[(2,40)],[(5,38),(4,36)],[(4,29)],[(4,42)]],[[],[(2,6)],[(2,36)],[(4,27)],[(4,18)],[(4,33)]],[[(2,6)],[],[(2,36)],[(4,27)],[(4,18)],[(4,33)]],[[(2,16)],[(2,16)],[(3,16)],[(4,16)],[(4,12)],[(4,16)]]]
noncomputable def cc_P12_61 : ℕ → ℕ → CapCert := gC [[Z,F 6 0 [(18,5)],A 6 31,F 6 31 [(20,23)]],[Z,F 6 11 [(21,19)],A 6 31],[Z,F 0 0 [(21,40)],F 18 4 [(21,18)],F 18 19 [(21,18)]],[Z,Z,Z,F 6 10 [(4,4),(21,9),(26,16)],F 18 16 [(18,3),(20,14),(25,13)],F 18 27 [(18,3),(20,3),(25,13)]],[Z,Z,Z,H 3 11 1 1 4 (I [(4,1),(31,1),(33,3)]) (L 0 22 2 [(18,1),(20,24),(26,44),(35,4)]) (I [(3,1),(23,2),(26,1),(33,4)]),F 18 16 [(20,13),(25,22)],F 18 27 [(20,2),(25,22)]],[Z,Z,Z,H 3 11 1 1 4 (I [(4,1),(31,1),(33,3)]) (F 0 8 [(18,4),(20,9),(21,4),(26,22),(35,2)]) (I [(3,1),(23,2),(26,1),(33,4)]),F 18 15 [(18,5),(20,6),(25,7)],F 18 28 [(21,15),(25,7)]],[F 0 0 [(23,1),(24,1),(26,1),(27,1),(28,1),(30,1),(32,1)]]]
noncomputable def m_P12_62 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[[],[(3,20)],[(3,7)],[(5,28)],[(5,6)],[(5,59)]],[[(3,20)],[],[(3,53)],[(4,39)],[(4,60)],[(4,8)]],[[(3,35)],[(3,34),(2,21)],[(4,34),(3,20)],[(6,46),(5,33),(4,28)],[(6,46),(5,33),(4,25)],[(6,46),(4,33)]],[],[[],[(2,7)],[(3,7)],[(5,23),(4,17)],[(5,23),(4,14)],[(5,23),(4,22)]],[[(2,7)],[],[(3,7)],[(5,23),(4,17)],[(5,23),(4,14)],[(5,23),(4,22)]],[[(4,60)],[(3,34)],[(3,33)],[(5,60)],[(4,53)],[(4,60)]],[[(3,34)],[(2,27)],[(2,40)],[(4,40)],[(4,40)],[(4,39)]],[[],[(2,7)],[(2,27)],[(4,29)],[(4,29)],[(4,28)]],[[(2,7)],[],[(2,27)],[(4,29)],[(4,29)],[(4,28)]],[[(2,16)],[(2,16)],[(3,16)],[(4,15)],[(4,15)],[(4,14)]]]
noncomputable def cc_P12_62 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,7),(18,8),(33,7)],F 7 28 [(32,13)],F 7 28 [(20,25),(32,13)]],[Z,F 7 14 [(21,6)],F 7 27 [(25,13)]],[Z,F 0 0 [(21,40)],F 7 13 [(21,20),(32,46)],F 7 27 [(21,20),(32,46)]],[Z,Z,Z,H 3 11 1 1 4 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 4 (I [(31,2),(33,2),(36,1),(38,9)]) (F 0 11 [(18,2),(21,6),(26,17),(32,22),(38,17)]) (F 0 11 [(18,2),(21,6),(26,17),(32,22),(38,17)])) (I [(3,1),(26,3),(33,3),(34,6)]),H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (L 2 60 6 [(18,14),(26,76),(33,10),(39,23),(40,53)]) (L 0 20 2 [(18,5),(20,34),(25,10),(32,32),(38,46)])) (I [(3,1),(26,3),(33,3),(34,6)]),H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (F 0 23 [(21,6),(26,3),(32,8),(38,11),(40,4)]) (F 0 23 [(20,8),(21,6),(25,5),(32,16),(38,23)])) (I [(3,1),(26,3),(33,3),(34,6)])],[Z,Z,Z,H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (L 0 22 2 [(18,4),(21,18),(26,50),(32,70),(39,5),(40,11)]) (F 0 11 [(18,2),(20,11),(21,9),(26,14),(32,46),(38,14)])) (I [(3,1),(26,3),(33,3),(34,6)]),H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (L 1 30 3 [(18,7),(26,83),(32,79),(38,20),(40,16)]) (L 0 20 2 [(18,5),(20,20),(26,34),(32,74),(38,46)])) (I [(3,1),(26,3),(33,3),(34,6)]),H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (L 0 46 2 [(21,12),(26,36),(32,72),(38,43),(40,1)]) (F 0 23 [(20,1),(21,6),(26,17),(32,37),(38,23)])) (I [(3,1),(26,3),(33,3),(34,6)])],[Z,Z,Z,H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (L 0 44 4 [(18,6),(21,6),(26,166),(33,134),(39,29),(40,39)]) (L 0 22 2 [(18,3),(20,39),(21,3),(26,44),(33,28),(38,44)])) (I [(3,1),(26,3),(33,3),(34,6)]),H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (L 0 20 2 [(18,4),(25,34),(33,68),(39,11),(40,19)]) (F 0 10 [(18,2),(20,19),(25,36),(33,15),(38,23)])) (I [(3,1),(26,3),(33,3),(34,6)]),H 3 11 1 4 1 (I [(4,1),(26,1),(33,1),(34,3)]) (H 4 4 1 1 3 (I [(31,2),(33,2),(36,1),(38,9)]) (L 0 46 2 [(21,10),(25,54),(33,48),(38,19),(40,9)]) (F 0 23 [(20,9),(21,5),(25,36),(33,15),(38,23)])) (I [(3,1),(26,3),(33,3),(34,6)])],[F 0 0 [(23,1),(24,1),(26,1),(27,1),(28,1),(30,1)]]]
noncomputable def m_P12_63 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[],[(3,14)],[(3,53)],[(4,60)],[(4,43)],[(4,10)]],[[],[(3,14)],[(3,9)],[(5,10)],[(5,27)],[(5,60)]],[],[[(3,35)],[(3,34),(2,20)],[(4,34),(3,19)],[(6,46),(5,34),(4,25)],[(6,46),(5,34),(4,28)],[(6,46),(5,34),(4,33)]],[],[[],[(2,9)],[(3,9)],[(5,21),(4,15)],[(5,21),(4,15)],[(4,21)]],[[(2,9)],[],[(3,9)],[(5,21),(4,15)],[(5,21),(4,15)],[(4,21)]],[[(4,60)],[(3,34)],[(3,36)],[(5,60)],[(4,54)],[(4,56)]],[[(3,40)],[(3,29),(2,25)],[(2,37)],[(5,39),(4,37)],[(4,39)],[(4,39)]],[[],[(2,14)],[(2,26)],[(4,26)],[(4,27)],[(4,27)]],[[(2,14)],[],[(2,26)],[(4,27)],[(4,27)],[(4,26)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_63 : ℕ → ℕ → CapCert := gC [[Z,F 9 0 [(18,3)],F 9 26 [(21,5)],L 27 78 3 [(18,5),(20,55)]],[Z,F 9 11 [(21,5)],A 14 20],[Z,F 0 0 [(21,37)],F 9 10 [(21,18),(26,44),(30,44)],F 9 25 [(21,17),(26,44),(30,44)]],[Z,Z,Z,H 3 11 1 2 3 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 3 (I [(31,2),(35,1),(37,9)]) (L 0 20 2 [(18,5),(21,9),(26,120),(30,90),(37,30)]) (L 0 20 2 [(18,5),(21,9),(26,120),(30,90),(37,30)])) (I [(3,1),(31,3),(33,6)]),H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(31,2),(35,1),(37,9)]) (L 0 26 2 [(18,2),(21,6),(26,100),(30,40),(38,15),(39,19)]) (F 0 13 [(18,1),(20,19),(21,3),(26,50),(30,39),(37,21)])) (I [(3,1),(31,3),(33,6)]),H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(31,2),(35,1),(37,9)]) (F 0 25 [(21,6),(26,50),(30,31),(37,9),(39,4)]) (F 0 25 [(20,8),(21,6),(26,50),(30,39),(37,21)])) (I [(3,1),(31,3),(33,6)])],[Z,Z,Z,H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(31,2),(35,1),(37,9)]) (L 0 26 2 [(18,2),(21,18),(26,86),(30,30),(38,9),(39,13)]) (F 0 13 [(18,1),(20,13),(21,9),(26,43),(30,28),(37,15)])) (I [(3,1),(31,3),(33,6)]),H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(31,2),(35,1),(37,9)]) (L 0 26 2 [(18,2),(21,6),(26,32),(30,18),(37,3),(39,13)]) (F 0 13 [(18,1),(20,13),(21,3),(26,16),(30,22),(37,21)])) (I [(3,1),(31,3),(33,6)]),H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(31,2),(35,1),(37,9)]) (F 0 25 [(21,6),(26,16),(30,20),(37,18),(39,1)]) (F 0 25 [(20,2),(21,6),(26,16),(30,22),(37,21)])) (I [(3,1),(31,3),(33,6)])],[Z,Z,Z,H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(31,2),(35,1),(37,9)]) (L 0 48 4 [(18,6),(21,6),(26,40),(31,106),(38,9),(39,31)]) (L 0 24 2 [(18,3),(20,31),(21,3),(26,20),(31,22),(37,42)])) (I [(3,1),(31,3),(33,6)]),H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 2 2 (I [(31,2),(35,1),(37,9)]) (L 0 26 2 [(18,2),(21,6),(25,100),(31,52),(38,3),(39,15)]) (F 0 13 [(18,1),(20,15),(21,3),(25,50),(31,11),(37,21)])) (I [(3,1),(31,3),(33,6)]),H 3 11 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 3 1 (I [(31,2),(35,1),(37,9)]) (F 0 25 [(21,6),(25,50),(31,15),(37,15),(39,2)]) (F 0 25 [(20,4),(21,6),(25,50),(31,11),(37,21)])) (I [(3,1),(31,3),(33,6)])],[F 0 0 [(23,1),(24,1),(27,1),(28,1),(32,1)]]]
noncomputable def m_P12_64 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[],[(3,60)],[(3,40)],[(4,40)],[],[(4,40)]],[[],[],[],[],[(5,60)],[(5,60)]],[[(3,60)],[],[(3,10)],[(4,60)],[(4,50)]],[[(3,28)],[(2,28)],[(4,28),(3,26)],[(6,38),(5,33),(4,26)],[(6,38),(4,33)],[(6,38),(4,33)]],[],[[],[],[(3,16)],[(5,21),(4,14)],[(4,23)],[(4,23)]],[[],[],[],[(5,30),(4,14)],[(4,30)],[(5,30),(4,16)]],[[(4,60)],[(3,28)],[(3,42)],[(5,60)],[(4,50)],[(4,60)]],[[(3,28)],[(2,28)],[(2,26)],[(5,48),(4,26)],[(4,50)],[(4,50)]],[[],[],[(2,16)],[],[(4,44)],[(4,60)]],[[],[],[],[(4,26)],[(4,50)],[(4,44)]],[[(2,20)],[(2,20)],[(3,20)],[(4,12)],[(4,11)],[(4,17)]]]
noncomputable def cc_P12_64 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(18,10)],F 0 28 [(32,60)],F 0 28 [(20,32),(32,60)]],[Z,A 0 28,F 0 28 [(26,60),(30,60)]],[Z,F 0 0 [(21,26)],H 3 10 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 4 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (H 5 5 1 3 1 (I [(38,1),(39,1)]) (H 5 5 0 3 1 (I [(38,1),(43,1)]) (F 0 26 [(26,40),(30,8),(33,6),(40,4),(46,4)]) (I [(40,1),(43,1)])) (F 2 10 [(18,4),(26,38),(30,24),(33,6),(39,14)]))) (I [(31,1),(33,1),(34,1)]),F 16 12 [(20,14),(26,24),(30,24)]],[Z,Z,Z,H 3 10 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (L 0 36 5 [(18,12),(26,200),(30,106),(32,206),(38,94)])) (I [(31,1),(33,1),(34,1)]),H 3 10 1 2 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 2 2 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (F 0 3 [(18,5),(20,7),(26,40),(30,10),(32,30),(38,30)])) (I [(31,1),(33,1),(34,1)]),H 3 10 1 2 3 (I [(4,1),(31,1),(33,1),(34,3)]) (L 0 96 12 [(18,40),(20,14),(26,480),(30,30),(32,270),(36,45)]) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 3 10 1 2 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 2 3 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (L 0 0 2 [(18,11),(21,1),(31,66),(32,34),(38,66)])) (I [(31,1),(33,1),(34,1)]),H 3 10 1 2 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 2 3 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (L 0 0 2 [(18,11),(21,1),(25,120),(31,66),(32,34),(38,66)])) (I [(31,1),(33,1),(34,1)]),H 3 10 1 2 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 2 3 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (L 0 9 5 [(18,23),(25,300),(31,181),(32,69),(38,181)])) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 3 10 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 4 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (V 14 0 (F 0 0 [(21,27),(26,40),(30,7),(33,33),(38,33),(39,17)]) (L 0 30 3 [(18,37),(26,120),(30,51),(33,69),(38,69),(39,53)]))) (I [(31,1),(33,1),(34,1)]),H 3 10 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (V 14 0 (F 0 0 [(21,27),(25,20),(30,7),(33,33),(38,33),(39,17)]) (F 0 3 [(18,10),(25,20),(30,10),(33,30),(38,30),(39,6)]))) (I [(31,1),(33,1),(34,1)]),H 3 10 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 4 4 1 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,2),(33,2),(39,3),(40,1)]) (L 0 7 5 [(18,39),(25,100),(30,17),(33,183),(38,183)])) (I [(31,1),(33,1),(34,1)])],[F 0 0 [(23,1),(24,1),(27,1),(28,1)]]]
noncomputable def m_P12_65 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[],[(3,120)],[(3,120)],[(4,120)]],[[],[(3,27)],[(3,34)],[(5,47)],[(5,12)],[(5,120)]],[[(3,80)],[],[(3,51)],[(4,43)],[(4,120)],[(4,66)]],[[(3,49)],[(2,49)],[(4,49),(3,33)],[(6,109),(5,79),(4,60)],[(6,109),(5,79),(4,52)],[(6,109),(4,79)]],[],[[],[],[],[(5,120)],[],[(4,120)]],[[(2,40)],[],[(3,34)],[(4,40)],[(4,40)],[(4,6)]],[[(4,120)],[(3,120)],[],[(5,120)],[(4,120)],[(4,120)]],[[(3,49)],[(2,62)],[(2,33)],[(5,108),(4,89)],[(5,108),(4,81)],[(4,108)]],[[],[],[],[(4,120)],[(4,120)],[(4,120)]],[[],[],[],[(4,120)],[(4,120)]],[[(2,34)],[(2,34)],[(3,33)],[(4,29)],[(4,29)],[(4,29)]]]
noncomputable def cc_P12_65 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,40),(18,17),(33,40)],F 49 0 [(32,31)],F 49 0 [(20,71),(32,31)]],[Z,F 0 49 [(21,13)],H 4 9 1 2 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 2 (I [(31,2),(33,2),(36,1),(38,8)]) (L 54 44 2 [(26,186),(30,44),(33,142),(39,173),(40,32),(41,13)]) (H 6 6 1 2 2 (I [(38,1),(39,1)]) (H 6 6 0 2 2 (I [(38,1),(43,1)]) (V 10 0 (L 76 0 3 [(18,13),(26,279),(30,213),(33,71),(38,71),(47,161)]) (I [(31,6),(33,6),(40,3),(46,1),(47,4)])) (I [(40,1),(43,1)])) (F 0 0 [(18,17),(20,3),(26,93),(30,71),(33,49),(39,49)]))) (I [(31,1),(33,1),(34,1)])],[Z,F 0 0 [(21,33)],F 33 0 [(14,1),(26,86),(30,87),(32,17)],F 49 0 [(26,71),(30,71),(32,2)]],[Z,Z,Z,H 4 9 1 2 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 1 2 3 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 1 3 2 (I [(38,1),(42,1)]) (H 5 5 0 2 2 (I [(38,1),(46,1)]) (V 6 3 (V 14 0 (L 0 0 2 [(21,160),(26,240),(30,36),(33,118),(39,13),(49,31),(50,102),(51,58)]) (I [(18,2),(27,6),(31,12),(33,12),(39,9),(49,3),(50,6),(51,4)])) (F 0 29 [(26,120),(31,48),(33,125),(40,24),(50,89)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (L 0 0 2 [(18,29),(21,33),(26,240),(30,120),(33,34),(38,120)])) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 0 2 2 (I [(38,1),(42,1)]) (V 6 3 (V 14 0 (L 0 0 2 [(21,58),(26,146),(31,164),(33,318),(38,117),(45,41),(47,58)]) (I [(18,2),(27,6),(31,12),(33,12),(39,9),(45,3),(46,6),(47,4)])) (F 0 29 [(26,73),(31,48),(33,125),(40,24),(46,70)])) (I [(39,1),(42,1)])) (H 6 6 0 4 2 (I [(38,1),(39,1)]) (H 6 6 0 3 2 (I [(38,1),(43,1)]) (L 0 0 4 [(18,58),(26,292),(31,164),(33,390),(38,193),(46,41)]) (I [(40,1),(43,1)])) (L 0 0 2 [(13,82),(18,29),(26,146),(33,72),(39,158)]))) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 0 2 2 (I [(38,1),(42,1)]) (F 0 29 [(26,73),(31,104),(33,181),(40,12),(45,20)]) (I [(39,1),(42,1)])) (L 0 0 2 [(13,22),(18,29),(26,146),(33,132),(38,218)])) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 9 1 2 3 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 1 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 1 2 3 (I [(38,1),(42,1)]) (H 5 5 0 2 2 (I [(38,1),(46,1)]) (V 6 3 (V 14 0 (L 0 0 2 [(21,58),(31,338),(33,98),(38,65),(49,39),(51,58)]) (I [(18,2),(27,6),(31,12),(33,12),(39,9),(49,3),(50,6),(51,4)])) (F 0 29 [(31,168),(33,48),(40,24),(50,97)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (L 0 0 2 [(18,29),(21,49),(31,104),(32,136),(38,104)])) (I [(31,1),(33,1),(34,1)]),H 4 9 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 2 2 (I [(31,2),(33,2),(36,1),(38,8)]) (V 6 3 (V 14 0 (F 0 0 [(21,29),(25,12),(31,115),(32,5),(38,73),(41,6),(43,29)]) (I [(18,2),(27,6),(31,12),(33,12),(39,9),(41,3),(42,6),(43,4)])) (F 0 29 [(25,12),(31,168),(33,48),(40,24),(42,70)])) (L 0 0 2 [(18,29),(25,24),(31,158),(32,82),(38,158)])) (I [(31,1),(33,1),(34,1)]),H 4 9 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 2 2 (I [(31,2),(33,2),(36,1),(38,8)]) (F 0 29 [(25,12),(31,560),(33,440),(41,80)]) (L 0 0 2 [(18,29),(25,24),(31,218),(32,22),(38,218)])) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 9 0 4 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 0 2 2 (I [(38,1),(42,1)]) (V 6 3 (V 14 0 (L 0 0 2 [(21,58),(31,404),(33,272),(38,117),(45,41),(47,58)]) (I [(18,2),(27,6),(31,12),(33,12),(39,9),(45,3),(46,6),(47,4)])) (F 0 29 [(31,168),(33,102),(40,24),(46,70)])) (I [(39,1),(42,1)])) (H 6 6 0 4 2 (I [(38,1),(39,1)]) (H 6 6 0 3 2 (I [(38,1),(43,1)]) (L 0 0 4 [(18,58),(31,644),(33,298),(38,193),(46,41)]) (I [(40,1),(43,1)])) (L 0 0 2 [(13,82),(18,29),(31,240),(33,26),(39,158)]))) (I [(31,1),(33,1),(34,1)]),H 4 9 0 4 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 0 2 2 (I [(38,1),(42,1)]) (V 6 3 (V 14 0 (L 0 0 2 [(21,58),(25,240),(31,404),(33,272),(38,117),(45,41),(47,58)]) (I [(18,2),(27,6),(31,12),(33,12),(39,9),(45,3),(46,6),(47,4)])) (F 0 29 [(25,120),(31,168),(33,102),(40,24),(46,70)])) (I [(39,1),(42,1)])) (H 6 6 0 4 2 (I [(38,1),(39,1)]) (H 6 6 0 3 2 (I [(38,1),(43,1)]) (L 0 0 4 [(18,58),(25,480),(31,644),(33,298),(38,193),(46,41)]) (I [(40,1),(43,1)])) (L 0 0 2 [(13,82),(18,29),(25,240),(31,240),(33,26),(39,158)]))) (I [(31,1),(33,1),(34,1)]),H 4 9 0 4 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 0 2 2 (I [(38,1),(42,1)]) (F 0 29 [(25,120),(31,224),(33,158),(40,12),(45,20)]) (I [(39,1),(42,1)])) (L 0 0 2 [(13,22),(18,29),(25,240),(31,240),(33,86),(38,218)])) (I [(31,1),(33,1),(34,1)])],[F 0 0 [(23,1),(24,1),(27,1),(28,1)]]]
noncomputable def m_P12_66 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[],[(3,13)],[(3,44)],[(4,59)],[(4,35)],[(4,29)]],[[],[(3,14)],[],[],[(5,46)],[(5,60)]],[],[[(3,36)],[(3,36),(2,28)],[(4,36),(3,16)],[(6,41),(5,34),(4,19)],[(6,41),(5,34),(4,31)],[(6,41),(4,34)]],[],[[],[],[],[(5,58),(4,38)],[(5,58),(4,20)],[(4,2)]],[[(2,18)],[],[],[(5,21),(4,18)],[(4,21)],[(4,21)]],[[(4,60)],[(3,58)],[(3,2)],[(5,60)],[(4,60)],[(4,60)]],[[(3,44)],[(3,36),(2,28)],[(2,36)],[(4,36)],[(4,36)],[(4,36)]],[[],[],[],[(4,56)],[(4,4)],[(4,60)]],[[(2,27)],[],[],[(4,36)],[(4,21)],[(4,36)]],[[(2,24)],[(2,24)],[(3,24)],[(4,9)],[(4,13)],[(4,14)]]]
noncomputable def cc_P12_66 : ℕ → ℕ → CapCert := gC [[Z,F 18 0 [(18,3)],H 3 10 1 3 2 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 3 2 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (F 0 18 [(18,3),(31,18),(37,18)])) (I [(31,1),(33,1)]),F 18 18 [(18,3),(20,12)]],[Z,A 0 28,H 3 10 1 3 0 (I [(4,1),(31,1),(33,3)]) (H 4 6 1 3 0 (I [(31,2),(35,1),(37,8)]) (H 5 5 0 3 1 (I [(31,2),(39,1),(41,5)]) (H 5 5 1 3 0 (I [(41,1),(45,1)]) (V 11 0 (V 13 0 (V 10 0 (F 13 23 [(25,1),(51,22)]) (I [(31,8),(42,1),(44,1),(51,4)])) (F 13 11 [(21,22),(25,1),(31,12),(41,12),(50,34)])) (F 13 23 [(21,22),(25,1),(49,22)])) (I [(42,1),(45,1)])) (H 6 6 0 3 0 (I [(41,1),(42,1)]) (V 11 0 (V 10 0 (F 13 11 [(25,1),(31,12),(41,12),(47,22)]) (L 26 0 2 [(18,11),(25,2),(31,230),(40,23),(41,23),(47,138)])) (F 13 23 [(21,22),(25,1),(46,22)])) (I [(38,1),(42,1)]))) (L 26 0 2 [(18,11),(25,2),(31,46),(37,46)])) (I [(31,1),(33,1)])],[Z,F 0 0 [(21,36)],F 0 16 [(18,4),(21,8),(26,44),(30,44)],F 0 36 [(26,44),(30,44)]],[Z,Z,Z,H 3 10 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 4 1 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (H 5 5 1 4 0 (I [(37,1),(38,1)]) (H 5 5 1 4 2 (I [(37,1),(42,1)]) (H 5 5 0 4 1 (I [(37,1),(46,1)]) (H 5 5 1 3 1 (I [(37,1),(50,1)]) (H 5 5 0 3 0 (I [(37,1),(54,1)]) (H 5 5 0 3 1 (I [(37,1),(58,1)]) (V 14 0 (L 0 0 4 [(21,38),(26,236),(30,8),(37,57),(53,17),(57,2),(62,36)]) (V 8 0 (V 12 0 (F 0 1 [(18,6),(26,59),(30,41),(37,18),(62,4),(63,20),(64,20)]) (I [(18,1),(62,2),(64,3)])) (I [(31,8),(39,1),(61,1),(63,4)]))) (I [(39,1),(58,1)])) (I [(39,1),(54,1)])) (I [(39,1),(50,1)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (L 0 0 2 [(13,38),(16,2),(18,9),(21,7),(26,118),(30,42),(38,38)]))) (I [(31,1),(33,1)]),H 3 10 1 4 0 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 4 0 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (H 5 5 1 4 0 (I [(37,1),(38,1)]) (H 5 5 0 4 1 (I [(37,1),(42,1)]) (H 5 5 0 3 0 (I [(37,1),(46,1)]) (V 14 0 (V 8 0 (F 0 0 [(21,10),(26,59),(31,7),(37,30),(49,4),(50,9),(51,8)]) (I [(31,10),(39,1),(45,1),(51,6)])) (V 13 0 (H 5 5 0 3 1 (I [(37,1),(52,1)]) (V 8 0 (L 0 35 9 [(18,23),(26,531),(31,68),(37,230),(49,41),(51,66),(56,87)]) (I [(31,8),(39,1),(55,1),(56,4)])) (I [(39,1),(52,1)])) (I [(18,1),(50,2),(51,3)]))) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (H 6 6 1 4 0 (I [(38,1),(39,1)]) (L 0 23 5 [(13,17),(18,11),(26,295),(31,79),(38,84),(42,21)]) (L 0 0 2 [(13,48),(18,9),(20,16),(26,118),(30,2),(39,68)])))) (I [(31,1),(33,1)]),H 3 10 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 4 0 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (L 0 0 2 [(13,34),(18,9),(20,2),(26,118),(30,2),(37,82)])) (I [(31,1),(33,1)])],[Z,Z,Z,H 3 10 1 3 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 3 1 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (H 5 5 1 3 0 (I [(37,1),(38,1)]) (H 5 5 0 3 0 (I [(37,1),(42,1)]) (V 10 0 (L 0 20 2 [(18,3),(21,1),(26,70),(30,28),(37,42),(46,45)]) (L 0 0 2 [(18,13),(26,70),(31,72),(37,52),(41,10),(46,54)])) (I [(39,1),(42,1)])) (L 0 0 2 [(18,13),(20,6),(26,70),(30,8),(38,62)]))) (I [(31,1),(33,1)]),H 3 10 1 4 0 (I [(4,1),(31,1),(33,3)]) (H 4 4 0 4 0 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (H 5 5 0 4 0 (I [(37,1),(38,1)]) (H 5 5 0 3 1 (I [(37,1),(42,1)]) (H 5 5 0 3 0 (I [(37,1),(46,1)]) (V 8 0 (L 0 26 4 [(18,13),(25,44),(31,74),(37,97),(49,13),(50,70)]) (I [(31,8),(39,1),(45,1),(50,4)])) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (H 6 6 1 4 0 (I [(38,1),(39,1)]) (H 6 6 0 4 0 (I [(38,1),(43,1)]) (L 0 30 8 [(18,37),(25,88),(31,332),(38,131),(46,37)]) (I [(40,1),(43,1)])) (L 0 0 2 [(13,48),(18,13),(25,22),(31,46),(39,68)])))) (I [(31,1),(33,1)]),H 3 10 1 4 0 (I [(4,1),(31,1),(33,3)]) (H 4 4 0 4 0 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (H 5 5 0 4 0 (I [(37,1),(38,1)]) (L 16 86 8 [(18,1),(25,88),(31,332),(37,189),(41,37)]) (L 0 0 2 [(13,34),(18,13),(25,22),(31,46),(38,82)]))) (I [(31,1),(33,1)])],[Z,Z,Z,H 3 10 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 4 1 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (H 5 5 1 4 0 (I [(37,1),(38,1)]) (H 5 5 0 3 0 (I [(37,1),(42,1)]) (V 13 0 (V 12 0 (V 10 0 (L 0 26 2 [(18,1),(21,1),(26,58),(30,16),(37,42),(46,26),(47,74),(48,47)]) (L 0 0 2 [(18,14),(26,58),(31,114),(37,55),(45,13),(48,56)])) (L 0 0 2 [(18,14),(26,58),(31,114),(37,55),(45,13),(47,42)])) (F 0 0 [(18,7),(21,5),(26,29),(31,5),(37,34),(46,24)])) (I [(39,1),(42,1)])) (F 0 0 [(16,5),(18,7),(26,29),(31,5),(38,34)]))) (I [(31,1),(33,1)]),H 3 10 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 4 1 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (H 5 5 1 4 0 (I [(37,1),(38,1)]) (H 5 5 0 3 0 (I [(37,1),(42,1)]) (V 13 0 (V 12 0 (V 10 0 (L 0 26 2 [(18,1),(21,1),(25,62),(30,16),(37,42),(46,26),(47,74),(48,47)]) (L 0 0 2 [(18,14),(25,62),(31,114),(37,55),(45,13),(48,56)])) (L 0 0 2 [(18,14),(25,62),(31,114),(37,55),(45,13),(47,42)])) (F 0 0 [(18,7),(21,5),(25,31),(31,5),(37,34),(46,24)])) (I [(39,1),(42,1)])) (F 0 0 [(16,5),(18,7),(25,31),(31,5),(38,34)]))) (I [(31,1),(33,1)]),H 3 10 1 4 1 (I [(4,1),(31,1),(33,3)]) (H 4 4 1 4 0 (I [(31,2),(35,1),(37,8)]) (I [(31,2),(38,3),(39,1)]) (L 0 4 5 [(18,33),(25,155),(31,56),(37,201)])) (I [(31,1),(33,1)])],[F 0 0 [(23,1),(24,1),(27,1),(28,1),(32,1)]]]
noncomputable def m_P12_67 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[],[(3,30)],[(3,26)],[(4,12)],[(4,52)],[(4,60)]],[[],[(3,15)],[(3,11)],[(5,49)],[(5,31)],[(5,14)]],[[(3,60)],[],[(3,60)],[(4,60)]],[[(3,30)],[(3,30),(2,29)],[(4,30),(3,11)],[(6,50),(5,40),(4,36)],[(6,50),(5,40),(4,30)],[(6,50),(5,40),(4,24)]],[],[[],[],[],[(5,60)],[(4,60)],[(5,60)]],[[(2,15)],[],[(3,11)],[(4,17)],[(5,17),(4,15)],[(4,17)]],[[(4,60)],[(3,59)],[(3,1)],[(5,60)],[(4,60)],[(4,60)]],[[(3,44)],[],[(2,16)],[(4,60)],[(4,60)],[(5,60),(4,44)]],[[],[],[],[(4,60)],[(4,60)],[(4,60)]],[[(2,44)],[],[],[(4,60)],[],[(4,16)]],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_67 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(14,30),(17,13),(18,15),(33,30)],H 4 9 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 1 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 0 3 1 (I [(38,1),(42,1)]) (I [(31,8),(33,4),(39,1),(45,1)]) (I [(39,1),(42,1)])) (L 0 17 5 [(18,29),(31,133),(32,167),(38,133)])) (I [(31,1),(33,1),(34,1)]),F 15 15 [(18,1),(21,26),(32,45)]],[Z,A 0 29,H 4 9 1 3 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 1 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (L 180 0 6 [(31,232),(33,116),(39,29),(41,29)]) (H 6 6 1 3 1 (I [(38,1),(39,1)]) (L 90 0 6 [(26,90),(31,232),(33,206),(38,3),(42,29)]) (L 2 0 4 [(18,29),(26,60),(33,118),(39,118)]))) (I [(31,1),(33,1),(34,1)])],[Z,F 0 0 [(21,16)],F 11 0 [(18,2),(26,15),(30,15),(32,49)],F 26 4 [(32,34)]],[Z,Z,Z,H 4 9 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 1 3 2 (I [(31,2),(33,2),(36,1),(38,8)]) (H 5 5 1 3 1 (I [(38,1),(42,1)]) (H 5 5 0 3 1 (I [(38,1),(46,1)]) (I [(31,8),(33,4),(39,1),(49,1)]) (I [(39,1),(46,1)])) (I [(39,1),(42,1)])) (L 0 0 2 [(18,15),(21,3),(26,24),(31,48),(32,48),(38,72)])) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (H 6 6 0 4 1 (I [(38,1),(39,1)]) (L 0 0 6 [(18,45),(25,222),(31,368),(32,40),(38,180),(42,20)]) (L 0 0 2 [(13,40),(18,15),(25,74),(31,96),(32,40),(39,80)]))) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (L 0 0 2 [(13,20),(18,15),(25,74),(31,96),(32,20),(38,100)])) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 9 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (H 6 6 1 4 1 (I [(38,1),(39,1)]) (H 6 6 0 3 1 (I [(38,1),(43,1)]) (L 0 0 2 [(18,15),(21,15),(26,104),(31,76),(33,120),(38,15),(46,15)]) (I [(40,1),(43,1)])) (L 0 0 2 [(13,60),(18,15),(21,15),(26,104),(31,16),(33,60),(39,60)]))) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (H 6 6 0 4 1 (I [(38,1),(39,1)]) (L 0 0 6 [(18,45),(26,126),(31,128),(33,320),(38,180),(42,20)]) (L 0 0 2 [(13,40),(18,15),(26,42),(31,16),(33,80),(39,80)]))) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (L 0 0 2 [(13,20),(18,15),(26,42),(31,16),(33,100),(38,100)])) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 9 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (L 0 0 2 [(16,15),(18,15),(21,12),(26,120),(30,72),(33,48),(38,48)])) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (H 6 6 0 4 1 (I [(38,1),(39,1)]) (L 0 0 6 [(18,45),(26,276),(31,80),(33,320),(38,180),(42,20)]) (L 0 0 2 [(13,40),(18,15),(26,92),(33,80),(39,80)]))) (I [(31,1),(33,1),(34,1)]),H 4 9 1 4 1 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 5 0 3 1 (I [(31,2),(33,2),(36,1),(38,8)]) (I [(31,8),(33,4),(39,1),(41,1)]) (L 0 0 2 [(13,20),(18,15),(26,92),(33,100),(38,100)])) (I [(31,1),(33,1),(34,1)])],[F 0 0 [(23,1),(24,1),(27,1),(28,1)]]]
noncomputable def m_P12_68 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[],[(3,54)],[(3,52)],[(4,15)],[(4,6)],[(4,53)]],[[],[],[(3,5)],[(5,19)],[(5,36)],[(5,60)]],[[(3,54)],[],[(3,5)],[(4,60)],[(4,60)],[(4,1)]],[[(3,22)],[(2,21)],[(4,60),(3,17)],[(6,60),(4,41)],[(6,60),(5,41),(4,17)],[(6,60),(4,41)]],[],[],[],[],[[(3,31)],[(2,31)],[(2,22)],[(5,60),(4,51)],[(5,60),(4,17)],[(4,60)]],[],[],[[(2,5)],[(2,5)],[(3,5)],[(6,45),(5,25),(4,5)],[(6,45),(4,25)],[(6,45),(4,25)]]]
noncomputable def cc_P12_68 : ℕ → ℕ → CapCert := gC [[Z,L 0 0 2 [(18,5)],H 4 8 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (L 15 0 3 [(31,187),(33,6),(37,17)]) (I [(31,1),(33,1),(34,1)])],[Z,F 0 21 [(21,10)],H 4 8 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (L 15 0 3 [(26,147),(31,29),(33,144),(37,16)]) (I [(31,1),(33,1),(34,1)])],[Z,F 0 0 [(21,22)],H 4 8 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (F 5 0 [(26,47),(30,3),(33,36),(37,4)]) (I [(31,1),(33,1),(34,1)]),H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (L 15 0 3 [(26,141),(31,464),(33,495),(37,55)]) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 8 1 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 6 6 0 3 2 (I [(31,8),(33,6),(37,1),(38,3)]) (I [(31,8),(33,6),(39,3),(41,1)]) (L 0 0 2 [(18,5),(21,5),(26,30),(31,52),(32,38),(38,82)])) (I [(31,1),(33,1),(34,1)]),H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 6 6 0 3 2 (I [(31,8),(33,6),(37,1),(38,3)]) (I [(31,8),(33,6),(39,3),(41,1)]) (L 0 0 2 [(18,25),(25,8),(31,52),(32,38),(38,82)])) (I [(31,1),(33,1),(34,1)]),H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 6 6 0 3 2 (I [(31,8),(33,6),(37,1),(38,3)]) (I [(31,8),(33,6),(39,3),(41,1)]) (L 0 0 2 [(18,45),(25,8),(31,90),(38,120)])) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,F 0 17 [(18,4),(26,6),(30,6),(32,60)],H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (L 0 0 6 [(18,75),(25,180),(31,866),(33,378),(37,82)]) (I [(31,1),(33,1),(34,1)]),H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 6 6 0 3 2 (I [(31,8),(33,6),(37,1),(38,3)]) (I [(31,8),(33,6),(39,3),(41,1)]) (L 0 0 2 [(18,45),(25,60),(31,108),(38,120)])) (I [(31,1),(33,1),(34,1)])],[Z,Z,Z,H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (L 0 0 6 [(18,75),(26,318),(31,584),(33,732),(37,82)]) (I [(31,1),(33,1),(34,1)]),H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (L 0 0 6 [(18,75),(25,42),(31,584),(33,732),(37,82)]) (I [(31,1),(33,1),(34,1)]),H 4 8 0 3 2 (I [(4,1),(31,1),(33,1),(34,3)]) (H 6 6 0 3 2 (I [(31,8),(33,6),(37,1),(38,3)]) (I [(31,8),(33,6),(39,3),(41,1)]) (L 0 0 2 [(18,45),(25,14),(31,14),(33,118),(38,120)])) (I [(31,1),(33,1),(34,1)])],[H 4 8 1 4 4 (I [(4,1),(31,1),(33,1),(34,3)]) (H 5 6 1 3 2 (I [(31,2),(33,2),(36,1),(38,7)]) (I [(31,8),(33,6),(39,2),(41,1)]) (H 7 7 0 3 3 (I [(38,1),(39,1)]) (H 7 7 0 3 2 (I [(38,1),(43,1)]) (L 0 0 2 [(27,2),(31,8),(33,6),(40,5),(46,1)]) (I [(40,1),(43,1)])) (F 0 0 [(31,1),(33,1),(39,1)]))) (I [(31,1),(33,1),(34,1)])]]
noncomputable def cc_P12_69 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 4 7 0 3 3 (I [(4,1),(31,1),(33,1),(34,3)]) (I [(31,8),(33,8),(35,2),(37,1)]) (I [(31,1),(33,1),(34,1)])]]
noncomputable def m_P12_70 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[],[[(3,34)],[(3,34),(2,8)],[(4,33),(3,25)],[(6,53),(5,41),(4,29)],[(6,53),(5,41),(4,29)],[(6,53),(5,37),(4,29)]],[[(3,20)],[(3,20)],[(4,20)],[(5,20)],[(5,20)]],[[],[(2,16)],[(3,16)],[(4,15)],[(4,16)],[(4,13)]],[[(2,16)],[],[(3,16)],[(4,15)],[(4,16)],[(4,13)]],[[(4,60)],[(3,33)],[(3,43)],[(5,60)],[(4,47)],[(4,57)]],[[(3,34)],[(2,33)],[(2,33)],[(5,44),(4,39)],[(5,36),(4,31)],[(4,44)]],[[],[(2,16)],[(2,34)],[(4,24)],[(4,18)],[(4,28)]],[],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_70 : ℕ → ℕ → CapCert := gC [[Z,F 15 0 [(14,1)],A 16 18,F 16 18 [(20,26)]],[Z,L 16 0 2 [(13,16),(18,7),(21,29)],A 16 18],[Z,F 0 0 [(16,1),(21,33)],F 16 9 [(21,18)],F 16 17 [(16,8),(21,10)]],[Z,Z,Z,F 15 14 [(21,10)],F 0 26 [(4,5),(18,3),(20,2),(27,15)],F 15 38 [(16,2),(21,7)]],[Z,Z,Z,L 0 39 3 [(4,16),(18,3),(20,26),(27,48)],F 4 25 [(4,4),(21,2),(27,12)],F 16 37 [(16,2)]],[Z,Z,Z,L 0 48 3 [(4,13),(18,15),(20,11),(27,39)],L 0 72 3 [(4,13),(18,2),(21,39),(27,39)],F 13 40 [(16,11),(21,4)]],[V 13 0 (F 0 0 [(23,1),(24,1),(25,1),(28,1),(29,1),(30,1),(31,1)]) (I [(21,1),(22,1),(31,2)])]]
noncomputable def m_P12_71 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[],[],[],[[],[(2,7)],[(3,15)],[(4,19)],[(4,19)],[(5,19),(4,15)]],[[(2,7)],[],[(3,15)],[(4,19)],[(5,19),(4,15)],[(4,19)]],[[(4,60)],[(3,60)],[(3,30)],[(5,60)],[(4,45)],[(4,45)]],[[(3,60)],[(3,60)],[],[(5,60),(4,30)],[(5,60),(4,45)],[(5,60),(4,45)]],[[],[(2,38)],[],[],[(4,22)],[(4,60)]],[],[[(2,15)],[(2,15)],[(3,15)],[(4,15)],[(4,15)],[(4,15)]]]
noncomputable def cc_P12_71 : ℕ → ℕ → CapCert := gC [[Z,F 7 0 [(18,4)],L 0 0 2 [(14,14),(18,15),(21,75)],L 0 0 2 [(14,14),(18,15),(21,75)]],[Z,L 0 0 2 [(13,14),(16,17),(18,15)],L 0 0 2 [(13,14),(18,15),(21,75)]],[Z,Z,F 15 0 [(20,15)]],[Z,Z,Z,L 0 0 2 [(2,38),(18,15),(21,15)],L 0 0 2 [(2,38),(18,15),(21,75)]],[Z,Z,Z,L 0 0 2 [(2,30),(13,8),(18,15),(21,45)],L 0 0 2 [(2,38),(18,15),(21,75)]],[Z,Z,Z,L 0 0 2 [(2,30),(14,8),(18,15),(21,45)],L 0 0 2 [(2,38),(18,15),(21,75)]],[V 13 0 (F 0 0 [(23,1),(24,1),(25,1),(26,1),(27,1),(28,1),(29,1),(30,1),(31,1)]) (I [(21,1),(22,1),(31,2)])]]
noncomputable def tbl_P12 (tid : ℕ) : ℕ × (ℕ → ℕ → ℕ → ℕ) := (if Nat.blt tid 36 then (if Nat.blt tid 18 then (if Nat.blt tid 9 then (if Nat.blt tid 4 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then (60, m_P12_0) else (60, m_P12_1)) else (if Nat.blt tid 3 then (60, m_P12_2) else (60, m_P12_3))) else (if Nat.blt tid 6 then (if Nat.blt tid 5 then (60, m_P12_4) else (60, m_P12_5)) else (if Nat.blt tid 7 then (60, m_P12_6) else (if Nat.blt tid 8 then (60, m_P12_7) else (60, m_P12_8))))) else (if Nat.blt tid 13 then (if Nat.blt tid 11 then (if Nat.blt tid 10 then (60, m_P12_9) else (60, m_P12_10)) else (if Nat.blt tid 12 then (60, m_P12_11) else (60, m_P12_12))) else (if Nat.blt tid 15 then (if Nat.blt tid 14 then (60, m_P12_13) else (60, m_P12_14)) else (if Nat.blt tid 16 then (60, m_P12_15) else (if Nat.blt tid 17 then (60, m_P12_16) else (60, m_P12_17)))))) else (if Nat.blt tid 27 then (if Nat.blt tid 22 then (if Nat.blt tid 20 then (if Nat.blt tid 19 then (60, m_P12_18) else (60, m_P12_19)) else (if Nat.blt tid 21 then (60, m_P12_20) else (60, m_P12_21))) else (if Nat.blt tid 24 then (if Nat.blt tid 23 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 25 then (1, mZero) else (if Nat.blt tid 26 then (1, mZero) else (1, mZero))))) else (if Nat.blt tid 31 then (if Nat.blt tid 29 then (if Nat.blt tid 28 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 30 then (1, mZero) else (1, mZero))) else (if Nat.blt tid 33 then (if Nat.blt tid 32 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 34 then (1, mZero) else (if Nat.blt tid 35 then (1, mZero) else (1, mZero))))))) else (if Nat.blt tid 54 then (if Nat.blt tid 45 then (if Nat.blt tid 40 then (if Nat.blt tid 38 then (if Nat.blt tid 37 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 39 then (1, mZero) else (1, mZero))) else (if Nat.blt tid 42 then (if Nat.blt tid 41 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 43 then (1, mZero) else (if Nat.blt tid 44 then (1, mZero) else (1, mZero))))) else (if Nat.blt tid 49 then (if Nat.blt tid 47 then (if Nat.blt tid 46 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 48 then (1, mZero) else (1, mZero))) else (if Nat.blt tid 51 then (if Nat.blt tid 50 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 52 then (1, mZero) else (if Nat.blt tid 53 then (1, mZero) else (1, mZero)))))) else (if Nat.blt tid 63 then (if Nat.blt tid 58 then (if Nat.blt tid 56 then (if Nat.blt tid 55 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 57 then (1, mZero) else (1, mZero))) else (if Nat.blt tid 60 then (if Nat.blt tid 59 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 61 then (1, mZero) else (if Nat.blt tid 62 then (60, m_P12_61) else (60, m_P12_62))))) else (if Nat.blt tid 67 then (if Nat.blt tid 65 then (if Nat.blt tid 64 then (60, m_P12_63) else (60, m_P12_64)) else (if Nat.blt tid 66 then (120, m_P12_65) else (60, m_P12_66))) else (if Nat.blt tid 69 then (if Nat.blt tid 68 then (60, m_P12_67) else (60, m_P12_68)) else (if Nat.blt tid 70 then (1, mZero) else (if Nat.blt tid 71 then (60, m_P12_70) else (60, m_P12_71))))))))
noncomputable def cert_P12 (tid : ℕ) : ℕ → ℕ → CapCert := (if Nat.blt tid 36 then (if Nat.blt tid 18 then (if Nat.blt tid 9 then (if Nat.blt tid 4 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then cc_P12_0 else cc_P12_1) else (if Nat.blt tid 3 then cc_P12_2 else cc_P12_3)) else (if Nat.blt tid 6 then (if Nat.blt tid 5 then cc_P12_4 else cc_P12_5) else (if Nat.blt tid 7 then cc_P12_6 else (if Nat.blt tid 8 then cc_P12_7 else cc_P12_8)))) else (if Nat.blt tid 13 then (if Nat.blt tid 11 then (if Nat.blt tid 10 then cc_P12_9 else cc_P12_10) else (if Nat.blt tid 12 then cc_P12_11 else cc_P12_12)) else (if Nat.blt tid 15 then (if Nat.blt tid 14 then cc_P12_13 else cc_P12_14) else (if Nat.blt tid 16 then cc_P12_15 else (if Nat.blt tid 17 then cc_P12_16 else cc_P12_17))))) else (if Nat.blt tid 27 then (if Nat.blt tid 22 then (if Nat.blt tid 20 then (if Nat.blt tid 19 then cc_P12_18 else cc_P12_19) else (if Nat.blt tid 21 then cc_P12_20 else cc_P12_21)) else (if Nat.blt tid 24 then (if Nat.blt tid 23 then cc_P12_22 else cc_P12_23) else (if Nat.blt tid 25 then cc_P12_24 else (if Nat.blt tid 26 then cc_P12_25 else cc_P12_26)))) else (if Nat.blt tid 31 then (if Nat.blt tid 29 then (if Nat.blt tid 28 then cc_P12_27 else cc_P12_28) else (if Nat.blt tid 30 then cc_P12_29 else cc_P12_30)) else (if Nat.blt tid 33 then (if Nat.blt tid 32 then cc_P12_31 else cc_P12_32) else (if Nat.blt tid 34 then cc_P12_33 else (if Nat.blt tid 35 then cc_P12_34 else cc_P12_35)))))) else (if Nat.blt tid 54 then (if Nat.blt tid 45 then (if Nat.blt tid 40 then (if Nat.blt tid 38 then (if Nat.blt tid 37 then cc_P12_36 else cc_P12_37) else (if Nat.blt tid 39 then cc_P12_38 else cc_P12_39)) else (if Nat.blt tid 42 then (if Nat.blt tid 41 then cc_P12_40 else cc_P12_41) else (if Nat.blt tid 43 then cc_P12_42 else (if Nat.blt tid 44 then cc_P12_43 else cc_P12_44)))) else (if Nat.blt tid 49 then (if Nat.blt tid 47 then (if Nat.blt tid 46 then cc_P12_45 else cc_P12_46) else (if Nat.blt tid 48 then cc_P12_47 else cc_P12_48)) else (if Nat.blt tid 51 then (if Nat.blt tid 50 then cc_P12_49 else cc_P12_50) else (if Nat.blt tid 52 then cc_P12_51 else (if Nat.blt tid 53 then cc_P12_52 else cc_P12_53))))) else (if Nat.blt tid 63 then (if Nat.blt tid 58 then (if Nat.blt tid 56 then (if Nat.blt tid 55 then cc_P12_54 else cc_P12_55) else (if Nat.blt tid 57 then cc_P12_56 else cc_P12_57)) else (if Nat.blt tid 60 then (if Nat.blt tid 59 then cc_P12_58 else cc_P12_59) else (if Nat.blt tid 61 then cc_P12_60 else (if Nat.blt tid 62 then cc_P12_61 else cc_P12_62)))) else (if Nat.blt tid 67 then (if Nat.blt tid 65 then (if Nat.blt tid 64 then cc_P12_63 else cc_P12_64) else (if Nat.blt tid 66 then cc_P12_65 else cc_P12_66)) else (if Nat.blt tid 69 then (if Nat.blt tid 68 then cc_P12_67 else cc_P12_68) else (if Nat.blt tid 70 then cc_P12_69 else (if Nat.blt tid 71 then cc_P12_70 else cc_P12_71)))))))
def meta_P12 (tid : ℕ) : ℕ × Bool × ℕ × ℕ × ℕ := (if Nat.blt tid 36 then (if Nat.blt tid 18 then (if Nat.blt tid 9 then (if Nat.blt tid 4 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then (0, false, 0, 0, 0) else (1, true, 0, 0, 0)) else (if Nat.blt tid 3 then (1, true, 0, 1, 0) else (1, true, 0, 1, 1))) else (if Nat.blt tid 6 then (if Nat.blt tid 5 then (1, true, 0, 2, 0) else (1, true, 0, 2, 1)) else (if Nat.blt tid 7 then (1, true, 0, 2, 2) else (if Nat.blt tid 8 then (1, true, 0, 3, 0) else (1, true, 0, 3, 1))))) else (if Nat.blt tid 13 then (if Nat.blt tid 11 then (if Nat.blt tid 10 then (1, true, 1, 0, 0) else (1, true, 1, 1, 0)) else (if Nat.blt tid 12 then (1, true, 1, 1, 1) else (1, true, 1, 2, 0))) else (if Nat.blt tid 15 then (if Nat.blt tid 14 then (1, true, 1, 2, 1) else (1, true, 1, 3, 0)) else (if Nat.blt tid 16 then (1, true, 2, 0, 0) else (if Nat.blt tid 17 then (1, true, 2, 1, 0) else (1, true, 2, 1, 1)))))) else (if Nat.blt tid 27 then (if Nat.blt tid 22 then (if Nat.blt tid 20 then (if Nat.blt tid 19 then (1, true, 2, 2, 0) else (1, true, 3, 0, 0)) else (if Nat.blt tid 21 then (1, true, 3, 1, 0) else (1, true, 4, 0, 0))) else (if Nat.blt tid 24 then (if Nat.blt tid 23 then (1, true, 0, 3, 2) else (1, true, 0, 3, 3)) else (if Nat.blt tid 25 then (1, true, 1, 2, 2) else (if Nat.blt tid 26 then (1, true, 1, 3, 1) else (1, true, 1, 3, 2))))) else (if Nat.blt tid 31 then (if Nat.blt tid 29 then (if Nat.blt tid 28 then (1, true, 1, 3, 3) else (1, true, 2, 2, 1)) else (if Nat.blt tid 30 then (1, true, 2, 2, 2) else (1, true, 2, 3, 0))) else (if Nat.blt tid 33 then (if Nat.blt tid 32 then (1, true, 2, 3, 1) else (1, true, 2, 3, 2)) else (if Nat.blt tid 34 then (1, true, 2, 3, 3) else (if Nat.blt tid 35 then (1, true, 3, 1, 1) else (1, true, 3, 2, 0))))))) else (if Nat.blt tid 54 then (if Nat.blt tid 45 then (if Nat.blt tid 40 then (if Nat.blt tid 38 then (if Nat.blt tid 37 then (1, true, 3, 2, 1) else (1, true, 3, 2, 2)) else (if Nat.blt tid 39 then (1, true, 3, 3, 0) else (1, true, 3, 3, 1))) else (if Nat.blt tid 42 then (if Nat.blt tid 41 then (1, true, 3, 3, 2) else (1, true, 3, 3, 3)) else (if Nat.blt tid 43 then (1, true, 4, 1, 0) else (if Nat.blt tid 44 then (1, true, 4, 1, 1) else (1, true, 4, 2, 0))))) else (if Nat.blt tid 49 then (if Nat.blt tid 47 then (if Nat.blt tid 46 then (1, true, 4, 2, 1) else (1, true, 4, 2, 2)) else (if Nat.blt tid 48 then (1, true, 4, 3, 0) else (1, true, 4, 3, 1))) else (if Nat.blt tid 51 then (if Nat.blt tid 50 then (1, true, 4, 3, 2) else (1, true, 4, 3, 3)) else (if Nat.blt tid 52 then (1, true, 5, 0, 0) else (if Nat.blt tid 53 then (1, true, 5, 1, 0) else (1, true, 5, 1, 1)))))) else (if Nat.blt tid 63 then (if Nat.blt tid 58 then (if Nat.blt tid 56 then (if Nat.blt tid 55 then (1, true, 5, 2, 0) else (1, true, 5, 2, 1)) else (if Nat.blt tid 57 then (1, true, 5, 2, 2) else (1, true, 5, 3, 0))) else (if Nat.blt tid 60 then (if Nat.blt tid 59 then (1, true, 5, 3, 1) else (1, true, 5, 3, 2)) else (if Nat.blt tid 61 then (1, true, 5, 3, 3) else (if Nat.blt tid 62 then (2, true, 0, 1, 0) else (2, true, 0, 1, 1))))) else (if Nat.blt tid 67 then (if Nat.blt tid 65 then (if Nat.blt tid 64 then (2, true, 0, 2, 0) else (2, true, 0, 2, 1)) else (if Nat.blt tid 66 then (2, true, 0, 2, 2) else (2, true, 0, 3, 0))) else (if Nat.blt tid 69 then (if Nat.blt tid 68 then (2, true, 0, 3, 1) else (2, true, 0, 3, 2)) else (if Nat.blt tid 70 then (2, true, 0, 3, 3) else (if Nat.blt tid 71 then (3, false, 0, 0, 0) else (4, false, 0, 0, 0))))))))
def getTid_P12 (sc a b c : ℕ) : ℕ := (if Nat.blt sc 2 then (if Nat.blt sc 1 then 0 else (if Nat.blt (a * 64 + b * 8 + c) 192 then (if Nat.blt (a * 64 + b * 8 + c) 82 then (if Nat.blt (a * 64 + b * 8 + c) 25 then (if Nat.blt (a * 64 + b * 8 + c) 16 then (if Nat.blt (a * 64 + b * 8 + c) 8 then (if Nat.beq (a * 64 + b * 8 + c) 0 then 1 else 72) else (if Nat.blt (a * 64 + b * 8 + c) 9 then (if Nat.beq (a * 64 + b * 8 + c) 8 then 2 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 9 then 3 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 18 then (if Nat.blt (a * 64 + b * 8 + c) 17 then (if Nat.beq (a * 64 + b * 8 + c) 16 then 4 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 17 then 5 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 24 then (if Nat.beq (a * 64 + b * 8 + c) 18 then 6 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 24 then 7 else 72)))) else (if Nat.blt (a * 64 + b * 8 + c) 72 then (if Nat.blt (a * 64 + b * 8 + c) 27 then (if Nat.blt (a * 64 + b * 8 + c) 26 then (if Nat.beq (a * 64 + b * 8 + c) 25 then 8 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 26 then 22 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 64 then (if Nat.beq (a * 64 + b * 8 + c) 27 then 23 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 64 then 9 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 80 then (if Nat.blt (a * 64 + b * 8 + c) 73 then (if Nat.beq (a * 64 + b * 8 + c) 72 then 10 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 73 then 11 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 81 then (if Nat.beq (a * 64 + b * 8 + c) 80 then 12 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 81 then 13 else 72))))) else (if Nat.blt (a * 64 + b * 8 + c) 137 then (if Nat.blt (a * 64 + b * 8 + c) 90 then (if Nat.blt (a * 64 + b * 8 + c) 88 then (if Nat.beq (a * 64 + b * 8 + c) 82 then 24 else 72) else (if Nat.blt (a * 64 + b * 8 + c) 89 then (if Nat.beq (a * 64 + b * 8 + c) 88 then 14 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 89 then 25 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 128 then (if Nat.blt (a * 64 + b * 8 + c) 91 then (if Nat.beq (a * 64 + b * 8 + c) 90 then 26 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 91 then 27 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 136 then (if Nat.beq (a * 64 + b * 8 + c) 128 then 15 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 136 then 16 else 72)))) else (if Nat.blt (a * 64 + b * 8 + c) 152 then (if Nat.blt (a * 64 + b * 8 + c) 145 then (if Nat.blt (a * 64 + b * 8 + c) 144 then (if Nat.beq (a * 64 + b * 8 + c) 137 then 17 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 144 then 18 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 146 then (if Nat.beq (a * 64 + b * 8 + c) 145 then 28 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 146 then 29 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 154 then (if Nat.blt (a * 64 + b * 8 + c) 153 then (if Nat.beq (a * 64 + b * 8 + c) 152 then 30 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 153 then 31 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 155 then (if Nat.beq (a * 64 + b * 8 + c) 154 then 32 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 155 then 33 else 72)))))) else (if Nat.blt (a * 64 + b * 8 + c) 274 then (if Nat.blt (a * 64 + b * 8 + c) 217 then (if Nat.blt (a * 64 + b * 8 + c) 208 then (if Nat.blt (a * 64 + b * 8 + c) 200 then (if Nat.beq (a * 64 + b * 8 + c) 192 then 19 else 72) else (if Nat.blt (a * 64 + b * 8 + c) 201 then (if Nat.beq (a * 64 + b * 8 + c) 200 then 20 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 201 then 34 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 210 then (if Nat.blt (a * 64 + b * 8 + c) 209 then (if Nat.beq (a * 64 + b * 8 + c) 208 then 35 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 209 then 36 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 216 then (if Nat.beq (a * 64 + b * 8 + c) 210 then 37 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 216 then 38 else 72)))) else (if Nat.blt (a * 64 + b * 8 + c) 264 then (if Nat.blt (a * 64 + b * 8 + c) 219 then (if Nat.blt (a * 64 + b * 8 + c) 218 then (if Nat.beq (a * 64 + b * 8 + c) 217 then 39 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 218 then 40 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 256 then (if Nat.beq (a * 64 + b * 8 + c) 219 then 41 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 256 then 21 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 272 then (if Nat.blt (a * 64 + b * 8 + c) 265 then (if Nat.beq (a * 64 + b * 8 + c) 264 then 42 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 265 then 43 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 273 then (if Nat.beq (a * 64 + b * 8 + c) 272 then 44 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 273 then 45 else 72))))) else (if Nat.blt (a * 64 + b * 8 + c) 329 then (if Nat.blt (a * 64 + b * 8 + c) 282 then (if Nat.blt (a * 64 + b * 8 + c) 280 then (if Nat.beq (a * 64 + b * 8 + c) 274 then 46 else 72) else (if Nat.blt (a * 64 + b * 8 + c) 281 then (if Nat.beq (a * 64 + b * 8 + c) 280 then 47 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 281 then 48 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 320 then (if Nat.blt (a * 64 + b * 8 + c) 283 then (if Nat.beq (a * 64 + b * 8 + c) 282 then 49 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 283 then 50 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 328 then (if Nat.beq (a * 64 + b * 8 + c) 320 then 51 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 328 then 52 else 72)))) else (if Nat.blt (a * 64 + b * 8 + c) 344 then (if Nat.blt (a * 64 + b * 8 + c) 337 then (if Nat.blt (a * 64 + b * 8 + c) 336 then (if Nat.beq (a * 64 + b * 8 + c) 329 then 53 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 336 then 54 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 338 then (if Nat.beq (a * 64 + b * 8 + c) 337 then 55 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 338 then 56 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 346 then (if Nat.blt (a * 64 + b * 8 + c) 345 then (if Nat.beq (a * 64 + b * 8 + c) 344 then 57 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 345 then 58 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 347 then (if Nat.beq (a * 64 + b * 8 + c) 346 then 59 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 347 then 60 else 72)))))))) else (if Nat.blt sc 3 then (if Nat.blt (a * 64 + b * 8 + c) 18 then (if Nat.blt (a * 64 + b * 8 + c) 16 then (if Nat.blt (a * 64 + b * 8 + c) 9 then (if Nat.beq (a * 64 + b * 8 + c) 8 then 61 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 9 then 62 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 17 then (if Nat.beq (a * 64 + b * 8 + c) 16 then 63 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 17 then 64 else 72))) else (if Nat.blt (a * 64 + b * 8 + c) 25 then (if Nat.blt (a * 64 + b * 8 + c) 24 then (if Nat.beq (a * 64 + b * 8 + c) 18 then 65 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 24 then 66 else 72)) else (if Nat.blt (a * 64 + b * 8 + c) 26 then (if Nat.beq (a * 64 + b * 8 + c) 25 then 67 else 72) else (if Nat.blt (a * 64 + b * 8 + c) 27 then (if Nat.beq (a * 64 + b * 8 + c) 26 then 68 else 72) else (if Nat.beq (a * 64 + b * 8 + c) 27 then 69 else 72))))) else (if Nat.blt sc 4 then 70 else 71)))
set_option maxHeartbeats 1200000 in
lemma ok_P12_mon : allN 72 (fun i => let (D, M) := tbl_P12 i; k7CheckMonLeD 15 D M) = true := rfl
set_option maxHeartbeats 1200000 in
lemma ok_P12_dem : allN 72 (fun i => let (D, M) := tbl_P12 i; k7CheckDem 0 D w_P12 k4_P12 0 1 M) = true := rfl
set_option maxHeartbeats 2400000 in
lemma ok_P12_cap : allN 72 (fun i => let (D, M) := tbl_P12 i; let (sc, hs, k1, k2, k3) := meta_P12 i; k7CheckCellCap 0 10 6 10 3 3 8 0 1 D true sc hs k1 k2 k3 w_P12 M (cert_P12 i)) = true := rfl

end E19K7

open Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro L L3 d2 d3 hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3
    c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne S Sl h10 hc1 hc2 hw hcap1 hcap2 hreq8
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1b : b = b₁; rw [h1b, hb1c]
    by_cases h2b : b = b₂; rw [h2b, hb2c]
    exact (hb3 b hb h1b h2b).trans (by decide)
  have hw' : ∀ i : Fin 6, (E19K7.colorSupp c3 (cAct i)).card = E19K7.w_P12 i.1 := fun i => by
    have := hw i; fin_cases i <;> simpa [E19K7.colorSupp, E19K7.w_P12] using this
  have hflow := E19K7.k7_close_kind0 L hsize hlin hcov hb4 hle5 hW12 hInd3Free hno6
    b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 hc2
    10 10 3 8 72 true E19K7.w_P12 E19K7.k4_P12 E19K7.tbl_P12 E19K7.cert_P12 E19K7.meta_P12 E19K7.getTid_P12
    h10 hw' rfl rfl rfl trivial (by
      have h7 : (univ.filter fun i : Fin 6 => (E19K7.colorSupp c3 (cAct i)).card = 7).card ≥ 2 := by
        have hsub : ({0,1} : Finset (Fin 6)) ⊆ univ.filter fun i : Fin 6 => (E19K7.colorSupp c3 (cAct i)).card = 7 := by
          intro i hi; simp only [mem_filter, mem_univ, true_and]; rw [hw' i]
          fin_cases i <;> first | decide | exact absurd hi (by decide)
        exact (card_le_card hsub).trans_eq' (by decide)
      omega) (by convert hcap1) (by convert hcap2) (by omega) (fun A hAc => by convert hreq8 A hAc) (by omega)
    E19K7.ok_P12_mon E19K7.ok_P12_dem E19K7.ok_P12_cap rfl (fun _ k1 hk1 => by interval_cases k1 <;> rfl)
  obtain ⟨sw, s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, hxz, hxd, hxc⟩ := hflow
  refine ⟨sw, s, need, D, x, hD, hs, hnds, hndo, hndl, hxle, ?_, hxd, ?_⟩
  · intro v i hvi; exact hxz v i (by cases sw <;> simpa only [Bool.false_eq_true, ↓reduceIte, E19K7.k7SwapCAct, E19K7.colorSupp] using hvi)
  · intro i b; cases sw <;> refine (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [E19K7.k7Score, E19K7.k7Av, E19K7.colorSupp, E19K7.k7SwapCAct, E19K7.k4_P12, mem_univ, true_and, Bool.false_eq_true, or_false]; congr!) fun _ _ => rfl).trans_le (hxc i b)
