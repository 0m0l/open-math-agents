import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

lemma mem_colorSupp {L3 : Finset Block13} {k : ℕ} {c3 : ↑L3 → Fin k} {c : Fin k} {u : Fin 13} :
    u ∈ colorSupp c3 c ↔ ∃ A : ↑L3, c3 A = c ∧ u ∈ A.1 := by
  simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]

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

def k7BuildItems : ℕ → (ℕ → Bool) → (ℕ → ℕ) → (ℕ → ℕ) → List (ℕ × ℕ × Bool)
  | 0, _, _, _ => []
  | m + 1, isOut, w, n =>
    let nm := n m
    let rest := k7BuildItems m isOut w n
    if Nat.beq nm 0 then rest else
    let wm := w m
    if Nat.beq wm 0 then rest else (nm, wm, isOut m) :: rest

def k7ListSum : List (ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | (nt, wt, _) :: rest => nt * wt + k7ListSum rest

def k7ListRemSum (lt lo : ℕ) : List (ℕ × ℕ × Bool) → ℕ
  | [] => 0
  | (nt, wt, isO) :: rest => nt * (if isO then wt - lt - lo else wt - lt) + k7ListRemSum lt lo rest

def k7ListTryLo (items : List (ℕ × ℕ × Bool)) (capTot capOut rhs lt lo : ℕ) : Bool :=
  Nat.ble (lt * capTot + lo * capOut + k7ListRemSum lt lo items) rhs

def k7ListTryLtLoop (items : List (ℕ × ℕ × Bool)) (capTot capOut rhs lt : ℕ) : List (ℕ × ℕ × Bool) → Bool
  | [] => false
  | (_, wt, isO) :: rest =>
    (isO && Nat.blt lt wt && k7ListTryLo items capTot capOut rhs lt (wt - lt)) ||
    k7ListTryLtLoop items capTot capOut rhs lt rest

def k7ListTryLt (items : List (ℕ × ℕ × Bool)) (capTot capOut rhs lt : ℕ) : Bool :=
  k7ListTryLo items capTot capOut rhs lt 0 || k7ListTryLtLoop items capTot capOut rhs lt items

def k7ListOkLoop (items : List (ℕ × ℕ × Bool)) (capTot capOut rhs : ℕ) : List (ℕ × ℕ × Bool) → Bool
  | [] => false
  | (_, wt, _) :: rest => k7ListTryLt items capTot capOut rhs wt || k7ListOkLoop items capTot capOut rhs rest

def k7DualOkFast (m : ℕ) (isOut : ℕ → Bool) (w n : ℕ → ℕ) (capTot capOut rhs : ℕ) : Bool :=
  let items := k7BuildItems m isOut w n
  Nat.ble (k7ListSum items) rhs ||
  k7ListTryLt items capTot capOut rhs 0 ||
  k7ListOkLoop items capTot capOut rhs items

lemma k7ListSum_build (m : ℕ) (isOut : ℕ → Bool) (w n : ℕ → ℕ) :
    k7ListSum (k7BuildItems m isOut w n) = sumN m fun t => n t * w t := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [k7BuildItems, sumN]
    by_cases hn : Nat.beq (n k) 0 = true
    · rw [if_pos hn, ih, Nat.eq_of_beq_eq_true hn, zero_mul, zero_add]
    · rw [if_neg hn]
      by_cases hw : Nat.beq (w k) 0 = true
      · rw [if_pos hw, ih, Nat.eq_of_beq_eq_true hw, mul_zero, zero_add]
      · rw [if_neg hw]; simp only [k7ListSum, ih]

lemma k7ListRemSum_build (m : ℕ) (isOut : ℕ → Bool) (w n : ℕ → ℕ) (lt lo : ℕ) :
    k7ListRemSum lt lo (k7BuildItems m isOut w n) =
    sumN m fun t => n t * (if isOut t then w t - lt - lo else w t - lt) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [k7BuildItems, sumN]
    by_cases hn : Nat.beq (n k) 0 = true
    · rw [if_pos hn, ih, Nat.eq_of_beq_eq_true hn, zero_mul, zero_add]
    · rw [if_neg hn]
      by_cases hw : Nat.beq (w k) 0 = true
      · rw [if_pos hw, ih, Nat.eq_of_beq_eq_true hw]; cases isOut k <;> simp
      · rw [if_neg hw]; simp only [k7ListRemSum, ih]

lemma k7DualOkFast_sound (m : ℕ) (isOut : ℕ → Bool) (w n : ℕ → ℕ) (capTot capOut rhs : ℕ)
    (hok : k7DualOkFast m isOut w n capTot capOut rhs = true)
    (S : Block13) (vType : Fin 13 → Fin m)
    (hScard : S.card ≤ capTot)
    (hSout : (S.filter fun v => isOut (vType v).1 = true).card ≤ capOut)
    (hcnt : ∀ t : Fin m, (S.filter fun v => vType v = t).card ≤ n t.1) :
    ∑ v ∈ S, w (vType v).1 ≤ rhs := by
  have hsum_by_type : ∀ (g : Fin m → ℕ), ∑ v ∈ S, g (vType v) ≤ ∑ t : Fin m, n t.1 * g t := fun g => by
    have hpart : ∑ v ∈ S, g (vType v) = ∑ t : Fin m, ∑ v ∈ S.filter (fun v => vType v = t), g (vType v) := by
      rw [← sum_biUnion]
      · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
      · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 =>
          hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    refine sum_le_sum fun t _ => ?_
    calc ∑ v ∈ S.filter (fun v => vType v = t), g (vType v)
        = (S.filter fun v => vType v = t).card * g t := by
          rw [sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2]), sum_const, smul_eq_mul]
      _ ≤ n t.1 * g t := Nat.mul_le_mul_right _ (hcnt t)
  have hdual : ∀ lt lo : ℕ,
      k7ListTryLo (k7BuildItems m isOut w n) capTot capOut rhs lt lo = true →
      ∑ v ∈ S, w (vType v).1 ≤ rhs := fun lt lo hlo => by
    have hle := Nat.le_of_ble_eq_true hlo
    rw [k7ListRemSum_build, sumN_eq_sum_fin] at hle
    let rem (t : Fin m) : ℕ := if isOut t.1 = true then w t.1 - lt - lo else w t.1 - lt
    have hpt : ∀ v ∈ S, w (vType v).1 ≤ lt + (if isOut (vType v).1 = true then lo else 0) + rem (vType v) := fun v _ => by
      dsimp only [rem]; split_ifs <;> omega
    have h1 : ∑ v ∈ S, w (vType v).1 ≤
        lt * S.card + lo * (S.filter fun v => isOut (vType v).1 = true).card + ∑ v ∈ S, rem (vType v) := by
      calc ∑ v ∈ S, w (vType v).1
          ≤ ∑ v ∈ S, (lt + (if isOut (vType v).1 = true then lo else 0) + rem (vType v)) := sum_le_sum hpt
        _ = (∑ _v ∈ S, lt) + (∑ v ∈ S, if isOut (vType v).1 = true then lo else 0) + ∑ v ∈ S, rem (vType v) := by
            rw [sum_add_distrib, sum_add_distrib]
        _ = lt * S.card + lo * (S.filter fun v => isOut (vType v).1 = true).card + ∑ v ∈ S, rem (vType v) := by
            rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; ring
    have h2 : ∑ v ∈ S, rem (vType v) ≤ ∑ t : Fin m, n t.1 * rem t := hsum_by_type rem
    have h4 : lt * S.card ≤ lt * capTot := Nat.mul_le_mul_left _ hScard
    have h5 : lo * (S.filter fun v => isOut (vType v).1 = true).card ≤ lo * capOut := Nat.mul_le_mul_left _ hSout
    have h3 : (∑ t : Fin m, n t.1 * rem t) = ∑ t : Fin m, n t.1 * (if isOut t.1 then w t.1 - lt - lo else w t.1 - lt) := rfl
    omega
  have htryLoop : ∀ lt (l : List (ℕ × ℕ × Bool)),
      k7ListTryLtLoop (k7BuildItems m isOut w n) capTot capOut rhs lt l = true →
      ∑ v ∈ S, w (vType v).1 ≤ rhs := by
    intro lt l; induction l with
    | nil => intro h; exact absurd h Bool.false_ne_true
    | cons hd tl ih =>
      rcases hd with ⟨_, wt, isO⟩
      intro h; simp only [k7ListTryLtLoop, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨_, hlo⟩ | htl
      · exact hdual lt (wt - lt) hlo
      · exact ih htl
  have htryLt : ∀ lt, k7ListTryLt (k7BuildItems m isOut w n) capTot capOut rhs lt = true →
      ∑ v ∈ S, w (vType v).1 ≤ rhs := fun lt hlt => by
    simp only [k7ListTryLt, Bool.or_eq_true] at hlt
    rcases hlt with h0 | hl; exact hdual lt 0 h0; exact htryLoop lt _ hl
  have hokLoop : ∀ (l : List (ℕ × ℕ × Bool)),
      k7ListOkLoop (k7BuildItems m isOut w n) capTot capOut rhs l = true →
      ∑ v ∈ S, w (vType v).1 ≤ rhs := by
    intro l; induction l with
    | nil => intro h; exact absurd h Bool.false_ne_true
    | cons hd tl ih =>
      rcases hd with ⟨_, wt, _⟩
      intro h; simp only [k7ListOkLoop, Bool.or_eq_true] at h
      rcases h with h1 | htl; exact htryLt wt h1; exact ih htl
  dsimp only [k7DualOkFast] at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with (h0 | hlt0) | hl
  · have hle := Nat.le_of_ble_eq_true h0
    rw [k7ListSum_build, sumN_eq_sum_fin] at hle
    exact (hsum_by_type fun t => w t.1).trans hle
  · exact htryLt 0 hlt0
  · exact hokLoop _ hl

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


private def K7FlowSL9 (L : Finset Block13)
    (c3 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7) : Prop :=
  ∃ (s : Fin 13) (need : Fin 13 → ℕ) (D : ℕ) (x : Fin 13 → Fin 6 → ℕ),
    0 < D ∧
    ((s ∉ colorSupp c3 c_last ∧
      (L.filter fun e => e.card = 2 ∧ s ∈ e).card - need s ≤ 7 ∧
      (∀ v : Fin 13, v ≠ s → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6) ∧
      (∀ v ∈ colorSupp c3 c_last, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 5)) ∨
     ((∀ v : Fin 13, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6) ∧
      (∀ v ∈ colorSupp c3 c_last, v ≠ s → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 5))) ∧
    (∀ v i, x v i ≤ D) ∧
    (∀ v i, v ∈ colorSupp c3 (cAct i) → x v i = 0) ∧
    (∀ v, need v * D ≤ ∑ i : Fin 6, x v i) ∧
    ∀ i : Fin 6, ∀ b : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b), x v i ≤ b * D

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
    (k4Mask : Fin 6 → Bool) (_hk4f : k4Mask = fun _ => false) (_hk4 : True)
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
    K7FlowSL9 L c3 c_last cAct :=
  ⟨s, need, D, x, hD, Or.inl ⟨hs_not_last, hnd_s, hnd_other, hnd_last⟩, hx_le, hx_zero, hx_dem,
    fun i b => by rw [← _hk4f]; exact hx_cap i b⟩

private lemma close_of_k7_int_frac_singleton (L : Finset Block13)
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
    (s0 : Fin 13) (need : Fin 13 → ℕ)
    (hnd_all : ∀ v : Fin 13, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (hnd_last : ∀ v ∈ colorSupp c3 c_last, v ≠ s0 → (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 5)
    (D : ℕ) (hD : 0 < D) (x : Fin 13 → Fin 6 → ℕ)
    (hx_le : ∀ v i, x v i ≤ D)
    (hx_zero : ∀ v i, v ∈ colorSupp c3 (cAct i) → x v i = 0)
    (hx_dem : ∀ v, need v * D ≤ ∑ i : Fin 6, x v i)
    (hx_cap : ∀ i : Fin 6, ∀ b : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b), x v i ≤ b * D) :
    K7FlowSL9 L c3 c_last cAct :=
  ⟨s0, need, D, x, hD, Or.inr ⟨hnd_all, hnd_last⟩, hx_le, hx_zero, hx_dem, hx_cap⟩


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
    (k4Mask : ℕ → Bool) (hk4f : (fun i : Fin 6 => k4Mask i.1) = fun _ => false)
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
    K7FlowSL9 L c3 c_last cAct := by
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
    cAct hcAct_inj hcAct_ne (fun i => k4Mask i.1) hk4f hk4 s hs_not_last need hnd_s hnd_other hnd_last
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

lemma k7_deg_class_sl4 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (v : Fin 13) (hv1 : v ∈ b₁) (h6 : 6 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    let d2 := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
    let d3 := ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
    (d2 = 9 ∧ d3 = 1 ∧ v ∉ b₂) ∨
    (d2 = 7 ∧ d3 = 2 ∧ v ∉ b₂) ∨
    (d2 = 6 ∧ d3 = 2 ∧ v ∈ b₂) := by
  have h12 := k7_deg_eq_12_n4_2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
  by_cases h2 : v ∈ b₂
  · have hd3 := k7_d3_ge2_of_mem_both L b₁ b₂ hb1L hb2L hb12 hb1c hb2c v hv1 h2
    rw [if_pos hv1, if_pos h2] at h12
    exact Or.inr (Or.inr ⟨by omega, by omega, h2⟩)
  · have hd3 := k7_d3_ge1_of_mem_one L b₁ b₂ hb1L hb2L hb1c hb2c v (Or.inl hv1)
    rw [if_pos hv1, if_neg h2] at h12
    have : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 ∨
           ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 := by omega
    rcases this with hd | hd
    · exact Or.inl ⟨by omega, hd, h2⟩
    · exact Or.inr (Or.inl ⟨by omega, hd, h2⟩)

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

lemma k7_pen_lb_pair (L : Finset Block13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (S : Block13) :
    let L3 := L.filter fun b => 3 ≤ b.card
    (b₁ ∩ S).card * ((b₁ ∩ S).card - 1) + (b₂ ∩ S).card * ((b₂ ∩ S).card - 1) ≤
      ∑ b ∈ L3, (b ∩ S).card * ((b ∩ S).card - 1) := by
  intro L3
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hsub : ({b₁, b₂} : Finset Block13) ⊆ L3 := insert_subset hb1L3 (singleton_subset_iff.mpr hb2L3)
  calc (b₁ ∩ S).card * ((b₁ ∩ S).card - 1) + (b₂ ∩ S).card * ((b₂ ∩ S).card - 1)
      = ∑ b ∈ ({b₁, b₂} : Finset Block13), (b ∩ S).card * ((b ∩ S).card - 1) :=
        (sum_pair (f := fun b : Block13 => (b ∩ S).card * ((b ∩ S).card - 1)) hb12).symm
    _ ≤ ∑ b ∈ L3, (b ∩ S).card * ((b ∩ S).card - 1) := sum_le_sum_of_subset hsub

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

private lemma k2_t7_getD (t : ℕ) (ht : t < 11) :
    (k7VecT7 2).getD t 0 = if 7 ≤ k7TD2 2 t then 1 else 0 := by interval_cases t <;> decide

private lemma k2_d37_getD (t : ℕ) (ht : t < 11) :
    (k7VecD3_7 2).getD t 0 = if 7 ≤ k7TD2 2 t then k7TD3 2 t else 0 := by interval_cases t <;> decide

private lemma k2_d47_getD (t : ℕ) (ht : t < 11) :
    (k7VecD4_7 2).getD t 0 = if 7 ≤ k7TD2 2 t then k7TD4 2 t else 0 := by interval_cases t <;> decide

private lemma k2_t8_getD (t : ℕ) (ht : t < 11) :
    (k7VecT8 2).getD t 0 = if 8 ≤ k7TD2 2 t then 1 else 0 := by interval_cases t <;> decide

private lemma k2_d38_getD (t : ℕ) (ht : t < 11) :
    (k7VecD3_8 2).getD t 0 = if 8 ≤ k7TD2 2 t then k7TD3 2 t else 0 := by interval_cases t <;> decide

private lemma k2_d48_getD (t : ℕ) (ht : t < 11) :
    (k7VecD4_8 2).getD t 0 = if 8 ≤ k7TD2 2 t then k7TD4 2 t else 0 := by interval_cases t <;> decide

private lemma k2_ot_getD (t : ℕ) (ht : t < 11) :
    (k7VecOutT 2).getD t 0 = if 7 ≤ k7TD2 2 t ∧ k7TD4 2 t = 0 then 1 else 0 := by interval_cases t <;> decide

private lemma k2_o3_getD (t : ℕ) (ht : t < 11) :
    (k7VecOut3 2).getD t 0 = if 7 ≤ k7TD2 2 t ∧ k7TD4 2 t = 0 then k7TD3 2 t else 0 := by interval_cases t <;> decide

private lemma k2_p07_getD (t : ℕ) (ht : t < 11) :
    ([0,0,0,0,0,0,0,0,1,1,0] : List ℕ).getD t 0 = if k7TInSl 2 t = 1 ∧ 7 ≤ k7TD2 2 t then 1 else 0 := by interval_cases t <;> decide

private lemma k2_p17_getD (t : ℕ) (ht : t < 11) :
    ([0,0,0,1,1,0,0,1,0,0,0] : List ℕ).getD t 0 = if (t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 10) ∧ 7 ≤ k7TD2 2 t then 1 else 0 := by interval_cases t <;> decide

private lemma k2_p08_getD (t : ℕ) (ht : t < 11) :
    ([0,0,0,0,0,0,0,0,1,0,0] : List ℕ).getD t 0 = if k7TInSl 2 t = 1 ∧ 8 ≤ k7TD2 2 t then 1 else 0 := by interval_cases t <;> decide

private lemma k2_p18_getD (t : ℕ) (ht : t < 11) :
    ([0,0,0,1,1,0,0,0,0,0,0] : List ℕ).getD t 0 = if (t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 10) ∧ 8 ≤ k7TD2 2 t then 1 else 0 := by interval_cases t <;> decide

private lemma k2_slc_getD (t : ℕ) (ht : t < 11) :
    ([0,0,0,0,0,0,0,0,1,1,1] : List ℕ).getD t 0 = if k7TInSl 2 t = 1 then 1 else 0 := by interval_cases t <;> decide

private lemma k2_slw_getD (t : ℕ) (ht : t < 11) :
    ([0,0,0,0,0,0,0,0,4,3,3] : List ℕ).getD t 0 = if k7TInSl 2 t = 1 then 5 - k7TD3 2 t else 0 := by interval_cases t <;> decide

private lemma k2_fk_props (t : ℕ) (ht : t < 11) :
    ((k7TFKind 2 t = 0 ∨ k7TFKind 2 t = 1) → ¬ (t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 10)) ∧
    (k7TFKind 2 t = 2 → k7TInSl 2 t = 0 ∧ ¬ (t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 10)) ∧
    (k7TFKind 2 t = 3 → (t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 10)) ∧
    (k7TFKind 2 t = 4 → k7TInSl 2 t = 0 ∧ (t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 10)) ∧
    k7TFKind 2 t ≠ 5 ∧ k7TFKind 2 t ≠ 6 ∧ k7TFKind 2 t ≠ 7 ∧ k7TFKind 2 t ≠ 8 := by
  interval_cases t <;> decide

private lemma k2_cb_props (cb1 t c : ℕ) (ht : t < 11) :
    k7CbMask 2 cb1 99 t c = true → c = cb1 ∧ (t = 3 ∨ t = 4 ∨ t = 7 ∨ t = 10) := by
  intro h; dsimp only [k7CbMask] at h
  have h0 : Nat.beq 2 0 = false := rfl
  have h22 : Nat.beq 2 2 = true := rfl
  rw [h0, h22] at h
  simp only [Bool.or_true, Bool.true_and] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨Nat.eq_of_beq_eq_true h.1, ?_⟩
  rcases h.2 with h3 | h4
  · have h3' := Nat.eq_of_beq_eq_true h3; exact (k2_fk_props t ht).2.2.1 h3'
  · have h4' := Nat.eq_of_beq_eq_true h4; exact ((k2_fk_props t ht).2.2.2.1 h4').2

set_option maxHeartbeats 900000 in
lemma k7_close_kind2 (L : Finset Block13)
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
    (hc1 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₁ → c3 X = c_last)
    (cb1 : ℕ) (hcb1 : cb1 < 6)
    (hc2 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₂ → c3 X = cAct ⟨cb1, hcb1⟩)
    (L3n minOutD3 cap1 reqSl nCells scMax : ℕ) (w : ℕ → ℕ) (k4Mask : ℕ → Bool) (hk4f : (fun i : Fin 6 => k4Mask i.1) = fun _ => false)
    (skip : ℕ → ℕ → ℕ → ℕ → Bool)
    (tbl : ℕ → ℕ × (ℕ → ℕ → ℕ → ℕ)) (cert : ℕ → ℕ → ℕ → CapCert)
    (cmeta : ℕ → ℕ × Bool × ℕ × ℕ × ℕ) (getTid : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hL3_eq : (L.filter fun b : Block13 => 3 ≤ b.card).card = L3n)
    (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (hk4 : True)
    (hminOut : minOutD3 ≤ (L3n - 2) + (Finset.univ.filter fun i : Fin 6 => (colorSupp c3 (cAct i)).card = 7).card)
    (hcap1 : (b₂.filter fun v => ((L.filter fun b => 3 ≤ b.card).filter fun x => v ∈ x).card = 1).card ≤ cap1)
    (hreqSl : reqSl ≤ (((L.filter fun b : Block13 => 3 ≤ b.card).erase b₁).filter fun B => (b₁ ∩ B).Nonempty).card)
    (hreqSl_ge6 : 6 ≤ reqSl)
    (hscMax_ok : scMax = 5 ∨ (scMax = 4 ∧ L3n = 9))
    (hmon : allN nCells (fun i => let (D, M) := tbl i; k7CheckMonLeD 11 D M) = true)
    (hdem : allN nCells (fun i => let (D, M) := tbl i; k7CheckDem 2 D w k4Mask cb1 99 M) = true)
    (hcap : allN nCells (fun i => let (D, M) := tbl i; let (sc, hs, k1, k2, k3) := cmeta i;
      k7CheckCellCap 2 L3n 6 minOutD3 cap1 0 reqSl cb1 99 D false sc hs k1 k2 k3 w M (cert i)) = true)
    (htid : k7CheckGetTid 2 6 cap1 0 reqSl false scMax skip nCells getTid cmeta = true)
    (hspecial : ∀ (s : Fin 13) (sc_i : ℕ) (T : Block13) (vType : Fin 13 → Fin 11) (n : ℕ → ℕ),
      s ∉ b₁ → sc_i < scMax → skip sc_i (n 1) (n 8) (n 9) = true →
      (∀ t : Fin 11, (T.filter fun v => vType v = t).card = n t.1) →
      (∀ v ∈ T, (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = k7TD2 2 (vType v).1 ∧
        ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun b => v ∈ b).card = k7TD3 2 (vType v).1 ∧
        (if v ∈ b₁ then 1 else 0) = k7TInSl 2 (vType v).1) →
      (∀ v : Fin 13, v ∉ b₁ → v ∉ T → (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 6) →
      (∀ v ∈ b₁, v ∉ T → (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 5) →
      (∀ v ∈ T, (vType v).1 = 0 → v = s ∧ sc_i = 0) →
      (∀ v ∈ T, (vType v).1 = 2 → v = s ∧ sc_i = 1) →
      (∀ v ∈ T, (vType v).1 = 4 → v = s ∧ sc_i = 2) →
      (∀ v ∈ T, (vType v).1 = 6 → v = s ∧ sc_i = 3) →
      (sc_i = 1 → s ∈ T ∧ (vType s).1 = 2 ∧ ∀ v : Fin 13, v ∉ b₁ → (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 10) →
      (sc_i = 3 → s ∈ T ∧ (vType s).1 = 6 ∧ ∀ v : Fin 13, v ∉ b₁ → (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 8) →
      QuadOk 2 L3n 6 minOutD3 n →
      LinOk 11 (k7BaseRows 2 L3n 6 minOutD3 cap1 0 reqSl false sc_i false 0 0 0) n → K7FlowSL9 L c3 c_last cAct) :
    K7FlowSL9 L c3 c_last cAct := by
  let L3 := L.filter fun b : Block13 => 3 ≤ b.card
  let d2 (v : Fin 13) := (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card
  let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) := ((L.filter fun b : Block13 => b.card = 4).filter fun b => v ∈ b).card
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hc1' : c3 ⟨b₁, hb1L3⟩ = c_last := hc1 ⟨b₁, hb1L3⟩ rfl
  have hc2' : c3 ⟨b₂, hb2L3⟩ = cAct ⟨cb1, hcb1⟩ := hc2 ⟨b₂, hb2L3⟩ rfl
  have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free
  obtain ⟨B_last, hBlL3, hcBl, hSuppBl⟩ := k7_singleton_block c3 c_last hc_last_1
  have hBl_eq : B_last = b₁ := by
    obtain ⟨X, hX⟩ := card_eq_one.mp hc_last_1
    have e1 : (⟨B_last, hBlL3⟩ : ↑L3) = X := mem_singleton.mp (hX ▸ mem_filter.mpr ⟨mem_attach _ _, hcBl⟩)
    have e2 : (⟨b₁, hb1L3⟩ : ↑L3) = X := mem_singleton.mp (hX ▸ mem_filter.mpr ⟨mem_attach _ _, hc1'⟩)
    exact congrArg Subtype.val (e1.trans e2.symm)
  rw [hBl_eq] at hSuppBl
  obtain ⟨s, sc_i, hsU, hsc_le4, hsc0, hsc1, hsc2, hsc3, hsc4⟩ :=
    k7_pick_s_and_sc L hsize hlin hcov b₁ b₂ b₁ hb1L hb2L hb12 hb1c hb2c hb3 (by omega)
  have hs_not_last : s ∉ colorSupp c3 c_last := by rw [hSuppBl]; exact (mem_sdiff.mp hsU).2
  let T : Block13 := (Finset.univ \ b₁).filter (fun v => 7 ≤ d2 v) ∪ b₁.filter (fun v => 6 ≤ d2 v)
  let need (v : Fin 13) : ℕ :=
    if v ∈ b₁ then (if 6 ≤ d2 v then d2 v - 5 else 0)
    else if 7 ≤ d2 v then (if v = s ∧ sc_i ≤ 3 then d2 v - 7 else d2 v - 6)
    else 0
  let vType (v : Fin 13) : Fin 11 :=
    if v ∈ b₁ then
      if d2 v = 9 then ⟨8, by omega⟩
      else if d2 v = 7 then ⟨9, by omega⟩
      else ⟨10, by omega⟩
    else
      if d2 v = 12 then ⟨0, by omega⟩
      else if d2 v = 10 then (if v = s then ⟨2, by omega⟩ else ⟨1, by omega⟩)
      else if d2 v = 9 then (if v = s then ⟨4, by omega⟩ else ⟨3, by omega⟩)
      else if d2 v = 8 then (if v = s then ⟨6, by omega⟩ else ⟨5, by omega⟩)
      else ⟨7, by omega⟩
  let n (t : ℕ) : ℕ := if h : t < 11 then (T.filter fun v => vType v = ⟨t, h⟩).card else 0
  have hn_cnt : ∀ t : Fin 11, (T.filter fun v => vType v = t).card = n t.1 := fun t => by
    dsimp only [n]; rw [dif_pos t.2]
  have hvT_spec : ∀ v ∈ T,
      d2 v = k7TD2 2 (vType v).1 ∧
      d3 v = k7TD3 2 (vType v).1 ∧
      d4 v = k7TD4 2 (vType v).1 ∧
      (if v ∈ b₁ then 1 else 0) = k7TInSl 2 (vType v).1 ∧
      need v = k7TNd 2 (vType v).1 ∧
      (v ∈ b₂ ↔ (vType v).1 = 3 ∨ (vType v).1 = 4 ∨ (vType v).1 = 7 ∨ (vType v).1 = 10) ∧
      ((vType v).1 = 0 → v = s ∧ sc_i = 0) ∧
      ((vType v).1 = 2 → v = s ∧ sc_i = 1) ∧
      ((vType v).1 = 4 → v = s ∧ sc_i = 2) ∧
      ((vType v).1 = 6 → v = s ∧ sc_i = 3) := by
    intro v hvT
    have hd4v := k7_d4_eq_ite L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
    by_cases hv1 : v ∈ b₁
    · have h6 : 6 ≤ d2 v := by
        rcases mem_union.mp hvT with h1 | h2
        · exact absurd hv1 (mem_sdiff.mp (mem_filter.mp h1).1).2
        · exact (mem_filter.mp h2).2
      have hcls := k7_deg_class_sl4 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v hv1 h6
      change (d2 v = 9 ∧ d3 v = 1 ∧ v ∉ b₂) ∨ (d2 v = 7 ∧ d3 v = 2 ∧ v ∉ b₂) ∨ (d2 v = 6 ∧ d3 v = 2 ∧ v ∈ b₂) at hcls
      rcases hcls with ⟨h2, h3, hn2⟩ | ⟨h2, h3, hn2⟩ | ⟨h2, h3, hv2⟩
      · have hvt : vType v = ⟨8, by omega⟩ := by dsimp only [vType]; rw [if_pos hv1, if_pos h2]
        have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_pos hv1, if_neg hn2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_pos hv1, hvt]; rfl, by dsimp only [need]; rw [if_pos hv1, if_pos (by omega), h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
          by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hvt : vType v = ⟨9, by omega⟩ := by dsimp only [vType]; rw [if_pos hv1, if_neg (by omega), if_pos h2]
        have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_pos hv1, if_neg hn2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_pos hv1, hvt]; rfl, by dsimp only [need]; rw [if_pos hv1, if_pos (by omega), h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
          by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hvt : vType v = ⟨10, by omega⟩ := by dsimp only [vType]; rw [if_pos hv1, if_neg (by omega), if_neg (by omega)]
        have hd42 : d4 v = 2 := by dsimp only [d4]; rw [hd4v, if_pos hv1, if_pos hv2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd42, by rw [if_pos hv1, hvt]; rfl, by dsimp only [need]; rw [if_pos hv1, if_pos (by omega), h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => hv2⟩,
          by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
    · have hvU : v ∈ Finset.univ \ b₁ := mem_sdiff.mpr ⟨mem_univ v, hv1⟩
      have h7 : 7 ≤ d2 v := by
        rcases mem_union.mp hvT with h1 | h2
        · exact (mem_filter.mp h1).2
        · exact absurd (mem_filter.mp h2).1 hv1
      obtain ⟨_, hcls⟩ := k7_deg_class_ge7 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v h7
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
      rcases hcls with ⟨h2, h3, _, hn2⟩ | ⟨h2, h3, _, hn2⟩ | ⟨h2, h3, h12⟩ | ⟨h2, h3, _, hn2⟩ | ⟨h2, h3, h12⟩
      · obtain ⟨rfl, hsc0'⟩ := hsc_d2_0 h2
        have hvt : vType v = ⟨0, by omega⟩ := by dsimp only [vType]; rw [if_neg hv1, if_pos h2]
        have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_neg hn2]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hv1, hvt]; rfl,
          by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_pos ⟨rfl, by omega⟩, h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
          fun _ => ⟨rfl, hsc0'⟩, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_neg hn2]
        by_cases hvs : v = s
        · have hsc1' : sc_i = 1 := by
            rw [hvs] at h2; by_contra hne
            rcases (show sc_i = 0 ∨ sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h | h | h | h
            · have := hsc0 h; dsimp only [d2] at h2 this; omega
            · have := (hsc2 h).1; dsimp only [d2] at h2 this; omega
            · have := (hsc3 h).1; dsimp only [d2] at h2 this; omega
            · have := hsc4 h s hsU; dsimp only [d2] at h2 this; omega
          have hvt : vType v = ⟨2, by omega⟩ := by dsimp only [vType]; rw [if_neg hv1, if_neg (by omega), if_pos h2, if_pos hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hv1, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_pos ⟨hvs, by omega⟩, h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, fun _ => ⟨hvs, hsc1'⟩, by rw [hvt]; simp, by rw [hvt]; simp⟩
        · have hvt : vType v = ⟨1, by omega⟩ := by dsimp only [vType]; rw [if_neg hv1, if_neg (by omega), if_pos h2, if_neg hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hv1, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_neg (fun h => hvs h.1), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hv2 : v ∈ b₂ := h12.resolve_left hv1
        have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_pos hv2]
        by_cases hvs : v = s
        · have hsc2' : sc_i = 2 := by
            rw [hvs] at h2; by_contra hne
            rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h | h | h | h
            · have := hsc0 h; dsimp only [d2] at h2 this; omega
            · have := (hsc1 h).1; dsimp only [d2] at h2 this; omega
            · have := (hsc3 h).1; dsimp only [d2] at h2 this; omega
            · have := hsc4 h s hsU; dsimp only [d2] at h2 this; omega
          have hvt : vType v = ⟨4, by omega⟩ := by dsimp only [vType]; rw [if_neg hv1, if_neg (by omega), if_neg (by omega), if_pos h2, if_pos hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hv1, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_pos ⟨hvs, by omega⟩, h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hv2⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, fun _ => ⟨hvs, hsc2'⟩, by rw [hvt]; simp⟩
        · have hvt : vType v = ⟨3, by omega⟩ := by dsimp only [vType]; rw [if_neg hv1, if_neg (by omega), if_neg (by omega), if_pos h2, if_neg hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hv1, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_neg (fun h => hvs h.1), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun _ => Or.inl rfl, fun _ => hv2⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hd40 : d4 v = 0 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_neg hn2]
        by_cases hvs : v = s
        · have hsc3' : sc_i = 3 := by
            rw [hvs] at h2; by_contra hne
            rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 2 ∨ sc_i = 4 by omega) with h | h | h | h
            · have := hsc0 h; dsimp only [d2] at h2 this; omega
            · have := (hsc1 h).1; dsimp only [d2] at h2 this; omega
            · have := (hsc2 h).1; dsimp only [d2] at h2 this; omega
            · have := hsc4 h s hsU; dsimp only [d2] at h2 this; omega
          have hvt : vType v = ⟨6, by omega⟩ := by
            dsimp only [vType]; rw [if_neg hv1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, if_pos hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hv1, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_pos ⟨hvs, by omega⟩, h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, fun _ => ⟨hvs, hsc3'⟩⟩
        · have hvt : vType v = ⟨5, by omega⟩ := by
            dsimp only [vType]; rw [if_neg hv1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, if_neg hvs]
          refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd40, by rw [if_neg hv1, hvt]; rfl,
            by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_neg (fun h => hvs h.1), h2, hvt]; rfl,
            by rw [hvt]; exact ⟨fun h => absurd h hn2, fun h => by rcases h with h | h | h | h <;> simp at h⟩,
            by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
      · have hv2 : v ∈ b₂ := h12.resolve_left hv1
        have hd41 : d4 v = 1 := by dsimp only [d4]; rw [hd4v, if_neg hv1, if_pos hv2]
        have hnot_s3 : ¬ (v = s ∧ sc_i ≤ 3) := by
          rintro ⟨rfl, hle3⟩
          rcases (show sc_i = 0 ∨ sc_i = 1 ∨ sc_i = 2 ∨ sc_i = 3 by omega) with h | h | h | h
          · have := hsc0 h; dsimp only [d2] at h2 this; omega
          · have := (hsc1 h).1; dsimp only [d2] at h2 this; omega
          · have := (hsc2 h).1; dsimp only [d2] at h2 this; omega
          · have := (hsc3 h).1; dsimp only [d2] at h2 this; omega
        have hvt : vType v = ⟨7, by omega⟩ := by
          dsimp only [vType]; rw [if_neg hv1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        refine ⟨by rw [hvt]; exact h2, by rw [hvt]; exact h3, by rw [hvt]; exact hd41, by rw [if_neg hv1, hvt]; rfl,
          by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), if_neg hnot_s3, h2, hvt]; rfl,
          by rw [hvt]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => hv2⟩,
          by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp, by rw [hvt]; simp⟩
  let S7 : Block13 := T.filter fun v => 7 ≤ d2 v
  let S8 : Block13 := T.filter fun v => 8 ≤ d2 v
  let OutT : Block13 := T.filter fun v => 7 ≤ d2 v ∧ d4 v = 0
  have hS7_d2 : ∀ v : Fin 13, v ∉ S7 → d2 v ≤ 6 := fun v hv => by
    by_contra h7; push Not at h7
    have hvT : v ∈ T := by
      by_cases hv1 : v ∈ b₁
      · exact mem_union_right _ (mem_filter.mpr ⟨hv1, by omega⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv1⟩, by omega⟩)
    exact hv (mem_filter.mpr ⟨hvT, by omega⟩)
  have hS8_d2 : ∀ v : Fin 13, v ∉ S8 → d2 v ≤ 7 := fun v hv => by
    by_contra h8; push Not at h8
    have hvT : v ∈ T := by
      by_cases hv1 : v ∈ b₁
      · exact mem_union_right _ (mem_filter.mpr ⟨hv1, by omega⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv1⟩, by omega⟩)
    exact hv (mem_filter.mpr ⟨hvT, by omega⟩)
  have hOutT_sub : OutT ⊆ Finset.univ \ (b₁ ∪ b₂) := fun v hv => by
    have hd4_0 := (mem_filter.mp hv).2.2
    have h4 := k7_d4_eq_ite L b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
    refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
    rcases mem_union.mp hu with h1 | h2
    · rw [if_pos h1] at h4; dsimp only [d4] at hd4_0; omega
    · rw [if_pos h2] at h4; dsimp only [d4] at hd4_0; omega
  have hdot : ∀ (a : List ℕ) (hlen : a.length ≤ 11) (f : Fin 13 → ℕ),
      (∀ v ∈ T, a.getD (vType v).1 0 = f v) → dotNat a n = ∑ v ∈ T, f v := fun a hlen f hf => by
    rw [dotNat_eq_sum_T a hlen T vType n hn_cnt]; exact sum_congr rfl hf
  have hT7 : dotNat (k7VecT7 2) n = S7.card := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v then 1 else 0) (fun v hv => by rw [k2_t7_getD _ (vType v).2, (hvT_spec v hv).1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hD3_7 : dotNat (k7VecD3_7 2) n = ∑ v ∈ S7, d3 v := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v then d3 v else 0) (fun v hv => by rw [k2_d37_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.1])]
    rw [← sum_filter]
  have hD4_7 : dotNat (k7VecD4_7 2) n = ∑ v ∈ S7, d4 v := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v then d4 v else 0) (fun v hv => by rw [k2_d47_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter]
  have hT8 : dotNat (k7VecT8 2) n = S8.card := by
    rw [hdot _ (by decide) (fun v => if 8 ≤ d2 v then 1 else 0) (fun v hv => by rw [k2_t8_getD _ (vType v).2, (hvT_spec v hv).1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hD3_8 : dotNat (k7VecD3_8 2) n = ∑ v ∈ S8, d3 v := by
    rw [hdot _ (by decide) (fun v => if 8 ≤ d2 v then d3 v else 0) (fun v hv => by rw [k2_d38_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.1])]
    rw [← sum_filter]
  have hD4_8 : dotNat (k7VecD4_8 2) n = ∑ v ∈ S8, d4 v := by
    rw [hdot _ (by decide) (fun v => if 8 ≤ d2 v then d4 v else 0) (fun v hv => by rw [k2_d48_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter]
  have hOT : dotNat (k7VecOutT 2) n = OutT.card := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v ∧ d4 v = 0 then 1 else 0) (fun v hv => by rw [k2_ot_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hO3 : dotNat (k7VecOut3 2) n = ∑ v ∈ OutT, d3 v := by
    rw [hdot _ (by decide) (fun v => if 7 ≤ d2 v ∧ d4 v = 0 then d3 v else 0) (fun v hv => by rw [k2_o3_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.1, (hvT_spec v hv).2.2.1])]
    rw [← sum_filter]
  have hpen_helper : ∀ (S : Block13) (p0 p1 : List ℕ)
      (hp0 : dotNat p0 n = (b₁ ∩ S).card) (hp1 : dotNat p1 n = (b₂ ∩ S).card) (k1 k2 : ℕ),
      dotNat (nVecAdd (nVecScale (Nat.mul 2 k1) p0) (nVecScale (Nat.mul 2 k2) p1)) n ≤
        (∑ b ∈ L3, (b ∩ S).card * ((b ∩ S).card - 1)) +
        Nat.add (Nat.mul k1 (Nat.add k1 1)) (Nat.mul k2 (Nat.add k2 1)) := by
    intro S p0 p1 hp0 hp1 k1 k2
    have ht1 := nat_quad_tangent (b₁ ∩ S).card k1
    have ht2 := nat_quad_tangent (b₂ ∩ S).card k2
    have hpr := k7_pen_lb_pair L b₁ b₂ hb1L hb2L hb12 hb1c hb2c S
    rw [dotNat_add, dotNat_scale, dotNat_scale, hp0, hp1]
    dsimp only [L3] at hpr ⊢
    change 2 * k1 * (b₁ ∩ S).card + 2 * k2 * (b₂ ∩ S).card ≤ _ + (k1 * (k1 + 1) + k2 * (k2 + 1))
    omega
  have hp0_7 : dotNat [0,0,0,0,0,0,0,0,1,1,0] n = (b₁ ∩ S7).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₁ ∧ 7 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k2_p07_getD _ (vType v).2, (hvT_spec v hv).1, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ b₁ <;> simp [h])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v
    simp only [S7, mem_inter, mem_filter]
    exact ⟨fun ⟨hvT, h1, h7⟩ => ⟨h1, hvT, h7⟩, fun ⟨h1, hvT, h7⟩ => ⟨hvT, h1, h7⟩⟩
  have hp1_7 : dotNat [0,0,0,1,1,0,0,1,0,0,0] n = (b₂ ∩ S7).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₂ ∧ 7 ≤ d2 v then 1 else 0) (fun v hv => by
      simp only [k2_p17_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.2.2.2.1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v
    simp only [S7, mem_inter, mem_filter]
    exact ⟨fun ⟨hvT, h2, h7⟩ => ⟨h2, hvT, h7⟩, fun ⟨h2, hvT, h7⟩ => ⟨hvT, h2, h7⟩⟩
  have hp0_8 : dotNat [0,0,0,0,0,0,0,0,1,0,0] n = (b₁ ∩ S8).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₁ ∧ 8 ≤ d2 v then 1 else 0) (fun v hv => by
      rw [k2_p08_getD _ (vType v).2, (hvT_spec v hv).1, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ b₁ <;> simp [h])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v
    simp only [S8, mem_inter, mem_filter]
    exact ⟨fun ⟨hvT, h1, h8⟩ => ⟨h1, hvT, h8⟩, fun ⟨h1, hvT, h8⟩ => ⟨hvT, h1, h8⟩⟩
  have hp1_8 : dotNat [0,0,0,1,1,0,0,0,0,0,0] n = (b₂ ∩ S8).card := by
    rw [hdot _ (by decide) (fun v => if v ∈ b₂ ∧ 8 ≤ d2 v then 1 else 0) (fun v hv => by
      simp only [k2_p18_getD _ (vType v).2, (hvT_spec v hv).1, (hvT_spec v hv).2.2.2.2.2.1])]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v
    simp only [S8, mem_inter, mem_filter]
    exact ⟨fun ⟨hvT, h2, h8⟩ => ⟨h2, hvT, h8⟩, fun ⟨h2, hvT, h8⟩ => ⟨hvT, h2, h8⟩⟩
  obtain ⟨hQuad, hCommon⟩ := k7_quad_common_of_sets L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hle5
    c3 hc3 hle2 c_last cAct hcAct_inj hcAct_ne b₁ hb1L3 2 L3n 6 minOutD3 n hL3_eq
    (by split_ifs <;> omega) hminOut S7 S8 OutT hS7_d2 hS8_d2 hOutT_sub hT7 hD3_7 hD4_7 hT8 hD3_8 hD4_8 hOT hO3
    (fun k1 k2 _ => hpen_helper S7 _ _ hp0_7 hp1_7 k1 k2)
    (fun k1 k2 _ => hpen_helper S8 _ _ hp0_8 hp1_8 k1 k2)
  have hcap_b2 := hcap1
  have ho9_le : n 3 + n 4 ≤ cap1 := by
    have hsub : T.filter (fun v => (vType v).1 = 3 ∨ (vType v).1 = 4) ⊆ b₂.filter fun v => d3 v = 1 := fun v hv => by
      have hvT := (mem_filter.mp hv).1; have h34 := (mem_filter.mp hv).2
      have hd3v := (hvT_spec v hvT).2.1; have hb2m := (hvT_spec v hvT).2.2.2.2.2.1
      exact mem_filter.mpr ⟨hb2m.mpr (by rcases h34 with h | h <;> simp [h]),
        by rcases h34 with h | h <;> rw [h] at hd3v <;> exact hd3v⟩
    have hdisj34 : Disjoint (T.filter fun v => vType v = ⟨3, by omega⟩) (T.filter fun v => vType v = ⟨4, by omega⟩) :=
      disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; simp at this
    have hu34 : (T.filter fun v => vType v = ⟨3, by omega⟩) ∪ (T.filter fun v => vType v = ⟨4, by omega⟩) =
        T.filter (fun v => (vType v).1 = 3 ∨ (vType v).1 = 4) := by
      ext v; simp only [mem_union, mem_filter]; constructor
      · rintro (⟨h, e⟩ | ⟨h, e⟩); exact ⟨h, Or.inl (congrArg Fin.val e)⟩; exact ⟨h, Or.inr (congrArg Fin.val e)⟩
      · rintro ⟨h, e | e⟩; exact Or.inl ⟨h, Fin.ext e⟩; exact Or.inr ⟨h, Fin.ext e⟩
    have hc1' := card_le_card hsub
    rw [← hu34, card_union_of_disjoint hdisj34, hn_cnt ⟨3, by omega⟩, hn_cnt ⟨4, by omega⟩] at hc1'
    have heq2 : (b₂.filter fun v => d3 v = 1) = (b₂.filter fun v => ((L.filter fun b => 3 ≤ b.card).filter fun x => v ∈ x).card = 1) := by ext v; simp [d3, L3]
    rw [heq2] at hc1'; dsimp only at hc1'; omega
  have hb2_le4 : n 3 + n 4 + n 7 ≤ 4 := by
    have h1 := hp1_7; simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at h1
    have h2 : (b₂ ∩ S7).card ≤ 4 := (card_le_card inter_subset_left).trans_eq hb2c
    omega
  have hsl_le4 : n 8 + n 9 + n 10 ≤ 4 := by
    have hsum : dotNat [0,0,0,0,0,0,0,0,1,1,1] n ≤ 4 := by
      rw [hdot _ (by decide) (fun v => if v ∈ b₁ then 1 else 0) (fun v hv => by
        rw [k2_slc_getD _ (vType v).2, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ b₁ <;> simp [h])]
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      exact (card_le_card fun v hv => (mem_filter.mp hv).2).trans_eq hb1c
    simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hsum; omega
  have hsl6_le1 : n 10 ≤ 1 := by
    rw [← hn_cnt ⟨10, by omega⟩]
    have hsub : T.filter (fun v => vType v = ⟨10, by omega⟩) ⊆ b₁ ∩ b₂ := fun v hv => by
      have hvT := (mem_filter.mp hv).1; have h10 := (mem_filter.mp hv).2
      have hsl := (hvT_spec v hvT).2.2.2.1; have hb2m := (hvT_spec v hvT).2.2.2.2.2.1
      have hv1 : v ∈ b₁ := by by_contra h; rw [if_neg h, h10] at hsl; simp [k7TInSl] at hsl
      exact mem_inter.mpr ⟨hv1, hb2m.mpr (Or.inr (Or.inr (Or.inr (congrArg Fin.val h10))))⟩
    exact (card_le_card hsub).trans (hlin b₁ hb1L b₂ hb2L hb12)
  have hsl_w : 4 * n 8 + 3 * n 9 + 3 * n 10 + reqSl ≤ 16 := by
    have hsl := k7_sl_weight_bound (L3 := L3) (fun a ha b hb hab => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      hle5 b₁ hb1L3 reqSl hreqSl
    rw [hb1c] at hsl
    have hsum_le : dotNat [0,0,0,0,0,0,0,0,4,3,3] n ≤ ∑ v ∈ b₁, (5 - d3 v) := by
      rw [hdot _ (by decide) (fun v => if v ∈ b₁ then 5 - d3 v else 0) (fun v hv => by
        rw [k2_slw_getD _ (vType v).2, (hvT_spec v hv).2.1, ← (hvT_spec v hv).2.2.2.1]; by_cases h : v ∈ b₁ <;> simp [h])]
      rw [← sum_filter]; exact sum_le_sum_of_subset (fun v hv => (mem_filter.mp hv).2)
    simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hsum_le; dsimp only [d3] at hsum_le; omega
  have hLinOk_gen : ∀ (hs : Bool),
      LinOk 11 (k7BaseRows 2 L3n 6 minOutD3 cap1 0 reqSl false sc_i hs (if hs then n 1 else 0) (if hs then n 8 else 0) (if hs then n 9 else 0)) n := by
    intro hs r hr
    dsimp only [k7BaseRows] at hr
    have h22 : Nat.beq 2 2 = true := rfl
    have h20 : Nat.beq 2 0 = false := rfl
    have h21 : Nat.beq 2 1 = false := rfl
    rw [h22, h20, h21] at hr
    simp only [Bool.false_eq_true, Bool.or_true, ↓reduceIte] at hr
    rcases List.mem_append.mp hr with hr123 | hrSp
    · rcases List.mem_append.mp hr123 with hr12 | hrSc
      · rcases List.mem_append.mp hr12 with hrC | hrK
        · exact hCommon r hrC
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrK
          rcases hrK with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨by simp, by simp, by simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero]; omega⟩
      · have hn_s : ∀ (t0 sc0 : ℕ) (ht0 : t0 < 11),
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
          (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.1)
          (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := hsc0 h; dsimp only [d2] at this ⊢; omega⟩), by
            dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_pos (hsc0 h)]⟩)
        have hn2 : n 2 = if Nat.beq sc_i 1 then 1 else 0 := hn_s 2 1 (by omega)
          (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.1)
          (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc1 h).1; dsimp only [d2] at this ⊢; omega⟩), by
            dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc1 h).1; dsimp only [d2] at this ⊢; omega), if_pos (hsc1 h).1, if_pos rfl]⟩)
        have hn4 : n 4 = if Nat.beq sc_i 2 then 1 else 0 := hn_s 4 2 (by omega)
          (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.2.1)
          (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc2 h).1; dsimp only [d2] at this ⊢; omega⟩), by
            dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc2 h).1; dsimp only [d2] at this ⊢; omega),
              if_neg (by have := (hsc2 h).1; dsimp only [d2] at this ⊢; omega), if_pos (hsc2 h).1, if_pos rfl]⟩)
        have hn6 : n 6 = if Nat.beq sc_i 3 then 1 else 0 := hn_s 6 3 (by omega)
          (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.2.2)
          (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega⟩), by
            dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega),
              if_neg (by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega), if_neg (by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega), if_pos (hsc3 h).1, if_pos rfl]⟩)
        have hn_zero_ge : ∀ (t0 d0 : ℕ) (ht0 : t0 < 11), (∀ v ∈ Finset.univ \ b₁, d2 v < d0) →
            (∀ v ∈ T, (vType v).1 = t0 → v ∉ b₁ ∧ d2 v = d0) → n t0 = 0 := fun t0 d0 ht0 hlt hprop => by
          rw [← hn_cnt ⟨t0, ht0⟩]; refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
          obtain ⟨hn1, hd2e⟩ := hprop v (mem_filter.mp hv).1 (congrArg Fin.val (mem_filter.mp hv).2)
          have := hlt v (mem_sdiff.mpr ⟨mem_univ _, hn1⟩); omega
        simp only [List.mem_append] at hrSc
        rcases hrSc with (((((h | h) | h) | h) | h) | h) | h
        · exact k7_fix_row_ok n 0 _ (by omega) hn0 r h
        · exact k7_fix_row_ok n 2 _ (by omega) hn2 r h
        · exact k7_fix_row_ok n 4 _ (by omega) hn4 r h
        · exact k7_fix_row_ok n 6 _ (by omega) hn6 r h
        · by_cases hle : Nat.ble 2 sc_i = true
          · rw [if_pos hle] at h; have h2le := Nat.le_of_ble_eq_true hle
            refine k7_fix_row_ok n 1 0 (by omega) (hn_zero_ge 1 10 (by omega) (fun v hv => by
              rcases (show sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h' | h' | h'
              · have := (hsc2 h').2.1 v hv; dsimp only [d2] at this ⊢; omega
              · have := (hsc3 h').2 v hv; dsimp only [d2] at this ⊢; omega
              · have := hsc4 h' v hv; dsimp only [d2] at this ⊢; omega)
              (fun v hvT h1 => ⟨by by_contra hv1; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hv1, h1] at this; simp [k7TInSl] at this,
                by have := (hvT_spec v hvT).1; rw [h1] at this; exact this⟩)) r h
          · rw [if_neg hle] at h; simp at h
        · by_cases hle : Nat.ble 3 sc_i = true
          · rw [if_pos hle] at h; have h3le := Nat.le_of_ble_eq_true hle
            refine k7_fix_row_ok n 3 0 (by omega) (hn_zero_ge 3 9 (by omega) (fun v hv => by
              rcases (show sc_i = 3 ∨ sc_i = 4 by omega) with h' | h'
              · have := (hsc3 h').2 v hv; dsimp only [d2] at this ⊢; omega
              · have := hsc4 h' v hv; dsimp only [d2] at this ⊢; omega)
              (fun v hvT h3 => ⟨by by_contra hv1; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hv1, h3] at this; simp [k7TInSl] at this,
                by have := (hvT_spec v hvT).1; rw [h3] at this; exact this⟩)) r h
          · rw [if_neg hle] at h; simp at h
        · by_cases hle : Nat.ble 4 sc_i = true
          · rw [if_pos hle] at h; have h4le := Nat.le_of_ble_eq_true hle
            refine k7_fix_row_ok n 5 0 (by omega) (hn_zero_ge 5 8 (by omega) (fun v hv => by have := hsc4 (by omega) v hv; dsimp only [d2] at this ⊢; omega)
              (fun v hvT h5 => ⟨by by_contra hv1; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos hv1, h5] at this; simp [k7TInSl] at this,
                by have := (hvT_spec v hvT).1; rw [h5] at this; exact this⟩)) r h
          · rw [if_neg hle] at h; simp at h
    · cases hs
      · simp at hrSp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true, List.mem_append] at hrSp
        rcases hrSp with h | (h | h)
        · exact k7_fix_row_ok n 1 (n 1) (by omega) rfl r h
        · exact k7_fix_row_ok n 8 (n 8) (by omega) rfl r h
        · exact k7_fix_row_ok n 9 (n 9) (by omega) rfl r h
  have hsc_lt : sc_i < scMax := by
    rcases hscMax_ok with rfl | ⟨rfl, hL39⟩
    · omega
    · by_contra hge4
      have hsc4_eq : sc_i = 4 := by omega
      have hzero : ∀ t0 : ℕ, t0 < 7 → n t0 = 0 := fun t0 ht0 => by
        rw [← hn_cnt ⟨t0, by omega⟩]; refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
        have hvT := (mem_filter.mp hv).1; have htv := congrArg Fin.val (mem_filter.mp hv).2
        have hv1 : v ∉ b₁ := by intro h; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos h, htv] at this; interval_cases t0 <;> simp [k7TInSl] at this
        have hle7 := hsc4 hsc4_eq v (mem_sdiff.mpr ⟨mem_univ _, hv1⟩); dsimp only at hle7
        have hd2v := (hvT_spec v hvT).1; rw [htv] at hd2v; dsimp only [d2] at hd2v; have hk : 8 ≤ k7TD2 2 t0 := by interval_cases t0 <;> decide
        omega
      have hn0 := hzero 0 (by omega); have hn1 := hzero 1 (by omega); have hn2 := hzero 2 (by omega)
      have hn3 := hzero 3 (by omega); have hn4 := hzero 4 (by omega); have hn5 := hzero 5 (by omega); have hn6 := hzero 6 (by omega)
      have hrow3 := (hCommon ⟨nVecAdd (nVecScale 2 (k7VecD3_7 2)) (k7VecD4_7 2), nVecScale 6 (k7VecT7 2), Nat.mul 6 L3n, 66⟩ (by simp)).2.2
      have h20 : Nat.beq 2 0 = false := rfl; have h21 : Nat.beq 2 1 = false := rfl
      dsimp only [k7VecD3_7, k7VecD4_7, k7VecT7] at hrow3; rw [h20, h21] at hrow3
      simp only [Bool.false_eq_true, ↓reduceIte, nVecAdd, nVecScale, dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hrow3
      omega
  by_cases hsk : skip sc_i (n 1) (n 8) (n 9) = true
  · exact hspecial s sc_i T vType n (mem_sdiff.mp hsU).2 hsc_lt hsk hn_cnt
      (fun v hv => ⟨(hvT_spec v hv).1, (hvT_spec v hv).2.1, (hvT_spec v hv).2.2.2.1⟩)
      (fun v hv1 hvT => by by_contra h7; exact hvT (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv1⟩, by dsimp only [d2]; omega⟩)))
      (fun v hv1 hvT => by by_contra h6; exact hvT (mem_union_right _ (mem_filter.mpr ⟨hv1, by dsimp only [d2]; omega⟩)))
      (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.1)
      (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.1)
      (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.2.1)
      (fun v hv => (hvT_spec v hv).2.2.2.2.2.2.2.2.2)
      (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc1 h).1; dsimp only [d2] at this ⊢; omega⟩), by
        dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc1 h).1; dsimp only [d2] at this ⊢; omega), if_pos (hsc1 h).1, if_pos rfl],
        fun v hv1 => (hsc1 h).2 v (mem_sdiff.mpr ⟨mem_univ _, hv1⟩)⟩)
      (fun h => ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega⟩), by
        dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega),
          if_neg (by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega), if_neg (by have := (hsc3 h).1; dsimp only [d2] at this ⊢; omega), if_pos (hsc3 h).1, if_pos rfl],
        fun v hv1 => (hsc3 h).2 v (mem_sdiff.mpr ⟨mem_univ _, hv1⟩)⟩)
      hQuad (hLinOk_gen false)
  · have hnskip : skip sc_i (n 1) (n 8) (n 9) = false := by cases h : skip sc_i (n 1) (n 8) (n 9); rfl; exact absurd h hsk
    have hk1_lt : n 1 < if Nat.ble 2 sc_i then 1 else 6 := by
      by_cases h2 : Nat.ble 2 sc_i = true
      · rw [if_pos h2]; have h2le := Nat.le_of_ble_eq_true h2
        have hn10 : n 1 = 0 := by
          rw [← hn_cnt ⟨1, by omega⟩]; refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
          have hvT := (mem_filter.mp hv).1; have hv1e := congrArg Fin.val (mem_filter.mp hv).2
          have hv1 : v ∉ b₁ := by intro h; have := (hvT_spec v hvT).2.2.2.1; rw [if_pos h, hv1e] at this; simp [k7TInSl] at this
          have hd2 := (hvT_spec v hvT).1; rw [hv1e] at hd2; dsimp only [d2] at hd2; change _ = 10 at hd2
          rcases (show sc_i = 2 ∨ sc_i = 3 ∨ sc_i = 4 by omega) with h' | h' | h'
          · have := (hsc2 h').2.1 v (mem_sdiff.mpr ⟨mem_univ _, hv1⟩); dsimp only [d2] at this ⊢; omega
          · have := (hsc3 h').2 v (mem_sdiff.mpr ⟨mem_univ _, hv1⟩); dsimp only [d2] at this ⊢; omega
          · have := hsc4 h' v (mem_sdiff.mpr ⟨mem_univ _, hv1⟩); dsimp only [d2] at this ⊢; omega
        omega
      · rw [if_neg h2]
        have hOT_le := hQuad.houtT_le
        have h20 : Nat.beq 2 0 = false := rfl; have h21 : Nat.beq 2 1 = false := rfl
        dsimp only [k7VecOutT] at hOT_le; rw [h20, h21] at hOT_le
        simp only [Bool.false_eq_true, ↓reduceIte, dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hOT_le
        have hs_in_out : n 0 + n 2 ≥ 1 := by
          have h01 : sc_i = 0 ∨ sc_i = 1 := by
            cases hb : Nat.ble 2 sc_i
            · have : ¬ 2 ≤ sc_i := fun h => by rw [(Iff.of_eq Nat.ble_eq).mpr h] at hb; exact Bool.noConfusion hb
              omega
            · exact absurd hb h2
          rcases h01 with h0 | h1
          · have : s ∈ T.filter fun v => vType v = ⟨0, by omega⟩ :=
              mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := hsc0 h0; dsimp only [d2] at this ⊢; omega⟩),
                Fin.ext (by dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_pos (hsc0 h0)])⟩
            have := card_pos.mpr ⟨s, this⟩; rw [hn_cnt ⟨0, by omega⟩] at this; dsimp only at this; omega
          · have : s ∈ T.filter fun v => vType v = ⟨2, by omega⟩ :=
              mem_filter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hsU, by have := (hsc1 h1).1; dsimp only [d2] at this ⊢; omega⟩),
                Fin.ext (by dsimp only [vType, d2]; rw [if_neg (mem_sdiff.mp hsU).2, if_neg (by have := (hsc1 h1).1; dsimp only [d2] at this ⊢; omega), if_pos (hsc1 h1).1, if_pos rfl])⟩
            have := card_pos.mpr ⟨s, this⟩; rw [hn_cnt ⟨2, by omega⟩] at this; dsimp only at this; omega
        omega
    have hbox : (Nat.ble (4 * n 8 + 3 * n 9) (16 - reqSl) && Nat.ble (n 8 + n 9) 4 && (Nat.beq 2 2 || !Nat.beq sc_i 1 || Nat.ble (n 1 + 1 + n 8 + n 9) 6)) = true := by
      have h22 : Nat.beq 2 2 = true := rfl; rw [h22]; simp only [Bool.and_eq_true, Bool.true_or, and_true]
      exact ⟨(Iff.of_eq Nat.ble_eq).mpr (by omega), (Iff.of_eq Nat.ble_eq).mpr (by omega)⟩
    obtain ⟨htid_lt, hmeta_sc, hmeta_rest⟩ := k7CheckGetTid_sound 2 6 cap1 0 reqSl false scMax skip nCells getTid cmeta
      htid sc_i (n 1) (n 8) (n 9) hsc_lt hk1_lt (by omega) (by omega) hbox hnskip
    set tid := getTid sc_i (n 1) (n 8) (n 9)
    have hmon_t := (allN_true_iff _ _).mp hmon tid htid_lt
    have hdem_t := (allN_true_iff _ _).mp hdem tid htid_lt
    have hcap_t := (allN_true_iff _ _).mp hcap tid htid_lt
    have hLin_t : LinOk 11 (k7BaseRows 2 L3n 6 minOutD3 cap1 0 reqSl false (cmeta tid).1 (cmeta tid).2.1
        (cmeta tid).2.2.1 (cmeta tid).2.2.2.1 (cmeta tid).2.2.2.2) n := by
      rcases hmeta_rest with ⟨hhs, ha, hb, hc⟩ | ⟨hhs, ha, hb, hc⟩
      · rw [hmeta_sc, hhs, ha, hb, hc]; exact hLinOk_gen false
      · rw [hmeta_sc, hhs, ha, hb, hc]; exact hLinOk_gen true
    refine k7_close_of_capcert L hsize hlin hcov hb4 hInd3Free hno6 c3 hc3 c_last hc_last_1
      cAct hcAct_inj hcAct_ne k4Mask hk4f hk4 2 L3n 6 minOutD3 cap1 0 reqSl cb1 99 (tbl tid).1 false
      (cmeta tid).1 (cmeta tid).2.1 (cmeta tid).2.2.1 (cmeta tid).2.2.2.1 (cmeta tid).2.2.2.2
      w (tbl tid).2 (cert tid) n hw hmon_t hcap_t hLin_t hQuad
      s hs_not_last T need vType ?_ ?_ ?_ ?_ hn_cnt ?_ ?_ ?_
    · dsimp only [need, d2]; rw [if_neg (mem_sdiff.mp hsU).2]; split_ifs with h7 hsc
      · omega
      · have h4 : sc_i = 4 := by omega
        have := hsc4 h4 s hsU; dsimp only at this ⊢; omega
      · omega
    · intro v hvs; dsimp only [need, d2]; split_ifs <;> omega
    · intro v hv; rw [hSuppBl] at hv; dsimp only [need, d2]; rw [if_pos hv]; split_ifs <;> omega
    · intro v hvT; dsimp only [need]
      by_cases hv1 : v ∈ b₁
      · rw [if_pos hv1, if_neg (fun h6 => hvT (mem_union_right _ (mem_filter.mpr ⟨hv1, h6⟩)))]
      · rw [if_neg hv1, if_neg (fun h7 => hvT (mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv1⟩, h7⟩)))]
    · intro i
      have hsub : T.filter (fun v => k7IsOut 2 (vType v).1 = true ∧ v ∉ colorSupp c3 (cAct i)) ⊆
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
      obtain ⟨hicb, hdisj⟩ := k2_cb_props cb1 (vType v).1 i.1 (vType v).2 hcb
      have hv2 : v ∈ b₂ := (hvT_spec v hvT).2.2.2.2.2.1.mpr hdisj
      rw [show i = ⟨cb1, hcb1⟩ from Fin.ext hicb]; simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]
      exact ⟨⟨b₂, hb2L3⟩, hc2', hv2⟩
    · intro v hvT
      obtain ⟨h2, h3, h4, hsl, hnd, hb2m, _⟩ := hvT_spec v hvT
      refine ⟨h2, h3, hSuppBl.symm ▸ hsl, hnd, ?_⟩
      exact k7_forb_dem_of_checkDem (L3 := L3) (fun b hb => (mem_filter.mp hb).2)
        b₁ b₂ hb1c hb2c (fun b hb => hb3 b (mem_filter.mp hb).1) c3 hc3 hle2 c_last cAct hcAct_inj hcAct_ne
        2 (tbl tid).1 cb1 99 w k4Mask (tbl tid).2 hw hdem_t
        (fun h => by omega)
        ⟨fun h => by omega, fun h => by omega, fun _ => ⟨hcb1, hb2L3, hc2'⟩⟩
        (fun h => by omega) (fun _ => ⟨hb1L3, hc1'⟩) v (vType v) h3 (hSuppBl.symm ▸ hsl)
        (by
          have hfk := k2_fk_props (vType v).1 (vType v).2
          refine ⟨fun h => by
                    have hnot2 : v ∉ b₂ := fun h2' => hfk.1 (Or.inl h) (hb2m.mp h2')
                    by_cases hv1 : v ∈ b₁; exact Or.inr ⟨rfl, hv1, hnot2⟩; exact Or.inl ⟨hv1, hnot2⟩,
                  fun h => by
                    have hnot2 : v ∉ b₂ := fun h2' => hfk.1 (Or.inr h) (hb2m.mp h2')
                    by_cases hv1 : v ∈ b₁; exact Or.inr ⟨rfl, hv1, hnot2⟩; exact Or.inl ⟨hv1, hnot2⟩,
                  fun h => by
                    obtain ⟨hsl0, hnotd⟩ := hfk.2.1 h
                    have hnot1 : v ∉ b₁ := fun hv1 => by rw [if_pos hv1, hsl0] at hsl; omega
                    exact ⟨hnot1, fun h2' => hnotd (hb2m.mp h2')⟩,
                  fun h => Or.inr ⟨rfl, hb2m.mpr (hfk.2.2.1 h)⟩,
                  fun h => by
                    obtain ⟨hsl0, hd⟩ := hfk.2.2.2.1 h
                    have hnot1 : v ∉ b₁ := fun hv1 => by rw [if_pos hv1, hsl0] at hsl; omega
                    exact Or.inr ⟨rfl, hb2m.mpr hd, hnot1⟩,
                  fun h => absurd h hfk.2.2.2.2.1, fun h => absurd h hfk.2.2.2.2.2.1,
                  fun h => absurd h hfk.2.2.2.2.2.2.1, fun h => absurd h hfk.2.2.2.2.2.2.2⟩)

private lemma k7_t2_d2_1 : k7TD2 2 1 = 10 := rfl

private lemma k7_t2_d3_1 : k7TD3 2 1 = 1 := rfl

private lemma k7_t2_sl_1 : k7TInSl 2 1 = 0 := rfl

private lemma k7_t2_d2_2 : k7TD2 2 2 = 10 := rfl

private lemma k7_t2_d3_2 : k7TD3 2 2 = 1 := rfl

private lemma k7_t2_sl_2 : k7TInSl 2 2 = 0 := rfl

private lemma k7_t2_d2_5 : k7TD2 2 5 = 8 := rfl

private lemma k7_t2_d3_5 : k7TD3 2 5 = 2 := rfl

private lemma k7_t2_sl_5 : k7TInSl 2 5 = 0 := rfl

private lemma k7_t2_d2_6 : k7TD2 2 6 = 8 := rfl

private lemma k7_t2_d3_6 : k7TD3 2 6 = 2 := rfl

private lemma k7_t2_sl_6 : k7TInSl 2 6 = 0 := rfl

private lemma k7_t2_d2_7 : k7TD2 2 7 = 7 := rfl

private lemma k7_t2_d3_7 : k7TD3 2 7 = 2 := rfl

private lemma k7_t2_sl_7 : k7TInSl 2 7 = 0 := rfl

private lemma k7_t2_d2_8 : k7TD2 2 8 = 9 := rfl

private lemma k7_t2_d3_8 : k7TD3 2 8 = 1 := rfl

private lemma k7_t2_sl_8 : k7TInSl 2 8 = 1 := rfl

private lemma k7_t2_d2_9 : k7TD2 2 9 = 7 := rfl

private lemma k7_t2_d3_9 : k7TD3 2 9 = 2 := rfl

private lemma k7_t2_sl_9 : k7TInSl 2 9 = 1 := rfl

private lemma k7_t2_d2_10 : k7TD2 2 10 = 6 := rfl

private lemma k7_t2_d3_10 : k7TD3 2 10 = 2 := rfl

private lemma k7_t2_sl_10 : k7TInSl 2 10 = 1 := rfl

private lemma k7_sp_cap_of_dual (L : Finset Block13)
    (c3 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 7)
    (c_last : Fin 7) (cAct : Fin 6 → Fin 7)
    (w : ℕ → ℕ) (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (hw_ge1 : ∀ i : Fin 6, 1 ≤ w i.1)
    (m D : ℕ) (isOut : ℕ → Bool) (cbCond : ℕ → ℕ → Bool) (M : ℕ → ℕ → ℕ → ℕ)
    (hmon : k7CheckMonLeD m D M = true)
    (T : Block13) (need : Fin 13 → ℕ) (spType : Fin 13 → Fin m) (cnt : ℕ → ℕ)
    (hcnt : ∀ t : Fin m, (T.filter fun v => spType v = t).card ≤ cnt t.1)
    (hOutCap : ∀ i : Fin 6, (T.filter fun v => isOut (spType v).1 = true ∧ v ∉ colorSupp c3 (cAct i)).card ≤ 6 - k7K3 (w i.1))
    (hcb : ∀ v ∈ T, ∀ i : Fin 6, cbCond i.1 (spType v).1 = true → v ∈ colorSupp c3 (cAct i))
    (hDual : ∀ c < 6, ∀ b0 < (13 - w c) - 1,
      k7DualOkFast m isOut (fun t => if cbCond c t then 0 else M t c (b0 + 1)) cnt (13 - w c) (6 - k7K3 (w c)) (D * (b0 + 1)) = true) :
    let x (v : Fin 13) (i : Fin 6) : ℕ :=
      if v ∈ T ∧ v ∉ colorSupp c3 (cAct i) then
        M (spType v).1 i.1 (min 12 (k7Score L c3 c_last cAct (fun _ => false) need v i))
      else 0
    ∀ i : Fin 6, ∀ b : ℕ,
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b), x v i ≤ b * D := by
  intro x i b
  obtain ⟨_, hM0, hMmon, hMleD⟩ := k7CheckMonLeD_sound m D M hmon
  by_cases hb0 : b = 0
  · subst hb0
    have hz : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
        v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ 0), x v i = 0 := by
      refine sum_eq_zero fun v hv => ?_
      have hsc0 : k7Score L c3 c_last cAct (fun _ => false) need v i = 0 := by have := (mem_filter.mp hv).2.2; omega
      dsimp only [x]; split_ifs with h
      · rw [hsc0, min_eq_right (by omega)]; exact hM0 _ (spType v).2 _ i.2
      · rfl
    rw [hz]; exact Nat.zero_le _
  · by_cases hbig : 13 - w i.1 ≤ b
    · calc ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
            v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b), x v i
          ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin 13 =>
            v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b), D :=
            sum_le_sum fun v _ => by dsimp only [x]; split_ifs; exact hMleD _ (spType v).2 _ i.2 _ (min_le_left _ _); exact Nat.zero_le _
        _ = (Finset.univ.filter fun v : Fin 13 =>
            v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b).card * D := by rw [sum_const, smul_eq_mul]
        _ ≤ (Finset.univ \ colorSupp c3 (cAct i)).card * D :=
            Nat.mul_le_mul_right D (card_le_card fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩)
        _ ≤ b * D := by
            rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin, hw i]
            exact Nat.mul_le_mul_right D hbig
    · have hb_ge1 : 1 ≤ b := by omega
      have hb_lt : b < 13 - w i.1 := by omega
      have hb_le12 : b ≤ 12 := by have := hw_ge1 i; omega
      let S : Block13 := T.filter fun v => v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b
      have hsum_eq : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 =>
          v ∉ colorSupp c3 (cAct i) ∧ k7Score L c3 c_last cAct (fun _ => false) need v i ≤ b), x v i = ∑ v ∈ S, x v i := by
        refine (sum_subset (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩) (fun v hv hvS => ?_)).symm
        have hvT : v ∉ T := fun h => hvS (mem_filter.mpr ⟨h, (mem_filter.mp hv).2⟩)
        dsimp only [x]; rw [if_neg (fun h => hvT h.1)]
      rw [hsum_eq]
      have hterm : ∑ v ∈ S, x v i ≤ ∑ v ∈ S, (if cbCond i.1 (spType v).1 then 0 else M (spType v).1 i.1 b) := by
        refine sum_le_sum fun v hv => ?_
        have hm := mem_filter.mp hv
        have hcb_f : cbCond i.1 (spType v).1 = false := by
          cases h : cbCond i.1 (spType v).1; rfl; exact absurd (hcb v hm.1 i h) hm.2.1
        rw [hcb_f, if_neg Bool.false_ne_true]
        dsimp only [x]; rw [if_pos ⟨hm.1, hm.2.1⟩]
        exact hMmon _ (spType v).2 _ i.2 _ _ ((min_le_right _ _).trans hm.2.2) hb_le12
      have hScard : S.card ≤ 13 - w i.1 := by
        have hsub : S ⊆ Finset.univ \ colorSupp c3 (cAct i) := fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
        exact (card_le_card hsub).trans_eq (by rw [card_sdiff, inter_eq_left.mpr (subset_univ _), card_univ, Fintype.card_fin, hw i])
      have hSout : (S.filter fun v => isOut (spType v).1 = true).card ≤ 6 - k7K3 (w i.1) :=
        (card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2,
          (mem_filter.mp (mem_filter.mp hv).1).2.1⟩).trans (hOutCap i)
      have hScnt : ∀ t : Fin m, (S.filter fun v => spType v = t).card ≤ cnt t.1 := fun t =>
        (card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩).trans (hcnt t)
      have hdual := hDual i.1 i.2 (b - 1) (by omega)
      rw [show b - 1 + 1 = b by omega] at hdual
      exact (hterm.trans (k7DualOkFast_sound m isOut _ cnt (13 - w i.1) (6 - k7K3 (w i.1)) (D * b) hdual S spType hScard hSout hScnt)).trans
        (by rw [mul_comm])

private lemma k7_sp_lin_common (L3n minOutD3 cap1 reqSl sc_i : ℕ) (n : ℕ → ℕ)
    (hLin : LinOk 11 (k7BaseRows 2 L3n 6 minOutD3 cap1 0 reqSl false sc_i false 0 0 0) n) :
    let T7 := dotNat (k7VecT7 2) n; let d3_7 := dotNat (k7VecD3_7 2) n; let d4_7 := dotNat (k7VecD4_7 2) n
    let T8 := dotNat (k7VecT8 2) n; let d3_8 := dotNat (k7VecD3_8 2) n; let d4_8 := dotNat (k7VecD4_8 2) n
    let outT := dotNat (k7VecOutT 2) n; let out3 := dotNat (k7VecOut3 2) n
    (2 * d3_7 + d4_7 + 66 ≤ 6 * T7 + 6 * L3n) ∧
    (5 * T7 + 3 * L3n ≤ d3_7 + 63) ∧
    (T7 ≤ d4_7 + 6) ∧
    (2 * d3_8 + d4_8 + 53 ≤ 5 * T8 + 6 * L3n) ∧
    (5 * T8 + 3 * L3n ≤ d3_8 + 63) ∧
    (T8 ≤ d4_8 + 6) ∧
    (5 * outT + minOutD3 ≤ out3 + 30) := by
  have hmem : ∀ r : NRow, r ∈ [⟨k7VecT7 2, [], 13, 0⟩, ⟨k7VecD3_7 2, [], Nat.add (Nat.mul 3 L3n) 2, 0⟩, ⟨k7VecD4_7 2, [], 8, 0⟩,
      ⟨nVecAdd (nVecScale 2 (k7VecD3_7 2)) (k7VecD4_7 2), nVecScale 6 (k7VecT7 2), Nat.mul 6 L3n, 66⟩,
      ⟨nVecScale 5 (k7VecT7 2), k7VecD3_7 2, 63, Nat.mul 3 L3n⟩,
      ⟨k7VecT7 2, k7VecD4_7 2, 6, 0⟩,
      ⟨nVecAdd (nVecScale 2 (k7VecD3_8 2)) (k7VecD4_8 2), nVecScale 5 (k7VecT8 2), Nat.mul 6 L3n, 53⟩,
      ⟨nVecScale 5 (k7VecT8 2), k7VecD3_8 2, 63, Nat.mul 3 L3n⟩,
      ⟨k7VecT8 2, k7VecD4_8 2, 6, 0⟩,
      ⟨k7VecOutT 2, [], 6, 0⟩,
      ⟨nVecScale 5 (k7VecOutT 2), k7VecOut3 2, Nat.mul 5 6, minOutD3⟩] →
      dotNat r.pos n + r.rNeg ≤ dotNat r.neg n + r.rPos := fun r hr =>
    (hLin r (by dsimp only [k7BaseRows]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hmem ⟨nVecAdd (nVecScale 2 (k7VecD3_7 2)) (k7VecD4_7 2), nVecScale 6 (k7VecT7 2), Nat.mul 6 L3n, 66⟩ (by simp)
    rw [dotNat_add, dotNat_scale, dotNat_scale] at h; simpa only [Nat.mul_eq] using h
  · have h := hmem ⟨nVecScale 5 (k7VecT7 2), k7VecD3_7 2, 63, Nat.mul 3 L3n⟩ (by simp)
    rw [dotNat_scale] at h; simpa only [Nat.mul_eq] using h
  · have h := hmem ⟨k7VecT7 2, k7VecD4_7 2, 6, 0⟩ (by simp)
    simpa only [Nat.add_zero] using h
  · have h := hmem ⟨nVecAdd (nVecScale 2 (k7VecD3_8 2)) (k7VecD4_8 2), nVecScale 5 (k7VecT8 2), Nat.mul 6 L3n, 53⟩ (by simp)
    rw [dotNat_add, dotNat_scale, dotNat_scale] at h; simpa only [Nat.mul_eq] using h
  · have h := hmem ⟨nVecScale 5 (k7VecT8 2), k7VecD3_8 2, 63, Nat.mul 3 L3n⟩ (by simp)
    rw [dotNat_scale] at h; simpa only [Nat.mul_eq] using h
  · have h := hmem ⟨k7VecT8 2, k7VecD4_8 2, 6, 0⟩ (by simp)
    simpa only [Nat.add_zero] using h
  · have h := hmem ⟨nVecScale 5 (k7VecOutT 2), k7VecOut3 2, Nat.mul 5 6, minOutD3⟩ (by simp)
    rw [dotNat_scale] at h; simpa only [Nat.mul_eq] using h

private lemma k7_sp_b2_and_forb (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7) (hc_last_1 : ((L.filter fun b : Block13 => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (hc1 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₁ → c3 X = c_last)
    (cb1 : ℕ) (hcb1 : cb1 < 6)
    (hc2 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₂ → c3 X = cAct ⟨cb1, hcb1⟩)
    (v : Fin 13) :
    let d2 := (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card
    let d3 := ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun b => v ∈ b).card
    (d2 + 2 * d3 + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) = 12) ∧
    (colorSupp c3 c_last = b₁) ∧
    (v ∈ b₂ → v ∈ colorSupp c3 (cAct ⟨cb1, hcb1⟩)) ∧
    (d3 = 1 → v ∈ b₁ → ∀ i : Fin 6, v ∉ colorSupp c3 (cAct i)) ∧
    (d3 = 1 → v ∉ b₁ → ∃ c : Fin 6, ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i = c) ∧
    (d3 = 2 → v ∈ b₁ → ∃ c : Fin 6, ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i = c) ∧
    (d3 = 2 → v ∉ b₁ → ∃ c1 c2 : Fin 6, c1.1 < c2.1 ∧ ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i = c1 ∨ i = c2) := by
  let L3 := L.filter fun b : Block13 => 3 ≤ b.card
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  have hSuppBl : colorSupp c3 c_last = b₁ := by
    obtain ⟨B, hBL3, hcB, hSB⟩ := k7_singleton_block c3 c_last hc_last_1
    obtain ⟨X, hX⟩ := card_eq_one.mp hc_last_1
    have e1 : (⟨B, hBL3⟩ : ↑L3) = X := mem_singleton.mp (hX ▸ mem_filter.mpr ⟨mem_attach _ _, hcB⟩)
    have e2 : (⟨b₁, hb1L3⟩ : ↑L3) = X := mem_singleton.mp (hX ▸ mem_filter.mpr ⟨mem_attach _ _, hc1 ⟨b₁, hb1L3⟩ rfl⟩)
    rw [hSB]; exact congrArg Subtype.val (e1.trans e2.symm)
  have hbij := k7_forb_set_bij (L3 := L3) c3 hc3 c_last cAct hcAct_inj hcAct_ne v
  have h12 := k7_deg_eq_12_n4_2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 v
  refine ⟨by omega, hSuppBl, fun hv2 => mem_colorSupp.mpr ⟨⟨b₂, hb2L3⟩, hc2 ⟨b₂, hb2L3⟩ rfl, hv2⟩, ?_, ?_, ?_, ?_⟩
  · intro hd3 hv1 i hvi
    have h0 : (Finset.univ.filter fun i : Fin 6 => v ∈ colorSupp c3 (cAct i)).card = 0 := by
      rw [hSuppBl, if_pos hv1] at hbij; dsimp only [L3] at hbij; omega
    have hi_mem : i ∈ Finset.univ.filter (fun i : Fin 6 => v ∈ colorSupp c3 (cAct i)) := mem_filter.mpr ⟨mem_univ _, hvi⟩
    have := card_pos.mpr ⟨i, hi_mem⟩; omega
  · intro hd3 hv1
    have h1 : (Finset.univ.filter fun i : Fin 6 => v ∈ colorSupp c3 (cAct i)).card = 1 := by
      rw [hSuppBl, if_neg hv1] at hbij; dsimp only [L3] at hbij; omega
    obtain ⟨c, hc⟩ := card_eq_one.mp h1
    exact ⟨c, fun i => by have := Finset.ext_iff.mp hc i; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this⟩
  · intro hd3 hv1
    have h1 : (Finset.univ.filter fun i : Fin 6 => v ∈ colorSupp c3 (cAct i)).card = 1 := by
      rw [hSuppBl, if_pos hv1] at hbij; dsimp only [L3] at hbij; omega
    obtain ⟨c, hc⟩ := card_eq_one.mp h1
    exact ⟨c, fun i => by have := Finset.ext_iff.mp hc i; simp only [mem_filter, mem_univ, true_and, mem_singleton] at this; exact this⟩
  · intro hd3 hv1
    have h2 : (Finset.univ.filter fun i : Fin 6 => v ∈ colorSupp c3 (cAct i)).card = 2 := by
      rw [hSuppBl, if_neg hv1] at hbij; dsimp only [L3] at hbij; omega
    obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp h2
    have hiff : ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i = a ∨ i = b := fun i => by
      have := Finset.ext_iff.mp heq i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] at this; exact this
    by_cases hlt : a.1 < b.1
    · exact ⟨a, b, hlt, hiff⟩
    · exact ⟨b, a, by have : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega, fun i => (hiff i).trans or_comm⟩

set_option maxHeartbeats 1600000 in
lemma k7_special_sl9_2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b : Block13 => 3 ≤ b.card, ∃ B ∈ L.filter fun b : Block13 => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b : Block13 => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (hno6 : ¬ ∃ c6 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c6 A ≠ c6 B)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (c3 : ↑(L.filter fun b : Block13 => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (c_last : Fin 7) (hc_last_1 : ((L.filter fun b : Block13 => 3 ≤ b.card).attach.filter fun X => c3 X = c_last).card = 1)
    (cAct : Fin 6 → Fin 7) (hcAct_inj : Function.Injective cAct) (hcAct_ne : ∀ i : Fin 6, cAct i ≠ c_last)
    (hc1 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₁ → c3 X = c_last)
    (cb1 : ℕ) (hcb1 : cb1 < 6)
    (hc2 : ∀ X : ↑(L.filter fun b : Block13 => 3 ≤ b.card), X.1 = b₂ → c3 X = cAct ⟨cb1, hcb1⟩)
    (minOutD3 cap1 : ℕ) (w : ℕ → ℕ) (hw : ∀ i : Fin 6, (colorSupp c3 (cAct i)).card = w i.1)
    (hw_ge3 : ∀ i : Fin 6, 3 ≤ w i.1)
    (M : ℕ → ℕ → ℕ → ℕ)
    (hmon : k7CheckMonLeD 4 60 M = true)
    (hdem : (let chk := fun t d2 d3 inSl nd => k7DemRow 60 w (fun _ => false) M t d2 d3 inSl nd
      (allN 6 fun c1 => if !k7IsNon4 w c1 then true else allN 6 fun c2 => if Nat.ble c2 c1 || !k7IsNon4 w c2 then true else chk 0 8 2 0 2 c1 c2) &&
      (allN 6 fun c => if Nat.beq c cb1 || !k7IsNon4 w c then true else chk 1 7 2 0 1 cb1 c) &&
      chk 2 9 1 1 3 6 6 && chk 3 9 1 1 4 6 6) = true)
    (hcap : (let isOut := fun t => Nat.beq t 0
      allN 6 fun n0_ => let n0 := n0_ + 1; allN 5 fun n1 =>
        let T7 := n0 + n1 + 2; let H7 := 13 - T7; let d3_7 := 2 * n0 + 2 * n1 + 2; let d4_7 := n1 + 2; let pen7 := 2 + n1 * (n1 - 1)
        if Nat.blt (H7 * (H7 - 1) + 2 * (2 * d3_7 + d4_7)) (78 + pen7) then true else
        let d3H7 := 35 - d3_7; let d4H7 := 8 - d4_7
        if Nat.blt (5 * H7) d3H7 || Nat.blt (22 + H7 * (H7 - 1)) (2 * d3H7) || Nat.blt (H7 + 1) d4H7 || Nat.blt (2 * d3H7 + d4H7) (6 * H7) then true else
        let T8 := n0 + 2; let H8 := 13 - T8; let d3_8 := 2 * n0 + 2
        if Nat.blt (H8 * (H8 - 1) + 2 * (2 * d3_8 + 2)) 80 then true else
        let d3H8 := 35 - d3_8
        if Nat.blt (5 * H8) d3H8 || Nat.blt (22 + H8 * (H8 - 1)) (2 * d3H8) || Nat.blt (H8 + 1) 6 || Nat.blt (2 * d3H8 + 6) (5 * H8) then true else
        let outH := 6 - n0
        if Nat.blt (2 * n0 + 5 * outH) minOutD3 || Nat.blt (18 + outH * (outH - 1)) (2 * (minOutD3 - 2 * n0)) then true else
        allN 6 fun c => let wc := w c; let capTot := 13 - wc; let capOut := 6 - k7K3 wc
          allN (capTot - 1) fun b0 => let b := b0 + 1
            k7DualOkFast 4 isOut (fun t => if Nat.beq c cb1 && Nat.beq t 1 then 0 else M t c b)
              (fun t => match t with | 0 => n0 | 1 => n1 | 2 => 1 | _ => 1)
              capTot capOut (60 * b)) = true)
    (s : Fin 13) (T : Block13) (vType : Fin 13 → Fin 11) (n : ℕ → ℕ)
    (hn8 : n 8 = 2) (hn9 : n 9 = 0)
    (hn_cnt : ∀ t : Fin 11, (T.filter fun v => vType v = t).card = n t.1)
    (hvT : ∀ v ∈ T, (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = k7TD2 2 (vType v).1 ∧
      ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun b => v ∈ b).card = k7TD3 2 (vType v).1 ∧
      (if v ∈ b₁ then 1 else 0) = k7TInSl 2 (vType v).1)
    (hout_le6 : ∀ v : Fin 13, v ∉ b₁ → v ∉ T → (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 6)
    (hsl_le5 : ∀ v ∈ b₁, v ∉ T → (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 5)
    (ht6 : ∀ v ∈ T, (vType v).1 = 6 → v = s ∧ 3 = 3)
    (hsc3 : s ∈ T ∧ (vType s).1 = 6 ∧ ∀ v : Fin 13, v ∉ b₁ → (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card ≤ 8)
    (hQuad : QuadOk 2 11 6 minOutD3 n)
    (hLin : LinOk 11 (k7BaseRows 2 11 6 minOutD3 cap1 0 6 false 3 false 0 0 0) n) :
    K7FlowSL9 L c3 c_last cAct := by
  have hle2 := card_class_le_two_of_ind3free c3 hc3 hInd3Free
  have hSuppBl : colorSupp c3 c_last = b₁ := (k7_sp_b2_and_forb L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 cb1 hcb1 hc2 s).2.1
  have hn_zero : ∀ t0 < 5, n t0 = 0 := fun t0 ht0 => by
    rw [← hn_cnt ⟨t0, by omega⟩]; refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv => ?_)
    have hvT' := hvT v (mem_filter.mp hv).1; have htv := congrArg Fin.val (mem_filter.mp hv).2
    have hv1 : v ∉ b₁ := fun h => by have := hvT'.2.2; rw [if_pos h, htv] at this; interval_cases t0 <;> simp [k7TInSl] at this
    have hle8 := hsc3.2.2 v hv1; have hd2 := hvT'.1; rw [htv] at hd2; rw [hd2] at hle8
    have hk : 9 ≤ k7TD2 2 t0 := by interval_cases t0 <;> decide
    exact absurd (hk.trans hle8) (by decide)
  have hn0 := hn_zero 0 (by omega); have hn1 := hn_zero 1 (by omega); have hn2 := hn_zero 2 (by omega)
  have hn3 := hn_zero 3 (by omega); have hn4 := hn_zero 4 (by omega)
  have hn6 : n 6 = 1 := by
    rw [← hn_cnt ⟨6, by omega⟩]
    have heq : T.filter (fun v => vType v = ⟨6, by omega⟩) = {s} := by
      ext v; simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hv, h⟩ => (ht6 v hv (congrArg Fin.val h)).1, fun h => by subst h; exact ⟨hsc3.1, Fin.ext hsc3.2.1⟩⟩
    rw [heq, card_singleton]
  have hn10 : n 10 = 0 := by
    have hr := (hLin ⟨[0,0,0,0,0,0,0,0,4,3,3], [], 16, 6⟩ (by
      dsimp only [k7BaseRows]; have h22 : Nat.beq 2 2 = true := rfl; rw [h22]; simp)).2.2
    simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hr; omega
  have h20 : Nat.beq 2 0 = false := rfl; have h21 : Nat.beq 2 1 = false := rfl
  have hOT_le := hQuad.houtT_le
  dsimp only [k7VecOutT] at hOT_le; rw [h20, h21] at hOT_le
  simp only [Bool.false_eq_true, ↓reduceIte, dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hOT_le
  have hn5_lt6 : n 5 < 6 := by omega
  have hn7_lt5 : n 7 < 5 := by
    have hr := (hLin ⟨[0,0,0,1,1,0,0,1,0,0,0], [], 4, 0⟩ (by
      dsimp only [k7BaseRows]; have h22 : Nat.beq 2 2 = true := rfl; rw [h22]; simp)).2.2
    simp only [dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hr; omega
  have hcard2 : (T.filter fun v => vType v = ⟨8, by omega⟩).card = 2 := by rw [hn_cnt ⟨8, by omega⟩]; exact hn8
  obtain ⟨s0, s1, hs01, hpair⟩ := card_eq_two.mp hcard2
  let spType (v : Fin 13) : Fin 4 :=
    if (vType v).1 = 5 ∨ (vType v).1 = 6 then ⟨0, by omega⟩
    else if (vType v).1 = 7 then ⟨1, by omega⟩
    else if v = s0 then ⟨2, by omega⟩
    else ⟨3, by omega⟩
  have hvT_in5678 : ∀ v ∈ T, (vType v).1 = 5 ∨ (vType v).1 = 6 ∨ (vType v).1 = 7 ∨ (vType v).1 = 8 := fun v hv => by
    have hlt := (vType v).2
    have hne : ∀ t0 : ℕ, t0 < 11 → n t0 = 0 → (vType v).1 ≠ t0 := fun t0 ht0 hz h => by
      have hvt_eq : vType v = ⟨t0, ht0⟩ := Fin.ext h
      have hv_mem : v ∈ T.filter (fun v => vType v = ⟨t0, ht0⟩) := mem_filter.mpr ⟨hv, hvt_eq⟩
      have := card_pos.mpr ⟨v, hv_mem⟩; rw [hn_cnt ⟨t0, ht0⟩] at this; dsimp only at this; omega
    have h0 := hne 0 (by omega) hn0; have h1 := hne 1 (by omega) hn1; have h2 := hne 2 (by omega) hn2
    have h3 := hne 3 (by omega) hn3; have h4 := hne 4 (by omega) hn4; have h9 := hne 9 (by omega) hn9; have h10 := hne 10 (by omega) hn10
    omega
  have hcm := k7_sp_lin_common 11 minOutD3 cap1 6 3 n hLin
  have hQ7 := hQuad.hH7_pair 2 (n 7) 0
  have hQ7d := hQuad.hH7_deg
  have hQ8 := hQuad.hH8_pair 2 0 0
  have hQ8d := hQuad.hH8_deg
  have hQOH := hQuad.hOH_deg
  dsimp only [k7VecT7, k7VecD3_7, k7VecD4_7, k7VecT8, k7VecD3_8, k7VecD4_8, k7VecOutT, k7VecOut3, k7Pen7Tan, k7Pen8Tan] at hcm hQ7 hQ7d hQ8 hQ8d hQOH
  rw [h20, h21] at hcm hQ7 hQ7d hQ8 hQ8d hQOH
  simp only [Bool.false_eq_true, ↓reduceIte, nVecAdd, nVecScale, dotNat, dotNatAux, Nat.add_eq, Nat.mul_eq, Nat.reduceAdd, zero_mul, one_mul, zero_add, add_zero] at hcm hQ7 hQ7d hQ8 hQ8d hQOH
  simp only [hn0, hn1, hn2, hn3, hn4, hn6, hn8, hn9, hn10, zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at hcm hQ7 hQ7d hQ8 hQ8d hQOH
  have hH7_eq : 13 - (n 5 + (1 + (n 7 + 2))) = 13 - (n 5 + 1 + n 7 + 2) := by omega
  have hH8_eq : 13 - (n 5 + (1 + 2)) = 13 - (n 5 + 1 + 2) := by omega
  rw [hH7_eq] at hQ7 hQ7d; rw [hH8_eq] at hQ8 hQ8d
  have hpen7_id : 2 * n 7 * n 7 = n 7 * (n 7 - 1) + n 7 * (n 7 + 1) := by cases h : n 7 with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
  have hdual_ok : ∀ c < 6, ∀ b0 < (13 - w c) - 1,
      k7DualOkFast 4 (fun t => Nat.beq t 0) (fun t => if Nat.beq c cb1 && Nat.beq t 1 then 0 else M t c (b0 + 1))
        (fun t => match t with | 0 => n 5 + 1 | 1 => n 7 | 2 => 1 | _ => 1)
        (13 - w c) (6 - k7K3 (w c)) (60 * (b0 + 1)) = true := by
    have h1 := (allN_true_iff _ _).mp hcap (n 5) hn5_lt6
    have h2 := (allN_true_iff _ _).mp h1 (n 7) hn7_lt5
    have hf : ∀ a b : ℕ, b ≤ a → Nat.blt a b = false := fun a b h => by cases hb : Nat.blt a b; rfl; have := (Iff.of_eq Nat.blt_eq).mp hb; omega
    dsimp only at h2
    rw [hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega),
        hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega), hf _ _ (by omega),
        hf _ _ (by omega), hf _ _ (by omega)] at h2
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h2
    intro c hc b0 hb0
    exact (allN_true_iff _ _).mp ((allN_true_iff _ _).mp h2 c hc) b0 hb0
  let need (v : Fin 13) : ℕ :=
    if v ∈ b₁ then
      if v = s0 then (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card - 6
      else if 6 ≤ (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card then (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card - 5 else 0
    else if 7 ≤ (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card then (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card - 6
    else 0
  let x (v : Fin 13) (i : Fin 6) : ℕ :=
    if v ∈ T ∧ v ∉ colorSupp c3 (cAct i) then
      M (spType v).1 i.1 (min 12 (k7Score L c3 c_last cAct (fun _ => false) need v i))
    else 0
  obtain ⟨hD, _, _, hMleD⟩ := k7CheckMonLeD_sound 4 60 M hmon
  refine close_of_k7_int_frac_singleton L hsize hlin hcov hb4 hInd3Free hno6 c3 hc3 c_last hc_last_1
    cAct hcAct_inj hcAct_ne s0 need
    (fun v => by dsimp only [need]; split_ifs <;> omega)
    (fun v hv hvs0 => by rw [hSuppBl] at hv; dsimp only [need]; rw [if_pos hv, if_neg hvs0]; split_ifs <;> omega)
    60 hD x
    (fun v i => by dsimp only [x]; split_ifs; exact hMleD _ (spType v).2 _ i.2 _ (min_le_left _ _); exact Nat.zero_le _)
    (fun v i hv => by dsimp only [x]; rw [if_neg (fun h => h.2 hv)])
    (fun v => ?_)
    (k7_sp_cap_of_dual L c3 c_last cAct w hw (fun i => by have := hw_ge3 i; omega) 4 60 (fun t => Nat.beq t 0)
      (fun c t => Nat.beq c cb1 && Nat.beq t 1) M hmon T need spType
      (fun t => match t with | 0 => n 5 + 1 | 1 => n 7 | 2 => 1 | _ => 1)
      (fun t => by
        fin_cases t
        · have hdisj : Disjoint (T.filter fun v => vType v = ⟨5, by omega⟩) (T.filter fun v => vType v = ⟨6, by omega⟩) :=
            disjoint_left.mpr fun v h1 h2 => by have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; simp at this
          have hsub : T.filter (fun v => spType v = ⟨0, by omega⟩) ⊆
              (T.filter fun v => vType v = ⟨5, by omega⟩) ∪ (T.filter fun v => vType v = ⟨6, by omega⟩) := fun v hv => by
            have hm := mem_filter.mp hv; rcases hvT_in5678 v hm.1 with h | h | h | h
            · exact mem_union_left _ (mem_filter.mpr ⟨hm.1, Fin.ext h⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hm.1, Fin.ext h⟩)
            all_goals (have := congrArg Fin.val hm.2; dsimp only [spType] at this; rw [if_neg (by omega)] at this; split_ifs at this <;> simp at this)
          have hc := (card_le_card hsub).trans_eq (card_union_of_disjoint hdisj)
          rw [hn_cnt ⟨5, by omega⟩, hn_cnt ⟨6, by omega⟩] at hc; simp only [Fin.val_mk] at hc ⊢; omega
        · rw [← hn_cnt ⟨7, by omega⟩]; exact card_le_card fun v hv => by
            have hm := mem_filter.mp hv; rcases hvT_in5678 v hm.1 with h | h | h | h
            · have := congrArg Fin.val hm.2; dsimp only [spType] at this; rw [if_pos (Or.inl h)] at this; simp at this
            · have := congrArg Fin.val hm.2; dsimp only [spType] at this; rw [if_pos (Or.inr h)] at this; simp at this
            · exact mem_filter.mpr ⟨hm.1, Fin.ext h⟩
            · have := congrArg Fin.val hm.2; dsimp only [spType] at this; rw [if_neg (by omega), if_neg (by omega)] at this; split_ifs at this <;> simp at this
        · have hsub : T.filter (fun v => spType v = ⟨2, by omega⟩) ⊆ {s0} := fun v hv => by
            have hm := mem_filter.mp hv; have h2 := congrArg Fin.val hm.2; dsimp only [spType] at h2
            by_cases hvs0 : v = s0
            · exact mem_singleton.mpr hvs0
            · exfalso; split_ifs at h2 <;> simp_all
          exact (card_le_card hsub).trans_eq (card_singleton s0)
        · have hsub : T.filter (fun v => spType v = ⟨3, by omega⟩) ⊆ {s1} := fun v hv => by
            have hm := mem_filter.mp hv; have h3 := congrArg Fin.val hm.2; dsimp only [spType] at h3
            rcases hvT_in5678 v hm.1 with h | h | h | h
            · rw [if_pos (Or.inl h)] at h3; simp at h3
            · rw [if_pos (Or.inr h)] at h3; simp at h3
            · rw [if_neg (by omega), if_pos h] at h3; simp at h3
            · have hmem : v ∈ ({s0, s1} : Block13) := by rw [← hpair]; exact mem_filter.mpr ⟨hm.1, Fin.ext h⟩
              rcases mem_insert.mp hmem with rfl | h1
              · rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at h3; simp at h3
              · exact h1
          exact (card_le_card hsub).trans_eq (card_singleton s1))
      (fun i => by
        have hsub : T.filter (fun v => Nat.beq (spType v).1 0 = true ∧ v ∉ colorSupp c3 (cAct i)) ⊆
            (Finset.univ \ (b₁ ∪ b₂)) \ colorSupp c3 (cAct i) := fun v hv => by
          have hm := mem_filter.mp hv
          have h12 := (k7_sp_b2_and_forb L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 cb1 hcb1 hc2 v).1
          have h0 : (spType v).1 = 0 := Nat.eq_of_beq_eq_true hm.2.1
          have h56 : (vType v).1 = 5 ∨ (vType v).1 = 6 := by
            rcases hvT_in567910 : hvT_in5678 v hm.1 with h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            all_goals (dsimp only [spType] at h0; rw [if_neg (by omega)] at h0; split_ifs at h0 <;> simp at h0)
          have hvt := hvT v hm.1
          have hd28 : (L.filter fun e : Block13 => e.card = 2 ∧ v ∈ e).card = 8 := by rcases h56 with h | h <;> (rw [h] at hvt; simp only [k7_t2_d2_1, k7_t2_d3_1, k7_t2_sl_1, k7_t2_d2_2, k7_t2_d3_2, k7_t2_sl_2, k7_t2_d2_5, k7_t2_d3_5, k7_t2_sl_5, k7_t2_d2_6, k7_t2_d3_6, k7_t2_sl_6, k7_t2_d2_7, k7_t2_d3_7, k7_t2_sl_7, k7_t2_d2_8, k7_t2_d3_8, k7_t2_sl_8, k7_t2_d2_9, k7_t2_d3_9, k7_t2_sl_9, k7_t2_d2_10, k7_t2_d3_10, k7_t2_sl_10] at hvt; exact hvt.1)
          have hd32 : ((L.filter fun b : Block13 => 3 ≤ b.card).filter fun b => v ∈ b).card = 2 := by rcases h56 with h | h <;> (rw [h] at hvt; simp only [k7_t2_d2_1, k7_t2_d3_1, k7_t2_sl_1, k7_t2_d2_2, k7_t2_d3_2, k7_t2_sl_2, k7_t2_d2_5, k7_t2_d3_5, k7_t2_sl_5, k7_t2_d2_6, k7_t2_d3_6, k7_t2_sl_6, k7_t2_d2_7, k7_t2_d3_7, k7_t2_sl_7, k7_t2_d2_8, k7_t2_d3_8, k7_t2_sl_8, k7_t2_d2_9, k7_t2_d3_9, k7_t2_sl_9, k7_t2_d2_10, k7_t2_d3_10, k7_t2_sl_10] at hvt; exact hvt.2.1)
          refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩, hm.2.2⟩
          rcases mem_union.mp hu with h1 | h2
          · rw [if_pos h1] at h12; split_ifs at h12 <;> omega
          · rw [if_pos h2] at h12; split_ifs at h12 <;> omega
        have hk3 := k7_k3_out_cap L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 hle2 (cAct i)
        dsimp only at hk3; rw [hw i] at hk3
        have hOut6 : (Finset.univ \ (b₁ ∪ b₂) : Block13).card ≤ 6 := by
          have hu := card_union_add_card_inter b₁ b₂; have hi := hlin b₁ hb1L b₂ hb2L hb12
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
        exact (card_le_card hsub).trans (by rw [card_sdiff, inter_comm]; omega))
      (fun v hv i hcb => by
        simp only [Bool.and_eq_true, Nat.beq_eq] at hcb
        have h12 := k7_sp_b2_and_forb L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 cb1 hcb1 hc2 v
        have h7 : (vType v).1 = 7 := by
          rcases hvT_in5678 v hv with h | h | h | h
          · exfalso; dsimp only [spType] at hcb; rw [if_pos (Or.inl h)] at hcb; simp at hcb
          · exfalso; dsimp only [spType] at hcb; rw [if_pos (Or.inr h)] at hcb; simp at hcb
          · exact h
          · exfalso; dsimp only [spType] at hcb; rw [if_neg (by omega), if_neg (by omega)] at hcb; split_ifs at hcb <;> simp at hcb
        have hvt := hvT v hv; rw [h7, k7_t2_d2_7, k7_t2_d3_7, k7_t2_sl_7] at hvt
        have hv1 : v ∉ b₁ := fun h1 => by rw [if_pos h1] at hvt; cases hvt.2.2
        have hv2 : v ∈ b₂ := by have h1 := h12.1; rw [hvt.1, hvt.2.1, if_neg hv1] at h1; by_contra hn2; rw [if_neg hn2] at h1; omega
        rw [show i = ⟨cb1, hcb1⟩ from Fin.ext hcb.1]; exact h12.2.2.1 hv2)
      hdual_ok)
  by_cases hvT_m : v ∈ T
  · have hfb := k7_sp_b2_and_forb L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 cb1 hcb1 hc2 v
    have hvt := hvT v hvT_m
    simp only [Bool.and_eq_true] at hdem
    have hx_eq : ∀ i : Fin 6, x v i = if v ∈ colorSupp c3 (cAct i) then 0 else M (spType v).1 i.1 (min 12 (k7Score L c3 c_last cAct (fun _ => false) need v i)) := fun i => by
      dsimp only [x]; by_cases hvi : v ∈ colorSupp c3 (cAct i) <;> simp [hvT_m, hvi]
    rw [sum_congr rfl fun i _ => hx_eq i]
    have hnon4 : ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) → v ∉ b₁ → v ∉ b₂ → k7IsNon4 w i.1 = true := fun i hvi hv1 hv2 => by
      obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp hvi
      exact k7_isNon4_of_block3 (L3 := L.filter fun b : Block13 => 3 ≤ b.card) (fun b hb => (mem_filter.mp hb).2)
        b₁ b₂ hb1c hb2c (fun b hb => hb3 b (mem_filter.mp hb).1) c3 hc3 hle2 cAct w hw A.1 A.2 (fun h => hv1 (h ▸ hvA)) (fun h => hv2 (h ▸ hvA)) i hAc
    rcases hvT_in5678 v hvT_m with h | h | h | h
    ·
      rw [h] at hvt; simp only [k7_t2_d2_1, k7_t2_d3_1, k7_t2_sl_1, k7_t2_d2_2, k7_t2_d3_2, k7_t2_sl_2, k7_t2_d2_5, k7_t2_d3_5, k7_t2_sl_5, k7_t2_d2_6, k7_t2_d3_6, k7_t2_sl_6, k7_t2_d2_7, k7_t2_d3_7, k7_t2_sl_7, k7_t2_d2_8, k7_t2_d3_8, k7_t2_sl_8, k7_t2_d2_9, k7_t2_d3_9, k7_t2_sl_9, k7_t2_d2_10, k7_t2_d3_10, k7_t2_sl_10] at hvt
      have hv1 : v ∉ b₁ := fun h1 => by rw [if_pos h1] at hvt; cases hvt.2.2
      have hv2 : v ∉ b₂ := fun h2 => by have h1 := hfb.1; rw [hvt.1, hvt.2.1, if_neg hv1, if_pos h2] at h1; omega
      have hnd2 : need v = 2 := by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), hvt.1]
      obtain ⟨c1, c2, hlt, hforb⟩ := hfb.2.2.2.2.2.2 hvt.2.1 hv1
      have hn4_1 := hnon4 c1 ((hforb c1).mpr (Or.inl rfl)) hv1 hv2
      have hn4_2 := hnon4 c2 ((hforb c2).mpr (Or.inr rfl)) hv1 hv2
      have hrow := (allN_true_iff _ _).mp hdem.1.1.1 c1.1 c1.2
      rw [hn4_1, Bool.not_true, if_neg Bool.false_ne_true] at hrow
      have hrow2 := (allN_true_iff _ _).mp hrow c2.1 c2.2
      rw [hn4_2, Bool.not_true, Bool.or_false, if_neg (by cases hb : Nat.ble c2.1 c1.1; exact Bool.false_ne_true; have := Nat.le_of_ble_eq_true hb; omega)] at hrow2
      have hsp0 : (spType v).1 = 0 := by dsimp only [spType]; rw [if_pos (Or.inl h)]
      have hdem_v := k7DemRow_sound 60 w (fun _ => false) M 0 8 2 0 2 c1.1 c2.1 hrow2 L c3 c_last cAct hw v hvt.1 hvt.2.1 (hSuppBl.symm ▸ hvt.2.2) (fun _ => trivial) (fun _ _ => by omega) (fun i => (hforb i).trans ⟨fun e => by rcases e with rfl | rfl <;> simp, fun e => by rcases e with e | e <;> [exact Or.inl (Fin.ext e); exact Or.inr (Fin.ext e)]⟩)
      rw [hnd2]
      refine hdem_v.trans_eq (sum_congr rfl fun i _ => ?_)
      rw [hsp0]; dsimp only [k7Score, k7Av]; rw [hnd2]
    ·
      rw [h] at hvt; simp only [k7_t2_d2_1, k7_t2_d3_1, k7_t2_sl_1, k7_t2_d2_2, k7_t2_d3_2, k7_t2_sl_2, k7_t2_d2_5, k7_t2_d3_5, k7_t2_sl_5, k7_t2_d2_6, k7_t2_d3_6, k7_t2_sl_6, k7_t2_d2_7, k7_t2_d3_7, k7_t2_sl_7, k7_t2_d2_8, k7_t2_d3_8, k7_t2_sl_8, k7_t2_d2_9, k7_t2_d3_9, k7_t2_sl_9, k7_t2_d2_10, k7_t2_d3_10, k7_t2_sl_10] at hvt
      have hv1 : v ∉ b₁ := fun h1 => by rw [if_pos h1] at hvt; cases hvt.2.2
      have hv2 : v ∉ b₂ := fun h2 => by have h1 := hfb.1; rw [hvt.1, hvt.2.1, if_neg hv1, if_pos h2] at h1; omega
      have hnd2 : need v = 2 := by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), hvt.1]
      obtain ⟨c1, c2, hlt, hforb⟩ := hfb.2.2.2.2.2.2 hvt.2.1 hv1
      have hn4_1 := hnon4 c1 ((hforb c1).mpr (Or.inl rfl)) hv1 hv2
      have hn4_2 := hnon4 c2 ((hforb c2).mpr (Or.inr rfl)) hv1 hv2
      have hrow := (allN_true_iff _ _).mp hdem.1.1.1 c1.1 c1.2
      rw [hn4_1, Bool.not_true, if_neg Bool.false_ne_true] at hrow
      have hrow2 := (allN_true_iff _ _).mp hrow c2.1 c2.2
      rw [hn4_2, Bool.not_true, Bool.or_false, if_neg (by cases hb : Nat.ble c2.1 c1.1; exact Bool.false_ne_true; have := Nat.le_of_ble_eq_true hb; omega)] at hrow2
      have hsp0 : (spType v).1 = 0 := by dsimp only [spType]; rw [if_pos (Or.inr h)]
      have hdem_v := k7DemRow_sound 60 w (fun _ => false) M 0 8 2 0 2 c1.1 c2.1 hrow2 L c3 c_last cAct hw v hvt.1 hvt.2.1 (hSuppBl.symm ▸ hvt.2.2) (fun _ => trivial) (fun _ _ => by omega) (fun i => (hforb i).trans ⟨fun e => by rcases e with rfl | rfl <;> simp, fun e => by rcases e with e | e <;> [exact Or.inl (Fin.ext e); exact Or.inr (Fin.ext e)]⟩)
      rw [hnd2]
      refine hdem_v.trans_eq (sum_congr rfl fun i _ => ?_)
      rw [hsp0]; dsimp only [k7Score, k7Av]; rw [hnd2]
    ·
      rw [h] at hvt; simp only [k7_t2_d2_1, k7_t2_d3_1, k7_t2_sl_1, k7_t2_d2_2, k7_t2_d3_2, k7_t2_sl_2, k7_t2_d2_5, k7_t2_d3_5, k7_t2_sl_5, k7_t2_d2_6, k7_t2_d3_6, k7_t2_sl_6, k7_t2_d2_7, k7_t2_d3_7, k7_t2_sl_7, k7_t2_d2_8, k7_t2_d3_8, k7_t2_sl_8, k7_t2_d2_9, k7_t2_d3_9, k7_t2_sl_9, k7_t2_d2_10, k7_t2_d3_10, k7_t2_sl_10] at hvt
      have hv1 : v ∉ b₁ := fun h1 => by rw [if_pos h1] at hvt; cases hvt.2.2
      have hv2 : v ∈ b₂ := by have h1 := hfb.1; rw [hvt.1, hvt.2.1, if_neg hv1] at h1; by_contra hn2; rw [if_neg hn2] at h1; omega
      have hnd1 : need v = 1 := by dsimp only [need]; rw [if_neg hv1, if_pos (by omega), hvt.1]
      obtain ⟨c1, c2, hlt, hforb⟩ := hfb.2.2.2.2.2.2 hvt.2.1 hv1
      have hcb_in : v ∈ colorSupp c3 (cAct ⟨cb1, hcb1⟩) := hfb.2.2.1 hv2
      obtain ⟨c_other, hc_ne, hforb'⟩ : ∃ c_other : Fin 6, c_other.1 ≠ cb1 ∧ ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i.1 = cb1 ∨ i.1 = c_other.1 := by
        rcases (hforb ⟨cb1, hcb1⟩).mp hcb_in with hcb1' | hcb2'
        · exact ⟨c2, by have := congrArg Fin.val hcb1'; dsimp only at this; omega, fun i => (hforb i).trans ⟨fun e => by rcases e with rfl | rfl; exact Or.inl (congrArg Fin.val hcb1').symm; exact Or.inr rfl, fun e => by rcases e with e | e; exact Or.inl (Fin.ext (e.trans (congrArg Fin.val hcb1'))); exact Or.inr (Fin.ext e)⟩⟩
        · exact ⟨c1, by have := congrArg Fin.val hcb2'; dsimp only at this; omega, fun i => (hforb i).trans ⟨fun e => by rcases e with rfl | rfl; exact Or.inr rfl; exact Or.inl (congrArg Fin.val hcb2').symm, fun e => by rcases e with e | e; exact Or.inr (Fin.ext (e.trans (congrArg Fin.val hcb2'))); exact Or.inl (Fin.ext e)⟩⟩
      have hn4_other : k7IsNon4 w c_other.1 = true := by
        obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp ((hforb' c_other).mpr (Or.inr rfl))
        have hA2 : A.1 ≠ b₂ := fun h => hc_ne (congrArg Fin.val (hcAct_inj (hAc.symm.trans (hc2 A h))))
        exact k7_isNon4_of_block3 (L3 := L.filter fun b : Block13 => 3 ≤ b.card) (fun b hb => (mem_filter.mp hb).2)
          b₁ b₂ hb1c hb2c (fun b hb => hb3 b (mem_filter.mp hb).1) c3 hc3 hle2 cAct w hw A.1 A.2 (fun h => hv1 (h ▸ hvA)) hA2 c_other hAc
      have hrow := (allN_true_iff _ _).mp hdem.1.1.2 c_other.1 c_other.2
      rw [hn4_other, Bool.not_true, Bool.or_false, if_neg (by cases hb : Nat.beq c_other.1 cb1; exact Bool.false_ne_true; exact absurd (Nat.eq_of_beq_eq_true hb) hc_ne)] at hrow
      have hsp1 : (spType v).1 = 1 := by dsimp only [spType]; rw [if_neg (by omega), if_pos h]
      have hdem_v := k7DemRow_sound 60 w (fun _ => false) M 1 7 2 0 1 cb1 c_other.1 hrow L c3 c_last cAct hw v hvt.1 hvt.2.1 (hSuppBl.symm ▸ hvt.2.2) (fun _ => trivial) (fun _ _ => hc_ne.symm) hforb'
      rw [hnd1]
      refine hdem_v.trans_eq (sum_congr rfl fun i _ => ?_)
      rw [hsp1]; dsimp only [k7Score, k7Av]; rw [hnd1]
    ·
      rw [h] at hvt; simp only [k7_t2_d2_1, k7_t2_d3_1, k7_t2_sl_1, k7_t2_d2_2, k7_t2_d3_2, k7_t2_sl_2, k7_t2_d2_5, k7_t2_d3_5, k7_t2_sl_5, k7_t2_d2_6, k7_t2_d3_6, k7_t2_sl_6, k7_t2_d2_7, k7_t2_d3_7, k7_t2_sl_7, k7_t2_d2_8, k7_t2_d3_8, k7_t2_sl_8, k7_t2_d2_9, k7_t2_d3_9, k7_t2_sl_9, k7_t2_d2_10, k7_t2_d3_10, k7_t2_sl_10] at hvt
      have hv1 : v ∈ b₁ := by by_contra hn1; rw [if_neg hn1] at hvt; cases hvt.2.2
      have hforb0 : ∀ i : Fin 6, v ∈ colorSupp c3 (cAct i) ↔ i.1 = 6 ∨ i.1 = 6 := fun i =>
        ⟨fun hvi => absurd hvi (hfb.2.2.2.1 hvt.2.1 hv1 i), fun h6 => by have := i.2; omega⟩
      by_cases hvs0 : v = s0
      · have hnd3 : need v = 3 := by dsimp only [need]; rw [if_pos hv1, if_pos hvs0, hvt.1]
        have hsp2 : (spType v).1 = 2 := by dsimp only [spType]; rw [if_neg (by omega), if_neg (by omega), if_pos hvs0]
        have hdem_v := k7DemRow_sound 60 w (fun _ => false) M 2 9 1 1 3 6 6 hdem.1.2 L c3 c_last cAct hw v hvt.1 hvt.2.1 (hSuppBl.symm ▸ hvt.2.2) (fun _ => trivial) (fun h => by omega) hforb0
        rw [hnd3]
        refine hdem_v.trans_eq (sum_congr rfl fun i _ => ?_)
        rw [hsp2]; dsimp only [k7Score, k7Av]; rw [hnd3]
      · have hnd4 : need v = 4 := by dsimp only [need]; rw [if_pos hv1, if_neg hvs0, if_pos (by omega), hvt.1]
        have hsp3 : (spType v).1 = 3 := by dsimp only [spType]; rw [if_neg (by omega), if_neg (by omega), if_neg hvs0]
        have hdem_v := k7DemRow_sound 60 w (fun _ => false) M 3 9 1 1 4 6 6 hdem.2 L c3 c_last cAct hw v hvt.1 hvt.2.1 (hSuppBl.symm ▸ hvt.2.2) (fun _ => trivial) (fun h => by omega) hforb0
        rw [hnd4]
        refine hdem_v.trans_eq (sum_congr rfl fun i _ => ?_)
        rw [hsp3]; dsimp only [k7Score, k7Av]; rw [hnd4]
  · have hnd0 : need v = 0 := by
      dsimp only [need]; by_cases hv1 : v ∈ b₁
      · have hvns0 : v ≠ s0 := fun h => hvT_m (mem_filter.mp (by rw [hpair, h]; exact mem_insert_self s0 {s1})).1
        rw [if_pos hv1, if_neg hvns0, if_neg (by have := hsl_le5 v hv1 hvT_m; omega)]
      · rw [if_neg hv1, if_neg (by have := hout_le6 v hv1 hvT_m; omega)]
    rw [hnd0, zero_mul]; exact Nat.zero_le _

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

def w_P10 : ℕ → ℕ := (fun c => (if Nat.blt c 3 then (if Nat.blt c 1 then 6 else (if Nat.blt c 2 then 6 else 6)) else (if Nat.blt c 4 then 6 else (if Nat.blt c 5 then 4 else 3))))
def k4_P10 : ℕ → Bool := (fun _ => false)
noncomputable def m_P10_0 : ℕ → ℕ → ℕ → ℕ := gM [[[(6,60)],[(5,60)],[(4,55)],[(3,26)],[(4,39)],[(5,60)]],[[(5,60)],[(4,60)],[(4,42),(3,40)],[(3,27),(2,22)],[(4,58),(3,51)],[(4,60)]],[],[[(4,53)],[(3,27)],[(2,23)],[(2,21)],[],[(5,56)]],[],[[(4,35)],[(4,35),(3,27)],[(4,35),(3,27)],[(3,27)],[(4,31),(3,27)],[(4,32)]],[],[[(3,25)],[(3,4)],[(3,10)],[(3,21)],[],[(5,25)]],[[(4,60)],[(3,51)],[(2,23)],[(1,6)],[(3,40)],[(4,60)]],[[(3,32)],[(2,28)],[(2,23)],[(2,21)],[(3,16)],[(4,32)]],[[(2,3)],[(2,6)],[(2,15)],[(2,21)],[],[(5,15)]]]
noncomputable def cc_P10_0 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,3)],H 4 12 3 4 0 (I [(4,1),(18,2),(22,3)]) (H 5 5 3 3 0 (I [(18,4),(24,1),(26,11)]) (L 0 0 12 [(15,28),(18,600),(27,75),(29,75)]) (L 0 0 3 [(15,7),(18,75),(26,75)])) (I [(18,1),(22,1)]),H 4 12 2 2 0 (I [(4,1),(18,2),(22,3)]) (H 5 5 2 0 0 (I [(18,4),(24,1),(26,11)]) (L 100 26 4 [(18,238),(27,203),(28,42),(29,7)]) (H 6 6 2 2 0 (I [(26,1),(27,1)]) (H 6 6 2 0 0 (I [(26,1),(31,1)]) (H 6 6 0 1 0 (I [(26,1),(35,1)]) (L 6 6 2 [(18,170),(26,16),(34,7),(38,7)]) (I [(28,1),(35,1)])) (I [(28,1),(31,1)])) (H 7 7 2 2 0 (I [(27,1),(28,1)]) (F 0 0 [(15,1),(16,3),(18,59),(27,20),(31,3)]) (F 0 0 [(11,18),(15,1),(16,21),(18,35),(28,35)])))) (I [(18,1),(22,1)]),H 4 12 2 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 0 2 0 (I [(18,4),(24,1),(26,11)]) (L 0 0 6 [(15,10),(16,8),(18,510),(28,27),(29,24)]) (H 7 7 1 0 0 (I [(26,1),(27,1)]) (L 0 0 6 [(11,28),(14,18),(18,500),(26,45),(30,35)]) (F 0 0 [(14,3),(18,60),(27,60)]))) (I [(18,1),(22,1)]),H 4 12 2 1 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 0 2 0 (I [(18,4),(24,1),(26,11)]) (L 64 0 2 [(15,6),(18,50),(27,24),(28,1),(29,12)]) (H 7 7 2 0 0 (I [(26,1),(27,1)]) (L 18 0 6 [(11,28),(18,140),(26,27),(30,35)]) (F 0 0 [(14,3),(27,60)]))) (I [(18,1),(22,1)])],[Z,L 0 0 3 [(15,28)],H 4 12 2 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 5 2 0 0 (I [(18,4),(24,1),(26,11)]) (V 10 0 (F 4 11 [(18,60),(26,6),(29,6),(30,2)]) (L 36 126 6 [(15,44),(18,252),(27,315),(28,63),(30,132)])) (H 6 6 2 0 0 (I [(26,1),(27,1)]) (V 9 1 (H 6 6 1 0 0 (I [(26,1),(32,1)]) (L 24 44 6 [(14,12),(18,470),(28,47),(31,50),(35,47)]) (I [(28,1),(32,1)])) (L 0 0 3 [(15,6),(18,145),(26,57),(30,8),(31,31)])) (H 7 7 2 0 0 (I [(27,1),(28,1)]) (H 7 7 1 0 0 (I [(27,1),(32,1)]) (L 0 0 3 [(14,15),(15,1),(18,217),(29,4),(35,17)]) (I [(29,1),(32,1)])) (F 0 0 [(15,2),(16,16),(18,27),(28,27)])))) (I [(18,1),(22,1)]),H 4 12 2 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 1 0 0 (I [(18,4),(24,1),(26,11)]) (L 62 28 4 [(18,250),(29,25)]) (H 7 7 1 0 0 (I [(26,1),(27,1)]) (L 0 28 4 [(14,24),(18,312),(28,13),(30,25)]) (H 8 8 0 0 0 (I [(27,1),(28,1)]) (L 0 0 18 [(14,78),(15,10),(18,1484),(29,31),(31,101)]) (F 0 0 [(14,6),(18,60),(28,60)])))) (I [(18,1),(22,1)]),H 4 12 2 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 2 0 0 (I [(18,4),(24,1),(26,11)]) (F 4 20 [(14,2),(18,24),(29,6)]) (H 7 7 2 0 0 (I [(26,1),(27,1)]) (F 4 20 [(14,2),(18,24),(28,18),(30,6)]) (F 0 9 [(14,6),(27,51)]))) (I [(18,1),(22,1)])],[Z,H 4 12 3 2 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 3 2 0 (I [(18,4),(24,1),(26,11)]) (L 0 0 18 [(14,132),(15,46),(18,552),(27,138),(29,69)]) (F 0 0 [(11,15),(15,5),(18,8),(26,8)])) (I [(18,1),(22,1)]),H 4 12 3 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 5 0 1 0 (I [(18,4),(24,1),(26,11)]) (L 46 8 2 [(18,52),(27,65),(28,13)]) (H 6 6 0 2 0 (I [(26,1),(27,1)]) (H 6 6 2 0 0 (I [(26,1),(31,1)]) (L 40 42 4 [(14,20),(18,130),(28,13),(34,13)]) (I [(28,1),(31,1)])) (H 7 7 0 1 0 (I [(27,1),(28,1)]) (L 0 0 12 [(14,150),(15,10),(18,636),(27,129),(31,39)]) (F 0 17 [(14,15),(18,23),(28,23)])))) (I [(18,1),(22,1)]),H 4 12 1 2 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 2 0 0 (I [(18,4),(24,1),(26,11)]) (L 64 62 4 [(17,24),(29,7)]) (H 7 7 0 2 0 (I [(26,1),(27,1)]) (H 7 7 2 0 0 (I [(26,1),(31,1)]) (L 60 62 4 [(17,24),(28,17),(34,7)]) (I [(28,1),(31,1)])) (F 0 19 [(14,15),(17,13),(27,23)]))) (I [(18,1),(22,1)])],[F 0 0 [(16,6)],H 4 12 3 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 2 0 0 (I [(18,4),(24,1),(26,11)]) (L 0 0 9 [(11,57),(14,132),(15,19),(18,330),(29,33)]) (H 7 7 1 0 0 (I [(26,1),(27,1)]) (H 7 7 2 2 0 (I [(26,1),(31,1)]) (L 0 0 24 [(14,138),(15,122),(18,1032),(28,606),(30,69),(34,57)]) (I [(28,1),(31,1)])) (F 0 1 [(14,21),(18,21),(27,21)]))) (I [(18,1),(22,1)]),A 21 6],[Z,Z,H 4 12 2 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 1 0 0 (I [(18,4),(24,1),(26,11)]) (F 0 0 [(5,11),(18,91),(29,8)]) (H 7 7 1 0 0 (I [(26,1),(27,1)]) (L 0 0 16 [(10,44),(18,1200),(28,125),(30,85)]) (H 8 8 0 0 0 (I [(27,1),(28,1)]) (L 0 0 6 [(16,4),(18,446),(29,79),(31,35)]) (F 0 0 [(18,51),(28,51)])))) (I [(18,1),(22,1)]),H 4 12 2 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 1 0 0 (I [(18,4),(24,1),(26,11)]) (L 0 60 4 [(18,184),(26,10),(29,27)]) (H 7 7 1 0 0 (I [(26,1),(27,1)]) (L 0 0 8 [(10,36),(18,368),(28,85),(30,45)]) (H 8 8 0 0 0 (I [(27,1),(28,1)]) (L 0 0 4 [(18,184),(29,65),(31,27)]) (F 0 0 [(18,19),(28,58)])))) (I [(18,1),(22,1)])],[Z,Z,Z,H 4 12 2 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 1 0 0 (I [(18,4),(24,1),(26,11)]) (L 0 0 5 [(18,440),(28,18),(29,26)]) (H 7 7 2 0 0 (I [(26,1),(27,1)]) (L 0 0 9 [(10,28),(18,792),(28,76),(30,56)]) (F 0 0 [(18,60),(27,60)]))) (I [(18,1),(22,1)]),H 4 12 1 0 0 (I [(4,1),(18,2),(22,3)]) (H 5 6 1 2 0 (I [(18,4),(24,1),(26,11)]) (H 5 5 2 0 0 (I [(18,4),(28,1),(30,6)]) (L 0 42 6 [(14,48),(15,14),(18,204),(31,315),(32,93)]) (H 6 6 2 0 0 (I [(30,1),(31,1)]) (H 6 6 1 1 0 (I [(30,1),(35,1)]) (F 0 2 [(14,15),(18,28),(30,9),(34,1),(38,6)]) (I [(27,1),(35,1)])) (I [(27,1),(31,1)]))) (H 7 7 1 0 0 (I [(26,1),(27,1)]) (H 7 7 1 3 0 (I [(26,1),(31,1)]) (L 0 0 6 [(11,18),(14,90),(18,168),(28,18),(30,35),(34,7)]) (I [(28,1),(31,1)])) (H 8 8 1 0 0 (I [(27,1),(28,1)]) (H 8 8 1 2 0 (I [(27,1),(32,1)]) (H 8 8 1 1 0 (I [(27,1),(36,1)]) (F 0 0 [(14,15),(18,28),(29,17),(31,2),(39,5)]) (I [(29,1),(36,1)])) (I [(29,1),(32,1)])) (F 0 0 [(14,15),(28,60)])))) (I [(18,1),(22,1)])],[F 0 0 [(19,1),(20,1),(21,1)]]]
noncomputable def m_P10_1 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(5,60),(4,43)],[(4,43),(3,12)],[(3,12)],[(5,53),(4,35)],[(5,30)]],[[(4,50)],[(3,28)],[(2,28)],[(2,28)],[],[(5,46)]],[],[[(4,35)],[(4,35),(3,26)],[(4,35),(3,26)],[(3,26)],[(4,34),(3,29)],[(4,30)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[],[[],[(2,2)],[(2,2)],[(2,2)],[],[(5,54)]]]
noncomputable def cc_P10_1 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15)],H 4 12 0 3 0 (I [(4,1),(19,1),(25,3)]) (H 5 5 0 3 0 (I [(19,2),(27,1),(29,11)]) (L 0 140 4 [(19,140),(24,30),(30,215),(31,40),(32,15)]) (F 0 20 [(11,35),(19,15),(29,15)])) (I [(19,1),(25,1)]),F 15 20 [(11,35),(18,25)]],[Z,F 0 0 [(14,2)],F 15 11 [(11,13)],F 15 20 [(11,13),(18,8)],F 15 20 [(11,13),(18,25)]],[Z,F 0 0 [(11,28),(14,2)],F 15 11 [(11,13)],F 15 20 [(11,13),(18,8)]],[Z,F 0 0 [(11,28),(14,2)],F 15 11 [(11,13)]],[Z,Z,F 0 0 [(9,29),(19,29)],F 0 0 [(9,34),(18,1)],F 0 0 [(9,34),(18,19)]],[Z,Z,Z,F 0 0 [(9,30),(19,30)],H 4 12 0 4 0 (I [(4,1),(19,1),(25,3)]) (H 5 5 0 3 0 (I [(19,2),(27,1),(29,11)]) (L 0 120 4 [(14,216),(19,124),(24,30),(30,175),(31,32),(32,15)]) (F 0 0 [(11,16),(14,54),(29,30)])) (I [(19,1),(25,1)])],[F 0 0 [(17,1),(20,1),(21,1),(22,1),(23,1),(24,1)]]]
noncomputable def m_P10_2 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(5,60),(4,38)],[(4,38),(3,18)],[(3,18)],[(5,46),(4,23)],[(5,41)]],[[(4,44)],[(3,26)],[(2,25)],[(2,25)],[],[(5,60)]],[],[[(4,39)],[(4,39),(3,25)],[(4,39),(3,25)],[(3,25)],[(4,31),(3,23)],[(4,33)]],[],[[(3,6)],[(3,18)],[(3,18)],[(3,18)],[],[(5,18)]],[],[[(3,18)],[(2,19)],[(2,19)],[(2,18)],[(3,47)],[(4,18)]],[[],[(2,18)],[(2,18)],[(2,18)],[],[(5,6)]]]
noncomputable def cc_P10_2 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,6),(24,18)],H 4 11 1 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 1 2 0 (I [(19,2),(28,1),(30,10)]) (F 0 33 [(19,44),(24,12),(31,89),(32,19)]) (F 0 0 [(11,5),(19,39),(25,21),(30,39)])) (I [(19,1),(25,1),(26,1)]),F 18 21 [(11,26),(18,21)]],[Z,F 0 0 [(14,18),(24,19)],F 19 6 [(11,7)],F 19 20 [(11,7)],F 19 20 [(11,7),(18,21)]],[Z,F 0 0 [(11,25),(14,18),(24,19)],F 19 6 [(11,6)],F 19 20 [(11,6)]],[Z,F 0 0 [(11,25),(14,18),(24,18)],F 18 7 [(11,7)]],[Z,Z,F 0 0 [(9,23),(19,23),(24,47)],F 0 0 [(9,31),(19,8),(24,47)],F 0 0 [(9,31),(18,15),(24,47)]],[Z,Z,Z,F 0 0 [(9,33),(19,33),(24,18)],H 4 11 1 3 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 1 2 0 (I [(19,2),(28,1),(30,10)]) (F 0 15 [(14,6),(19,34),(31,87),(32,21)]) (F 0 0 [(11,27),(14,6),(18,8),(25,15),(30,33)])) (I [(19,1),(25,1),(26,1)])],[F 0 0 [(17,1),(20,1),(21,1),(22,1),(23,1)]]]
noncomputable def m_P10_3 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(5,60),(4,51)],[(4,51),(3,28)],[(3,28)],[(5,13),(4,1)],[(5,40)]],[[(4,37)],[(3,28)],[(2,27)],[(2,28)],[],[(5,60)]],[],[[(4,41)],[(4,41),(3,29)],[(4,41),(3,29)],[(3,29)],[(4,22),(3,10)],[(4,40)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,15)],[(2,15)],[(2,15)],[(2,15)],[(3,60)],[(4,15)]],[[(2,15)],[(2,15)],[(2,15)],[(2,15)]]]
noncomputable def cc_P10_3 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,15)],F 0 0 [(12,15),(14,15),(24,15)],H 4 10 2 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 2 1 0 (I [(19,2),(28,1),(30,9)]) (L 105 72 7 [(19,154),(25,110),(32,22)]) (F 15 4 [(19,22),(25,22),(30,22)])) (I [(19,1),(25,1),(26,1)]),F 15 26 [(11,22),(18,19)]],[Z,F 0 0 [(14,15),(24,15)],H 4 10 2 2 0 (I [(4,1),(19,1),(26,3)]) (L 165 37 11 [(19,143),(25,117),(28,13)]) (I [(19,1),(25,1),(26,1)]),H 4 10 2 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 2 2 0 (I [(19,2),(28,1),(30,9)]) (L 30 52 2 [(19,6),(31,65),(32,13)]) (F 15 13 [(18,10),(25,13),(30,13)])) (I [(19,1),(25,1),(26,1)]),F 15 26 [(11,13),(18,19)]],[Z,F 0 0 [(11,27),(14,15),(24,15)],H 4 10 2 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 2 2 0 (I [(19,2),(28,1),(30,9)]) (L 30 26 2 [(19,24),(25,2),(31,53),(32,11)]) (F 15 2 [(19,1),(25,12),(30,12)])) (I [(19,1),(25,1),(26,1)]),H 4 10 2 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 2 2 0 (I [(19,2),(28,1),(30,9)]) (F 15 26 [(19,2),(31,30),(32,6)]) (F 15 14 [(18,10),(25,12),(30,12)])) (I [(19,1),(25,1),(26,1)])],[Z,F 0 0 [(11,28),(14,15),(24,15)],H 4 10 2 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 2 2 0 (I [(19,2),(28,1),(30,9)]) (F 15 13 [(19,13),(25,1),(31,29),(32,6)]) (F 15 1 [(19,1),(25,13),(30,13)])) (I [(19,1),(25,1),(26,1)])],[Z,Z,F 0 0 [(9,10),(19,10),(24,60)],F 0 0 [(9,22),(19,21),(24,60)],F 0 0 [(9,22),(19,9),(24,60)]],[Z,Z,Z,F 0 0 [(9,40),(19,40),(24,15)],H 4 10 2 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 2 2 0 (I [(19,2),(28,1),(30,9)]) (F 0 0 [(19,20),(25,25),(31,10),(32,10)]) (F 0 0 [(11,20),(25,25),(30,40)])) (I [(19,1),(25,1),(26,1)])],[F 0 0 [(17,1),(20,1),(21,1),(22,1),(23,1)]]]
noncomputable def m_P10_4 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(5,60),(4,47)],[(4,47),(3,26)],[(3,26)],[(5,21),(4,4)],[(5,43)]],[[(4,51)],[(3,26)],[(2,22)],[(2,21)],[],[(5,60)]],[],[[(4,37)],[(4,37),(3,26)],[(4,37),(3,26)],[(3,26)],[(4,31),(3,17)],[(4,40)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,22)],[(2,22)],[(2,22)],[(2,22)],[(3,33)],[(4,22)]]]
noncomputable def cc_P10_4 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(24,22)],H 4 9 3 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 3 1 0 (I [(19,2),(28,1),(30,8)]) (L 44 0 2 [(19,58),(25,58),(30,23),(33,7)]) (F 0 0 [(11,14),(19,37),(25,15),(30,37)])) (I [(19,1),(25,1),(26,1)]),F 22 15 [(11,29),(18,23)]],[Z,F 0 0 [(24,22)],F 22 1 [(4,1),(19,4),(25,3)],F 22 15 [(11,4),(18,10)],F 22 15 [(11,4),(18,23)]],[Z,F 0 0 [(11,22),(24,22)],A 22 4,F 22 15 [(18,10)]],[Z,F 0 0 [(11,21),(24,22)],A 22 4],[Z,Z,H 4 9 3 0 0 (I [(4,1),(19,1),(26,3)]) (L 0 0 8 [(19,170),(24,128),(28,17)]) (I [(19,1),(25,1),(26,1)]),H 4 9 3 0 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 3 0 0 (I [(19,2),(28,1),(30,8)]) (F 0 0 [(19,27),(24,2),(30,31)]) (F 0 0 [(19,27),(24,2),(30,31)])) (I [(19,1),(25,1),(26,1)]),F 0 0 [(9,31),(19,10),(24,33)]],[Z,Z,Z,H 4 9 3 0 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 3 0 0 (I [(19,2),(28,1),(30,8)]) (F 0 0 [(19,40),(25,18),(30,40)]) (F 0 0 [(19,40),(25,18),(30,40)])) (I [(19,1),(25,1),(26,1)]),H 4 9 3 2 0 (I [(4,1),(19,1),(26,3)]) (H 5 5 3 1 0 (I [(19,2),(28,1),(30,8)]) (F 0 0 [(19,17),(25,38),(30,35),(33,5)]) (F 0 0 [(11,20),(18,3),(25,18),(30,40)])) (I [(19,1),(25,1),(26,1)])],[V 10 0 (F 0 0 [(17,1),(20,1),(21,1),(22,1),(23,1),(26,1)]) (I [(15,1),(25,3),(26,3)])]]
noncomputable def m_P10_5 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(4,60)],[(4,60),(3,23)],[(3,23)],[(4,22)],[(5,15)]],[[(4,60)],[(3,15)],[(2,21)],[(2,24)],[],[(5,60)]],[],[[(4,31)],[(4,31),(3,24)],[(4,31),(3,24)],[(3,24)],[(4,42),(3,34)],[(4,31)]],[],[[(3,30)],[],[(3,21)],[(3,9)],[],[(5,30)]],[[(4,44)],[(3,60)],[(2,33)],[(1,43)],[],[(4,60)]],[],[[],[],[(2,21)],[(2,9)],[],[(5,30)]]]
noncomputable def cc_P10_5 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,30)],H 4 11 1 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 1 2 0 (I [(19,2),(24,2),(28,1),(30,10)]) (F 0 1 [(19,60),(24,16),(31,45),(32,15)]) (H 6 6 1 2 0 (I [(30,1),(31,1)]) (L 0 0 6 [(19,302),(24,38),(30,99),(34,29)]) (F 0 0 [(11,29),(19,31),(23,13),(31,31)]))) (I [(19,1),(24,1),(26,1)]),H 4 11 1 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 6 1 2 0 (I [(19,2),(24,2),(28,1),(30,10)]) (L 30 32 2 [(19,2),(24,2),(31,30),(33,15)]) (F 0 0 [(11,29),(18,29),(23,13),(30,31)])) (I [(19,1),(24,1),(26,1)])],[Z,Z,H 4 11 1 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 1 2 0 (I [(19,2),(24,2),(28,1),(30,10)]) (L 0 48 2 [(19,30),(23,90),(31,75),(32,15)]) (F 0 9 [(19,15),(23,45),(30,15)])) (I [(19,1),(24,1),(26,1)]),H 4 11 1 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 6 1 2 0 (I [(19,2),(24,2),(28,1),(30,10)]) (L 0 62 2 [(18,38),(23,100),(31,10),(33,5)]) (F 0 16 [(18,29),(23,45),(30,15)])) (I [(19,1),(24,1),(26,1)])],[Z,F 0 0 [(11,21),(14,21),(23,33)],F 21 3 [(23,12)],F 21 10 [(18,29),(23,12)]],[F 0 0 [(23,43)],F 0 0 [(11,24),(14,9),(23,43)],H 4 11 1 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 1 2 0 (I [(19,2),(24,2),(28,1),(30,10)]) (L 18 30 2 [(19,30),(23,38),(31,75),(32,15)]) (H 6 6 1 2 0 (I [(30,1),(31,1)]) (L 27 42 3 [(19,31),(23,71),(32,18),(34,7)]) (F 9 0 [(19,1),(23,19),(31,15)]))) (I [(19,1),(24,1),(26,1)])],[Z,Z,F 0 0 [(9,34),(19,34)],F 0 0 [(9,42),(19,20)]],[Z,Z,Z,F 0 0 [(9,31),(19,31),(23,60)],H 4 11 1 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 1 2 0 (I [(19,2),(24,2),(28,1),(30,10)]) (F 0 1 [(14,30),(19,46),(31,45),(32,15)]) (H 6 6 1 2 0 (I [(30,1),(31,1)]) (L 0 0 6 [(14,180),(19,212),(23,58),(30,99),(34,29)]) (F 0 0 [(11,29),(14,30),(19,16),(23,29),(31,31)]))) (I [(19,1),(24,1),(26,1)])],[F 0 0 [(17,1),(20,1),(21,1),(22,1),(25,1)]]]
noncomputable def m_P10_6 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(5,60),(4,30)],[(4,30),(3,20)],[(3,19)],[(5,51),(4,22)],[(5,49)]],[[(4,55)],[(3,25)],[(2,20)],[(2,20)],[],[(5,60)]],[],[[(4,40)],[(4,40),(3,25)],[(4,40),(3,25)],[(3,25)],[(4,30),(3,23)],[(4,32)]],[],[[(3,16)],[(3,16)],[(3,14)],[(3,14)],[],[(5,16)]],[[(4,45)],[(3,45)],[(2,46)],[(1,46)],[],[(4,58)]],[[(3,15)],[(2,15)],[(2,15)],[(2,15)],[(3,60)],[(4,15)]],[[],[(2,15)],[(2,15)],[(2,14)],[],[(5,16)]]]
noncomputable def cc_P10_6 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,16),(25,15)],H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (L 0 48 2 [(19,110),(24,20),(26,2),(32,163),(33,39)]) (H 6 6 2 2 0 (I [(31,1),(32,1)]) (L 0 0 2 [(19,100),(24,20),(26,60),(31,65),(35,5)]) (F 0 0 [(11,15),(19,40),(23,5),(26,25),(32,40)]))) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (L 32 48 2 [(19,38),(24,20),(32,195),(33,39)]) (H 6 6 2 2 0 (I [(31,1),(32,1)]) (L 30 0 2 [(18,20),(24,20),(26,60),(31,35),(35,5)]) (F 0 0 [(11,15),(18,20),(23,5),(26,25),(32,40)]))) (I [(19,1),(24,1),(26,1),(27,1)])],[Z,F 0 0 [(14,15),(25,15)],H 4 10 2 1 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (L 30 18 2 [(19,20),(23,40),(26,2),(32,43),(33,9)]) (F 15 0 [(19,10),(23,20),(26,10),(31,10)])) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 10 2 1 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (L 30 48 2 [(19,20),(23,40),(26,2),(32,43),(33,9)]) (F 15 15 [(19,10),(23,20),(26,10),(31,10)])) (I [(19,1),(24,1),(26,1),(27,1)]),F 25 15 [(18,20),(23,20)]],[Z,F 0 0 [(11,20),(14,15),(23,46),(25,15)],H 4 10 2 1 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (L 30 20 2 [(19,10),(23,52),(32,25),(33,5)]) (F 15 5 [(19,5),(23,26),(26,5),(31,5)])) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 10 2 1 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (L 30 50 2 [(19,10),(23,52),(32,25),(33,5)]) (F 14 16 [(14,1),(19,10),(23,22),(26,9),(31,10)])) (I [(19,1),(24,1),(26,1),(27,1)])],[F 0 0 [(23,46)],F 0 0 [(11,20),(14,14),(23,46),(25,15)],H 4 10 2 1 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (F 14 11 [(19,6),(23,26),(25,1),(32,15),(33,3)]) (F 14 5 [(19,6),(23,26),(26,5),(31,6)])) (I [(19,1),(24,1),(26,1),(27,1)])],[Z,Z,F 0 0 [(9,23),(19,23),(25,60)],F 0 0 [(9,30),(19,8),(25,60)],F 0 0 [(9,30),(18,21),(25,60)]],[Z,Z,Z,F 0 0 [(9,32),(19,32),(23,58),(25,15)],H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(29,1),(31,9)]) (F 0 16 [(14,16),(19,27),(24,2),(26,1),(32,94),(33,22)]) (H 6 6 2 2 0 (I [(31,1),(32,1)]) (H 6 6 2 1 0 (I [(31,1),(36,1)]) (F 0 0 [(14,16),(19,11),(24,16),(26,31),(31,11),(39,7)]) (I [(33,1),(36,1)])) (F 0 0 [(11,28),(14,16),(18,17),(23,26),(26,17),(32,32)]))) (I [(19,1),(24,1),(26,1),(27,1)])],[F 0 0 [(17,1),(20,1),(21,1),(22,1)]]]
noncomputable def m_P10_7 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(5,60),(4,44)],[(4,44),(3,16)],[(3,16)],[(5,44),(4,16)],[(5,44)]],[[(4,60)],[(3,49)],[(2,6)],[(2,5)],[],[(5,60)]],[],[[(4,27)],[(4,27),(3,17)],[(4,27),(3,17)],[(3,16)],[(4,60),(3,46)],[(4,31)]],[],[[(3,11)],[(3,17)],[(3,16)],[(3,16)],[],[(5,17)]],[[(4,60)],[(3,45)],[(2,27)],[(1,27)],[(3,21)],[(4,60)]],[[(3,32)],[(2,24)],[(2,32)],[(2,32)],[],[(4,32)]]]
noncomputable def cc_P10_7 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,11),(25,32)],H 4 9 3 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 3 1 0 (I [(19,2),(24,2),(29,1),(31,8)]) (L 44 64 4 [(19,196),(24,196),(26,112),(32,49),(34,49)]) (H 6 6 3 2 0 (I [(31,1),(32,1)]) (L 0 0 2 [(19,98),(24,22),(26,34),(31,21),(35,11)]) (H 7 7 3 2 0 (I [(32,1),(33,1)]) (L 0 0 2 [(19,98),(24,22),(26,34),(34,1),(36,11)]) (F 0 0 [(19,60),(26,28),(33,60)])))) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 9 3 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 6 3 2 0 (I [(19,2),(24,2),(29,1),(31,8)]) (L 54 0 2 [(18,22),(24,22),(26,34),(32,22),(34,11)]) (H 7 7 3 2 0 (I [(31,1),(32,1)]) (L 0 0 2 [(18,22),(24,22),(26,34),(33,1),(35,11)]) (F 0 0 [(26,28),(32,60)]))) (I [(19,1),(24,1),(26,1),(27,1)])],[Z,F 0 0 [(25,24)],H 4 9 3 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 6 3 2 0 (I [(19,2),(24,2),(29,1),(31,8)]) (H 5 5 3 0 0 (I [(19,2),(24,2),(33,1),(35,6)]) (F 17 0 [(19,32),(24,4),(25,7),(36,80),(37,16)]) (L 0 0 3 [(19,115),(24,44),(26,43),(34,16),(35,19)])) (H 7 7 3 2 0 (I [(31,1),(32,1)]) (H 7 7 3 1 0 (I [(31,1),(36,1)]) (F 0 0 [(19,49),(24,36),(26,25),(33,23),(39,8)]) (I [(33,1),(36,1)])) (F 0 0 [(19,49),(24,4),(26,25),(32,49)]))) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 9 3 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 6 3 2 0 (I [(19,2),(24,2),(29,1),(31,8)]) (L 59 0 3 [(18,7),(24,34),(26,53),(34,11)]) (F 0 0 [(11,22),(18,17),(23,18),(26,3),(31,27)])) (I [(19,1),(24,1),(26,1),(27,1)]),F 24 0 [(4,1),(11,21),(18,32),(23,17),(26,3)]],[Z,F 0 0 [(11,6),(23,27),(25,32)],F 17 0 [(23,10),(25,15)],F 27 0 [(18,17),(25,5)]],[F 0 0 [(23,27)],F 0 0 [(11,5),(23,27),(25,32)],F 16 0 [(23,11),(25,16)]],[Z,Z,H 4 9 3 0 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(24,2),(29,1),(31,8)]) (F 0 0 [(19,138),(24,209),(26,138),(31,23),(34,23)]) (F 0 0 [(19,46),(24,25),(26,46),(31,46)])) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 9 3 0 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(24,2),(29,1),(31,8)]) (F 0 0 [(19,164),(24,279),(26,180),(31,30),(34,30)]) (F 0 0 [(19,44),(24,39),(26,60),(31,60)])) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 9 3 0 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(24,2),(29,1),(31,8)]) (F 0 0 [(19,136),(24,279),(26,180),(31,30),(34,30)]) (F 0 0 [(19,16),(24,39),(26,60),(31,60)])) (I [(19,1),(24,1),(26,1),(27,1)])],[Z,Z,Z,H 4 9 3 0 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(24,2),(29,1),(31,8)]) (L 0 0 2 [(19,186),(24,190),(26,122),(31,31),(34,31)]) (F 0 0 [(19,31),(23,29),(25,1),(31,31)])) (I [(19,1),(24,1),(26,1),(27,1)]),H 4 9 3 2 0 (I [(4,1),(19,1),(24,1),(27,3)]) (H 5 5 3 1 0 (I [(19,2),(24,2),(29,1),(31,8)]) (L 0 0 4 [(19,64),(24,116),(26,112),(31,95),(34,29)]) (H 6 6 3 2 0 (I [(31,1),(32,1)]) (L 0 0 6 [(19,38),(24,58),(26,110),(31,99),(35,29)]) (F 0 0 [(11,29),(18,13),(23,29),(25,1),(32,31)]))) (I [(19,1),(24,1),(26,1),(27,1)])],[L 0 0 3 [(15,1),(17,3),(20,3),(21,3),(22,3),(24,4),(26,3)]]]
noncomputable def m_P10_8 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[[(5,60)],[(5,60),(4,53)],[(4,45)],[(3,7)],[(5,60),(4,39)],[(5,29)]],[[(4,42)],[(3,40)],[(2,8)],[(2,30)],[],[(5,60)]],[],[[(4,28)],[(4,28),(3,25)],[(4,28),(3,25)],[(3,25)],[(4,42),(3,34)],[(4,33)]],[],[[(3,14)],[(3,15)],[],[(3,31)],[],[(5,31)]],[[(4,60)],[(3,33)],[(2,41)],[(1,19)],[(3,27)],[(4,60)]]]
noncomputable def cc_P10_8 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,14)],H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (H 6 6 2 2 0 (I [(30,1),(31,1)]) (H 6 6 2 0 0 (I [(30,1),(35,1)]) (F 0 0 [(19,56),(24,10),(30,7),(38,7)]) (I [(32,1),(35,1)])) (F 0 0 [(11,14),(16,32),(19,28),(31,28)]))) (I [(19,1),(24,1),(26,1)]),H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 6 2 2 0 (I [(19,2),(24,2),(28,1),(30,9)]) (F 0 28 [(16,18),(18,4),(31,14),(33,7)]) (F 0 0 [(11,14),(16,32),(18,32),(30,28)])) (I [(19,1),(24,1),(26,1)])],[Z,Z,H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (H 6 6 2 2 0 (I [(30,1),(31,1)]) (L 0 0 2 [(19,70),(24,14),(30,35),(34,5)]) (F 0 0 [(11,15),(16,8),(19,25),(31,25)]))) (I [(19,1),(24,1),(26,1)]),H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 6 2 2 0 (I [(19,2),(24,2),(28,1),(30,9)]) (L 10 102 4 [(24,28),(31,50),(33,25)]) (F 0 0 [(11,12),(16,5),(18,25),(30,28)])) (I [(19,1),(24,1),(26,1)]),F 28 0 [(11,12),(16,5),(18,32)]],[Z,F 0 0 [(11,8),(16,41)],H 4 10 2 1 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 0 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (H 6 6 2 0 0 (I [(30,1),(31,1)]) (L 0 0 2 [(19,150),(24,118),(32,25),(34,25)]) (F 0 0 [(16,16),(19,25),(31,25)]))) (I [(19,1),(24,1),(26,1)]),F 8 20 [(16,33),(18,17)]],[F 0 0 [(16,19)],F 0 0 [(11,30),(16,19)],H 4 10 2 4 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 3 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (F 7 0 [(12,6),(19,18),(24,6),(30,18)])) (I [(19,1),(24,1),(26,1)])],[Z,Z,H 4 10 2 0 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 0 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (H 6 6 2 0 0 (I [(30,1),(31,1)]) (F 0 0 [(19,102),(24,109),(32,17),(34,17)]) (F 0 0 [(19,34),(24,7),(31,34)]))) (I [(19,1),(24,1),(26,1)]),H 4 10 2 0 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 0 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (H 6 6 2 0 0 (I [(30,1),(31,1)]) (F 0 0 [(19,87),(24,141),(32,21),(34,21)]) (F 0 0 [(19,3),(24,15),(31,42)]))) (I [(19,1),(24,1),(26,1)]),H 4 10 2 0 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 0 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (F 0 0 [(18,18),(24,15),(30,42)])) (I [(19,1),(24,1),(26,1)])],[Z,Z,Z,H 4 10 2 0 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 0 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (H 6 6 2 0 0 (I [(30,1),(31,1)]) (L 0 0 2 [(19,198),(24,144),(32,33),(34,33)]) (F 0 0 [(16,27),(19,33),(31,33)]))) (I [(19,1),(24,1),(26,1)]),H 4 10 2 2 0 (I [(4,1),(19,1),(24,1),(26,3)]) (H 5 5 2 1 0 (I [(19,2),(24,2),(28,1),(30,9)]) (I [(19,2),(24,2),(31,5),(32,1)]) (H 6 6 2 2 0 (I [(30,1),(31,1)]) (L 0 0 2 [(19,44),(30,39),(34,9)]) (H 7 7 2 2 0 (I [(31,1),(32,1)]) (L 0 0 2 [(19,44),(31,21),(35,9)]) (F 0 0 [(11,27),(16,27),(19,4),(32,33)])))) (I [(19,1),(24,1),(26,1)])],[V 10 0 (F 0 0 [(17,1),(20,1),(21,1),(22,1),(25,1),(26,1)]) (I [(15,1),(24,4),(26,3)])]]
noncomputable def m_P10_9 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(3,60)],[(4,30)]],[[(5,52)],[(5,52),(4,32)],[(4,32),(3,18)],[(3,18)],[(5,60),(4,57)],[(5,21)]],[[(4,50)],[(3,23)],[(2,24)],[(2,23)],[],[(5,60)]],[],[[(4,38)],[(4,38),(3,30)],[(4,38),(3,30)],[(3,30)],[(4,22),(3,21)],[(4,31)]],[],[[(3,25)],[(3,12)],[(3,12)],[(3,11)],[],[(5,25)]],[],[],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_9 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,25)],H 4 11 0 2 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 5 0 1 0 (I [(19,2),(23,2),(28,1),(30,10)]) (L 0 78 6 [(19,300),(23,300),(32,25),(33,25)]) (F 0 0 [(11,12),(19,38),(23,38),(30,38)])) (I [(19,1),(23,1),(26,1)]),H 4 11 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 6 0 3 0 (I [(19,2),(23,2),(28,1),(30,10)]) (L 0 152 4 [(19,44),(23,12),(25,50),(31,50),(33,25)]) (F 0 13 [(11,25),(18,14),(22,22),(30,25)])) (I [(19,1),(23,1),(26,1)])],[Z,Z,F 0 18 [(4,4),(11,7),(19,16),(23,16)],F 12 26 [(11,11),(22,22)],F 12 26 [(11,11),(18,14),(22,22)]],[Z,F 0 0 [(11,24)],F 12 18 [(11,12)],F 12 26 [(11,12),(22,22)]],[Z,F 0 0 [(11,23),(22,30)],F 11 19 [(11,12)]],[Z,Z,F 0 0 [(9,21),(19,21),(22,39)],F 0 0 [(9,22),(18,35),(22,38)],F 0 0 [(9,22),(18,38),(22,38)]],[Z,Z,Z,F 0 0 [(9,31),(19,31),(23,1)],H 4 11 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 5 0 2 0 (I [(19,2),(23,2),(28,1),(30,10)]) (L 0 84 4 [(9,10),(14,240),(19,180),(23,144),(25,40),(31,5),(33,35)]) (H 6 6 0 2 0 (I [(30,1),(31,1)]) (L 0 63 3 [(14,180),(19,130),(23,103),(25,20),(32,45),(34,25)]) (F 0 0 [(11,29),(14,60),(19,10),(23,1),(31,31)]))) (I [(19,1),(23,1),(26,1)])],[F 0 0 [(17,1),(20,1),(21,1),(24,1),(25,1)]]]
noncomputable def m_P10_10 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(3,60)],[(4,30)]],[[(5,38)],[(4,38)],[(4,37),(3,22)],[(3,22)],[(5,60),(4,53)],[(5,30)]],[[(4,57)],[(3,19)],[(2,22)],[(2,22)],[],[(5,60)]],[],[[(4,41)],[(4,41),(3,33)],[(4,41),(3,33)],[(3,33)],[(4,13),(3,11)],[(4,35)]],[],[[(3,30)],[(3,8)],[(3,11)],[(3,11)],[],[(5,30)]],[],[[(3,18)],[(2,18)],[(2,12)],[(2,12)],[(3,60)],[(4,18)]],[[(2,14)],[(2,5)],[],[],[],[(5,41)]]]
noncomputable def cc_P10_10 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,14)],F 0 0 [(12,30),(14,14),(25,18)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,9)]) (L 0 22 2 [(14,28),(19,114),(23,114),(26,24),(32,75),(33,27)]) (F 0 0 [(11,16),(14,14),(19,41),(23,41),(26,23),(31,41)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 10 1 3 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 2 0 (I [(19,2),(23,2),(29,1),(31,9)]) (L 36 40 2 [(19,60),(23,16),(26,6),(32,48),(33,9),(34,9)]) (H 6 6 1 2 0 (I [(31,1),(32,1)]) (L 42 72 3 [(19,89),(23,23),(25,3),(33,51),(35,20)]) (F 14 0 [(11,16),(19,3),(22,19),(26,23),(32,27)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(14,5),(25,18)],H 4 10 1 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 55 182 11 [(19,154),(23,154),(25,17),(29,14)]) (I [(19,1),(23,1),(26,1),(27,1)]),F 18 23 [(11,1),(22,19)]],[Z,F 0 0 [(11,22),(25,12)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,9)]) (L 16 44 2 [(19,28),(23,28),(25,2),(32,49),(33,11)]) (F 11 11 [(19,11),(23,3),(26,10),(31,11)])) (I [(19,1),(23,1),(26,1),(27,1)]),F 12 29 [(11,10),(22,19)]],[Z,F 0 0 [(11,22),(22,30),(25,12)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,9)]) (L 16 44 2 [(19,28),(23,28),(25,2),(32,49),(33,11)]) (F 11 11 [(19,11),(23,3),(26,10),(31,11)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,Z,F 0 0 [(9,11),(19,11),(22,49),(25,60)],F 0 0 [(9,13),(18,40),(22,47),(25,60)],F 0 0 [(9,13),(18,47),(22,47),(25,60)]],[Z,Z,Z,F 0 0 [(9,35),(19,35),(23,5),(25,18)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,9)]) (F 0 5 [(14,41),(19,35),(23,35),(26,12),(32,45),(33,15)]) (H 6 6 1 2 0 (I [(31,1),(32,1)]) (L 0 0 6 [(14,246),(19,130),(23,130),(26,102),(31,135),(35,25)]) (F 0 0 [(11,25),(14,41),(19,5),(23,5),(26,17),(32,35)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[F 0 0 [(17,1),(20,1),(21,1),(24,1)]]]
noncomputable def m_P10_11 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(5,60),(4,59)],[(4,59),(3,33)],[(3,33),(2,32)],[(3,56)],[(4,32)]],[[(5,55)],[(5,55),(4,29)],[(4,29),(3,18)],[(3,18)],[(5,60),(4,29)],[(5,49)]],[[(4,51)],[(3,28)],[(2,22)],[(2,19)],[],[(5,60)]],[],[[(4,44)],[(4,44),(3,33)],[(4,44),(3,33)],[(3,32)],[(4,11),(3,4)],[(4,40)]],[],[[(3,35)],[(3,14)],[(3,7)],[(3,4)],[],[(5,35)]],[],[[(3,19)],[(2,14)],[(2,17)],[(2,19)],[(3,51)],[(4,19)]],[[(2,19)],[(2,14)],[(2,7)],[(2,4)],[],[(5,16)]]]
noncomputable def cc_P10_11 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,19)],H 4 9 2 4 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 4 0 (I [(19,2),(23,2),(29,1),(31,8)]) (L 0 0 6 [(14,114),(19,140),(23,140),(25,44),(32,35),(34,35)]) (F 0 0 [(14,19),(19,35),(23,35),(26,16),(31,35)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (F 0 9 [(14,19),(19,51),(23,51),(26,16),(32,5),(33,8)]) (F 0 0 [(11,7),(14,19),(19,44),(23,44),(26,25),(31,44)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (F 19 9 [(19,5),(26,16),(32,24),(33,8)]) (F 19 0 [(11,7),(18,11),(22,16),(26,25),(31,25)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(14,14),(25,14)],H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 70 39 5 [(19,70),(23,70),(26,56),(29,7)]) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (F 14 30 [(19,14),(22,1),(32,35),(33,7)]) (F 14 16 [(19,14),(22,15),(26,14),(31,14)])) (I [(19,1),(23,1),(26,1),(27,1)]),F 14 30 [(11,14),(18,11),(22,16)]],[Z,F 0 0 [(11,22),(14,7),(25,17)],H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (L 14 52 2 [(19,30),(23,30),(25,20),(32,75),(33,15)]) (F 7 11 [(19,15),(26,5),(31,15)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (L 14 74 2 [(19,30),(25,20),(32,75),(33,15)]) (F 7 22 [(19,15),(22,15),(26,5),(31,15)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(11,19),(14,4),(22,32),(25,19)],H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (L 8 56 2 [(19,30),(23,28),(25,30),(32,75),(33,15)]) (F 5 13 [(19,14),(22,1),(31,14)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,Z,F 0 0 [(9,4),(19,4),(22,52),(25,51)],F 0 0 [(9,11),(18,18),(22,45),(25,51)],F 0 0 [(9,11),(18,49),(22,45),(25,51)]],[Z,Z,Z,F 0 0 [(9,40),(19,40),(23,8),(25,19)],H 4 9 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (L 0 10 2 [(14,32),(19,32),(23,66),(26,32),(32,55),(33,25)]) (F 0 0 [(11,20),(14,16),(18,9),(23,8),(26,21),(31,40)])) (I [(19,1),(23,1),(26,1),(27,1)])],[F 0 0 [(17,1),(20,1),(21,1),(24,1)]]]
noncomputable def m_P10_12 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(3,60)],[(4,30)]],[[(5,60)],[(5,58),(4,20)],[(4,20),(3,19)],[(3,21)],[(5,60),(4,23)],[(5,58)]],[[(4,46)],[(3,46)],[(2,28)],[],[],[(5,60)]],[],[[(4,23)],[(4,23),(3,20)],[(4,23),(3,19)],[(3,20)],[(4,58),(3,49)],[(4,29)]],[],[[(3,19)],[(3,20)],[(3,20)],[(3,19)],[],[(5,2)]],[],[[(3,38)],[(2,31)],[(2,23)],[(2,23)],[(4,6)],[(4,43)]]]
noncomputable def cc_P10_12 : ℕ → ℕ → CapCert := gC [[Z,Z,H 4 8 3 4 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 0 0 9 [(19,133),(23,133),(25,209),(30,19)]) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 0 0 180 [(19,7128),(23,7128),(25,400),(29,345),(30,576)]) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 6 3 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (L 92 0 4 [(18,56),(22,56),(26,32),(32,46),(34,23)]) (F 0 0 [(18,14),(22,14),(26,8),(31,46)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(25,31)],H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 3 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (L 0 0 2 [(19,92),(23,92),(26,30),(31,27),(34,13)]) (L 0 0 3 [(19,112),(23,112),(26,19),(30,13),(31,21)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 6 3 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (L 80 0 4 [(19,104),(22,56),(26,60),(32,34),(34,23)]) (F 0 0 [(19,26),(22,14),(26,15),(31,46)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 69 0 6 [(18,118),(22,130),(26,44),(30,23)]) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 0 0 9 [(19,196),(23,196),(25,11),(30,28)]) (I [(19,1),(23,1),(26,1),(27,1)]),F 20 0 [(11,8),(22,10),(25,3)],F 23 0 [(11,5),(22,37)]],[Z,F 0 0 [(22,30),(25,23)],F 20 0 [(18,1),(22,10),(25,3)]],[Z,Z,H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(23,2),(29,1),(31,7)]) (L 0 0 10 [(19,1568),(23,968),(26,1470),(33,49),(34,245)]) (F 0 0 [(19,49),(22,11),(26,49),(31,49)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(23,2),(29,1),(31,7)]) (L 0 0 5 [(19,813),(23,628),(26,840),(33,29),(34,145)]) (F 0 0 [(19,35),(22,2),(26,52),(31,58)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(23,2),(29,1),(31,7)]) (L 0 0 5 [(19,628),(23,628),(26,840),(33,29),(34,145)]) (F 0 0 [(18,2),(22,2),(26,52),(31,58)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,Z,Z,H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 3 0 0 (I [(19,2),(23,2),(29,1),(31,7)]) (L 0 0 10 [(19,928),(23,628),(26,440),(33,29),(34,145)]) (F 0 0 [(19,29),(22,1),(25,14),(31,29)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 3 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (H 5 5 3 0 0 (I [(31,1),(35,1)]) (L 0 0 2 [(19,58),(23,114),(26,88),(31,29),(34,2),(38,27)]) (I [(32,1),(35,1)])) (H 6 6 3 1 0 (I [(31,1),(32,1)]) (L 0 0 4 [(19,8),(23,120),(26,68),(31,23),(35,31)]) (F 0 0 [(19,2),(23,30),(26,17),(32,60)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[V 10 0 (F 0 0 [(17,1),(20,1),(21,1),(24,1),(27,1)]) (I [(15,1),(26,3),(27,3)])]]
noncomputable def m_P10_13 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(3,60)],[(4,30)]],[[(5,49)],[(5,49),(4,33)],[(4,33),(3,19)],[(3,19)],[(4,60)],[(5,19)]],[[(4,57)],[(3,30)],[(2,20)],[(2,16)],[],[(5,57)]],[],[[(4,29)],[(3,29)],[(3,29)],[(3,29)],[(3,34)],[(4,29)]],[],[[(3,29)],[(3,15)],[(3,10)],[(3,6)],[],[(5,29)]],[[(4,60)],[(3,42)],[(2,37)],[(1,41)],[],[(4,60)]],[],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_13 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,29)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 0 34 11 [(19,513),(23,513),(24,147),(30,57)]) (I [(19,1),(23,1),(25,1),(27,1)]),H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 6 1 2 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (F 15 14 [(19,8),(22,3),(24,17),(32,14),(34,7)]) (H 7 7 1 3 0 (I [(31,1),(32,1)]) (H 7 7 1 1 0 (I [(31,1),(36,1)]) (F 0 0 [(19,8),(22,3),(24,3),(33,6),(39,7)]) (I [(33,1),(36,1)])) (F 0 0 [(11,28),(18,20),(22,31),(24,31),(32,29)]))) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,H 4 10 1 1 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 5 1 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,2),(23,2),(25,2),(32,5),(33,1)]) (F 0 0 [(11,1),(19,29),(23,29),(24,13),(31,29)])) (I [(19,1),(23,1),(25,1),(27,1)]),H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 6 1 2 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (L 30 86 4 [(19,44),(22,64),(24,78),(32,30),(34,15)]) (F 0 0 [(11,1),(18,4),(22,31),(24,13),(31,29)])) (I [(19,1),(23,1),(25,1),(27,1)]),F 29 0 [(11,1),(18,20),(22,31),(24,13)]],[Z,F 0 0 [(11,20),(24,37)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,2),(23,2),(25,2),(32,5),(33,1)]) (H 6 6 1 2 0 (I [(31,1),(32,1)]) (L 0 48 2 [(19,30),(23,18),(24,44),(33,5),(35,5)]) (F 0 9 [(19,10),(22,1),(24,17),(32,20)]))) (I [(19,1),(23,1),(25,1),(27,1)]),F 20 9 [(18,4),(22,31),(24,17)]],[F 0 0 [(24,41)],F 0 0 [(11,16),(22,30),(24,41)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,2),(23,2),(25,2),(32,5),(33,1)]) (F 6 13 [(19,10),(22,1),(24,25),(31,10)])) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,H 4 10 1 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 6 1 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (F 0 0 [(19,102),(23,42),(25,102),(34,17)]) (F 0 0 [(19,34),(22,26),(25,34),(31,34)])) (I [(19,1),(23,1),(25,1),(27,1)]),H 4 10 1 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 6 1 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (F 0 0 [(19,42),(23,42),(25,102),(34,17)]) (F 0 0 [(18,26),(22,26),(25,34),(31,34)])) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,Z,F 0 0 [(9,29),(19,29),(22,1),(24,60)],H 4 10 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,2),(23,2),(25,2),(32,5),(33,1)]) (H 6 6 1 2 0 (I [(31,1),(32,1)]) (F 0 14 [(14,60),(19,38),(23,27),(24,17),(33,6),(35,7)]) (H 7 7 1 3 0 (I [(32,1),(33,1)]) (H 7 7 1 1 0 (I [(32,1),(37,1)]) (F 0 0 [(14,60),(19,38),(23,27),(24,3),(34,6),(40,7)]) (I [(34,1),(37,1)])) (F 0 0 [(11,28),(14,60),(19,10),(22,1),(24,31),(33,29)])))) (I [(19,1),(23,1),(25,1),(27,1)])],[F 0 0 [(17,1),(20,1),(21,1),(26,1)]]]
noncomputable def m_P10_14 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(3,60)],[(4,30)]],[[(5,60)],[(5,60),(4,35)],[(4,35),(3,13)],[(3,13)],[(5,60),(4,21)],[(5,51)]],[[(4,33)],[(3,33)],[(2,34)],[(2,20)],[],[(5,60)]],[],[[(4,34)],[(4,34),(3,33)],[(4,34),(3,33)],[(3,33)],[(4,20)],[(4,53)]],[],[[(3,17)],[(3,17)],[(3,13)],[(3,13)],[],[(5,17)]],[[(4,60)],[(3,25)],[(2,22)],[(1,22)],[(3,51)],[(4,60)]],[[(3,18)],[(3,18),(2,17)],[(2,17)],[(2,17)],[(3,51)],[(4,17)]],[[(2,17)],[(2,17)],[(2,13)],[(2,13)]]]
noncomputable def cc_P10_14 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,17)],F 0 0 [(12,17),(14,17),(26,18)],H 4 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (L 51 19 3 [(19,64),(23,64),(24,49),(27,45),(31,8)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (F 18 1 [(18,26),(22,26),(24,27),(27,15),(32,15)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[Z,F 0 0 [(14,17),(26,17)],H 4 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (F 0 0 [(14,17),(19,33),(23,33),(25,8),(27,15),(32,33)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (F 18 1 [(18,1),(22,26),(25,8),(27,15),(32,15)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),F 25 9 [(11,8),(18,26),(22,26)]],[Z,F 0 0 [(11,34),(14,13),(24,22),(26,17)],H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (H 6 6 2 1 0 (I [(32,1),(33,1)]) (H 6 6 2 0 0 (I [(32,1),(37,1)]) (F 13 0 [(19,60),(23,43),(25,71),(27,36),(34,10),(40,10)]) (I [(34,1),(37,1)])) (F 13 0 [(11,1),(19,20),(23,3),(25,11),(27,16),(33,20)]))) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (F 17 0 [(18,1),(22,26),(25,12),(27,17),(32,17)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[F 0 0 [(24,22)],H 4 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 7 2 2 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (L 0 0 3 [(14,39),(19,40),(22,50),(24,6),(26,31),(33,30),(35,10)]) (F 0 0 [(14,13),(19,20),(22,10),(24,2),(27,3),(32,20)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (H 6 6 2 0 0 (I [(32,1),(33,1)]) (F 13 0 [(19,60),(23,43),(25,71),(27,36),(34,10),(36,10)]) (F 13 0 [(19,20),(23,3),(25,11),(27,16),(33,20)]))) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[Z,Z,F 0 0 [(22,60),(24,51),(26,51)],H 4 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (H 6 6 2 0 0 (I [(32,1),(33,1)]) (F 0 0 [(19,39),(25,29),(26,11),(34,10),(36,10)]) (F 0 0 [(18,1),(22,40),(24,31),(26,31),(33,20)]))) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (F 0 0 [(18,40),(22,40),(24,31),(26,31),(32,20)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[Z,Z,Z,H 4 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (H 6 6 2 0 0 (I [(32,1),(33,1)]) (L 0 0 2 [(19,318),(23,258),(25,304),(27,178),(34,53),(36,53)]) (F 0 0 [(19,53),(23,23),(24,7),(27,36),(33,53)]))) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 9 2 1 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (I [(19,2),(23,2),(25,2),(33,5),(34,1)]) (H 6 6 2 1 0 (I [(32,1),(33,1)]) (H 6 6 2 0 0 (I [(32,1),(37,1)]) (F 0 0 [(19,74),(23,95),(25,101),(27,72),(34,1),(40,18)]) (I [(34,1),(37,1)])) (F 0 0 [(11,7),(19,2),(23,23),(24,7),(27,36),(33,53)]))) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[F 0 0 [(17,1),(20,1),(21,1)]]]
noncomputable def m_P10_15 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(3,60)],[(4,30)]],[[(5,60)],[(5,60),(4,30)],[],[(3,30)],[(5,60),(4,30)],[(5,60)]],[],[],[[(4,30)],[(3,30)],[(3,30)],[(3,30)],[(3,30)],[(4,30)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[[(4,60)],[(3,60)],[(2,30)],[],[(3,30)],[(4,60)]],[[(3,27)],[(2,12)],[(2,27)],[(2,27)],[(4,27),(3,12)],[(4,42)]]]
noncomputable def cc_P10_15 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(26,27)],F 0 15 [(4,5),(19,20),(23,20),(24,40),(26,12)],F 27 3 [(18,30),(22,30),(24,33)]],[Z,F 0 0 [(26,12)],H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (L 0 0 84 [(19,5220),(23,5220),(25,2700),(27,4032),(30,91),(31,630)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),F 15 15 [(22,30),(24,45)],F 15 15 [(18,30),(22,30),(24,45)]],[Z,F 0 0 [(24,30),(26,27)],H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 5 3 1 0 (I [(19,2),(23,2),(25,2),(30,1),(32,7)]) (I [(19,4),(23,4),(25,8),(27,4),(33,1),(35,1)]) (L 0 0 2 [(19,120),(23,60),(25,120),(27,66),(31,15),(32,15)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),F 27 3 [(22,30),(24,3)]],[Z,F 0 0 [(22,30),(26,27)],H 4 8 3 1 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 6 6 3 0 0 (I [(19,4),(23,4),(25,8),(27,4),(31,1),(32,3)]) (L 0 0 2 [(19,60),(23,60),(25,180),(27,66),(32,15),(35,15)]) (F 0 0 [(25,30),(27,3),(32,30)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[Z,Z,H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (F 0 0 [(19,70),(23,10),(25,80),(27,58),(31,10)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (F 0 0 [(19,40),(23,10),(25,80),(27,43),(31,10)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (F 0 0 [(19,10),(23,10),(25,80),(27,43),(31,10)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[Z,Z,Z,H 4 8 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (F 0 0 [(19,70),(23,40),(25,50),(27,28),(31,10)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 4 8 3 1 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 6 6 3 0 0 (I [(19,4),(23,4),(25,8),(27,4),(31,1),(32,3)]) (L 0 0 2 [(23,60),(25,60),(27,36),(32,15),(35,15)]) (F 0 0 [(18,30),(24,30),(26,12),(32,30)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[H 4 8 3 2 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 5 6 3 1 0 (I [(19,2),(23,2),(25,2),(30,1),(32,7)]) (I [(19,4),(23,4),(25,8),(27,4),(33,2),(35,1)]) (H 7 7 3 1 0 (I [(32,1),(33,1)]) (H 7 7 3 0 0 (I [(32,1),(37,1)]) (V 7 0 (L 0 0 6 [(15,2),(19,12),(21,6),(23,12),(25,32),(27,18),(34,15),(40,3),(41,6)]) (L 0 0 3 [(15,1),(19,3),(23,3),(25,7),(27,6),(33,3),(41,3)])) (I [(34,1),(37,1)])) (L 0 0 3 [(15,1),(19,3),(23,3),(25,7),(27,6),(33,3)]))) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])]]
noncomputable def m_P10_16 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,33)],[(2,33)],[(3,54)],[(4,33)]],[[(5,46)],[],[(3,27)],[(3,47)],[(5,60),(4,47)],[(5,60)]],[[(4,40)],[(3,40)],[(2,20)],[(2,27)],[],[(5,53)]],[],[[(4,20)],[(3,20)],[(3,20)],[(3,20)],[(4,60),(3,47)],[(4,33)]],[],[[(3,20)],[(3,20)],[],[(3,20)],[],[(5,20)]],[[(4,60)],[(3,52)],[(2,33)],[(1,13)],[(3,22)],[(4,60)]]]
noncomputable def cc_P10_16 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,20)],L 0 0 3 [(4,20),(11,40),(16,100),(19,80),(23,80)],H 5 9 2 3 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 2 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,4),(23,4),(25,6),(32,3),(34,1)]) (H 7 7 2 1 0 (I [(31,1),(32,1)]) (F 0 0 [(16,10),(18,6),(22,20),(33,5),(35,5)]) (F 0 0 [(16,20),(18,6),(22,20),(32,40)]))) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,H 5 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 0 0 11 [(16,132),(19,370),(23,370),(29,5),(30,35)]) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 0 20 11 [(16,132),(19,360),(22,280),(30,40)]) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,F 0 0 [(11,20),(16,33)],H 5 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 2 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,8),(23,8),(25,12),(30,1),(32,8),(34,1)]) (F 0 0 [(16,13),(18,7),(22,13),(31,20)])) (I [(19,1),(23,1),(25,1),(27,1)]),F 20 0 [(16,13),(18,7),(22,40)]],[F 0 0 [(16,13)],F 0 0 [(11,27),(16,13),(22,33)],H 5 9 2 4 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 1040 0 80 [(18,1894),(22,774),(25,924),(29,35),(30,49)]) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,H 5 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 2 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (L 0 0 2 [(19,282),(23,174),(25,332),(32,47),(34,47)]) (H 7 7 2 0 0 (I [(31,1),(32,1)]) (L 0 0 2 [(19,282),(23,174),(25,332),(33,141),(35,47)]) (F 0 0 [(19,47),(22,7),(25,25),(32,47)]))) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 2 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (F 0 0 [(19,133),(23,126),(25,218),(32,30),(34,30)]) (H 7 7 2 0 0 (I [(31,1),(32,1)]) (F 0 0 [(19,133),(23,126),(25,218),(33,90),(35,30)]) (F 0 0 [(19,13),(23,6),(25,38),(32,60)]))) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 2 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (F 0 0 [(19,120),(23,126),(25,218),(32,30),(34,30)]) (F 0 0 [(23,6),(25,38),(31,60)])) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,Z,H 5 9 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 0 0 5 [(19,297),(23,132),(25,63),(30,33)]) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 2 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,8),(23,8),(25,12),(30,1),(32,8),(34,1)]) (H 7 7 2 1 0 (I [(31,1),(32,1)]) (F 0 0 [(18,7),(23,20),(25,3),(31,8),(35,5)]) (F 0 0 [(16,7),(18,7),(23,20),(32,53)]))) (I [(19,1),(23,1),(25,1),(27,1)])],[V 10 0 (F 0 0 [(17,1),(20,1),(21,1),(26,1),(27,1)]) (I [(15,1),(25,4),(27,3)])]]
noncomputable def m_P10_17 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(5,60),(4,58)],[(4,58),(3,31)],[(2,31)],[(3,60)],[(4,31)]],[[(5,60)],[(5,47),(4,18)],[(3,11)],[(3,31)],[(5,60),(4,55)],[(5,36)]],[[(4,43)],[(3,35)],[(2,36)],[(2,12)],[],[(5,54)]],[],[[(4,38)],[(3,36)],[(3,36)],[(3,38)],[(4,10),(3,8)],[(4,40)]],[],[[(3,24)],[(3,18)],[(3,11)],[(3,7)],[],[(5,24)]],[],[],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_17 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,24)],L 0 0 3 [(4,24),(10,14),(11,33),(19,152),(23,152)],H 4 10 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 6 0 2 0 (I [(19,2),(23,2),(28,1),(30,9)]) (F 0 38 [(19,26),(23,26),(25,24),(31,24),(33,12)]) (H 7 7 0 2 0 (I [(30,1),(31,1)]) (L 0 94 4 [(18,12),(22,12),(32,37),(34,19)]) (F 0 0 [(11,5),(18,22),(22,22),(31,38)]))) (I [(19,1),(23,1),(26,1)])],[Z,Z,H 4 10 0 2 0 (I [(4,1),(19,1),(23,1),(26,3)]) (L 0 0 770 [(10,5159),(19,42680),(23,42680),(29,2450)]) (I [(19,1),(23,1),(26,1)]),H 4 10 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 6 0 2 0 (I [(19,2),(23,2),(28,1),(30,9)]) (F 0 36 [(19,36),(23,14),(25,18),(31,18),(33,9)]) (F 0 1 [(19,18),(22,22),(30,35)])) (I [(19,1),(23,1),(26,1)]),F 18 18 [(11,17),(18,11),(22,24)]],[Z,F 0 0 [(11,36)],H 4 10 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 6 0 2 0 (I [(19,2),(23,2),(28,1),(30,9)]) (L 0 372 12 [(10,26),(19,386),(23,386),(25,168),(31,168),(33,75)]) (H 7 7 0 2 0 (I [(30,1),(31,1)]) (L 0 66 6 [(19,194),(23,74),(30,95),(34,11)]) (F 0 0 [(19,25),(23,5),(31,36)]))) (I [(19,1),(23,1),(26,1)]),H 4 10 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 6 0 2 0 (I [(19,2),(23,2),(28,1),(30,9)]) (L 0 144 4 [(10,2),(19,102),(23,14),(25,56),(31,56),(33,25)]) (F 0 0 [(19,25),(22,22),(30,36)])) (I [(19,1),(23,1),(26,1)])],[Z,F 0 0 [(11,12),(22,31)],L 0 93 3 [(4,7),(11,8),(19,28),(23,28)]],[Z,Z,L 0 0 3 [(10,8),(19,32),(22,148)],L 0 0 3 [(10,10),(18,125),(22,140)],L 0 0 3 [(10,10),(18,140),(22,140)]],[Z,Z,Z,L 0 0 3 [(10,40),(19,160),(23,67)],H 4 10 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 5 6 0 2 0 (I [(19,2),(23,2),(28,1),(30,9)]) (L 0 62 2 [(14,120),(19,68),(23,78),(25,12),(31,12),(33,15)]) (H 7 7 0 2 0 (I [(30,1),(31,1)]) (L 0 0 3 [(14,180),(19,40),(23,55),(30,85),(34,7)]) (F 0 0 [(11,14),(14,60),(19,4),(23,9),(31,40)]))) (I [(19,1),(23,1),(26,1)])],[F 0 0 [(17,1),(20,1),(21,1),(24,1),(25,1)]]]
noncomputable def m_P10_18 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(4,60),(3,52)],[(4,38)]],[[(5,59)],[(5,59),(4,20)],[(3,21)],[(3,21)],[(5,60),(4,42)],[(5,38)]],[[(4,21)],[(3,39)],[(2,21)],[(2,39)],[],[(5,60)]],[],[[(4,40)],[(3,40)],[(3,40)],[(3,40)],[(4,1)],[(4,40)]],[],[[(3,20)],[(3,20)],[(3,2)],[(3,19)],[],[(5,19)]],[],[[(3,27)],[(2,5)],[(2,23)],[(2,5)],[(3,60)],[(4,27)]],[[(2,17)],[],[],[],[],[(5,43)]]]
noncomputable def cc_P10_18 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,17)],F 0 0 [(12,20),(14,17),(25,27)],L 51 0 3 [(4,3),(10,20),(19,92),(23,92),(25,21)],F 21 19 [(18,19),(22,20),(25,6)]],[Z,F 0 0 [(25,5)],H 4 9 1 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 0 0 6 [(10,40),(19,394),(23,394),(26,90),(29,1),(30,28)]) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(19,4),(23,4),(32,1),(34,1)]) (H 6 6 1 1 0 (I [(31,1),(32,1)]) (L 0 80 4 [(19,156),(22,4),(26,60),(31,23),(35,19)]) (F 0 1 [(19,20),(22,20),(26,34),(32,39)]))) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 1 3 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 6 1 2 0 (I [(19,2),(23,2),(29,1),(31,8)]) (L 20 118 4 [(22,4),(26,22),(32,16),(34,19)]) (F 0 1 [(18,19),(22,20),(26,34),(31,39)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(11,21),(25,23)],H 4 9 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(19,4),(23,4),(32,1),(34,1)]) (H 6 6 1 1 0 (I [(31,1),(32,1)]) (L 0 120 4 [(19,84),(23,84),(25,52),(31,7),(35,11)]) (F 0 19 [(19,19),(23,10),(25,2),(32,21)]))) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(19,4),(23,4),(32,1),(34,1)]) (H 6 6 1 1 0 (I [(31,1),(32,1)]) (L 0 152 4 [(19,84),(22,4),(25,84),(33,49),(35,19)]) (F 0 19 [(19,19),(22,20),(25,2),(32,21)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,H 4 9 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 7 1 2 0 (I [(19,2),(23,2),(29,1),(31,8)]) (L 0 0 2 [(19,52),(22,8),(25,10),(32,39),(34,13)]) (F 0 0 [(19,39),(23,9),(26,34),(31,39)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 9 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(19,4),(23,4),(32,1),(34,1)]) (H 6 6 1 1 0 (I [(31,1),(32,1)]) (F 0 21 [(19,39),(23,30),(26,14),(31,4),(35,5)]) (F 0 1 [(19,19),(23,10),(26,34),(32,39)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,Z,F 0 0 [(22,52),(25,60)],L 0 0 3 [(10,1),(18,122),(22,176),(25,180)],L 0 0 3 [(10,1),(18,176),(22,176),(25,180)]],[Z,Z,Z,L 0 0 3 [(10,40),(19,160),(23,46),(25,81)],H 4 9 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 1 1 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(19,4),(23,4),(32,1),(34,1)]) (H 6 6 1 1 0 (I [(31,1),(32,1)]) (L 0 84 4 [(14,172),(19,172),(23,172),(25,32),(33,47),(35,41)]) (H 7 7 1 2 0 (I [(32,1),(33,1)]) (L 0 0 3 [(14,129),(19,46),(23,46),(26,39),(32,70),(36,10)]) (F 0 0 [(14,43),(19,22),(23,22),(26,33),(33,60)])))) (I [(19,1),(23,1),(26,1),(27,1)])],[F 0 0 [(17,1),(20,1),(21,1),(24,1)]]]
noncomputable def m_P10_19 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(5,60),(4,53)],[(4,53),(3,34)],[(3,34),(2,33)],[(3,60)],[(4,33)]],[[(5,60)],[(5,60),(4,34)],[(4,34),(3,13)],[(3,13)],[(5,60),(4,13)],[(5,60)]],[[(4,40)],[(3,40)],[(2,40)],[],[],[(5,60)]],[],[[(4,40)],[(3,40)],[(3,40)],[(3,40)],[],[(4,40)]],[],[[(3,20)],[(3,7)],[(3,13)],[(3,20)],[],[(5,20)]],[],[[(3,23)],[(2,20)],[(2,17)],[(2,13)],[(4,47),(3,23)],[(4,47)]],[[(2,20)],[(2,7)],[(2,13)],[(2,13)],[],[(5,7)]]]
noncomputable def cc_P10_19 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,20)],F 0 0 [(12,20),(14,20),(25,23)],L 0 0 3 [(4,30),(10,10),(14,60),(19,160),(23,160),(26,21)],H 4 8 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (H 6 6 2 1 0 (I [(31,1),(32,1)]) (F 20 20 [(26,7),(33,15),(35,5)]) (F 20 0 [(18,20),(22,20),(26,17),(32,20)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(14,7),(25,20)],H 4 8 2 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 0 0 3 [(14,21),(19,280),(23,280),(26,140),(30,40)]) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (H 6 6 2 1 0 (I [(31,1),(32,1)]) (L 28 108 4 [(19,132),(23,56),(26,26),(33,57),(35,27)]) (F 7 0 [(19,6),(22,13),(26,20),(32,33)]))) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (F 20 0 [(18,20),(22,20),(26,20),(31,20)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,H 4 8 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (L 0 0 9 [(14,117),(19,280),(23,280),(26,47),(30,40)]) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (H 6 6 2 1 0 (I [(31,1),(32,1)]) (H 6 6 2 0 0 (I [(31,1),(36,1)]) (L 26 0 2 [(19,162),(23,120),(26,100),(33,27),(39,27)]) (I [(33,1),(36,1)])) (F 13 0 [(19,27),(23,6),(26,23),(32,27)]))) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (H 6 6 2 1 0 (I [(31,1),(32,1)]) (L 52 84 4 [(19,108),(23,32),(26,50),(33,39),(35,21)]) (F 13 0 [(19,6),(22,13),(26,23),(32,27)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(14,13),(22,33),(25,13)],H 4 8 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 1 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (H 6 6 2 0 0 (I [(31,1),(32,1)]) (F 13 0 [(19,67),(23,46),(26,47),(33,3),(35,10)]) (F 0 0 [(14,13),(19,27),(23,6),(26,27),(32,40)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,Z,F 0 0 [(22,60),(25,23)],F 0 0 [(18,13),(22,60),(25,47)],F 0 0 [(18,60),(22,60),(25,47)]],[Z,Z,Z,H 4 8 2 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (F 0 0 [(19,40),(23,7),(25,7),(31,40)])) (I [(19,1),(23,1),(26,1),(27,1)]),H 4 8 2 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 2 0 0 (I [(19,2),(23,2),(29,1),(31,7)]) (I [(19,2),(23,2),(32,5),(33,1)]) (H 6 6 2 1 0 (I [(31,1),(32,1)]) (H 6 6 2 0 0 (I [(31,1),(36,1)]) (F 0 0 [(14,7),(19,20),(23,47),(26,13),(31,10),(39,10)]) (I [(33,1),(36,1)])) (F 0 0 [(14,7),(23,27),(26,13),(32,60)]))) (I [(19,1),(23,1),(26,1),(27,1)])],[F 0 0 [(17,1),(20,1),(21,1),(24,1)]]]
noncomputable def m_P10_20 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(3,60)],[],[(3,60)],[(4,60)]],[[(5,60)],[],[],[(3,60)],[(4,60)],[(5,60)]],[],[],[],[],[],[],[[(3,32)],[(2,32)],[(2,12)],[(2,32)],[(3,12)],[(4,32)]]]
noncomputable def cc_P10_20 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(25,32)],Z,F 0 0 [(18,60),(22,60),(25,32)]],[Z,F 0 0 [(25,32)],Z,F 0 0 [(22,60),(25,32)]],[Z,F 0 0 [(25,12)],F 0 0 [(22,60),(25,12)]],[Z,F 0 0 [(25,32)],F 0 0 [(18,60),(25,32)]],[Z,Z,F 0 0 [(22,60),(25,12)],F 0 0 [(18,60),(22,60),(25,12)]],[Z,Z,Z,F 0 0 [(22,60),(25,32)],F 0 0 [(18,60),(22,60),(25,32)]],[H 4 7 3 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 5 5 3 2 0 (I [(19,2),(23,2),(29,1),(31,6)]) (I [(19,2),(23,2),(32,5),(33,1)]) (H 6 6 3 1 0 (I [(31,1),(32,1)]) (I [(19,4),(23,4),(26,4),(33,3),(35,1)]) (V 10 0 (F 0 0 [(19,1),(23,1),(26,1),(32,1),(33,1)]) (I [(15,1),(26,3),(33,3)])))) (I [(19,1),(23,1),(26,1),(27,1)])]]
noncomputable def m_P10_21 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(3,60)],[(4,30)]],[[(5,60)],[(5,60),(4,20)],[(3,20)],[(3,20)],[(5,60),(4,41)],[(5,39)]],[[(4,40)],[(3,40)],[(2,41)],[],[],[(5,59)]],[],[[(4,26)],[(4,26),(3,25)],[(3,25)],[(3,25)],[(4,44),(3,26)],[(4,44)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[[(4,57)],[(3,37)],[(2,37)],[(1,37)],[(3,12)],[(4,60)]],[],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_21 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15)],L 0 0 3 [(4,26),(11,16),(19,104),(23,104),(24,67)],H 5 9 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 1 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,4),(23,4),(25,4),(32,3),(34,1)]) (H 7 7 1 1 0 (I [(31,1),(32,1)]) (L 0 44 4 [(18,36),(22,36),(24,68),(33,65),(35,25)]) (F 0 0 [(18,20),(22,20),(24,17),(32,40)]))) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,L 0 0 3 [(4,25),(11,20),(19,100),(23,100),(24,11)],H 5 9 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 1 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,4),(23,4),(25,4),(32,3),(34,1)]) (H 7 7 1 1 0 (I [(31,1),(32,1)]) (L 0 44 4 [(19,124),(22,36),(25,12),(33,65),(35,25)]) (F 0 0 [(19,20),(22,20),(25,3),(32,40)]))) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 0 86 11 [(18,214),(22,214),(24,47),(30,40)]) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,F 0 0 [(11,41),(24,37)],H 5 9 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 1 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,4),(23,4),(25,4),(32,3),(34,1)]) (H 7 7 1 1 0 (I [(31,1),(32,1)]) (L 0 20 2 [(19,62),(23,42),(25,8),(33,35),(35,13)]) (F 0 0 [(19,21),(23,11),(25,4),(32,41)]))) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 1 1 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,4),(23,4),(25,4),(32,3),(34,1)]) (H 7 7 1 1 0 (I [(31,1),(32,1)]) (L 0 20 2 [(19,62),(22,18),(25,8),(33,35),(35,13)]) (F 0 0 [(19,21),(22,19),(25,4),(32,41)]))) (I [(19,1),(23,1),(25,1),(27,1)])],[F 0 0 [(24,37)],F 0 0 [(22,30),(24,37)],F 15 10 [(22,5),(24,22)]],[Z,Z,H 5 9 1 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 1 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (F 0 0 [(19,78),(23,18),(25,66),(32,13),(34,13)]) (H 7 7 1 0 0 (I [(31,1),(32,1)]) (F 0 0 [(19,78),(23,18),(25,66),(33,39),(35,13)]) (F 0 0 [(19,26),(22,34),(25,14),(32,26)]))) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 1 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 1 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (F 0 0 [(19,91),(23,72),(25,120),(32,22),(34,22)]) (H 7 7 1 0 0 (I [(31,1),(32,1)]) (F 0 0 [(19,91),(23,72),(25,120),(33,66),(35,22)]) (F 0 0 [(19,3),(22,16),(25,32),(32,44)]))) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 1 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 0 0 5 [(19,96),(23,96),(25,336),(30,44)]) (I [(19,1),(23,1),(25,1),(27,1)])],[Z,Z,Z,H 5 9 1 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (L 0 0 5 [(19,396),(23,246),(25,96),(30,44)]) (I [(19,1),(23,1),(25,1),(27,1)]),H 5 9 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 6 6 1 0 0 (I [(19,2),(23,2),(25,2),(29,1),(31,9)]) (I [(19,8),(23,8),(25,8),(30,1),(32,8),(34,1)]) (H 7 7 1 1 0 (I [(31,1),(32,1)]) (H 7 7 1 0 0 (I [(31,1),(36,1)]) (L 0 0 2 [(14,120),(19,126),(23,144),(25,84),(33,57),(39,29)]) (I [(33,1),(36,1)])) (F 0 0 [(14,60),(19,20),(23,29),(24,1),(32,59)]))) (I [(19,1),(23,1),(25,1),(27,1)])],[F 0 0 [(17,1),(20,1),(21,1),(26,1)]]]
noncomputable def m_P10_22 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(4,60)],[(4,60),(3,30)],[(2,30)],[(4,60),(3,56)],[(4,34)]],[[(5,55)],[(5,40),(4,25)],[],[(3,40)],[(5,60),(4,53)],[(5,47)]],[],[],[],[],[[(3,20)],[],[(3,20)],[(3,20)],[],[(5,20)]],[[(4,60)],[(3,50)],[(2,55)],[(1,15)],[],[(4,60)]],[[(3,20)],[(2,20)],[(2,20)],[(2,19)],[(3,42)],[(4,19)]],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_22 : ℕ → ℕ → CapCert := gC [[Z,Z,L 0 0 3 [(4,20),(19,80),(23,80),(25,80)],L 0 0 3 [(4,20),(19,80),(23,80),(24,100)],F 20 0 [(18,35),(22,40),(24,40)]],[Z,F 0 0 [(26,20)],F 0 0 [(24,50),(26,20)],F 0 0 [(18,25),(22,60),(24,50),(26,20)],F 0 0 [(18,40),(22,60),(24,50),(26,20)]],[Z,F 0 0 [(24,55),(26,20)],H 5 8 2 3 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (L 0 0 2 [(19,40),(22,20),(24,60),(26,10),(31,5)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)]),H 5 8 2 3 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (L 0 0 2 [(19,40),(22,80),(24,60),(26,10),(31,5)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[F 0 0 [(24,15)],F 0 0 [(22,30),(24,15),(26,19)],L 57 0 3 [(4,1),(18,59),(22,29),(25,4),(27,3)]],[Z,Z,F 0 0 [(22,56),(26,42)],F 0 0 [(18,53),(22,60),(26,42)],F 0 0 [(18,60),(22,60),(26,42)]],[Z,Z,Z,F 0 0 [(22,34),(24,60),(26,19)],H 5 8 2 3 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (L 0 0 2 [(14,120),(18,54),(22,28),(24,70),(26,8),(31,5)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])],[H 5 8 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 6 7 2 0 0 (I [(19,2),(23,2),(25,2),(30,1),(32,8)]) (L 0 0 2 [(19,6),(23,6),(25,8),(27,4),(33,2),(35,1)]) (F 0 0 [(19,1),(23,1),(25,1),(27,1),(32,1)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])]]
noncomputable def m_P10_23 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,48)],[(4,48)],[(3,48)],[(2,48)],[(3,48)],[(4,48)]],[[(5,60)],[],[],[(3,60)],[(4,60)],[(5,60)]],[],[],[],[],[],[[(4,60)],[(3,60)],[(2,30)],[],[(3,30)],[(4,60)]]]
noncomputable def cc_P10_23 : ℕ → ℕ → CapCert := gC [[Z,Z,Z,F 0 0 [(16,60)],F 0 0 [(16,60),(18,60),(22,48)]],[Z,Z,F 0 0 [(16,60)],F 0 0 [(16,60),(22,48)]],[Z,F 0 0 [(16,30)],F 0 0 [(16,30),(22,48)]],[Z,F 0 0 [(22,48)],F 0 0 [(18,60),(22,48)]],[Z,Z,F 0 0 [(16,30),(22,48)],F 0 0 [(16,30),(18,60),(22,48)]],[Z,Z,Z,F 0 0 [(16,60),(22,48)],F 0 0 [(16,60),(18,60),(22,48)]],[H 5 8 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (V 10 0 (L 0 0 2 [(19,8),(23,8),(25,10),(30,1),(31,2)]) (I [(15,1),(25,4),(31,3)])) (I [(19,1),(23,1),(25,1),(27,1)])]]
noncomputable def m_P10_24 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(5,60),(4,57)],[(4,57),(3,37)],[(3,37),(2,29)],[(4,58),(3,52)],[(4,34)]],[[(5,37)],[(4,18)],[(3,29)],[(3,36)],[(5,60),(4,43)],[(5,54)]],[[(4,60)],[(3,30)],[(2,19)],[(2,11)],[],[(5,60)]],[],[[(4,60)],[(4,48),(3,35)],[(3,25)],[(3,48)],[],[(4,48)]],[],[[(3,30)],[(3,30)],[],[],[],[(5,30)]],[],[],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_24 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,30)],F 0 0 [(4,10),(10,10),(11,20),(19,80),(23,80)],H 5 9 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 6 7 0 1 0 (I [(19,2),(23,2),(28,1),(30,9)]) (I [(19,4),(23,4),(25,2),(31,4),(33,1)]) (F 0 37 [(19,60),(23,37),(30,60)])) (I [(19,1),(23,1),(26,1)])],[Z,Z,L 0 0 3 [(4,30),(10,5),(19,140),(23,140)],H 5 9 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 6 6 0 1 0 (I [(19,2),(23,2),(28,1),(30,9)]) (I [(19,4),(23,4),(25,2),(31,3),(33,1)]) (H 7 7 0 2 0 (I [(30,1),(31,1)]) (H 7 7 0 1 0 (I [(30,1),(35,1)]) (I [(19,4),(23,4),(25,2),(32,5),(38,1)]) (I [(32,1),(35,1)])) (F 0 18 [(19,30),(22,9),(31,30)]))) (I [(19,1),(23,1),(26,1)]),H 5 9 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (L 0 94 3 [(19,90),(23,4),(29,10)]) (I [(19,1),(23,1),(26,1)])],[Z,F 0 0 [(11,19)],F 0 25 [(11,19),(18,4),(22,12)],F 0 25 [(11,19),(18,4),(22,32)]],[Z,F 0 0 [(11,11),(22,29)],H 5 9 0 2 0 (I [(4,1),(19,1),(23,1),(26,3)]) (F 0 37 [(10,2),(19,17),(23,17),(29,1)]) (I [(19,1),(23,1),(26,1)])],[Z,Z,F 0 0 [(22,52)],F 0 0 [(18,43),(22,58)],F 0 0 [(18,60),(22,58)]],[Z,Z,Z,F 0 0 [(10,16),(19,64),(23,30)],H 5 9 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 6 6 0 1 0 (I [(19,2),(23,2),(28,1),(30,9)]) (I [(19,4),(23,4),(25,2),(31,3),(33,1)]) (H 7 7 0 1 0 (I [(30,1),(31,1)]) (I [(19,4),(23,4),(25,2),(32,5),(34,1)]) (F 0 0 [(14,60),(19,6),(23,26),(31,60)]))) (I [(19,1),(23,1),(26,1)])],[F 0 0 [(17,1),(20,1),(21,1),(24,1),(25,1)]]]
noncomputable def m_P10_25 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,60)],[(5,60),(4,56)],[(4,56),(3,36)],[(3,36),(2,28)],[(4,60),(3,47)],[(4,41)]],[[(5,60)],[(5,60),(4,20)],[(3,20)],[(3,20)],[(5,60),(4,23)],[(5,57)]],[],[],[],[],[[(3,19)],[(3,11)],[(3,11)],[(3,19)],[],[(5,19)]],[],[[(3,26)],[(2,27)],[(2,26)],[(2,19)],[(3,22)],[(4,27)]],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_25 : ℕ → ℕ → CapCert := gC [[Z,Z,L 0 0 3 [(4,19),(19,76),(23,76),(25,21)],Z,H 5 8 1 3 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 6 6 1 2 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(10,2),(19,14),(23,14),(25,6),(32,15),(34,3)]) (F 0 0 [(18,41),(22,41),(25,7),(31,19)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,F 0 0 [(25,27)],L 0 0 3 [(4,11),(19,44),(23,44),(25,48)],F 11 0 [(18,9),(22,45),(25,16)],F 11 0 [(18,49),(22,49),(25,16)]],[Z,F 0 0 [(25,26)],F 11 0 [(18,9),(22,25),(25,15)],F 11 0 [(18,9),(22,45),(25,15)]],[Z,F 0 0 [(22,28),(25,19)],H 5 8 1 3 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 6 6 1 2 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(10,2),(19,14),(23,14),(25,6),(32,15),(34,3)]) (F 0 0 [(18,1),(22,17),(31,19)])) (I [(19,1),(23,1),(26,1),(27,1)])],[Z,Z,F 0 0 [(22,47),(25,22)],F 0 0 [(18,23),(22,60),(25,22)],F 0 0 [(18,60),(22,60),(25,22)]],[Z,Z,Z,F 0 0 [(22,41),(25,27)],H 5 8 1 3 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 6 6 1 2 0 (I [(19,2),(23,2),(29,1),(31,8)]) (I [(10,2),(19,14),(23,14),(25,6),(32,15),(34,3)]) (F 0 0 [(14,60),(18,38),(22,22),(25,8),(31,19)])) (I [(19,1),(23,1),(26,1),(27,1)])],[H 5 8 1 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 7 7 1 0 0 (I [(19,4),(23,4),(30,1),(31,4)]) (L 0 0 2 [(19,6),(23,6),(26,2),(32,3),(34,1)]) (F 0 0 [(19,1),(23,1),(26,1),(31,1)])) (I [(19,1),(23,1),(26,1),(27,1)])]]
noncomputable def m_P10_26 : ℕ → ℕ → ℕ → ℕ := gM [[],[[(5,56)],[(4,56)],[(4,56),(3,36)],[(2,36)],[(3,56)],[(4,36)]],[[(5,60)],[],[],[(3,60)],[(4,60)],[(5,60)]],[],[],[],[],[],[[(4,60)],[(3,60)],[(2,60)],[],[],[(4,60)]],[],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_26 : ℕ → ℕ → CapCert := gC [[Z,Z,Z,F 0 0 [(24,60)],F 0 0 [(18,60),(22,56),(24,60)]],[Z,Z,F 0 0 [(24,60)],F 0 0 [(22,56),(24,60)]],[Z,F 0 0 [(24,60)],F 0 0 [(22,36),(24,60)],F 0 0 [(22,56),(24,60)]],[Z,F 0 0 [(22,36)],F 0 0 [(18,60),(22,36)]],[Z,Z,F 0 0 [(22,56)],F 0 0 [(18,60),(22,56)]],[Z,Z,Z,F 0 0 [(22,36),(24,60)],F 0 0 [(14,60),(18,60),(22,36),(24,60)]],[H 5 8 1 1 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (H 8 8 1 0 0 (I [(19,4),(23,4),(25,4),(30,1),(31,4)]) (F 0 0 [(19,1),(23,1),(25,1),(31,1)]) (I [(28,1),(31,1)])) (I [(19,1),(23,1),(25,1),(27,1)])]]
noncomputable def cc_P10_27 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 7 3 2 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 7 7 3 0 0 (I [(19,4),(23,4),(25,8),(27,4),(31,1),(32,3)]) (I [(19,6),(23,6),(25,10),(27,6),(29,3),(35,1)]) (I [(29,1),(32,1)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])]]
noncomputable def cc_P10_28 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 7 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 7 7 2 0 0 (I [(19,4),(23,4),(26,2),(30,1),(31,3)]) (I [(19,6),(23,6),(26,4),(28,3),(34,1)]) (I [(28,1),(31,1)])) (I [(19,1),(23,1),(26,1),(27,1)])]]
noncomputable def cc_P10_29 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 3 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (I [(19,6),(23,6),(26,6),(30,1)]) (I [(19,1),(23,1),(26,1),(27,1)])]]
noncomputable def cc_P10_30 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 7 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (H 7 7 2 0 0 (I [(19,4),(23,4),(25,6),(27,2),(31,1),(32,3)]) (I [(19,6),(23,6),(25,8),(27,4),(29,3),(35,1)]) (I [(29,1),(32,1)])) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])]]
noncomputable def cc_P10_31 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (I [(19,6),(23,6),(25,10),(27,6),(31,1)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])]]
noncomputable def cc_P10_32 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 7 2 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (I [(19,4),(23,4),(25,6),(28,3),(30,1)]) (I [(19,1),(23,1),(25,1),(27,1)])]]
noncomputable def cc_P10_33 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 8 0 3 0 (I [(4,1),(19,1),(23,1),(26,3)]) (H 7 7 0 1 0 (I [(10,4),(19,16),(23,16),(24,6),(25,18),(29,3),(30,24)]) (I [(19,4),(23,4),(25,2),(31,5),(33,1)]) (H 8 8 0 0 0 (I [(30,1),(31,1)]) (I [(19,6),(23,6),(27,5),(34,1)]) (I [(27,1),(31,1)]))) (I [(19,1),(23,1),(26,1)])]]
noncomputable def cc_P10_34 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 7 1 2 0 (I [(4,1),(19,1),(23,1),(27,3)]) (H 7 7 1 0 0 (I [(19,4),(23,4),(30,1),(31,3)]) (I [(19,6),(23,6),(26,2),(28,3),(34,1)]) (I [(28,1),(31,1)])) (I [(19,1),(23,1),(26,1),(27,1)])]]
noncomputable def cc_P10_35 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 2 1 0 (I [(4,1),(19,1),(23,1),(27,3)]) (I [(19,4),(23,4),(26,2),(28,2),(30,1)]) (I [(19,1),(23,1),(26,1),(27,1)])]]
noncomputable def cc_P10_36 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 3 0 0 (I [(4,1),(19,1),(23,1),(27,3)]) (I [(19,96),(23,96),(26,90),(29,5),(30,15)]) (I [(19,1),(23,1),(26,1),(27,1)])]]
noncomputable def cc_P10_37 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 7 1 2 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (I [(19,4),(23,4),(25,4),(28,3),(30,1)]) (I [(19,1),(23,1),(25,1),(27,1)])]]
noncomputable def cc_P10_38 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 6 2 1 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (I [(19,4),(23,4),(25,6),(27,2),(29,2),(31,1)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])]]
noncomputable def cc_P10_39 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 5 5 3 0 0 (I [(4,1),(19,1),(23,1),(25,1),(28,3)]) (I [(19,2),(23,2),(25,2),(29,5),(30,1)]) (I [(19,1),(23,1),(25,1),(27,1),(28,1)])]]
noncomputable def cc_P10_40 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[H 6 6 2 0 0 (I [(4,1),(19,1),(23,1),(25,1),(27,3)]) (I [(19,6),(23,6),(25,8),(28,1),(30,1)]) (I [(19,1),(23,1),(25,1),(27,1)])]]
noncomputable def cc_P10_41 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def cc_P10_42 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def cc_P10_43 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def cc_P10_44 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def cc_P10_45 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def cc_P10_46 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def cc_P10_47 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def cc_P10_48 : ℕ → ℕ → CapCert := gC [[],[],[],[],[],[],[I [(10,1),(19,4),(23,4)]]]
noncomputable def m_P10_49 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,5)],[(3,29)],[(2,29)],[(2,57)],[],[(5,60)]],[[(4,51)],[(3,4)],[(3,5)],[],[],[(6,60)]],[[(4,38)],[(4,38),(3,23)],[(4,38),(3,23)],[(3,23)],[(4,36),(3,26)],[(4,33)]],[],[[(3,5)],[(3,26)],[(3,26)],[(3,3)],[],[(5,26)]],[],[],[[(2,4)],[(2,4)],[(2,5)],[],[],[(5,47)]]]
noncomputable def cc_P10_49 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,4)],F 0 0 [(12,5),(14,4),(20,5)],F 5 33 [(19,46)]],[Z,F 0 0 [(14,4)],F 23 0 [(11,3),(12,3),(20,6)],F 26 12 [(11,3),(20,3)]],[Z,F 0 0 [(11,29),(14,5),(20,29)],F 23 0 [(11,3),(12,3),(20,6)],F 26 12 [(11,3),(20,3)]],[Z,F 0 0 [(11,57),(20,57)],F 3 20 [(11,54),(20,54)]],[Z,Z,F 0 0 [(9,26)],F 0 0 [(9,36)]],[Z,Z,Z,A 0 33,H 4 12 0 4 0 (I [(4,1),(20,1),(26,3)]) (H 5 5 0 3 0 (I [(20,2),(28,1),(30,11)]) (L 0 66 2 [(11,16),(14,94),(20,120),(25,26),(31,13),(33,13)]) (F 0 7 [(11,34),(14,47),(20,60),(30,26)])) (I [(20,1),(26,1)]),H 4 12 0 4 0 (I [(4,1),(20,1),(26,3)]) (H 5 5 0 3 0 (I [(20,2),(28,1),(30,11)]) (L 0 66 2 [(11,16),(14,94),(25,26),(31,13),(33,13)]) (F 0 7 [(11,34),(14,47),(30,26)])) (I [(20,1),(26,1)])],[F 0 0 [(17,1),(18,1),(21,1),(22,1),(24,1),(25,1)]]]
noncomputable def m_P10_50 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,30)],[(3,30)],[(2,30)],[(2,30)],[],[(5,60)]],[[(4,15)],[(3,15)],[(3,15)],[(3,15)],[],[(6,60)]],[[(4,41)],[(4,41),(3,26)],[(4,41),(3,26)],[(3,26)],[(4,27),(3,17)],[(4,36)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,15)],[(2,15)],[(2,15)],[(2,15)],[(3,60)],[(4,15)]],[[(2,15)],[(2,1)],[(2,15)],[],[],[(5,29)]]]
noncomputable def cc_P10_50 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,15)],F 0 0 [(12,15),(14,15),(20,15),(25,15)],F 15 26 [(11,15),(20,15)]],[Z,F 0 0 [(14,1),(25,15)],F 15 11 [(11,15),(20,15)],F 15 26 [(11,15),(20,15)]],[Z,F 0 0 [(11,30),(14,15),(20,30),(25,15)],F 15 11 [(11,15),(20,15)],F 15 26 [(11,15),(20,15)]],[Z,F 0 0 [(11,30),(20,30),(25,15)],F 15 11 [(11,15),(20,15)]],[Z,Z,F 0 0 [(9,17),(25,60)],F 0 0 [(9,27),(25,60)]],[Z,Z,Z,F 0 36 [(25,15)],H 4 11 1 3 0 (I [(4,1),(20,1),(27,3)]) (L 0 42 2 [(11,84),(14,58),(20,120),(29,3)]) (I [(20,1),(26,1),(27,1)]),F 15 21 [(11,45),(14,14)]],[F 0 0 [(17,1),(18,1),(21,1),(22,1),(24,1)]]]
noncomputable def m_P10_51 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,45)],[(3,25)],[(2,25)],[(2,25)],[],[(5,60)]],[[(4,23)],[(3,17)],[],[(3,20)],[],[(6,60)]],[[(4,34)],[(4,34),(3,20)],[(4,34),(3,20)],[(3,20)],[(4,46),(3,34)],[(4,32)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,23)],[(2,33)],[(2,33)],[(2,32)],[],[(4,32)]],[[(2,23)],[],[],[],[],[(5,37)]]]
noncomputable def cc_P10_51 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,23)],F 0 0 [(12,15),(14,23),(20,15),(25,23)],F 23 11 [(11,22),(20,22)]],[Z,F 0 0 [(25,33)],F 20 0 [(11,5),(20,5),(25,13)],F 25 9 [(25,8)]],[Z,F 0 0 [(11,25),(20,25),(25,33)],F 20 0 [(11,5),(20,5),(25,13)],F 25 9 [(25,8)]],[Z,F 0 0 [(11,25),(20,25),(25,32)],F 20 0 [(11,5),(20,5),(25,12)]],[Z,Z,H 4 10 2 1 0 (I [(4,1),(20,1),(27,3)]) (H 5 5 2 1 0 (I [(20,2),(29,1),(31,9)]) (F 0 0 [(20,34),(26,34),(31,34)]) (F 0 0 [(20,34),(26,34),(31,34)])) (I [(20,1),(26,1),(27,1)]),H 4 10 2 1 0 (I [(4,1),(20,1),(27,3)]) (H 5 5 2 1 0 (I [(20,2),(29,1),(31,9)]) (F 0 0 [(20,46),(26,46),(31,46)]) (F 0 0 [(20,46),(26,46),(31,46)])) (I [(20,1),(26,1),(27,1)])],[Z,Z,Z,F 0 32 [(25,32)],H 4 10 2 2 0 (I [(4,1),(20,1),(27,3)]) (H 5 5 2 2 0 (I [(20,2),(29,1),(31,9)]) (F 0 0 [(11,28),(14,37),(20,60),(31,32)]) (F 0 0 [(11,28),(14,37),(20,60),(31,32)])) (I [(20,1),(26,1),(27,1)]),H 4 10 2 2 0 (I [(4,1),(20,1),(27,3)]) (H 5 5 2 2 0 (I [(20,2),(29,1),(31,9)]) (F 0 0 [(11,28),(14,37),(31,32)]) (F 0 0 [(11,28),(14,37),(31,32)])) (I [(20,1),(26,1),(27,1)])],[F 0 0 [(17,1),(18,1),(21,1),(22,1),(24,1)]]]
noncomputable def m_P10_52 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,38)],[(3,31)],[(2,25)],[(2,26)],[],[(5,60)]],[[(4,24)],[(3,20)],[(3,16)],[],[],[(6,60)]],[[(4,38)],[(4,38),(3,20)],[(4,37),(3,20)],[(3,20)],[(4,42),(3,27)],[(4,36)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,25)],[(3,25),(2,24)],[(2,26)],[(2,26)],[(3,19)],[(4,26)]]]
noncomputable def cc_P10_52 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(20,15),(25,25)],F 25 13 [(11,13),(20,13)]],[Z,F 0 0 [(25,24)],F 20 0 [(11,11),(20,11),(25,5)],F 25 13 [(11,6),(20,6)]],[Z,F 0 0 [(11,25),(20,25),(25,26)],F 20 0 [(11,5),(20,5),(25,6)],F 25 12 [(25,1)]],[Z,F 0 0 [(11,26),(20,26),(25,26)],F 20 0 [(11,6),(20,6),(25,6)]],[Z,Z,H 4 9 3 1 0 (I [(4,1),(20,1),(27,3)]) (H 5 5 3 1 0 (I [(20,2),(29,1),(31,8)]) (F 0 0 [(20,27),(26,8),(31,27)]) (F 0 0 [(20,27),(26,8),(31,27)])) (I [(20,1),(26,1),(27,1)]),H 4 9 3 1 0 (I [(4,1),(20,1),(27,3)]) (H 5 5 3 1 0 (I [(20,2),(29,1),(31,8)]) (F 0 0 [(20,42),(26,23),(31,42)]) (F 0 0 [(20,42),(26,23),(31,42)])) (I [(20,1),(26,1),(27,1)])],[Z,Z,Z,H 4 9 3 1 0 (I [(4,1),(20,1),(27,3)]) (H 5 5 3 1 0 (I [(20,2),(29,1),(31,8)]) (F 0 0 [(20,36),(26,10),(31,36)]) (F 0 0 [(20,36),(26,10),(31,36)])) (I [(20,1),(26,1),(27,1)]),F 0 0 [(4,12),(11,12),(20,60),(26,10)],F 0 0 [(4,12),(11,12),(26,10)]],[V 10 0 (F 0 0 [(17,1),(18,1),(21,1),(22,1),(24,1),(27,1)]) (I [(15,1),(26,3),(27,3)])]]
noncomputable def m_P10_53 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,34)],[(3,8)],[(2,52)],[(2,26)],[],[(5,60)]],[[(4,19)],[(3,7)],[],[(3,34)],[],[(6,60)]],[[(4,40)],[(4,40),(3,25)],[(4,40),(3,25)],[(3,25)],[(4,30),(3,20)],[(4,35)]],[],[[(3,26)],[(3,8)],[(3,26)],[],[],[(5,26)]],[[(4,23)],[(3,60)],[(2,23)],[(1,15)],[(3,59)],[(4,60)]],[],[[(2,19)],[(2,7)],[],[],[],[(5,34)]]]
noncomputable def cc_P10_53 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,19)],F 0 0 [(12,26),(14,19),(20,26)],H 4 11 1 4 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 1 3 0 (I [(20,2),(25,2),(29,1),(31,10)]) (L 76 84 4 [(20,60),(25,16),(32,17),(33,2),(34,7)]) (F 19 14 [(11,8),(20,15),(25,3),(31,7)])) (I [(20,1),(25,1),(27,1)])],[Z,F 0 0 [(14,7)],F 8 17 [(24,52)],F 8 32 [(24,52)]],[Z,F 0 0 [(11,52),(20,52),(24,23)],H 4 11 1 4 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 1 3 0 (I [(20,2),(25,2),(29,1),(31,10)]) (L 0 50 2 [(20,104),(25,6),(32,13),(34,13)]) (F 0 0 [(11,26),(12,1),(20,52),(25,2),(31,25)])) (I [(20,1),(25,1),(27,1)]),H 4 11 1 4 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 1 3 0 (I [(20,2),(25,2),(29,1),(31,10)]) (L 0 80 2 [(20,104),(25,6),(32,13),(34,13)]) (F 0 14 [(11,26),(20,52),(25,3),(31,26)])) (I [(20,1),(25,1),(27,1)])],[F 0 0 [(24,15)],F 0 0 [(11,26),(20,26),(24,15)],F 0 25 [(11,26),(19,8),(24,15)]],[Z,Z,F 0 0 [(9,20),(24,59)],F 0 0 [(9,30),(24,59)]],[Z,Z,Z,F 0 35 [(24,60)],H 4 11 1 3 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 1 2 0 (I [(20,2),(25,2),(29,1),(31,10)]) (F 0 9 [(14,34),(20,60),(32,59),(33,17)]) (F 0 0 [(11,25),(14,34),(20,60),(24,25),(31,35)])) (I [(20,1),(25,1),(27,1)]),H 4 11 1 3 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 1 2 0 (I [(20,2),(25,2),(29,1),(31,10)]) (F 0 9 [(14,34),(32,59),(33,17)]) (F 0 0 [(11,25),(14,34),(24,25),(31,35)])) (I [(20,1),(25,1),(27,1)])],[F 0 0 [(17,1),(18,1),(21,1),(22,1),(26,1)]]]
noncomputable def m_P10_54 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,39)],[(3,29)],[(2,29)],[(2,23)],[],[(5,60)]],[[(4,15)],[(3,15)],[(3,15)],[(3,15)],[],[(6,60)]],[[(4,39)],[(4,39),(3,23)],[(4,39),(3,23)],[(3,23)],[(4,35),(3,23)],[(4,35)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[[(4,47)],[(3,47)],[(2,47)],[(1,53)],[],[(4,46)]],[[(3,15)],[(2,15)],[(2,15)],[(2,15)],[(3,60)],[(4,15)]],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_54 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(20,15),(26,15)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 15 24 [(20,24),(24,8),(33,60),(34,12)]) (F 15 0 [(20,24),(24,8),(27,24),(32,24)])) (I [(20,1),(25,1),(27,1),(28,1)])],[Z,F 0 0 [(26,15)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 15 8 [(20,14),(24,18),(33,35),(34,7)]) (F 15 0 [(11,6),(20,14),(24,24),(27,8),(32,8)])) (I [(20,1),(25,1),(27,1),(28,1)]),H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 15 24 [(20,14),(24,18),(33,35),(34,7)]) (F 15 10 [(20,14),(24,18),(27,14),(32,14)])) (I [(20,1),(25,1),(27,1),(28,1)])],[Z,F 0 0 [(11,29),(20,29),(24,47),(26,15)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 15 8 [(20,14),(24,18),(33,35),(34,7)]) (F 15 0 [(11,6),(20,14),(24,24),(27,8),(32,8)])) (I [(20,1),(25,1),(27,1),(28,1)]),H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 15 24 [(20,14),(24,18),(33,35),(34,7)]) (F 15 10 [(20,14),(24,18),(27,14),(32,14)])) (I [(20,1),(25,1),(27,1),(28,1)])],[F 0 0 [(24,53)],F 0 0 [(11,23),(20,23),(24,53),(26,15)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 15 8 [(20,8),(24,30),(33,20),(34,4)]) (F 15 0 [(20,8),(24,30),(27,8),(32,8)])) (I [(20,1),(25,1),(27,1),(28,1)])],[Z,Z,H 4 10 2 1 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 1 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 0 0 [(20,23),(25,23),(26,37),(32,23)]) (F 0 0 [(20,23),(25,23),(26,37),(32,23)])) (I [(20,1),(25,1),(27,1),(28,1)]),H 4 10 2 1 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 1 0 (I [(20,2),(25,2),(30,1),(32,9)]) (F 0 0 [(20,35),(25,35),(26,25),(32,35)]) (F 0 0 [(20,35),(25,35),(26,25),(32,35)])) (I [(20,1),(25,1),(27,1),(28,1)])],[Z,Z,Z,F 0 35 [(24,46),(26,15)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (L 0 0 2 [(14,120),(20,120),(25,28),(27,40),(33,55),(34,25)]) (F 0 0 [(11,25),(14,60),(20,60),(24,11),(27,20),(32,35)])) (I [(20,1),(25,1),(27,1),(28,1)]),H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(30,1),(32,9)]) (L 0 40 2 [(14,120),(25,28),(33,195),(34,45)]) (F 0 0 [(11,25),(14,60),(24,11),(27,20),(32,35)])) (I [(20,1),(25,1),(27,1),(28,1)])],[F 0 0 [(17,1),(18,1),(21,1),(22,1)]]]
noncomputable def m_P10_55 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,60)],[(3,49)],[(2,5)],[(2,6)],[],[(5,60)]],[[(4,29)],[],[(3,16)],[(3,15)],[],[(6,60)]],[[(4,32)],[(4,32),(3,16)],[(4,32),(3,16)],[(3,16)],[(4,56),(3,41)],[(4,31)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[[(4,48)],[(3,48)],[(2,48)],[(1,48)],[],[(4,48)]],[[(3,29)],[(2,29)],[(2,29)],[(2,29)],[(3,4)],[(4,29)]]]
noncomputable def cc_P10_55 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(20,15),(26,29)],H 4 9 3 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 3 2 0 (I [(20,2),(25,2),(30,1),(32,8)]) (L 58 6 2 [(20,62),(25,24),(33,155),(34,31)]) (H 6 6 3 2 0 (I [(32,1),(33,1)]) (H 6 6 3 1 0 (I [(32,1),(37,1)]) (V 5 2 (L 60 0 4 [(20,124),(21,90),(25,138),(27,34),(34,225),(36,45),(41,158)]) (F 0 0 [(20,31),(25,12),(27,31),(33,60),(41,28)])) (I [(34,1),(37,1)])) (F 0 0 [(11,28),(20,31),(24,16),(27,3),(33,32)]))) (I [(20,1),(25,1),(27,1),(28,1)])],[Z,F 0 0 [(26,29)],H 4 9 3 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 3 2 0 (I [(20,2),(25,2),(30,1),(32,8)]) (F 15 1 [(20,34),(25,1),(26,14),(33,85),(34,17)]) (H 6 6 3 2 0 (I [(32,1),(33,1)]) (L 0 0 2 [(20,98),(25,24),(27,18),(34,1),(36,11)]) (F 0 0 [(11,33),(20,49),(24,32),(26,13),(33,16)]))) (I [(20,1),(25,1),(27,1),(28,1)]),H 4 9 3 2 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 3 2 0 (I [(20,2),(25,2),(30,1),(32,8)]) (F 15 17 [(20,34),(25,1),(26,14),(33,85),(34,17)]) (F 0 0 [(11,17),(20,49),(24,16),(27,3),(32,32)])) (I [(20,1),(25,1),(27,1),(28,1)])],[Z,F 0 0 [(11,5),(20,5),(24,48),(26,29)],F 16 0 [(24,32),(26,13)],F 16 16 [(24,32),(26,13)]],[F 0 0 [(24,48)],F 0 0 [(11,6),(20,6),(24,48),(26,29)],F 15 1 [(24,33),(26,14)]],[Z,Z,H 4 9 3 1 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 3 1 0 (I [(20,2),(25,2),(30,1),(32,8)]) (F 0 0 [(20,41),(25,41),(27,37),(32,41)]) (F 0 0 [(20,41),(25,41),(27,37),(32,41)])) (I [(20,1),(25,1),(27,1),(28,1)]),H 4 9 3 1 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 3 1 0 (I [(20,2),(25,2),(30,1),(32,8)]) (F 0 0 [(20,56),(25,56),(27,52),(32,56)]) (F 0 0 [(20,56),(25,56),(27,52),(32,56)])) (I [(20,1),(25,1),(27,1),(28,1)])],[Z,Z,Z,H 4 9 3 1 0 (I [(4,1),(20,1),(25,1),(28,3)]) (H 5 5 3 1 0 (I [(20,2),(25,2),(30,1),(32,8)]) (F 0 0 [(20,31),(24,17),(27,2),(32,31)]) (F 0 0 [(20,31),(24,17),(27,2),(32,31)])) (I [(20,1),(25,1),(27,1),(28,1)]),L 0 0 3 [(4,31),(11,56),(20,180),(24,20),(27,6)],L 0 0 3 [(4,31),(11,56),(24,20),(27,6)]],[L 0 0 3 [(15,1),(17,3),(18,3),(21,3),(22,3),(25,4),(27,3)]]]
noncomputable def m_P10_56 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[[(4,60)],[(3,22)],[(2,6)],[(2,32)],[],[(5,60)]],[[],[],[(3,3)],[(3,57)],[],[(6,60)]],[[(4,31)],[(4,31),(3,16)],[(4,30),(3,16)],[(3,16)],[(4,58),(3,43)],[(4,31)]],[],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[[(4,54)],[(3,54)],[(2,52)],[(1,26)],[],[(4,54)]]]
noncomputable def cc_P10_56 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(20,15)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 2 1 0 (I [(20,2),(25,2),(29,1),(31,9)]) (I [(20,2),(25,2),(32,5),(33,1)]) (H 6 6 2 2 0 (I [(31,1),(32,1)]) (H 6 6 2 1 0 (I [(31,1),(36,1)]) (L 0 0 4 [(20,240),(25,82),(31,37),(39,29)]) (I [(33,1),(36,1)])) (F 0 0 [(11,29),(16,23),(20,60),(32,31)]))) (I [(20,1),(25,1),(27,1)])],[Z,Z,H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(29,1),(31,9)]) (I [(20,2),(25,2),(32,5),(33,1)]) (F 0 0 [(11,6),(16,38),(20,22),(31,16)])) (I [(20,1),(25,1),(27,1)]),H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(29,1),(31,9)]) (I [(20,2),(25,2),(32,5),(33,1)]) (F 0 9 [(16,32),(20,22),(31,22)])) (I [(20,1),(25,1),(27,1)])],[Z,F 0 0 [(11,6),(16,52),(20,6)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 2 2 0 (I [(20,2),(25,2),(29,1),(31,9)]) (I [(20,2),(25,2),(32,5),(33,1)]) (F 3 1 [(16,37),(20,12),(31,12)])) (I [(20,1),(25,1),(27,1)]),F 15 15 [(16,37)]],[F 0 0 [(16,26)],F 0 0 [(11,32),(16,26),(20,32)],H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 6 2 2 0 (I [(20,2),(25,2),(29,1),(31,9)]) (L 48 0 3 [(19,75),(25,18),(32,16),(34,8)]) (F 0 0 [(11,16),(16,10),(19,25),(31,16)])) (I [(20,1),(25,1),(27,1)])],[Z,Z,H 4 10 2 1 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 2 1 0 (I [(20,2),(25,2),(29,1),(31,9)]) (I [(20,2),(25,2),(32,5),(33,1)]) (F 0 0 [(20,43),(25,43),(31,43)])) (I [(20,1),(25,1),(27,1)]),H 4 10 2 1 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 2 1 0 (I [(20,2),(25,2),(29,1),(31,9)]) (I [(20,2),(25,2),(32,5),(33,1)]) (F 0 0 [(20,58),(25,58),(31,58)])) (I [(20,1),(25,1),(27,1)])],[Z,Z,Z,H 4 10 2 1 0 (I [(4,1),(20,1),(25,1),(27,3)]) (H 5 5 2 1 0 (I [(20,2),(25,2),(29,1),(31,9)]) (I [(20,2),(25,2),(32,5),(33,1)]) (F 0 0 [(16,23),(20,31),(31,31)])) (I [(20,1),(25,1),(27,1)]),H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(27,3)]) (L 0 0 44 [(20,2640),(25,264),(29,41),(30,199)]) (I [(20,1),(25,1),(27,1)]),H 4 10 2 2 0 (I [(4,1),(20,1),(25,1),(27,3)]) (L 0 0 44 [(25,264),(29,41),(30,199)]) (I [(20,1),(25,1),(27,1)])],[V 10 0 (F 0 0 [(17,1),(18,1),(21,1),(22,1),(26,1),(27,1)]) (I [(15,1),(25,4),(27,3)])]]
noncomputable def m_P10_57 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[[(4,37)],[(4,37),(3,22)],[(4,37),(3,22)],[(3,22)],[(4,39),(3,27)],[(4,34)]],[[(4,20)],[(4,20)],[(4,20)],[(4,20)],[],[(5,20)]],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[],[[(2,15)],[],[(2,15)],[(2,15)],[],[(5,15)]]]
noncomputable def cc_P10_57 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,15)],F 0 0 [(12,15),(14,15)],A 15 22],[Z,Z,A 15 7,A 15 22],[Z,F 0 0 [(14,15)],A 15 7,A 15 22],[Z,F 0 0 [(14,15)],A 15 7,A 15 7],[Z,Z,F 0 0 [(9,27),(21,27)],F 0 0 [(9,39),(21,39)]],[Z,Z,Z,A 0 34,F 15 5 [(9,14),(21,14)]],[F 0 0 [(17,1),(18,1),(19,1),(22,1),(23,1),(25,1),(26,1)]]]
noncomputable def m_P10_58 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[[(4,37)],[(4,37),(3,21)],[(4,36),(3,21)],[(3,21)],[(4,41),(3,29)],[(4,34)]],[[(4,20)],[(4,20)],[(4,20)],[(4,20)],[],[(5,20)]],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,30)],[(2,30)],[(2,30)],[(2,30)],[],[(4,30)]],[[(2,15)],[(2,15)],[],[],[],[(5,30)]]]
noncomputable def cc_P10_58 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,15)],F 0 0 [(12,15),(14,15),(26,30)],F 15 22 [(26,15)]],[Z,F 0 0 [(14,15),(26,30)],F 15 6 [(26,15)],F 15 22 [(26,15)]],[Z,F 0 0 [(26,30)],F 15 6 [(26,15)],F 15 21 [(26,15)]],[Z,F 0 0 [(26,30)],F 15 6 [(26,15)],F 15 6 [(26,15)]],[Z,Z,F 0 0 [(9,29),(21,29)],F 0 0 [(9,41),(21,41)]],[Z,Z,Z,F 0 34 [(26,30)],F 15 5 [(9,14),(14,15),(21,14),(26,15)]],[F 0 0 [(17,1),(18,1),(19,1),(22,1),(23,1),(25,1)]]]
noncomputable def m_P10_59 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[[(4,36)],[(4,35),(3,20)],[(4,35),(3,20)],[(3,21)],[(4,44),(3,32)],[(4,33)]],[[(4,20)],[(4,20)],[(4,20)],[(4,20)],[],[(5,20)]],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,31)],[(2,31)],[(2,31)],[(2,30)],[],[(4,28)]],[[(2,15)],[],[],[(2,15)],[],[(5,30)]]]
noncomputable def cc_P10_59 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,15)],F 0 0 [(12,15),(14,15),(26,31)],F 15 21 [(26,16)]],[Z,F 0 0 [(26,31)],F 15 5 [(26,16)],F 15 20 [(26,16)]],[Z,F 0 0 [(26,31)],F 15 5 [(26,16)],F 15 20 [(26,16)]],[Z,F 0 0 [(14,15),(26,30)],F 15 6 [(26,15)],F 15 6 [(26,15)]],[Z,Z,F 0 0 [(9,32),(21,32)],F 0 0 [(9,44),(21,44)]],[Z,Z,Z,F 0 33 [(26,28)],F 15 5 [(9,13),(14,15),(21,13),(26,13)]],[F 0 0 [(17,1),(18,1),(19,1),(22,1),(23,1),(25,1)]]]
noncomputable def m_P10_60 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[[(4,34)],[(4,35),(3,20)],[(4,34),(3,20)],[(3,19)],[(4,47),(3,35)],[(4,32)]],[[(4,20)],[(4,20)],[(4,20)],[(4,20)],[],[(5,20)]],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[],[[(3,32)],[(2,31)],[(2,32)],[(2,32)],[],[(4,25)]]]
noncomputable def cc_P10_60 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(26,32)],A 32 2],[Z,F 0 0 [(26,31)],F 15 5 [(26,16)],A 31 4],[Z,F 0 0 [(26,32)],F 15 5 [(26,17)],A 32 2],[Z,F 0 0 [(26,32)],F 15 4 [(26,17)],F 19 0 [(20,1),(26,13)]],[Z,Z,F 0 0 [(9,35),(21,35)],F 0 0 [(9,47),(21,47)]],[Z,Z,Z,F 0 32 [(26,25)],F 3 17 [(4,4),(21,12),(26,10)]],[V 10 0 (F 0 0 [(17,1),(18,1),(19,1),(22,1),(23,1),(25,1),(28,1)]) (I [(15,1),(27,3),(28,3)])]]
noncomputable def m_P10_61 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[[(4,36)],[(4,36),(3,21)],[(4,36),(3,20)],[(3,21)],[(4,44),(3,32)],[(4,32)]],[[(4,20)],[(4,20)],[(4,20)],[(4,20)],[],[(5,20)]],[[(3,8)],[(3,18)],[(3,15)],[(3,19)],[],[(5,19)]],[[(4,60)],[(3,41)],[(2,45)],[(1,38)],[],[(4,56)]],[],[[(2,8)],[(2,18)],[],[],[],[(5,34)]]]
noncomputable def cc_P10_61 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,8)],F 0 0 [(12,8),(14,8)],F 8 28 [(25,52)]],[Z,F 0 0 [(14,18)],F 18 3 [(25,23)],F 18 18 [(25,23)]],[Z,F 0 0 [(25,45)],F 15 5 [(25,30)],F 15 21 [(25,30)]],[F 0 0 [(25,38)],Z,F 19 2 [(25,19)],F 19 2 [(25,19)]],[Z,Z,F 0 0 [(9,32),(21,32)],F 0 0 [(9,44),(21,44)]],[Z,Z,Z,F 0 32 [(25,56)],H 4 11 1 3 0 (I [(4,1),(26,1),(28,3)]) (L 0 130 10 [(14,340),(21,120),(25,332),(30,19)]) (I [(21,1),(26,1),(28,1)])],[F 0 0 [(17,1),(18,1),(19,1),(22,1),(23,1),(27,1)]]]
noncomputable def m_P10_62 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[[(4,35)],[(4,35),(3,20)],[(4,35),(3,20)],[(3,20)],[(4,46),(3,34)],[(4,31)]],[[(4,20)],[(4,20)],[(4,20)],[(4,20)],[],[(5,20)]],[[(3,17)],[(3,4)],[(3,20)],[(3,20)],[],[(5,19)]],[[(4,47)],[(3,60)],[(2,44)],[(1,45)],[],[(4,44)]],[[(3,30)],[(2,30)],[(2,30)],[(2,30)],[],[(4,30)]],[[(2,8)],[],[],[],[],[(5,52)]]]
noncomputable def cc_P10_62 : ℕ → ℕ → CapCert := gC [[Z,F 0 0 [(14,8)],F 0 0 [(12,17),(14,8),(27,30)],F 17 18 [(25,30),(27,13)]],[Z,F 0 0 [(27,30)],F 4 16 [(25,56),(27,26)],F 4 31 [(25,56),(27,26)]],[Z,F 0 0 [(25,44),(27,30)],F 20 0 [(25,24),(27,10)],F 20 15 [(25,24),(27,10)]],[F 0 0 [(25,45)],F 0 0 [(25,45),(27,30)],F 20 0 [(25,25),(27,10)],F 20 0 [(25,25),(27,10)]],[Z,Z,F 0 0 [(9,34),(21,34)],F 0 0 [(9,46),(21,46)]],[Z,Z,Z,F 0 31 [(25,44),(27,30)],H 4 10 2 2 0 (I [(4,1),(26,1),(29,3)]) (H 5 5 2 1 0 (I [(26,2),(31,1),(33,9)]) (F 0 12 [(14,52),(21,11),(25,25),(27,11),(33,19)]) (F 0 1 [(14,52),(21,11),(25,14),(33,30)])) (I [(21,1),(26,1),(28,1),(29,1)])],[F 0 0 [(17,1),(18,1),(19,1),(22,1),(23,1)]]]
noncomputable def m_P10_63 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[[(4,31)],[(4,31),(3,16)],[(4,31),(3,16)],[(3,16)],[(4,58),(3,43)],[(4,30)]],[[(4,20)],[(4,20)],[(4,20)],[(4,20)],[],[(5,20)]],[[(3,15)],[(3,15)],[(3,15)],[(3,15)],[],[(5,15)]],[[(4,48)],[(3,48)],[(2,48)],[(1,48)],[],[(4,48)]],[[(3,30)],[(2,30)],[(2,30)],[(2,30)],[],[(4,30)]]]
noncomputable def cc_P10_63 : ℕ → ℕ → CapCert := gC [[Z,Z,F 0 0 [(12,15),(27,30)],F 30 1 [(25,18)]],[Z,F 0 0 [(27,30)],F 15 1 [(25,33),(27,15)],F 30 1 [(25,18)]],[Z,F 0 0 [(25,48),(27,30)],F 15 1 [(25,33),(27,15)],F 30 1 [(25,18)]],[F 0 0 [(25,48)],F 0 0 [(25,48),(27,30)],F 15 1 [(25,33),(27,15)],F 16 0 [(20,4),(25,32),(27,14)]],[Z,Z,H 4 9 3 0 0 (I [(4,1),(26,1),(29,3)]) (H 5 5 3 0 0 (I [(26,2),(31,1),(33,8)]) (F 0 0 [(21,43),(26,43),(28,43),(33,43)]) (F 0 0 [(21,43),(26,43),(28,43),(33,43)])) (I [(21,1),(26,1),(28,1),(29,1)]),H 4 9 3 0 0 (I [(4,1),(26,1),(29,3)]) (H 5 5 3 0 0 (I [(26,2),(31,1),(33,8)]) (F 0 0 [(21,58),(26,58),(28,58),(33,58)]) (F 0 0 [(21,58),(26,58),(28,58),(33,58)])) (I [(21,1),(26,1),(28,1),(29,1)])],[Z,Z,Z,H 4 9 3 0 0 (I [(4,1),(26,1),(29,3)]) (H 5 5 3 0 0 (I [(26,2),(31,1),(33,8)]) (F 0 0 [(21,30),(25,18),(33,30)]) (F 0 0 [(21,30),(25,18),(33,30)])) (I [(21,1),(26,1),(28,1),(29,1)]),F 0 15 [(4,5),(21,10),(25,28),(27,15)]],[L 0 0 3 [(15,1),(17,3),(18,3),(19,3),(22,3),(23,3),(26,4),(28,3)]]]
noncomputable def m_P10_64 : ℕ → ℕ → ℕ → ℕ := gM [[],[],[],[],[],[],[],[[(3,19)],[(3,4)],[(3,19)],[(3,19)],[],[(5,18)]],[[(4,53)],[(3,52)],[(2,15)],[],[(3,60)],[(4,60)]],[[(3,15)],[(2,15)],[(2,15)],[(2,15)],[(4,60),(3,30)],[(4,45)]],[[],[],[],[],[],[(5,60)]]]
noncomputable def cc_P10_64 : ℕ → ℕ → CapCert := gC [[Z,Z,F 15 0 [(12,4)],F 0 0 [(12,19),(15,5),(16,33)]],[Z,F 0 0 [(15,5)],F 0 0 [(12,4),(15,5),(16,32)]],[Z,F 0 0 [(15,5)],F 15 0 [(12,4)]],[Z,F 0 0 [(15,5)],F 15 0 [(12,4)]],[Z,Z,F 0 0 [(15,10),(16,20)],F 0 0 [(15,20)]],[Z,Z,Z,F 0 0 [(15,15)],F 0 0 [(12,18),(14,15),(15,15)]],[F 0 0 [(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1)]]]
noncomputable def tbl_P10 (tid : ℕ) : ℕ × (ℕ → ℕ → ℕ → ℕ) := (if Nat.blt tid 32 then (if Nat.blt tid 16 then (if Nat.blt tid 8 then (if Nat.blt tid 4 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then (60, m_P10_0) else (60, m_P10_1)) else (if Nat.blt tid 3 then (60, m_P10_2) else (60, m_P10_3))) else (if Nat.blt tid 6 then (if Nat.blt tid 5 then (60, m_P10_4) else (60, m_P10_5)) else (if Nat.blt tid 7 then (60, m_P10_6) else (60, m_P10_7)))) else (if Nat.blt tid 12 then (if Nat.blt tid 10 then (if Nat.blt tid 9 then (60, m_P10_8) else (60, m_P10_9)) else (if Nat.blt tid 11 then (60, m_P10_10) else (60, m_P10_11))) else (if Nat.blt tid 14 then (if Nat.blt tid 13 then (60, m_P10_12) else (60, m_P10_13)) else (if Nat.blt tid 15 then (60, m_P10_14) else (60, m_P10_15))))) else (if Nat.blt tid 24 then (if Nat.blt tid 20 then (if Nat.blt tid 18 then (if Nat.blt tid 17 then (60, m_P10_16) else (60, m_P10_17)) else (if Nat.blt tid 19 then (60, m_P10_18) else (60, m_P10_19))) else (if Nat.blt tid 22 then (if Nat.blt tid 21 then (60, m_P10_20) else (60, m_P10_21)) else (if Nat.blt tid 23 then (60, m_P10_22) else (60, m_P10_23)))) else (if Nat.blt tid 28 then (if Nat.blt tid 26 then (if Nat.blt tid 25 then (60, m_P10_24) else (60, m_P10_25)) else (if Nat.blt tid 27 then (60, m_P10_26) else (1, mZero))) else (if Nat.blt tid 30 then (if Nat.blt tid 29 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 31 then (1, mZero) else (1, mZero)))))) else (if Nat.blt tid 48 then (if Nat.blt tid 40 then (if Nat.blt tid 36 then (if Nat.blt tid 34 then (if Nat.blt tid 33 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 35 then (1, mZero) else (1, mZero))) else (if Nat.blt tid 38 then (if Nat.blt tid 37 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 39 then (1, mZero) else (1, mZero)))) else (if Nat.blt tid 44 then (if Nat.blt tid 42 then (if Nat.blt tid 41 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 43 then (1, mZero) else (1, mZero))) else (if Nat.blt tid 46 then (if Nat.blt tid 45 then (1, mZero) else (1, mZero)) else (if Nat.blt tid 47 then (1, mZero) else (1, mZero))))) else (if Nat.blt tid 56 then (if Nat.blt tid 52 then (if Nat.blt tid 50 then (if Nat.blt tid 49 then (1, mZero) else (60, m_P10_49)) else (if Nat.blt tid 51 then (60, m_P10_50) else (60, m_P10_51))) else (if Nat.blt tid 54 then (if Nat.blt tid 53 then (60, m_P10_52) else (60, m_P10_53)) else (if Nat.blt tid 55 then (60, m_P10_54) else (60, m_P10_55)))) else (if Nat.blt tid 60 then (if Nat.blt tid 58 then (if Nat.blt tid 57 then (60, m_P10_56) else (60, m_P10_57)) else (if Nat.blt tid 59 then (60, m_P10_58) else (60, m_P10_59))) else (if Nat.blt tid 62 then (if Nat.blt tid 61 then (60, m_P10_60) else (60, m_P10_61)) else (if Nat.blt tid 63 then (60, m_P10_62) else (if Nat.blt tid 64 then (60, m_P10_63) else (60, m_P10_64))))))))
noncomputable def cert_P10 (tid : ℕ) : ℕ → ℕ → CapCert := (if Nat.blt tid 32 then (if Nat.blt tid 16 then (if Nat.blt tid 8 then (if Nat.blt tid 4 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then cc_P10_0 else cc_P10_1) else (if Nat.blt tid 3 then cc_P10_2 else cc_P10_3)) else (if Nat.blt tid 6 then (if Nat.blt tid 5 then cc_P10_4 else cc_P10_5) else (if Nat.blt tid 7 then cc_P10_6 else cc_P10_7))) else (if Nat.blt tid 12 then (if Nat.blt tid 10 then (if Nat.blt tid 9 then cc_P10_8 else cc_P10_9) else (if Nat.blt tid 11 then cc_P10_10 else cc_P10_11)) else (if Nat.blt tid 14 then (if Nat.blt tid 13 then cc_P10_12 else cc_P10_13) else (if Nat.blt tid 15 then cc_P10_14 else cc_P10_15)))) else (if Nat.blt tid 24 then (if Nat.blt tid 20 then (if Nat.blt tid 18 then (if Nat.blt tid 17 then cc_P10_16 else cc_P10_17) else (if Nat.blt tid 19 then cc_P10_18 else cc_P10_19)) else (if Nat.blt tid 22 then (if Nat.blt tid 21 then cc_P10_20 else cc_P10_21) else (if Nat.blt tid 23 then cc_P10_22 else cc_P10_23))) else (if Nat.blt tid 28 then (if Nat.blt tid 26 then (if Nat.blt tid 25 then cc_P10_24 else cc_P10_25) else (if Nat.blt tid 27 then cc_P10_26 else cc_P10_27)) else (if Nat.blt tid 30 then (if Nat.blt tid 29 then cc_P10_28 else cc_P10_29) else (if Nat.blt tid 31 then cc_P10_30 else cc_P10_31))))) else (if Nat.blt tid 48 then (if Nat.blt tid 40 then (if Nat.blt tid 36 then (if Nat.blt tid 34 then (if Nat.blt tid 33 then cc_P10_32 else cc_P10_33) else (if Nat.blt tid 35 then cc_P10_34 else cc_P10_35)) else (if Nat.blt tid 38 then (if Nat.blt tid 37 then cc_P10_36 else cc_P10_37) else (if Nat.blt tid 39 then cc_P10_38 else cc_P10_39))) else (if Nat.blt tid 44 then (if Nat.blt tid 42 then (if Nat.blt tid 41 then cc_P10_40 else cc_P10_41) else (if Nat.blt tid 43 then cc_P10_42 else cc_P10_43)) else (if Nat.blt tid 46 then (if Nat.blt tid 45 then cc_P10_44 else cc_P10_45) else (if Nat.blt tid 47 then cc_P10_46 else cc_P10_47)))) else (if Nat.blt tid 56 then (if Nat.blt tid 52 then (if Nat.blt tid 50 then (if Nat.blt tid 49 then cc_P10_48 else cc_P10_49) else (if Nat.blt tid 51 then cc_P10_50 else cc_P10_51)) else (if Nat.blt tid 54 then (if Nat.blt tid 53 then cc_P10_52 else cc_P10_53) else (if Nat.blt tid 55 then cc_P10_54 else cc_P10_55))) else (if Nat.blt tid 60 then (if Nat.blt tid 58 then (if Nat.blt tid 57 then cc_P10_56 else cc_P10_57) else (if Nat.blt tid 59 then cc_P10_58 else cc_P10_59)) else (if Nat.blt tid 62 then (if Nat.blt tid 61 then cc_P10_60 else cc_P10_61) else (if Nat.blt tid 63 then cc_P10_62 else (if Nat.blt tid 64 then cc_P10_63 else cc_P10_64)))))))
def meta_P10 (tid : ℕ) : ℕ × Bool × ℕ × ℕ × ℕ := (if Nat.blt tid 32 then (if Nat.blt tid 16 then (if Nat.blt tid 8 then (if Nat.blt tid 4 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then (0, false, 0, 0, 0) else (1, true, 0, 0, 0)) else (if Nat.blt tid 3 then (1, true, 0, 0, 1) else (1, true, 0, 0, 2))) else (if Nat.blt tid 6 then (if Nat.blt tid 5 then (1, true, 0, 0, 3) else (1, true, 0, 1, 0)) else (if Nat.blt tid 7 then (1, true, 0, 1, 1) else (1, true, 0, 1, 2)))) else (if Nat.blt tid 12 then (if Nat.blt tid 10 then (if Nat.blt tid 9 then (1, true, 0, 2, 0) else (1, true, 1, 0, 0)) else (if Nat.blt tid 11 then (1, true, 1, 0, 1) else (1, true, 1, 0, 2))) else (if Nat.blt tid 14 then (if Nat.blt tid 13 then (1, true, 1, 0, 3) else (1, true, 1, 1, 0)) else (if Nat.blt tid 15 then (1, true, 1, 1, 1) else (1, true, 1, 1, 2))))) else (if Nat.blt tid 24 then (if Nat.blt tid 20 then (if Nat.blt tid 18 then (if Nat.blt tid 17 then (1, true, 1, 2, 0) else (1, true, 2, 0, 0)) else (if Nat.blt tid 19 then (1, true, 2, 0, 1) else (1, true, 2, 0, 2))) else (if Nat.blt tid 22 then (if Nat.blt tid 21 then (1, true, 2, 0, 3) else (1, true, 2, 1, 0)) else (if Nat.blt tid 23 then (1, true, 2, 1, 1) else (1, true, 2, 2, 0)))) else (if Nat.blt tid 28 then (if Nat.blt tid 26 then (if Nat.blt tid 25 then (1, true, 3, 0, 0) else (1, true, 3, 0, 1)) else (if Nat.blt tid 27 then (1, true, 3, 1, 0) else (1, true, 2, 1, 2))) else (if Nat.blt tid 30 then (if Nat.blt tid 29 then (1, true, 3, 0, 2) else (1, true, 3, 0, 3)) else (if Nat.blt tid 31 then (1, true, 3, 1, 1) else (1, true, 3, 1, 2)))))) else (if Nat.blt tid 48 then (if Nat.blt tid 40 then (if Nat.blt tid 36 then (if Nat.blt tid 34 then (if Nat.blt tid 33 then (1, true, 3, 2, 0) else (1, true, 4, 0, 0)) else (if Nat.blt tid 35 then (1, true, 4, 0, 1) else (1, true, 4, 0, 2))) else (if Nat.blt tid 38 then (if Nat.blt tid 37 then (1, true, 4, 0, 3) else (1, true, 4, 1, 0)) else (if Nat.blt tid 39 then (1, true, 4, 1, 1) else (1, true, 4, 1, 2)))) else (if Nat.blt tid 44 then (if Nat.blt tid 42 then (if Nat.blt tid 41 then (1, true, 4, 2, 0) else (1, true, 5, 0, 0)) else (if Nat.blt tid 43 then (1, true, 5, 0, 1) else (1, true, 5, 0, 2))) else (if Nat.blt tid 46 then (if Nat.blt tid 45 then (1, true, 5, 0, 3) else (1, true, 5, 1, 0)) else (if Nat.blt tid 47 then (1, true, 5, 1, 1) else (1, true, 5, 1, 2))))) else (if Nat.blt tid 56 then (if Nat.blt tid 52 then (if Nat.blt tid 50 then (if Nat.blt tid 49 then (1, true, 5, 2, 0) else (2, true, 0, 0, 0)) else (if Nat.blt tid 51 then (2, true, 0, 0, 1) else (2, true, 0, 0, 2))) else (if Nat.blt tid 54 then (if Nat.blt tid 53 then (2, true, 0, 0, 3) else (2, true, 0, 1, 0)) else (if Nat.blt tid 55 then (2, true, 0, 1, 1) else (2, true, 0, 1, 2)))) else (if Nat.blt tid 60 then (if Nat.blt tid 58 then (if Nat.blt tid 57 then (2, true, 0, 2, 0) else (3, true, 0, 0, 0)) else (if Nat.blt tid 59 then (3, true, 0, 0, 1) else (3, true, 0, 0, 2))) else (if Nat.blt tid 62 then (if Nat.blt tid 61 then (3, true, 0, 0, 3) else (3, true, 0, 1, 0)) else (if Nat.blt tid 63 then (3, true, 0, 1, 1) else (if Nat.blt tid 64 then (3, true, 0, 1, 2) else (4, false, 0, 0, 0))))))))
def getTid_P10 (sc a b c : ℕ) : ℕ := (if Nat.blt sc 2 then (if Nat.blt sc 1 then 0 else (if Nat.blt (a * 64 + b * 8 + c) 192 then (if Nat.blt (a * 64 + b * 8 + c) 72 then (if Nat.blt (a * 64 + b * 8 + c) 10 then (if Nat.blt (a * 64 + b * 8 + c) 3 then (if Nat.blt (a * 64 + b * 8 + c) 1 then (if Nat.beq (a * 64 + b * 8 + c) 0 then 1 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 2 then (if Nat.beq (a * 64 + b * 8 + c) 1 then 2 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 2 then 3 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 8 then (if Nat.beq (a * 64 + b * 8 + c) 3 then 4 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 9 then (if Nat.beq (a * 64 + b * 8 + c) 8 then 5 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 9 then 6 else 65)))) else (if Nat.blt (a * 64 + b * 8 + c) 65 then (if Nat.blt (a * 64 + b * 8 + c) 16 then (if Nat.beq (a * 64 + b * 8 + c) 10 then 7 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 64 then (if Nat.beq (a * 64 + b * 8 + c) 16 then 8 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 64 then 9 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 66 then (if Nat.beq (a * 64 + b * 8 + c) 65 then 10 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 67 then (if Nat.beq (a * 64 + b * 8 + c) 66 then 11 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 67 then 12 else 65))))) else (if Nat.blt (a * 64 + b * 8 + c) 130 then (if Nat.blt (a * 64 + b * 8 + c) 80 then (if Nat.blt (a * 64 + b * 8 + c) 73 then (if Nat.beq (a * 64 + b * 8 + c) 72 then 13 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 74 then (if Nat.beq (a * 64 + b * 8 + c) 73 then 14 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 74 then 15 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 128 then (if Nat.beq (a * 64 + b * 8 + c) 80 then 16 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 129 then (if Nat.beq (a * 64 + b * 8 + c) 128 then 17 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 129 then 18 else 65)))) else (if Nat.blt (a * 64 + b * 8 + c) 137 then (if Nat.blt (a * 64 + b * 8 + c) 131 then (if Nat.beq (a * 64 + b * 8 + c) 130 then 19 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 136 then (if Nat.beq (a * 64 + b * 8 + c) 131 then 20 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 136 then 21 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 138 then (if Nat.beq (a * 64 + b * 8 + c) 137 then 22 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 144 then (if Nat.beq (a * 64 + b * 8 + c) 138 then 27 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 144 then 23 else 65)))))) else (if Nat.blt (a * 64 + b * 8 + c) 264 then (if Nat.blt (a * 64 + b * 8 + c) 202 then (if Nat.blt (a * 64 + b * 8 + c) 195 then (if Nat.blt (a * 64 + b * 8 + c) 193 then (if Nat.beq (a * 64 + b * 8 + c) 192 then 24 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 194 then (if Nat.beq (a * 64 + b * 8 + c) 193 then 25 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 194 then 28 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 200 then (if Nat.beq (a * 64 + b * 8 + c) 195 then 29 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 201 then (if Nat.beq (a * 64 + b * 8 + c) 200 then 26 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 201 then 30 else 65)))) else (if Nat.blt (a * 64 + b * 8 + c) 257 then (if Nat.blt (a * 64 + b * 8 + c) 208 then (if Nat.beq (a * 64 + b * 8 + c) 202 then 31 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 256 then (if Nat.beq (a * 64 + b * 8 + c) 208 then 32 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 256 then 33 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 258 then (if Nat.beq (a * 64 + b * 8 + c) 257 then 34 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 259 then (if Nat.beq (a * 64 + b * 8 + c) 258 then 35 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 259 then 36 else 65))))) else (if Nat.blt (a * 64 + b * 8 + c) 322 then (if Nat.blt (a * 64 + b * 8 + c) 272 then (if Nat.blt (a * 64 + b * 8 + c) 265 then (if Nat.beq (a * 64 + b * 8 + c) 264 then 37 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 266 then (if Nat.beq (a * 64 + b * 8 + c) 265 then 38 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 266 then 39 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 320 then (if Nat.beq (a * 64 + b * 8 + c) 272 then 40 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 321 then (if Nat.beq (a * 64 + b * 8 + c) 320 then 41 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 321 then 42 else 65)))) else (if Nat.blt (a * 64 + b * 8 + c) 329 then (if Nat.blt (a * 64 + b * 8 + c) 323 then (if Nat.beq (a * 64 + b * 8 + c) 322 then 43 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 328 then (if Nat.beq (a * 64 + b * 8 + c) 323 then 44 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 328 then 45 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 330 then (if Nat.beq (a * 64 + b * 8 + c) 329 then 46 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 336 then (if Nat.beq (a * 64 + b * 8 + c) 330 then 47 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 336 then 48 else 65)))))))) else (if Nat.blt sc 3 then (if Nat.blt (a * 64 + b * 8 + c) 8 then (if Nat.blt (a * 64 + b * 8 + c) 2 then (if Nat.blt (a * 64 + b * 8 + c) 1 then (if Nat.beq (a * 64 + b * 8 + c) 0 then 49 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 1 then 50 else 65)) else (if Nat.blt (a * 64 + b * 8 + c) 3 then (if Nat.beq (a * 64 + b * 8 + c) 2 then 51 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 3 then 52 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 10 then (if Nat.blt (a * 64 + b * 8 + c) 9 then (if Nat.beq (a * 64 + b * 8 + c) 8 then 53 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 9 then 54 else 65)) else (if Nat.blt (a * 64 + b * 8 + c) 16 then (if Nat.beq (a * 64 + b * 8 + c) 10 then 55 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 16 then 56 else 65)))) else (if Nat.blt sc 4 then (if Nat.blt (a * 64 + b * 8 + c) 3 then (if Nat.blt (a * 64 + b * 8 + c) 1 then (if Nat.beq (a * 64 + b * 8 + c) 0 then 57 else 65) else (if Nat.blt (a * 64 + b * 8 + c) 2 then (if Nat.beq (a * 64 + b * 8 + c) 1 then 58 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 2 then 59 else 65))) else (if Nat.blt (a * 64 + b * 8 + c) 9 then (if Nat.blt (a * 64 + b * 8 + c) 8 then (if Nat.beq (a * 64 + b * 8 + c) 3 then 60 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 8 then 61 else 65)) else (if Nat.blt (a * 64 + b * 8 + c) 10 then (if Nat.beq (a * 64 + b * 8 + c) 9 then 62 else 65) else (if Nat.beq (a * 64 + b * 8 + c) 10 then 63 else 65)))) else 64)))
set_option maxHeartbeats 1200000 in
lemma ok_P10_mon : allN 65 (fun i => let (D, M) := tbl_P10 i; k7CheckMonLeD 11 D M) = true := rfl
set_option maxHeartbeats 1200000 in
lemma ok_P10_dem : allN 65 (fun i => let (D, M) := tbl_P10 i; k7CheckDem 2 D w_P10 k4_P10 4 99 M) = true := rfl
set_option maxHeartbeats 2400000 in
lemma ok_P10_cap : allN 65 (fun i => let (D, M) := tbl_P10 i; let (sc, hs, k1, k2, k3) := meta_P10 i; k7CheckCellCap 2 11 6 9 2 0 6 4 99 D false sc hs k1 k2 k3 w_P10 M (cert_P10 i)) = true := rfl

noncomputable def m_SP10 : ℕ → ℕ → ℕ → ℕ := gM [[[(4,44)],[(4,44),(3,29)],[(4,41),(3,29)],[(3,29)],[(3,19)],[(4,31)]],[[],[(3,20)],[(3,20)],[(3,20)],[],[(5,20)]],[[],[(3,20)],[(2,20)],[(2,20)],[(4,60)],[(5,60)]],[[(4,60)],[(3,20)],[(2,20)],[(1,20)],[(3,60)],[(4,60)]]]
lemma ok_SP10_mon : k7CheckMonLeD 4 60 m_SP10 = true := rfl
noncomputable def checkDem_SP10 : Bool :=
  let chk := fun t d2 d3 inSl nd => k7DemRow 60 w_P10 (fun _ => false) m_SP10 t d2 d3 inSl nd
  (allN 6 fun c1 => if !k7IsNon4 w_P10 c1 then true else allN 6 fun c2 => if Nat.ble c2 c1 || !k7IsNon4 w_P10 c2 then true else chk 0 8 2 0 2 c1 c2) &&
  (allN 6 fun c => if Nat.beq c 4 || !k7IsNon4 w_P10 c then true else chk 1 7 2 0 1 4 c) &&
  chk 2 9 1 1 3 6 6 && chk 3 9 1 1 4 6 6
lemma ok_SP10_dem : checkDem_SP10 = true := rfl
noncomputable def checkCap_SP10 : Bool :=
  let isOut := fun t => Nat.beq t 0
  allN 6 fun n0_ => let n0 := n0_ + 1; allN 5 fun n1 =>
    let T7 := n0 + n1 + 2; let H7 := 13 - T7; let d3_7 := 2 * n0 + 2 * n1 + 2; let d4_7 := n1 + 2; let pen7 := 2 + n1 * (n1 - 1)
    if Nat.blt (H7 * (H7 - 1) + 2 * (2 * d3_7 + d4_7)) (78 + pen7) then true else
    let d3H7 := 35 - d3_7; let d4H7 := 8 - d4_7
    if Nat.blt (5 * H7) d3H7 || Nat.blt (22 + H7 * (H7 - 1)) (2 * d3H7) || Nat.blt (H7 + 1) d4H7 || Nat.blt (2 * d3H7 + d4H7) (6 * H7) then true else
    let T8 := n0 + 2; let H8 := 13 - T8; let d3_8 := 2 * n0 + 2
    if Nat.blt (H8 * (H8 - 1) + 2 * (2 * d3_8 + 2)) 80 then true else
    let d3H8 := 35 - d3_8
    if Nat.blt (5 * H8) d3H8 || Nat.blt (22 + H8 * (H8 - 1)) (2 * d3H8) || Nat.blt (H8 + 1) 6 || Nat.blt (2 * d3H8 + 6) (5 * H8) then true else
    let outH := 6 - n0
    if Nat.blt (2 * n0 + 5 * outH) 9 || Nat.blt (18 + outH * (outH - 1)) (2 * (9 - 2 * n0)) then true else
    allN 6 fun c => let wc := w_P10 c; let capTot := 13 - wc; let capOut := 6 - k7K3 wc
      allN (capTot - 1) fun b0 => let b := b0 + 1
        k7DualOkFast 4 isOut (fun t => if Nat.beq c 4 && Nat.beq t 1 then 0 else m_SP10 t c b)
          (fun t => match t with | 0 => n0 | 1 => n1 | 2 => 1 | _ => 1)
          capTot capOut (60 * b)
set_option maxHeartbeats 1200000 in
lemma ok_SP10_cap : checkCap_SP10 = true := rfl

end E19K7

open Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro L L3 d2 d3 hsize hlin hcov hW12 hle5 hInd3Free hno6 b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3
    c3 hc3 c_last cAct hc_last_1 hcAct_inj hcAct_ne S Sl h11 hc1 hc2 hw hcap2
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1b : b = b₁; rw [h1b, hb1c]
    by_cases h2b : b = b₂; rw [h2b, hb2c]
    exact (hb3 b hb h1b h2b).trans (by decide)
  have hw' : ∀ i : Fin 6, (E19K7.colorSupp c3 (cAct i)).card = E19K7.w_P10 i.1 := fun i => by
    have := hw i; fin_cases i <;> simpa [E19K7.colorSupp, E19K7.w_P10] using this
  have hflow := E19K7.k7_close_kind2 L hsize hlin hcov hb4 hle5 hW12 hInd3Free hno6
    b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 4 (by omega) hc2
    11 9 2 6 65 5 E19K7.w_P10 E19K7.k4_P10 rfl (fun sc a b c => sc == 3 && a == 0 && b == 2 && c == 0)
    E19K7.tbl_P10 E19K7.cert_P10 E19K7.meta_P10 E19K7.getTid_P10
    h11 hw' trivial (by omega) (by convert hcap2) (by
      have hb1L3 : b₁ ∈ L.filter fun b : E19K7.Block13 => 3 ≤ b.card := mem_filter.mpr ⟨hb1L, by omega⟩
      have hAc : c3 ⟨b₁, hb1L3⟩ = c_last := hc1 ⟨b₁, hb1L3⟩ rfl
      have hcls : (L.filter fun b : E19K7.Block13 => 3 ≤ b.card).attach.filter (fun X => c3 X = c_last) = {⟨b₁, hb1L3⟩} := by
        obtain ⟨W, hW⟩ := card_eq_one.mp (by convert hc_last_1)
        have hm : (⟨b₁, hb1L3⟩ : ↑(L.filter fun b : E19K7.Block13 => 3 ≤ b.card)) ∈ (L.filter fun b : E19K7.Block13 => 3 ≤ b.card).attach.filter fun X => c3 X = c_last := mem_filter.mpr ⟨mem_attach _ _, hAc⟩
        rw [hW, mem_singleton] at hm; rw [hW, hm]
      let pick : Fin 6 → ↑(L.filter fun b : E19K7.Block13 => 3 ≤ b.card) :=
        fun i => Classical.choose (E19K7.non6col_singleton_hits_all c3 hc3 hno6 c_last ⟨b₁, hb1L3⟩ hcls (cAct i) (hcAct_ne i))
      have hinj : Function.Injective (fun i : Fin 6 => (pick i).1) := by
        intro i j heq
        have h1 := (Classical.choose_spec (E19K7.non6col_singleton_hits_all c3 hc3 hno6 c_last ⟨b₁, hb1L3⟩ hcls (cAct i) (hcAct_ne i))).1
        have h2 := (Classical.choose_spec (E19K7.non6col_singleton_hits_all c3 hc3 hno6 c_last ⟨b₁, hb1L3⟩ hcls (cAct j) (hcAct_ne j))).1
        exact hcAct_inj (h1.symm.trans ((congrArg c3 (Subtype.ext heq)).trans h2))
      have hsub : (univ : Finset (Fin 6)).image (fun i => (pick i).1) ⊆
          ((L.filter fun b : E19K7.Block13 => 3 ≤ b.card).erase b₁).filter fun B => (b₁ ∩ B).Nonempty := by
        intro B hB; rcases mem_image.mp hB with ⟨i, _, rfl⟩
        have hsp := Classical.choose_spec (E19K7.non6col_singleton_hits_all c3 hc3 hno6 c_last ⟨b₁, hb1L3⟩ hcls (cAct i) (hcAct_ne i))
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun heq => hcAct_ne i (hsp.1.symm.trans ((congrArg c3 (Subtype.ext heq)).trans hAc)), (pick i).2⟩, hsp.2⟩
      calc 6 = (univ : Finset (Fin 6)).card := by decide
        _ = ((univ : Finset (Fin 6)).image (fun i => (pick i).1)).card := (card_image_of_injective _ hinj).symm
        _ ≤ _ := card_le_card hsub) (by omega) (Or.inl rfl)
    E19K7.ok_P10_mon E19K7.ok_P10_dem E19K7.ok_P10_cap rfl
    (fun s sc_i T vType n _ _ hsk hcnt hvT hout hsl _ _ _ ht6 _ hsc3 hQuad hLin => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hsk
      rcases hsk with ⟨⟨⟨rfl, _⟩, hn8⟩, hn9⟩
      exact E19K7.k7_special_sl9_2 L hsize hlin hcov hb4 hInd3Free hno6 b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3
        c3 hc3 c_last hc_last_1 cAct hcAct_inj hcAct_ne hc1 4 (by omega) hc2 9 2 E19K7.w_P10 hw'
        (fun i => by fin_cases i <;> decide) E19K7.m_SP10 E19K7.ok_SP10_mon E19K7.ok_SP10_dem E19K7.ok_SP10_cap
        s T vType n hn8 hn9 hcnt hvT hout hsl ht6 (hsc3 rfl) hQuad hLin)
  obtain ⟨s, need, D, x, hD, hneed, hxle, hxz, hxd, hxc⟩ := hflow
  exact ⟨s, need, D, x, hD, hneed, hxle, hxz, hxd, fun i b => (Finset.sum_congr (Finset.ext fun v => by rw [mem_filter, mem_filter]; simp only [E19K7.k7Score, E19K7.k7Av, E19K7.colorSupp, mem_univ, true_and, Bool.false_eq_true, or_false]; congr!) fun _ _ => rfl).trans_le (hxc i b)⟩
