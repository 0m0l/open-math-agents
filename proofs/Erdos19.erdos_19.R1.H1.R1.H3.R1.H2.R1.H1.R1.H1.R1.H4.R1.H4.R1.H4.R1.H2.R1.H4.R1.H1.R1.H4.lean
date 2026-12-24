import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace E19H4Obs
open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

private def Ind3Free (C : Finset Block13) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c →
    Disjoint a b → Disjoint a c → Disjoint b c → False

private def HasClique (C : Finset Block13) (r : ℕ) : Prop :=
  ∃ K ⊆ C, K.card = r ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty


private def maskOf (S : Block13) : ℕ :=
  (List.finRange 13).foldr (fun i acc => if i ∈ S then acc ||| (1 <<< i.1) else acc) 0

private lemma testBit_one_shl (n k : ℕ) : (1 <<< n).testBit k = decide (n = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma maskOf_testBit_aux : ∀ (l : List (Fin 13)) (S : Block13) (k : ℕ),
    (l.foldr (fun i acc => if i ∈ S then acc ||| (1 <<< i.1) else acc) 0).testBit k =
    decide (∃ i ∈ l, i ∈ S ∧ i.1 = k)
  | [], _, k => by simp
  | a :: t, S, k => by
    simp only [List.foldr_cons]
    by_cases ha : a ∈ S
    · rw [if_pos ha, Nat.testBit_or, maskOf_testBit_aux t S k, testBit_one_shl]
      by_cases hke : a.1 = k
      · subst hke; simp [ha]
      · simp [ha, hke]
    · rw [if_neg ha, maskOf_testBit_aux t S k]
      simp [ha]

private lemma maskOf_testBit (S : Block13) (k : ℕ) :
    (maskOf S).testBit k = decide (∃ i : Fin 13, i ∈ S ∧ i.1 = k) := by
  unfold maskOf
  rw [maskOf_testBit_aux]
  congr 1; simp [List.mem_finRange]

private def bDisj (a b : ℕ) : Bool := (a &&& b) == 0

private def bHit1 (a b : ℕ) : Bool :=
  let x := a &&& b
  x != 0 && (x &&& (x - 1)) == 0

private def mk3 (a b c : ℕ) : ℕ × Bool := ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c), false)
private def mk4 (a b c d : ℕ) : ℕ × Bool := ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d), true)

private lemma maskOf_bDisj {A B : Block13} (h : Disjoint A B) :
    bDisj (maskOf A) (maskOf B) = true := by
  unfold bDisj; rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit, Nat.zero_testBit]
  by_cases hk : ∃ i : Fin 13, i ∈ A ∧ i.1 = k
  · rcases hk with ⟨i, hiA, rfl⟩
    have hiB : ¬ ∃ j : Fin 13, j ∈ B ∧ j.1 = i.1 := by
      rintro ⟨j, hjB, hji⟩
      exact disjoint_left.mp h hiA ((Fin.ext hji) ▸ hjB)
    simp [hiB]
  · simp [hk]

private lemma maskOf_bHit1 {A B : Block13} (h : (A ∩ B).card = 1) :
    bHit1 (maskOf A) (maskOf B) = true := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h
  have hpow : maskOf A &&& maskOf B = 2 ^ x.1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit, Nat.testBit_two_pow]
    by_cases hkx : x.1 = k
    · subst hkx
      have hxAB : x ∈ A ∩ B := hx ▸ mem_singleton_self x
      have h1 : ∃ i : Fin 13, i ∈ A ∧ i.1 = x.1 := ⟨x, (mem_inter.mp hxAB).1, rfl⟩
      have h2 : ∃ i : Fin 13, i ∈ B ∧ i.1 = x.1 := ⟨x, (mem_inter.mp hxAB).2, rfl⟩
      simp [h1, h2]
    · have hnot : ¬ ((∃ i : Fin 13, i ∈ A ∧ i.1 = k) ∧ (∃ i : Fin 13, i ∈ B ∧ i.1 = k)) := by
        rintro ⟨⟨i, hiA, hik⟩, ⟨j, hjB, hjk⟩⟩
        have hij : i = j := Fin.ext (hik.trans hjk.symm)
        have hiAB : i ∈ A ∩ B := mem_inter.mpr ⟨hiA, hij ▸ hjB⟩
        rw [hx, mem_singleton] at hiAB
        exact hkx (hiAB ▸ hik)
      by_cases h1 : ∃ i : Fin 13, i ∈ A ∧ i.1 = k
      · have h2 : ¬ ∃ i : Fin 13, i ∈ B ∧ i.1 = k := fun h2 => hnot ⟨h1, h2⟩
        simp [h1, h2, hkx]
      · simp [h1, hkx]
  unfold bHit1; dsimp only; rw [hpow]
  fin_cases x <;> decide

private lemma maskOf_mk3 {a b c : Fin 13} :
    maskOf {a, b, c} = (mk3 a.1 b.1 c.1).1 := by
  unfold mk3; dsimp only
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit, Nat.testBit_or, Nat.testBit_or,
      testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases ha : a.1 = k
  · subst ha; simp [show ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c) ∧ i.1 = a.1 from ⟨a, Or.inl rfl, rfl⟩]
  · by_cases hb : b.1 = k
    · subst hb; simp [ha, show ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c) ∧ i.1 = b.1 from ⟨b, Or.inr (Or.inl rfl), rfl⟩]
    · by_cases hc : c.1 = k
      · subst hc; simp [ha, hb, show ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c) ∧ i.1 = c.1 from ⟨c, Or.inr (Or.inr rfl), rfl⟩]
      · have hno : ¬ ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c) ∧ i.1 = k := by
          rintro ⟨i, rfl | rfl | rfl, rfl⟩ <;> tauto
        simp [ha, hb, hc, hno]

private lemma maskOf_mk4 {a b c d : Fin 13} :
    maskOf {a, b, c, d} = (mk4 a.1 b.1 c.1 d.1).1 := by
  unfold mk4; dsimp only
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      testBit_one_shl, testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases ha : a.1 = k
  · subst ha; simp [show ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c ∨ i = d) ∧ i.1 = a.1 from ⟨a, Or.inl rfl, rfl⟩]
  · by_cases hb : b.1 = k
    · subst hb; simp [ha, show ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c ∨ i = d) ∧ i.1 = b.1 from ⟨b, Or.inr (Or.inl rfl), rfl⟩]
    · by_cases hc : c.1 = k
      · subst hc; simp [ha, hb, show ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c ∨ i = d) ∧ i.1 = c.1 from ⟨c, Or.inr (Or.inr (Or.inl rfl)), rfl⟩]
      · by_cases hd : d.1 = k
        · subst hd; simp [ha, hb, hc, show ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c ∨ i = d) ∧ i.1 = d.1 from ⟨d, Or.inr (Or.inr (Or.inr rfl)), rfl⟩]
        · have hno : ¬ ∃ i : Fin 13, (i = a ∨ i = b ∨ i = c ∨ i = d) ∧ i.1 = k := by
            rintro ⟨i, rfl | rfl | rfl | rfl, rfl⟩ <;> tauto
          simp [ha, hb, hc, hd, hno]

private lemma maskOf_inj : Function.Injective maskOf := by
  intro A B h
  ext i
  have ht := congrArg (fun n => n.testBit i.1) h
  rw [maskOf_testBit, maskOf_testBit] at ht
  have hiff : (∃ j : Fin 13, j ∈ A ∧ j.1 = i.1) ↔ (∃ j : Fin 13, j ∈ B ∧ j.1 = i.1) := by
    simpa [decide_eq_decide] using ht
  constructor
  · intro hi; obtain ⟨j, hj, hji⟩ := hiff.mp ⟨i, hi, rfl⟩; exact (Fin.ext hji) ▸ hj
  · intro hi; obtain ⟨j, hj, hji⟩ := hiff.mpr ⟨i, hi, rfl⟩; exact (Fin.ext hji) ▸ hj

private def allTri444Masks : List (ℕ × Bool) :=
  let rs := [9, 10, 11, 12]
  let rpairs := [(9, 10), (9, 11), (9, 12), (10, 11), (10, 12), (11, 12)]
  let mkPart (v : ℕ) (ps : List ℕ) : List (ℕ × Bool) :=
    ps.flatMap fun p =>
      (rs.map fun r => mk3 v p r) ++ (rpairs.map fun qr => mk4 v p qr.1 qr.2)
  let c0 := mkPart 0 [5, 6]
  let c1 := mkPart 1 [7, 8]
  let c2 := mkPart 2 [3, 4]
  let cout := [3, 4].flatMap fun x => [5, 6].flatMap fun y => [7, 8].flatMap fun z =>
    mk3 x y z :: (rs.map fun r => mk4 x y z r)
  c0 ++ c1 ++ c2 ++ cout

private def hasA3For (hitD : List (ℕ × Bool)) (b0 b1 b2 : ℕ) (rem4 : Bool) : Bool :=
  let a0s := hitD.filter fun p => bDisj p.1 b0 && bHit1 p.1 b1 && bHit1 p.1 b2 && (rem4 || !p.2)
  let a1s := hitD.filter fun p => bHit1 p.1 b0 && bDisj p.1 b1 && bHit1 p.1 b2 && (rem4 || !p.2)
  let a2s := hitD.filter fun p => bHit1 p.1 b0 && bHit1 p.1 b1 && bDisj p.1 b2 && (rem4 || !p.2)
  a0s.any fun p0 =>
    let r1 := rem4 && !p0.2
    a1s.any fun p1 =>
      bDisj p0.1 p1.1 && (r1 || !p1.2) &&
      let r2 := r1 && !p1.2
      a2s.any fun p2 =>
        bDisj p0.1 p2.1 && bDisj p1.1 p2.1 && (r2 || !p2.2)

private lemma hasA3For_sound (hitD : List (ℕ × Bool)) (b0 b1 b2 : ℕ) (rem4 : Bool)
    (p0 p1 p2 : ℕ × Bool) (hp0 : p0 ∈ hitD) (hp1 : p1 ∈ hitD) (hp2 : p2 ∈ hitD)
    (h00 : bDisj p0.1 b0 = true) (h01 : bHit1 p0.1 b1 = true) (h02 : bHit1 p0.1 b2 = true)
    (h10 : bHit1 p1.1 b0 = true) (h11 : bDisj p1.1 b1 = true) (h12 : bHit1 p1.1 b2 = true)
    (h20 : bHit1 p2.1 b0 = true) (h21 : bHit1 p2.1 b1 = true) (h22 : bDisj p2.1 b2 = true)
    (hd01 : bDisj p0.1 p1.1 = true) (hd02 : bDisj p0.1 p2.1 = true) (hd12 : bDisj p1.1 p2.1 = true)
    (hrem : (if p0.2 then 1 else 0) + (if p1.2 then 1 else 0) + (if p2.2 then 1 else 0) ≤ if rem4 then 1 else 0) :
    hasA3For hitD b0 b1 b2 rem4 = true := by
  rcases p0 with ⟨m0, f0⟩; rcases p1 with ⟨m1, f1⟩; rcases p2 with ⟨m2, f2⟩
  dsimp only at *
  unfold hasA3For
  rw [List.any_eq_true]
  refine ⟨(m0, f0), List.mem_filter.mpr ⟨hp0, by cases rem4 <;> cases f0 <;> cases f1 <;> cases f2 <;> simp_all⟩, ?_⟩
  rw [List.any_eq_true]
  refine ⟨(m1, f1), List.mem_filter.mpr ⟨hp1, by cases rem4 <;> cases f0 <;> cases f1 <;> cases f2 <;> simp_all⟩, ?_⟩
  simp only [Bool.and_eq_true]
  refine ⟨⟨hd01, by cases rem4 <;> cases f0 <;> cases f1 <;> cases f2 <;> simp_all⟩, ?_⟩
  rw [List.any_eq_true]
  refine ⟨(m2, f2), List.mem_filter.mpr ⟨hp2, by cases rem4 <;> cases f0 <;> cases f1 <;> cases f2 <;> simp_all⟩, ?_⟩
  cases rem4 <;> cases f0 <;> cases f1 <;> cases f2 <;> simp_all

private def noK6Tri444Go1 (hitD : List (ℕ × Bool)) (p0 : ℕ × Bool) (r1 : Bool) : List (ℕ × Bool) → Bool
  | [] => true
  | p1 :: rest1 =>
    (if bHit1 p0.1 p1.1 && (r1 || !p1.2) then
      let r2 := r1 && !p1.2
      rest1.all fun p2 =>
        !(bHit1 p0.1 p2.1 && bHit1 p1.1 p2.1 && (r2 || !p2.2) &&
          hasA3For hitD p0.1 p1.1 p2.1 (r2 && !p2.2))
    else true) && noK6Tri444Go1 hitD p0 r1 rest1

private def noK6Tri444Aux (hitD : List (ℕ × Bool)) : List (ℕ × Bool) → Bool → Bool
  | [], _ => true
  | p0 :: rest0, rem0 =>
    noK6Tri444Go1 hitD p0 (rem0 && !p0.2) rest0 && noK6Tri444Aux hitD rest0 rem0

private def checkNoK6Tri444 (dMask : ℕ) (dIs4 : Bool) : Bool :=
  let rem0 := !dIs4
  let disjD := allTri444Masks.filter fun p => bDisj p.1 dMask && (rem0 || !p.2)
  let hitD := allTri444Masks.filter fun p => bHit1 p.1 dMask && (rem0 || !p.2)
  noK6Tri444Aux hitD disjD rem0

set_option maxHeartbeats 2000000 in
private lemma tri444_d1 : checkNoK6Tri444 (mk3 0 5 9).1 false = true := by decide
set_option maxHeartbeats 2000000 in
private lemma tri444_d2 : checkNoK6Tri444 (mk4 0 5 9 10).1 true = true := by decide
set_option maxHeartbeats 2000000 in
private lemma tri444_d3 : checkNoK6Tri444 (mk3 3 5 7).1 false = true := by decide
set_option maxHeartbeats 2000000 in
private lemma tri444_d4 : checkNoK6Tri444 (mk4 3 5 7 9).1 true = true := by decide

private lemma noK6Tri444Go1_sound (hitD : List (ℕ × Bool)) (p0 : ℕ × Bool) (r1 : Bool) :
    ∀ (l : List (ℕ × Bool)), noK6Tri444Go1 hitD p0 r1 l = true →
      ∀ (i j : Fin l.length), i.1 < j.1 →
        let p1 := l[i.1]
        let p2 := l[j.1]
        bHit1 p0.1 p1.1 = true → bHit1 p0.1 p2.1 = true → bHit1 p1.1 p2.1 = true →
        (if p1.2 then 1 else 0) + (if p2.2 then 1 else 0) ≤ (if r1 then 1 else 0) →
        hasA3For hitD p0.1 p1.1 p2.1 (r1 && !p1.2 && !p2.2) = false
  | [], _, i, _, _, _, _, _, _ => Fin.elim0 i
  | x :: xs, hok, i, j, hij, h01, h02, h12, hcnt => by
    simp only [noK6Tri444Go1, Bool.and_eq_true] at hok
    rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
    · simp only [Fin.val_mk] at hij; omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01 h02 h12 hcnt ⊢
      have hcond : bHit1 p0.1 x.1 = true ∧ (r1 || !x.2) = true := by
        cases hr1 : r1 <;> cases hx2 : x.2 <;> simp_all
      have hall := hok.1
      rw [if_pos hcond, List.all_eq_true] at hall
      have hm := hall (xs[j']'(Nat.lt_of_succ_lt_succ hj)) (List.getElem_mem _)
      cases hr1 : r1 <;> cases hx2 : x.2 <;> cases hj2 : (xs[j']'(Nat.lt_of_succ_lt_succ hj)).2 <;> simp_all
    · simp only [Fin.val_mk] at hij; omega
    · simp only [List.getElem_cons_succ] at h01 h02 h12 hcnt ⊢
      exact noK6Tri444Go1_sound hitD p0 r1 xs hok.2 ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩
        (Nat.lt_of_succ_lt_succ hij) h01 h02 h12 hcnt

private lemma noK6Tri444Aux_sound (hitD : List (ℕ × Bool)) :
    ∀ (l : List (ℕ × Bool)) (rem0 : Bool), noK6Tri444Aux hitD l rem0 = true →
      ∀ (i j k : Fin l.length), i.1 < j.1 → j.1 < k.1 →
        let p0 := l[i.1]; let p1 := l[j.1]; let p2 := l[k.1]
        bHit1 p0.1 p1.1 = true → bHit1 p0.1 p2.1 = true → bHit1 p1.1 p2.1 = true →
        (if p0.2 then 1 else 0) + (if p1.2 then 1 else 0) + (if p2.2 then 1 else 0) ≤ (if rem0 then 1 else 0) →
        hasA3For hitD p0.1 p1.1 p2.1 (rem0 && !p0.2 && !p1.2 && !p2.2) = false
  | [], _, _, i, _, _, _, _, _, _, _, _ => Fin.elim0 i
  | x :: xs, rem0, hok, i, j, k, hij, hjk, h01, h02, h12, hcnt => by
    simp only [noK6Tri444Aux, Bool.and_eq_true] at hok
    rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩ <;> rcases k with ⟨_ | k', hk⟩
    · simp only [Fin.val_mk] at hij; omega
    · simp only [Fin.val_mk] at hij; omega
    · simp only [Fin.val_mk] at hjk; omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01 h02 h12 hcnt ⊢
      exact noK6Tri444Go1_sound hitD x (rem0 && !x.2) xs hok.1
        ⟨j', Nat.lt_of_succ_lt_succ hj⟩ ⟨k', Nat.lt_of_succ_lt_succ hk⟩ (Nat.lt_of_succ_lt_succ hjk) h01 h02 h12
        (by dsimp only; cases hrm : rem0 <;> cases hx2 : x.2 <;> simp only [hrm, hx2, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hcnt ⊢ <;> omega)
    · simp only [Fin.val_mk] at hij; omega
    · simp only [Fin.val_mk] at hij; omega
    · simp only [Fin.val_mk] at hjk; omega
    · simp only [List.getElem_cons_succ] at h01 h02 h12 hcnt ⊢
      exact noK6Tri444Aux_sound hitD xs rem0 hok.2
        ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ ⟨k', Nat.lt_of_succ_lt_succ hk⟩
        (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hjk) h01 h02 h12 hcnt

set_option maxHeartbeats 1200000 in
private lemma mem_allTri444Masks_of_norm (B : Block13)
    (h3 : 3 ≤ B.card) (h4 : B.card ≤ 4)
    (hk0 : (B ∩ ({0, 1, 3, 4} : Block13)).card = 1)
    (hk1 : (B ∩ ({1, 2, 5, 6} : Block13)).card = 1)
    (hk2 : (B ∩ ({2, 0, 7, 8} : Block13)).card = 1) :
    (maskOf B, decide (B.card = 4)) ∈ allTri444Masks := by
  have h1in : ∀ x ∈ B, x ∈ ({0, 1, 3, 4} : Block13) → ∀ y ∈ B, y ∈ ({0, 1, 3, 4} : Block13) → x = y := fun x hx1 hx2 y hy1 hy2 =>
    card_le_one.mp hk0.le x (mem_inter.mpr ⟨hx1, hx2⟩) y (mem_inter.mpr ⟨hy1, hy2⟩)
  have h2in : ∀ x ∈ B, x ∈ ({1, 2, 5, 6} : Block13) → ∀ y ∈ B, y ∈ ({1, 2, 5, 6} : Block13) → x = y := fun x hx1 hx2 y hy1 hy2 =>
    card_le_one.mp hk1.le x (mem_inter.mpr ⟨hx1, hx2⟩) y (mem_inter.mpr ⟨hy1, hy2⟩)
  have h3in : ∀ x ∈ B, x ∈ ({2, 0, 7, 8} : Block13) → ∀ y ∈ B, y ∈ ({2, 0, 7, 8} : Block13) → x = y := fun x hx1 hx2 y hy1 hy2 =>
    card_le_one.mp hk2.le x (mem_inter.mpr ⟨hx1, hx2⟩) y (mem_inter.mpr ⟨hy1, hy2⟩)
  let R : Block13 := {9, 10, 11, 12}
  have hpart_case : ∀ (v p : Fin 13) (hvp : v ≠ p) (hvR : v ∉ R) (hpR : p ∉ R),
      B ⊆ insert v (insert p R) → v ∈ B → p ∈ B →
      ((∃ r ∈ R, B = {v, p, r}) ∨ (∃ r1 ∈ R, ∃ r2 ∈ R, r1.1 < r2.1 ∧ B = {v, p, r1, r2})) := by
    intro v p hvp hvR hpR hsub hvB hpB
    let BR := B ∩ R
    have hdisj : Disjoint ({v, p} : Block13) BR := disjoint_left.mpr fun x h1 h2 => by
      rcases mem_insert.mp h1 with rfl | h1'
      · exact hvR (mem_inter.mp h2).2
      · rw [mem_singleton.mp h1'] at h2; exact hpR (mem_inter.mp h2).2
    have hun : ({v, p} : Block13) ∪ BR = B := by
      ext x; simp only [BR, mem_union, mem_insert, mem_singleton, mem_inter]
      constructor
      · rintro ((rfl | rfl) | ⟨hxB, _⟩) <;> assumption
      · intro hxB; have := hsub hxB; simp only [mem_insert] at this
        rcases this with rfl | rfl | hxR
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hxB, hxR⟩
    have hc := congrArg Finset.card hun
    rw [card_union_of_disjoint hdisj, card_pair hvp] at hc
    by_cases hB3 : B.card = 3
    · left
      obtain ⟨r, hr⟩ := card_eq_one.mp (by omega : BR.card = 1)
      have hrR : r ∈ R := (mem_inter.mp (hr ▸ mem_singleton_self r)).2
      refine ⟨r, hrR, ?_⟩
      rw [← hun, hr]; ext x; simp
    · right
      obtain ⟨r1, r2, hne, hr⟩ := card_eq_two.mp (by omega : BR.card = 2)
      have hr1R : r1 ∈ R := (mem_inter.mp (hr ▸ mem_insert_self r1 {r2})).2
      have hr2R : r2 ∈ R := (mem_inter.mp (hr ▸ mem_insert_of_mem (mem_singleton_self r2))).2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · refine ⟨r1, hr1R, r2, hr2R, hlt, ?_⟩; rw [← hun, hr]; ext x; simp; tauto
      · refine ⟨r2, hr2R, r1, hr1R, hgt, ?_⟩; rw [← hun, hr]; ext x; simp; tauto
  by_cases h0 : (0 : Fin 13) ∈ B
  · obtain ⟨p, hp⟩ := card_eq_one.mp hk1
    have hpB : p ∈ B := (mem_inter.mp (hp ▸ mem_singleton_self p)).1
    have hpK1 : p ∈ ({1, 2, 5, 6} : Block13) := (mem_inter.mp (hp ▸ mem_singleton_self p)).2
    have hp56 : p = 5 ∨ p = 6 := by
      simp only [mem_insert, mem_singleton] at hpK1
      rcases hpK1 with rfl | rfl | rfl | rfl
      · exact absurd (h1in 0 h0 (by decide) 1 hpB (by decide)) (by decide)
      · exact absurd (h3in 0 h0 (by decide) 2 hpB (by decide)) (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hp56 with rfl | rfl
    · have hsub : B ⊆ insert (0 : Fin 13) (insert 5 R) := fun x hxB => by
        fin_cases x <;> simp only [R, mem_insert, mem_singleton]
        all_goals first
          | decide
          | exact absurd (h1in 0 h0 (by decide) _ hxB (by decide)) (by decide)
          | exact absurd (h2in 5 hpB (by decide) _ hxB (by decide)) (by decide)
          | exact absurd (h3in 0 h0 (by decide) _ hxB (by decide)) (by decide)
      rcases hpart_case 0 5 (by decide) (by decide) (by decide) hsub h0 hpB with ⟨r, hrR, rfl⟩ | ⟨r1, hr1R, r2, hr2R, hlt, rfl⟩
      · fin_cases r <;> first | exact absurd hrR (by decide) | (rw [maskOf_mk3]; decide)
      · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd hr1R (by decide) | exact absurd hr2R (by decide) | (exfalso; revert hlt; decide) | (rw [maskOf_mk4]; decide)
    · have hsub : B ⊆ insert (0 : Fin 13) (insert 6 R) := fun x hxB => by
        fin_cases x <;> simp only [R, mem_insert, mem_singleton]
        all_goals first
          | decide
          | exact absurd (h1in 0 h0 (by decide) _ hxB (by decide)) (by decide)
          | exact absurd (h2in 6 hpB (by decide) _ hxB (by decide)) (by decide)
          | exact absurd (h3in 0 h0 (by decide) _ hxB (by decide)) (by decide)
      rcases hpart_case 0 6 (by decide) (by decide) (by decide) hsub h0 hpB with ⟨r, hrR, rfl⟩ | ⟨r1, hr1R, r2, hr2R, hlt, rfl⟩
      · fin_cases r <;> first | exact absurd hrR (by decide) | (rw [maskOf_mk3]; decide)
      · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd hr1R (by decide) | exact absurd hr2R (by decide) | (exfalso; revert hlt; decide) | (rw [maskOf_mk4]; decide)
  · by_cases h1 : (1 : Fin 13) ∈ B
    · obtain ⟨p, hp⟩ := card_eq_one.mp hk2
      have hpB : p ∈ B := (mem_inter.mp (hp ▸ mem_singleton_self p)).1
      have hpK2 : p ∈ ({2, 0, 7, 8} : Block13) := (mem_inter.mp (hp ▸ mem_singleton_self p)).2
      have hp78 : p = 7 ∨ p = 8 := by
        simp only [mem_insert, mem_singleton] at hpK2
        rcases hpK2 with rfl | rfl | rfl | rfl
        · exact absurd (h2in 1 h1 (by decide) 2 hpB (by decide)) (by decide)
        · exact absurd hpB h0
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hp78 with rfl | rfl
      · have hsub : B ⊆ insert (1 : Fin 13) (insert 7 R) := fun x hxB => by
          fin_cases x <;> simp only [R, mem_insert, mem_singleton]
          all_goals first
            | decide | exact absurd hxB h0
            | exact absurd (h1in 1 h1 (by decide) _ hxB (by decide)) (by decide)
            | exact absurd (h2in 1 h1 (by decide) _ hxB (by decide)) (by decide)
            | exact absurd (h3in 7 hpB (by decide) _ hxB (by decide)) (by decide)
        rcases hpart_case 1 7 (by decide) (by decide) (by decide) hsub h1 hpB with ⟨r, hrR, rfl⟩ | ⟨r1, hr1R, r2, hr2R, hlt, rfl⟩
        · fin_cases r <;> first | exact absurd hrR (by decide) | (rw [maskOf_mk3]; decide)
        · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd hr1R (by decide) | exact absurd hr2R (by decide) | (exfalso; revert hlt; decide) | (rw [maskOf_mk4]; decide)
      · have hsub : B ⊆ insert (1 : Fin 13) (insert 8 R) := fun x hxB => by
          fin_cases x <;> simp only [R, mem_insert, mem_singleton]
          all_goals first
            | decide | exact absurd hxB h0
            | exact absurd (h1in 1 h1 (by decide) _ hxB (by decide)) (by decide)
            | exact absurd (h2in 1 h1 (by decide) _ hxB (by decide)) (by decide)
            | exact absurd (h3in 8 hpB (by decide) _ hxB (by decide)) (by decide)
        rcases hpart_case 1 8 (by decide) (by decide) (by decide) hsub h1 hpB with ⟨r, hrR, rfl⟩ | ⟨r1, hr1R, r2, hr2R, hlt, rfl⟩
        · fin_cases r <;> first | exact absurd hrR (by decide) | (rw [maskOf_mk3]; decide)
        · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd hr1R (by decide) | exact absurd hr2R (by decide) | (exfalso; revert hlt; decide) | (rw [maskOf_mk4]; decide)
    · by_cases h2 : (2 : Fin 13) ∈ B
      · obtain ⟨p, hp⟩ := card_eq_one.mp hk0
        have hpB : p ∈ B := (mem_inter.mp (hp ▸ mem_singleton_self p)).1
        have hpK0 : p ∈ ({0, 1, 3, 4} : Block13) := (mem_inter.mp (hp ▸ mem_singleton_self p)).2
        have hp34 : p = 3 ∨ p = 4 := by
          simp only [mem_insert, mem_singleton] at hpK0
          rcases hpK0 with rfl | rfl | rfl | rfl
          · exact absurd hpB h0
          · exact absurd hpB h1
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hp34 with rfl | rfl
        · have hsub : B ⊆ insert (2 : Fin 13) (insert 3 R) := fun x hxB => by
            fin_cases x <;> simp only [R, mem_insert, mem_singleton]
            all_goals first
              | decide | exact absurd hxB h0 | exact absurd hxB h1
              | exact absurd (h1in 3 hpB (by decide) _ hxB (by decide)) (by decide)
              | exact absurd (h2in 2 h2 (by decide) _ hxB (by decide)) (by decide)
              | exact absurd (h3in 2 h2 (by decide) _ hxB (by decide)) (by decide)
          rcases hpart_case 2 3 (by decide) (by decide) (by decide) hsub h2 hpB with ⟨r, hrR, rfl⟩ | ⟨r1, hr1R, r2, hr2R, hlt, rfl⟩
          · fin_cases r <;> first | exact absurd hrR (by decide) | (rw [maskOf_mk3]; decide)
          · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd hr1R (by decide) | exact absurd hr2R (by decide) | (exfalso; revert hlt; decide) | (rw [maskOf_mk4]; decide)
        · have hsub : B ⊆ insert (2 : Fin 13) (insert 4 R) := fun x hxB => by
            fin_cases x <;> simp only [R, mem_insert, mem_singleton]
            all_goals first
              | decide | exact absurd hxB h0 | exact absurd hxB h1
              | exact absurd (h1in 4 hpB (by decide) _ hxB (by decide)) (by decide)
              | exact absurd (h2in 2 h2 (by decide) _ hxB (by decide)) (by decide)
              | exact absurd (h3in 2 h2 (by decide) _ hxB (by decide)) (by decide)
          rcases hpart_case 2 4 (by decide) (by decide) (by decide) hsub h2 hpB with ⟨r, hrR, rfl⟩ | ⟨r1, hr1R, r2, hr2R, hlt, rfl⟩
          · fin_cases r <;> first | exact absurd hrR (by decide) | (rw [maskOf_mk3]; decide)
          · fin_cases r1 <;> fin_cases r2 <;> first | exact absurd hr1R (by decide) | exact absurd hr2R (by decide) | (exfalso; revert hlt; decide) | (rw [maskOf_mk4]; decide)
      · obtain ⟨x, hx⟩ := card_eq_one.mp hk0
        obtain ⟨y, hy⟩ := card_eq_one.mp hk1
        obtain ⟨z, hz⟩ := card_eq_one.mp hk2
        have hxB : x ∈ B := (mem_inter.mp (hx ▸ mem_singleton_self x)).1
        have hyB : y ∈ B := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
        have hzB : z ∈ B := (mem_inter.mp (hz ▸ mem_singleton_self z)).1
        have hx34 : x = 3 ∨ x = 4 := by
          have := (mem_inter.mp (hx ▸ mem_singleton_self x)).2
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl <;> tauto
        have hy56 : y = 5 ∨ y = 6 := by
          have := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl <;> tauto
        have hz78 : z = 7 ∨ z = 8 := by
          have := (mem_inter.mp (hz ▸ mem_singleton_self z)).2
          simp only [mem_insert, mem_singleton] at this; rcases this with rfl | rfl | rfl | rfl <;> tauto
        have hsub : B ⊆ insert x (insert y (insert z R)) := fun w hwB => by
          rcases hx34 with rfl | rfl <;> rcases hy56 with rfl | rfl <;> rcases hz78 with rfl | rfl <;>
            (fin_cases w <;> simp only [R, mem_insert, mem_singleton] <;>
              first | decide | exact absurd hwB h0 | exact absurd hwB h1 | exact absurd hwB h2
                    | exact absurd (h1in _ hxB (by decide) _ hwB (by decide)) (by decide)
                    | exact absurd (h2in _ hyB (by decide) _ hwB (by decide)) (by decide)
                    | exact absurd (h3in _ hzB (by decide) _ hwB (by decide)) (by decide))
        let BR := B ∩ R
        have hxyz_disj : Disjoint ({x, y, z} : Block13) BR := disjoint_left.mpr fun w hw1 hw2 => by
          have hwR := (mem_inter.mp hw2).2
          rcases hx34 with rfl | rfl <;> rcases hy56 with rfl | rfl <;> rcases hz78 with rfl | rfl <;>
            simp only [R, mem_insert, mem_singleton] at hw1 hwR <;> rcases hw1 with rfl | rfl | rfl <;> simp at hwR
        have hun : ({x, y, z} : Block13) ∪ BR = B := by
          ext w; simp only [BR, mem_union, mem_insert, mem_singleton, mem_inter]
          constructor
          · rintro ((rfl | rfl | rfl) | ⟨hwB, _⟩) <;> assumption
          · intro hwB; have := hsub hwB; simp only [mem_insert] at this
            rcases this with rfl | rfl | rfl | hwR <;> tauto
        have hxyz3 : ({x, y, z} : Block13).card = 3 := by
          rcases hx34 with rfl | rfl <;> rcases hy56 with rfl | rfl <;> rcases hz78 with rfl | rfl <;> decide
        have hc := congrArg Finset.card hun
        rw [card_union_of_disjoint hxyz_disj, hxyz3] at hc
        by_cases hB3 : B.card = 3
        · have hBR0 : BR = ∅ := card_eq_zero.mp (by omega)
          have hBeq : B = {x, y, z} := by rw [← hun, hBR0, union_empty]
          subst hBeq
          rcases hx34 with rfl | rfl <;> rcases hy56 with rfl | rfl <;> rcases hz78 with rfl | rfl <;>
            (rw [maskOf_mk3]; decide)
        · obtain ⟨r, hr⟩ := card_eq_one.mp (by omega : BR.card = 1)
          have hrR : r ∈ R := (mem_inter.mp (hr ▸ mem_singleton_self r)).2
          have hBeq : B = {x, y, z, r} := by rw [← hun, hr]; ext w; simp
          subst hBeq
          rcases hx34 with rfl | rfl <;> rcases hy56 with rfl | rfl <;> rcases hz78 with rfl | rfl <;>
            (fin_cases r <;> first | exact absurd hrR (by decide) | (rw [maskOf_mk4]; decide))

set_option maxHeartbeats 1200000 in
private lemma no_K6DI2_norm_tri444 (b a : Fin 3 → Block13) (D : Block13)
    (hb3 : ∀ i, 3 ≤ (b i).card) (hb4' : ∀ i, (b i).card ≤ 4)
    (ha3 : ∀ i, 3 ≤ (a i).card) (ha4' : ∀ i, (a i).card ≤ 4)
    (hD_cases : D = {0, 5, 9} ∨ D = {0, 5, 9, 10} ∨ D = {3, 5, 7} ∨ D = {3, 5, 7, 9})
    (hb_k : ∀ i, ((b i) ∩ ({0, 1, 3, 4} : Block13)).card = 1 ∧ ((b i) ∩ ({1, 2, 5, 6} : Block13)).card = 1 ∧ ((b i) ∩ ({2, 0, 7, 8} : Block13)).card = 1)
    (ha_k : ∀ i, ((a i) ∩ ({0, 1, 3, 4} : Block13)).card = 1 ∧ ((a i) ∩ ({1, 2, 5, 6} : Block13)).card = 1 ∧ ((a i) ∩ ({2, 0, 7, 8} : Block13)).card = 1)
    (hb_hit1 : ∀ i j : Fin 3, i ≠ j → (b i ∩ b j).card = 1)
    (ha_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (a i) (a j))
    (hD_disj_b : ∀ i : Fin 3, Disjoint D (b i))
    (hD_hit1_a : ∀ i : Fin 3, (D ∩ a i).card = 1)
    (ha_disj_b : ∀ i : Fin 3, Disjoint (a i) (b i))
    (ha_hit1_b : ∀ i j : Fin 3, i ≠ j → (a i ∩ b j).card = 1)
    (hb_inj : Function.Injective b)
    (h4tot : (if D.card = 4 then 1 else 0) + (∑ i : Fin 3, if (b i).card = 4 then 1 else 0) + (∑ i : Fin 3, if (a i).card = 4 then 1 else 0) ≤ 1) :
    False := by
  have hcheck : checkNoK6Tri444 (maskOf D) (decide (D.card = 4)) = true := by
    rcases hD_cases with rfl | rfl | rfl | rfl
    · rw [maskOf_mk3]; exact tri444_d1
    · rw [maskOf_mk4]; exact tri444_d2
    · rw [maskOf_mk3]; exact tri444_d3
    · rw [maskOf_mk4]; exact tri444_d4
  unfold checkNoK6Tri444 at hcheck
  set rem0 := !decide (D.card = 4)
  set disjD := allTri444Masks.filter fun p => bDisj p.1 (maskOf D) && (rem0 || !p.2)
  set hitD := allTri444Masks.filter fun p => bHit1 p.1 (maskOf D) && (rem0 || !p.2)
  have hrem0_le : (∑ i : Fin 3, if (b i).card = 4 then 1 else 0) + (∑ i : Fin 3, if (a i).card = 4 then 1 else 0) ≤ (if rem0 then 1 else 0) := by
    by_cases hD4 : D.card = 4
    · have hrm : rem0 = false := by simp [rem0, hD4]
      rw [hrm]; simp only [hD4, ↓reduceIte, Bool.false_eq_true] at h4tot ⊢; omega
    · have hrm : rem0 = true := by simp [rem0, hD4]
      rw [hrm]; simp only [hD4, ↓reduceIte] at h4tot ⊢; omega
  have hpb_mem : ∀ i : Fin 3, (maskOf (b i), decide ((b i).card = 4)) ∈ disjD := fun i => by
    refine List.mem_filter.mpr ⟨mem_allTri444Masks_of_norm (b i) (hb3 i) (hb4' i) (hb_k i).1 (hb_k i).2.1 (hb_k i).2.2, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨maskOf_bDisj (hD_disj_b i).symm, ?_⟩
    have hi_le : (if (b i).card = 4 then 1 else 0) ≤ (if rem0 then 1 else 0) :=
      (single_le_sum (f := fun j : Fin 3 => if (b j).card = 4 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (by omega)
    by_cases hbi4 : (b i).card = 4 <;> cases hrm : rem0 <;> simp_all
  have hpa_mem : ∀ i : Fin 3, (maskOf (a i), decide ((a i).card = 4)) ∈ hitD := fun i => by
    refine List.mem_filter.mpr ⟨mem_allTri444Masks_of_norm (a i) (ha3 i) (ha4' i) (ha_k i).1 (ha_k i).2.1 (ha_k i).2.2, ?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨maskOf_bHit1 (by rw [inter_comm]; exact hD_hit1_a i), ?_⟩
    have hi_le : (if (a i).card = 4 then 1 else 0) ≤ (if rem0 then 1 else 0) :=
      (single_le_sum (f := fun j : Fin 3 => if (a j).card = 4 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (by omega)
    by_cases hai4 : (a i).card = 4 <;> cases hrm : rem0 <;> simp_all
  have hex_idx : ∀ i : Fin 3, ∃ k : Fin disjD.length, disjD[k.1] = (maskOf (b i), decide ((b i).card = 4)) := fun i => by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (hpb_mem i)
    exact ⟨⟨k, hk⟩, hget⟩
  let k0 := (hex_idx 0).choose; let k1 := (hex_idx 1).choose; let k2 := (hex_idx 2).choose
  have hk_ne : ∀ (i j : Fin 3), i ≠ j → (hex_idx i).choose ≠ (hex_idx j).choose := fun i j hij heq => by
    have h1 := (hex_idx i).choose_spec; have h2 := (hex_idx j).choose_spec
    rw [heq] at h1; exact hij (hb_inj (maskOf_inj (congrArg Prod.fst (h1.symm.trans h2))))
  have hclose : ∀ (u v w : Fin 3), u ≠ v → u ≠ w → v ≠ w →
      (hex_idx u).choose.1 < (hex_idx v).choose.1 → (hex_idx v).choose.1 < (hex_idx w).choose.1 → False := by
    intro u v w huv huw hvw hlt1 hlt2
    have hbu := (hex_idx u).choose_spec; have hbv := (hex_idx v).choose_spec; have hbw := (hex_idx w).choose_spec
    have fin3_sum_perm : ∀ (f : Fin 3 → ℕ), f u + f v + f w = ∑ i : Fin 3, f i := fun f => by
      have hu : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp
      have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
      have hw : w = 0 ∨ w = 1 ∨ w = 2 := by fin_cases w <;> simp
      rw [Fin.sum_univ_three]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first | exact absurd rfl huv | exact absurd rfl huw | exact absurd rfl hvw | omega
    have hsum_b : (if (b u).card = 4 then 1 else 0) + (if (b v).card = 4 then 1 else 0) + (if (b w).card = 4 then 1 else 0) =
        ∑ i : Fin 3, if (b i).card = 4 then 1 else 0 := fin3_sum_perm (fun i => if (b i).card = 4 then 1 else 0)
    have hsum_a : (if (a u).card = 4 then 1 else 0) + (if (a v).card = 4 then 1 else 0) + (if (a w).card = 4 then 1 else 0) =
        ∑ i : Fin 3, if (a i).card = 4 then 1 else 0 := fin3_sum_perm (fun i => if (a i).card = 4 then 1 else 0)
    have hfalse := noK6Tri444Aux_sound hitD disjD rem0 hcheck
      (hex_idx u).choose (hex_idx v).choose (hex_idx w).choose hlt1 hlt2
      (by rw [hbu, hbv]; exact maskOf_bHit1 (hb_hit1 u v huv))
      (by rw [hbu, hbw]; exact maskOf_bHit1 (hb_hit1 u w huw))
      (by rw [hbv, hbw]; exact maskOf_bHit1 (hb_hit1 v w hvw))
      (by rw [hbu, hbv, hbw]; dsimp only; by_cases h1 : (b u).card = 4 <;> by_cases h2 : (b v).card = 4 <;> by_cases h3 : (b w).card = 4 <;> simp only [h1, h2, h3, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] at hsum_b ⊢ <;> omega)
    rw [hbu, hbv, hbw] at hfalse
    have htrue := hasA3For_sound hitD (maskOf (b u)) (maskOf (b v)) (maskOf (b w))
      (rem0 && !decide ((b u).card = 4) && !decide ((b v).card = 4) && !decide ((b w).card = 4))
      (maskOf (a u), decide ((a u).card = 4)) (maskOf (a v), decide ((a v).card = 4)) (maskOf (a w), decide ((a w).card = 4))
      (hpa_mem u) (hpa_mem v) (hpa_mem w)
      (maskOf_bDisj (ha_disj_b u)) (maskOf_bHit1 (ha_hit1_b u v huv)) (maskOf_bHit1 (ha_hit1_b u w huw))
      (maskOf_bHit1 (ha_hit1_b v u huv.symm)) (maskOf_bDisj (ha_disj_b v)) (maskOf_bHit1 (ha_hit1_b v w hvw))
      (maskOf_bHit1 (ha_hit1_b w u huw.symm)) (maskOf_bHit1 (ha_hit1_b w v hvw.symm)) (maskOf_bDisj (ha_disj_b w))
      (maskOf_bDisj (ha_disj u v huv)) (maskOf_bDisj (ha_disj u w huw)) (maskOf_bDisj (ha_disj v w hvw))
      (by
        dsimp only
        cases hrm : rem0 <;> by_cases hb1 : (b u).card = 4 <;> by_cases hb2 : (b v).card = 4 <;> by_cases hb3 : (b w).card = 4 <;>
          by_cases ha1 : (a u).card = 4 <;> by_cases ha2 : (a v).card = 4 <;> by_cases ha3' : (a w).card = 4 <;>
          simp only [hrm, hb1, hb2, hb3, ha1, ha2, ha3', decide_true, decide_false, Bool.not_true, Bool.not_false,
            Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true] at hsum_b hsum_a hrem0_le ⊢ <;> omega)
    rw [htrue] at hfalse; exact Bool.noConfusion hfalse
  have h01 : k0.1 ≠ k1.1 := Fin.val_ne_of_ne (hk_ne 0 1 (by decide))
  have h02 : k0.1 ≠ k2.1 := Fin.val_ne_of_ne (hk_ne 0 2 (by decide))
  have h12 : k1.1 ≠ k2.1 := Fin.val_ne_of_ne (hk_ne 1 2 (by decide))
  rcases lt_or_gt_of_ne h01 with hlt01 | hlt10
  · rcases lt_or_gt_of_ne h12 with hlt12 | hlt21
    · exact hclose 0 1 2 (by decide) (by decide) (by decide) hlt01 hlt12
    · rcases lt_or_gt_of_ne h02 with hlt02 | hlt20
      · exact hclose 0 2 1 (by decide) (by decide) (by decide) hlt02 hlt21
      · exact hclose 2 0 1 (by decide) (by decide) (by decide) hlt20 hlt01
  · rcases lt_or_gt_of_ne h02 with hlt02 | hlt20
    · exact hclose 1 0 2 (by decide) (by decide) (by decide) hlt10 hlt02
    · rcases lt_or_gt_of_ne h12 with hlt12 | hlt21
      · exact hclose 1 2 0 (by decide) (by decide) (by decide) hlt12 hlt20
      · exact hclose 2 1 0 (by decide) (by decide) (by decide) hlt21 hlt10



private lemma exists_perm_of_9 (v : Fin 9 → Fin 13) (hv : Function.Injective v)
    (S_rem : Block13) (hS_eq : S_rem = Finset.univ \ Finset.univ.image v)
    (r_pref : List (Fin 13)) (hr_sub : ∀ x ∈ r_pref, x ∈ S_rem) (hr_nodup : r_pref.Nodup) :
    ∃ σ : Fin 13 ≃ Fin 13, (∀ i : Fin 9, σ ⟨i.1, by omega⟩ = v i) ∧
      ∀ (j : ℕ) (hj : j < r_pref.length), σ ⟨9 + j, by
        have hS4 : S_rem.card = 4 := by
          rw [hS_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_image_of_injective _ hv, card_univ, Fintype.card_fin]
        have hle : r_pref.length ≤ S_rem.card := by
          have := card_le_card (show r_pref.toFinset ⊆ S_rem from fun x hx => hr_sub x (List.mem_toFinset.mp hx))
          rwa [List.toFinset_card_of_nodup hr_nodup] at this
        omega⟩ = r_pref[j] := by
  have hS4 : S_rem.card = 4 := by
    rw [hS_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  let remRest := (S_rem \ r_pref.toFinset).toList
  have hdisj_l : ∀ x ∈ r_pref, x ∉ remRest := fun x hx h2 => by
    have := (mem_sdiff.mp (Finset.mem_toList.mp h2)).2
    exact this (List.mem_toFinset.mpr hx)
  let rAll := r_pref ++ remRest
  have hrAll_nodup : rAll.Nodup := List.nodup_append.mpr ⟨hr_nodup, Finset.nodup_toList _, fun x hx y hy hxy => hdisj_l x hx (hxy ▸ hy)⟩
  have hrAll_sub : ∀ x ∈ rAll, x ∈ S_rem := fun x hx => by
    rcases List.mem_append.mp hx with h1 | h2
    · exact hr_sub x h1
    · exact (mem_sdiff.mp (Finset.mem_toList.mp h2)).1
  have hrAll_len : rAll.length = 4 := by
    have hsub : r_pref.toFinset ⊆ S_rem := fun x hx => hr_sub x (List.mem_toFinset.mp hx)
    have h1 : remRest.length = (S_rem \ r_pref.toFinset).card := Finset.length_toList _
    have h2 : (S_rem \ r_pref.toFinset).card + r_pref.toFinset.card = S_rem.card := card_sdiff_add_card_eq_card hsub
    rw [List.toFinset_card_of_nodup hr_nodup] at h2
    simp only [rAll, List.length_append]; omega
  let f : Fin 13 → Fin 13 := fun i =>
    if hi : i.1 < 9 then v ⟨i.1, hi⟩ else rAll[i.1 - 9]'(by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by have := congrArg Fin.val (hv hab); dsimp at this; exact this)
    · exfalso
      have hmem : rAll[b.1 - 9]'(by omega) ∈ S_rem := hrAll_sub _ (List.getElem_mem _)
      rw [← hab, hS_eq] at hmem
      exact (mem_sdiff.mp hmem).2 (mem_image.mpr ⟨⟨a.1, ha⟩, mem_univ _, rfl⟩)
    · exfalso
      have hmem : rAll[a.1 - 9]'(by omega) ∈ S_rem := hrAll_sub _ (List.getElem_mem _)
      rw [hab, hS_eq] at hmem
      exact (mem_sdiff.mp hmem).2 (mem_image.mpr ⟨⟨b.1, hb⟩, mem_univ _, rfl⟩)
    · have heq := (List.Nodup.getElem_inj_iff hrAll_nodup).mp hab
      exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_, ?_⟩
  · intro i; simp [Equiv.ofBijective_apply, f, i.2]
  · intro j hj
    have h1 : ¬ (9 + j < 9) := by omega
    simp only [Equiv.ofBijective_apply, f, dif_neg h1, Nat.add_sub_cancel_left, rAll]
    exact List.getElem_append_left hj


set_option maxHeartbeats 4800000 in
private lemma no_K6_D_I2_av3_of_n4_le_4 (L : Finset Block13)
    (hlin : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (x ∩ y).card ≤ 1)
    (hb4 : ∀ x ∈ L, x.card ≤ 4)
    (hn4 : (L.filter fun x => x.card = 4).card ≤ 4)
    (b a : Fin 3 → Block13) (D : Block13)
    (hbL : ∀ i, b i ∈ L.filter fun x => 3 ≤ x.card)
    (haL : ∀ i, a i ∈ L.filter fun x => 3 ≤ x.card)
    (hDL : D ∈ L.filter fun x => 3 ≤ x.card)
    (hb_int : ∀ i j : Fin 3, i ≠ j → (b i ∩ b j).Nonempty)
    (ha_disj : ∀ i j : Fin 3, i ≠ j → Disjoint (a i) (a j))
    (hD_disj_b : ∀ i : Fin 3, Disjoint D (b i))
    (hD_hit_a : ∀ i : Fin 3, (D ∩ a i).Nonempty)
    (ha_disj_b : ∀ i : Fin 3, Disjoint (a i) (b i))
    (ha_hit_b : ∀ i j : Fin 3, i ≠ j → (a i ∩ b j).Nonempty)
    (K : Finset Block13) (hKL : K ⊆ L.filter fun x => 3 ≤ x.card)
    (hK3 : K.card = 3)
    (hKint : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (x ∩ y).Nonempty)
    (hK_hit_b : ∀ k ∈ K, ∀ i : Fin 3, (k ∩ b i).Nonempty)
    (hK_hit_a : ∀ k ∈ K, ∀ i : Fin 3, (k ∩ a i).Nonempty)
    (hK_hit_D : ∀ k ∈ K, (k ∩ D).Nonempty)
    (hK_ne_b : ∀ k ∈ K, ∀ i : Fin 3, k ≠ b i)
    (hK_ne_a : ∀ k ∈ K, ∀ i : Fin 3, k ≠ a i)
    (hK_ne_D : ∀ k ∈ K, k ≠ D) : False := by
  -- Build C = {b 0, b 1, b 2, a 0, a 1, a 2, D} (7 distinct blocks!)
  have hb_inj : Function.Injective b := fun i j heq => by
    by_contra hne; obtain ⟨x, hx⟩ := ha_hit_b i j hne
    exact disjoint_left.mp (ha_disj_b i) (mem_inter.mp hx).1 (heq ▸ (mem_inter.mp hx).2)
  have ha_inj : Function.Injective a := fun i j heq => by
    by_contra hne; obtain ⟨x, hx⟩ := hD_hit_a i
    exact disjoint_left.mp (ha_disj i j hne) (mem_inter.mp hx).2 (heq ▸ (mem_inter.mp hx).2)
  have hab_ne : ∀ i j, a i ≠ b j := fun i j heq => by
    obtain ⟨x, hx⟩ := hD_hit_a i; exact disjoint_left.mp (hD_disj_b j) (mem_inter.mp hx).1 (heq ▸ (mem_inter.mp hx).2)
  have hDb_ne : ∀ i, D ≠ b i := fun i heq => by
    obtain ⟨x, hx⟩ := hD_hit_a i; exact disjoint_left.mp (hD_disj_b i) (mem_inter.mp hx).1 (heq ▸ (mem_inter.mp hx).1)
  have hDa_ne : ∀ i, D ≠ a i := fun i heq => by
    obtain ⟨x, hx⟩ := ha_hit_b i (i + 1) (by fin_cases i <;> decide)
    exact disjoint_left.mp (hD_disj_b (i + 1)) (heq ▸ (mem_inter.mp hx).1) (mem_inter.mp hx).2
  let C : Finset Block13 := {b 0, b 1, b 2, a 0, a 1, a 2, D}
  have hC7 : C.card = 7 := by
    dsimp only [C]
    rw [card_insert_of_notMem (by simp [hb_inj.ne, (hab_ne _ _).symm, (hDb_ne _).symm]),
        card_insert_of_notMem (by simp [hb_inj.ne, (hab_ne _ _).symm, (hDb_ne _).symm]),
        card_insert_of_notMem (by simp [(hab_ne _ _).symm, (hDb_ne _).symm]),
        card_insert_of_notMem (by simp [ha_inj.ne, (hDa_ne _).symm]),
        card_insert_of_notMem (by simp [ha_inj.ne, (hDa_ne _).symm]),
        card_pair (hDa_ne 2).symm]
  have hCL : C ⊆ L.filter fun x => 3 ≤ x.card := fun x hx => by
    dsimp only [C] at hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbL 0
    · exact hbL 1
    · exact hbL 2
    · exact haL 0
    · exact haL 1
    · exact haL 2
    · exact hDL
  have hKhit : ∀ k ∈ K, ∀ B ∈ C, (k ∩ B).Nonempty := fun k hk B hBC => by
    dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
    rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hK_hit_b k hk 0
    · exact hK_hit_b k hk 1
    · exact hK_hit_b k hk 2
    · exact hK_hit_a k hk 0
    · exact hK_hit_a k hk 1
    · exact hK_hit_a k hk 2
    · exact hK_hit_D k hk
  have hKneC : ∀ k ∈ K, ∀ B ∈ C, k ≠ B := fun k hk B hBC => by
    dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
    rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hK_ne_b k hk 0
    · exact hK_ne_b k hk 1
    · exact hK_ne_b k hk 2
    · exact hK_ne_a k hk 0
    · exact hK_ne_a k hk 1
    · exact hK_ne_a k hk 2
    · exact hK_ne_D k hk
  -- Key structural fact about ANY clique Q ⊆ C (e.g., C.filter (v ∈ ·)):
  -- (1) Q.card <= 3; (2) if D ∈ Q, then Q.card <= 2; (3) if Q.card = 3, then Q contains >= 2 of {b 0, b 1, b 2}!
  have hclique_struct : ∀ v : Fin 13, (C.filter fun B => v ∈ B).card ≤ 3 ∧
      (D ∈ C.filter (fun B => v ∈ B) → (C.filter fun B => v ∈ B).card ≤ 2) ∧
      ((C.filter fun B => v ∈ B).card = 3 → 2 ≤ ((C.filter fun B => v ∈ B) ∩ {b 0, b 1, b 2}).card) := by
    intro v
    let Q := C.filter fun B => v ∈ B
    have hD_not_b : v ∈ D → ∀ i : Fin 3, v ∉ b i := fun hvD i hvb => disjoint_left.mp (hD_disj_b i) hvD hvb
    have ha_at_most_1 : (Q ∩ {a 0, a 1, a 2}).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      have hxQ := (mem_inter.mp hx).1; have hyQ := (mem_inter.mp hy).1
      have hxa := (mem_inter.mp hx).2; have hya := (mem_inter.mp hy).2
      simp only [mem_insert, mem_singleton] at hxa hya
      rcases hxa with rfl | rfl | rfl <;> rcases hya with rfl | rfl | rfl
      all_goals first
        | rfl
        | exact absurd (mem_filter.mp hyQ).2 (disjoint_left.mp (ha_disj _ _ (by decide)) (mem_filter.mp hxQ).2)
    have hD_le2 : D ∈ Q → Q.card ≤ 2 := fun hDQ => by
      have hvD : v ∈ D := (mem_filter.mp hDQ).2
      have hsub : Q ⊆ {D} ∪ (Q ∩ {a 0, a 1, a 2}) := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hvB := (mem_filter.mp hB).2
        dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
        rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hvB (hD_not_b hvD 0)
        · exact absurd hvB (hD_not_b hvD 1)
        · exact absurd hvB (hD_not_b hvD 2)
        · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
        · exact mem_union_left _ (mem_singleton_self _)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_singleton]; omega))
    have hQ_sub : Q ⊆ (Q ∩ {b 0, b 1, b 2}) ∪ (Q ∩ {a 0, a 1, a 2}) ∪ (Q ∩ {D}) := fun B hB => by
      have hBC := (mem_filter.mp hB).1
      dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
      rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩))
      · exact mem_union_right _ (mem_inter.mpr ⟨hB, by simp⟩)
    -- Also if Q ∩ {a 0, a 1, a 2} is nonempty (say a i ∈ Q), then b i ∉ Q, so |(Q ∩ {b0,b1,b2})| <= 2!
    have hQ_le3 : Q.card ≤ 3 := by
      by_cases hDQ : D ∈ Q
      · exact (hD_le2 hDQ).trans (by omega)
      · have hQD0 : (Q ∩ {D}).card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro B hB; exact hDQ (mem_singleton.mp (mem_inter.mp hB).2 ▸ (mem_inter.mp hB).1)
        by_cases haQ : (Q ∩ {a 0, a 1, a 2}).Nonempty
        · obtain ⟨x, hx⟩ := haQ
          have hxQ := (mem_inter.mp hx).1; have hxa := (mem_inter.mp hx).2
          have hb_le2 : (Q ∩ {b 0, b 1, b 2}).card ≤ 2 := by
            simp only [mem_insert, mem_singleton] at hxa
            rcases hxa with rfl | rfl | rfl
            · have hsub2 : Q ∩ {b 0, b 1, b 2} ⊆ {b 1, b 2} := fun B hB => by
                have hBm := (mem_inter.mp hB).2; simp only [mem_insert, mem_singleton] at hBm ⊢
                rcases hBm with rfl | h1 | h2
                · exact absurd (mem_filter.mp (mem_inter.mp hB).1).2 (disjoint_left.mp (ha_disj_b 0) (mem_filter.mp hxQ).2)
                · exact Or.inl h1
                · exact Or.inr h2
              exact (card_le_card hsub2).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
            · have hsub2 : Q ∩ {b 0, b 1, b 2} ⊆ {b 0, b 2} := fun B hB => by
                have hBm := (mem_inter.mp hB).2; simp only [mem_insert, mem_singleton] at hBm ⊢
                rcases hBm with h0 | rfl | h2
                · exact Or.inl h0
                · exact absurd (mem_filter.mp (mem_inter.mp hB).1).2 (disjoint_left.mp (ha_disj_b 1) (mem_filter.mp hxQ).2)
                · exact Or.inr h2
              exact (card_le_card hsub2).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
            · have hsub2 : Q ∩ {b 0, b 1, b 2} ⊆ {b 0, b 1} := fun B hB => by
                have hBm := (mem_inter.mp hB).2; simp only [mem_insert, mem_singleton] at hBm ⊢
                rcases hBm with h0 | h1 | rfl
                · exact Or.inl h0
                · exact Or.inr h1
                · exact absurd (mem_filter.mp (mem_inter.mp hB).1).2 (disjoint_left.mp (ha_disj_b 2) (mem_filter.mp hxQ).2)
              exact (card_le_card hsub2).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
          have hle := (card_le_card hQ_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          omega
        · rw [not_nonempty_iff_eq_empty] at haQ
          have hle := (card_le_card hQ_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          have hb3 : (Q ∩ {b 0, b 1, b 2}).card ≤ 3 := (card_le_card inter_subset_right).trans
            ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _))
          rw [haQ, card_empty] at hle; omega
    refine ⟨hQ_le3, hD_le2, fun hQ3 => ?_⟩
    change Q.card = 3 at hQ3
    change 2 ≤ (Q ∩ {b 0, b 1, b 2}).card
    have hDnQ : D ∉ Q := fun h => by have := hD_le2 h; omega
    have hQD0 : (Q ∩ {D}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro B hB; exact hDnQ (mem_singleton.mp (mem_inter.mp hB).2 ▸ (mem_inter.mp hB).1)
    have hle := (card_le_card hQ_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  by_cases hex_k2 : ∃ k2 ∈ K, k2.card = 3
  · obtain ⟨k2, hk2K, hk2_3⟩ := hex_k2

    have hKe : (K.erase k2).card = 2 := by rw [card_erase_of_mem hk2K, hK3]
    obtain ⟨k0, k1, hk01, hKe_eq⟩ := card_eq_two.mp hKe
    have hk0e : k0 ∈ K.erase k2 := hKe_eq ▸ mem_insert_self k0 {k1}
    have hk1e : k1 ∈ K.erase k2 := hKe_eq ▸ mem_insert_of_mem (mem_singleton_self k1)
    have hk0K : k0 ∈ K := mem_of_mem_erase hk0e; have hk1K : k1 ∈ K := mem_of_mem_erase hk1e
    have hk02 : k0 ≠ k2 := ne_of_mem_erase hk0e; have hk12 : k1 ≠ k2 := ne_of_mem_erase hk1e
    have hk0L : k0 ∈ L := (mem_filter.mp (hKL hk0K)).1
    have hk1L : k1 ∈ L := (mem_filter.mp (hKL hk1K)).1
    have hk2L : k2 ∈ L := (mem_filter.mp (hKL hk2K)).1
    -- Helper: any 3-element partition of C into 3 vertex-cliques C_x, C_y, C_z (of k2 = {x, y, z}) has sizes {3, 2, 2},
    -- with the size-3 clique containing >= 2 of {b 0, b 1, b 2} and NOT D!
    -- Even better: for ANY vertex v ∈ k2, C_v = C.filter (v ∈ ·) has card ∈ {2, 3}, and ONE has card 3, TWO have card 2!
    have hpart_k2 : ∀ x y z : Fin 13, x ≠ y → x ≠ z → y ≠ z → k2 = {x, y, z} →
        let Cx := C.filter fun B => x ∈ B
        let Cy := C.filter fun B => y ∈ B
        let Cz := C.filter fun B => z ∈ B
        Disjoint Cx Cy ∧ Disjoint Cx Cz ∧ Disjoint Cy Cz ∧ Cx ∪ (Cy ∪ Cz) = C ∧
        Cx.card + Cy.card + Cz.card = 7 ∧
        ((Cx.card = 3 ∧ Cy.card = 2 ∧ Cz.card = 2) ∨
         (Cy.card = 3 ∧ Cx.card = 2 ∧ Cz.card = 2) ∨
         (Cz.card = 3 ∧ Cx.card = 2 ∧ Cy.card = 2)) := by
      intro x y z hxy hxz hyz hk2eq
      let Cx := C.filter fun B => x ∈ B
      let Cy := C.filter fun B => y ∈ B
      let Cz := C.filter fun B => z ∈ B
      have hdxy : Disjoint Cx Cy := disjoint_left.mpr fun B h1 h2 => by
        have hBC := (mem_filter.mp h1).1
        have h2c : 2 ≤ (B ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hk2eq ▸ mem_insert_self _ _⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hk2eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)))
          rw [card_pair hxy] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hKneC k2 hk2K B hBC).symm; omega
      have hdxz : Disjoint Cx Cz := disjoint_left.mpr fun B h1 h2 => by
        have hBC := (mem_filter.mp h1).1
        have h2c : 2 ≤ (B ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hk2eq ▸ mem_insert_self _ _⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hk2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)))
          rw [card_pair hxz] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hKneC k2 hk2K B hBC).symm; omega
      have hdyz : Disjoint Cy Cz := disjoint_left.mpr fun B h1 h2 => by
        have hBC := (mem_filter.mp h1).1
        have h2c : 2 ≤ (B ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hk2eq ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hk2eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩)))
          rw [card_pair hyz] at this; exact this
        have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hKneC k2 hk2K B hBC).symm; omega
      have hu : Cx ∪ (Cy ∪ Cz) = C := by
        ext B; simp only [Cx, Cy, Cz, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hBC; obtain ⟨w, hw⟩ := hKhit k2 hk2K B hBC
          have hwk := (mem_inter.mp hw).1; have hwB := (mem_inter.mp hw).2
          rw [hk2eq] at hwk
          rcases mem_insert.mp hwk with rfl | h1
          · exact Or.inl ⟨hBC, hwB⟩
          · rcases mem_insert.mp h1 with rfl | h2
            · exact Or.inr (Or.inl ⟨hBC, hwB⟩)
            · exact Or.inr (Or.inr ⟨hBC, (mem_singleton.mp h2) ▸ hwB⟩)
      have hsum : Cx.card + Cy.card + Cz.card = 7 := by
        have hc := congrArg Finset.card hu
        rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdxy, hdxz⟩), card_union_of_disjoint hdyz, hC7] at hc
        omega
      have hx3 : Cx.card ≤ 3 := (hclique_struct x).1
      have hy3 : Cy.card ≤ 3 := (hclique_struct y).1
      have hz3 : Cz.card ≤ 3 := (hclique_struct z).1
      -- At most ONE of Cx, Cy, Cz can have card 3 (because each card-3 clique uses >= 2 of {b 0, b 1, b 2}, card 3)!
      have hno_two3 : ∀ (Q1 Q2 : Finset Block13), Disjoint Q1 Q2 →
          2 ≤ (Q1 ∩ {b 0, b 1, b 2}).card → 2 ≤ (Q2 ∩ {b 0, b 1, b 2}).card → False := fun Q1 Q2 hd h1 h2 => by
        have hd' : Disjoint (Q1 ∩ {b 0, b 1, b 2}) (Q2 ∩ {b 0, b 1, b 2}) :=
          disjoint_left.mpr fun B ha hb => disjoint_left.mp hd (mem_inter.mp ha).1 (mem_inter.mp hb).1
        have hsub : (Q1 ∩ {b 0, b 1, b 2}) ∪ (Q2 ∩ {b 0, b 1, b 2}) ⊆ {b 0, b 1, b 2} :=
          union_subset inter_subset_right inter_subset_right
        have hle := card_le_card hsub
        rw [card_union_of_disjoint hd'] at hle
        have h3 : ({b 0, b 1, b 2} : Finset Block13).card ≤ 3 :=
          (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _)
        omega
      have hnot_xy : ¬ (Cx.card = 3 ∧ Cy.card = 3) := fun ⟨h1, h2⟩ =>
        hno_two3 Cx Cy hdxy ((hclique_struct x).2.2 h1) ((hclique_struct y).2.2 h2)
      have hnot_xz : ¬ (Cx.card = 3 ∧ Cz.card = 3) := fun ⟨h1, h2⟩ =>
        hno_two3 Cx Cz hdxz ((hclique_struct x).2.2 h1) ((hclique_struct z).2.2 h2)
      have hnot_yz : ¬ (Cy.card = 3 ∧ Cz.card = 3) := fun ⟨h1, h2⟩ =>
        hno_two3 Cy Cz hdyz ((hclique_struct y).2.2 h1) ((hclique_struct z).2.2 h2)
      refine ⟨hdxy, hdxz, hdyz, hu, hsum, ?_⟩
      dsimp only [Cx, Cy, Cz] at hx3 hy3 hz3 hnot_xy hnot_xz hnot_yz hsum ⊢
      omega
    -- Split K into Star vs Triangle!
    obtain ⟨v0, hv0⟩ := hKint k0 hk0K k1 hk1K hk01
    have hv0_0 : v0 ∈ k0 := (mem_inter.mp hv0).1; have hv0_1 : v0 ∈ k1 := (mem_inter.mp hv0).2
    by_cases hv0_2 : v0 ∈ k2
    · -- CASE 1: STAR at v0 ∈ k0 ∩ k1 ∩ k2!
      -- EVERY B ∈ C \ C0 that intersects ANY B0 ∈ C0 MUST have B.card = 4!
      -- (Because B hits k0\{v0}, k1\{v0}, k2\{v0} at 3 distinct vertices in UK, PLUS hits B0 outside UK!)
      -- AND for ANY choice of C0 among the 3 cliques of k2 (sizes 3, 2, 2), at least 3 blocks of C \ C0 hit C0 -> n_4 >= 3 > 2!!
      have hrem2 : (k2.erase v0).card = 2 := by rw [card_erase_of_mem hv0_2, hk2_3]
      obtain ⟨p, q, hpq, hpeq⟩ := card_eq_two.mp hrem2
      have hpm : p ∈ k2.erase v0 := hpeq ▸ mem_insert_self p {q}
      have hqm : q ∈ k2.erase v0 := hpeq ▸ mem_insert_of_mem (mem_singleton_self q)
      have hp2 : p ∈ k2 := mem_of_mem_erase hpm; have hpv : p ≠ v0 := ne_of_mem_erase hpm
      have hq2 : q ∈ k2 := mem_of_mem_erase hqm; have hqv : q ≠ v0 := ne_of_mem_erase hqm
      have hk2eq : k2 = {v0, p, q} := (eq_of_subset_of_card_le
        (insert_subset hv0_2 (insert_subset hp2 (singleton_subset_iff.mpr hq2)))
        (by rw [card_insert_of_notMem (by simp [hpv.symm, hqv.symm]), card_pair hpq, hk2_3])).symm
      obtain ⟨hd0p, hd0q, hdpq, huC, hsum7, hsizes⟩ := hpart_k2 v0 p q hpv.symm hqv.symm hpq hk2eq
      let C0 := C.filter fun B => v0 ∈ B
      let UK : Block13 := k0 ∪ (k1 ∪ k2)
      have hhit_C0_is_4 : ∀ B ∈ C, B ∉ C0 → (∃ B0 ∈ C0, (B ∩ B0).Nonempty) → B.card = 4 := by
        intro B hBC hBn0 ⟨B0, hB0, x, hx⟩
        have hv0nB : v0 ∉ B := fun h => hBn0 (mem_filter.mpr ⟨hBC, h⟩)
        have hB0C := (mem_filter.mp hB0).1; have hv0B0 := (mem_filter.mp hB0).2
        obtain ⟨x0, hx0⟩ := hKhit k0 hk0K B hBC
        obtain ⟨x1, hx1⟩ := hKhit k1 hk1K B hBC
        obtain ⟨x2, hx2⟩ := hKhit k2 hk2K B hBC
        have hx0v : x0 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx0).2)
        have hx1v : x1 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx1).2)
        have hx2v : x2 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx2).2)
        have hx01 : x0 ≠ x1 := fun h => by
          have h2c : 2 ≤ (k0 ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx1).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_1⟩)))
            rw [card_pair hx0v] at this; exact this
          have := hlin k0 hk0L k1 hk1L hk01; omega
        have hx02 : x0 ≠ x2 := fun h => by
          have h2c : 2 ≤ (k0 ∩ k2).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx2).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_2⟩)))
            rw [card_pair hx0v] at this; exact this
          have := hlin k0 hk0L k2 hk2L hk02; omega
        have hx12 : x1 ≠ x2 := fun h => by
          have h2c : 2 ≤ (k1 ∩ k2).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx2).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_1, hv0_2⟩)))
            rw [card_pair hx1v] at this; exact this
          have := hlin k1 hk1L k2 hk2L hk12; omega
        have hxv : x ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx).1)
        have hx_not_k : ∀ k ∈ K, v0 ∈ k → x ∉ k := fun k hk hv0k hxk => by
          have h2c : 2 ≤ (B0 ∩ k).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).2, hxk⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B0, hv0k⟩)))
            rw [card_pair hxv] at this; exact this
          have := hlin B0 (mem_filter.mp (hCL hB0C)).1 k (mem_filter.mp (hKL hk)).1 (hKneC k hk B0 hB0C).symm; omega
        have hxx0 : x ≠ x0 := fun h => hx_not_k k0 hk0K hv0_0 (h ▸ (mem_inter.mp hx0).1)
        have hxx1 : x ≠ x1 := fun h => hx_not_k k1 hk1K hv0_1 (h ▸ (mem_inter.mp hx1).1)
        have hxx2 : x ≠ x2 := fun h => hx_not_k k2 hk2K hv0_2 (h ▸ (mem_inter.mp hx2).1)
        have hsub4 : ({x, x0, x1, x2} : Block13) ⊆ B :=
          insert_subset (mem_inter.mp hx).1 (insert_subset (mem_inter.mp hx0).2
            (insert_subset (mem_inter.mp hx1).2 (singleton_subset_iff.mpr (mem_inter.mp hx2).2)))
        have h4c := card_le_card hsub4
        rw [card_insert_of_notMem (by simp [hxx0, hxx1, hxx2]),
            card_insert_of_notMem (by simp [hx01, hx02]), card_pair hx12] at h4c
        have hle := hb4 B (mem_filter.mp (hCL hBC)).1; omega
      -- Show at least 3 blocks of C \ C0 hit C0!
      -- Notice: EVERY block B ∈ C has AT LEAST 3 neighbors in C (D has 3: a0,a1,a2; a_i has 3: D, b_j, b_k; b_i has 4: b_j, b_k, a_j, a_k)!
      -- Wait: C0 has card >= 2 (by hsizes!).
      -- Even better: for EVERY B0 ∈ C0, B0 has >= 3 neighbors in C (by checking each of the 7 blocks of C!):
      --   - if |C0| = 2: pick ANY B0 ∈ C0; B0 has >= 3 neighbors in C, at most 1 of them is in C0, so >= 2 in C\C0!
      --     Wait: check specifically for |C0| = 2 (B0, B0' ∈ C0):
      --     If B0 = D: D hits a0, a1, a2 (3 blocks!), at most 1 in C0 -> >= 2 of {a0,a1,a2} in C\C0;
      --       and the OTHER block B0' ∈ C0 is some a_i (hits b_j, b_k, BOTH ∉ C0 since D ∈ C0!) -> >= 4 blocks in C\C0 hit C0!!
      --     If D ∉ C0: then SOME b_i ∈ C0 (since a_0,a_1,a_2 are pairwise disjoint, a clique of size >= 2 avoiding D MUST contain some b_i!)!
      --       AND b_i has FOUR neighbors in C (the other two b's + the other two a's)!
      --       - If |C0| = 2: b_i has 4 neighbors in C, at most 1 in C0 => >= 3 in C \ C0 hit b_i ∈ C0!!
      --       - If |C0| = 3: b_i has 4 neighbors in C, at most 2 in C0 => >= 2 in C \ C0 hit b_i ∈ C0;
      --         AND by hclique_struct, C0 contains TWO b's (say b_i, b_j) -> D is disjoint from b_i, b_j;
      --         if C0 = {b0, b1, b2}: ALL THREE of {a0, a1, a2} hit C0 (each hits 2 of {b0,b1,b2}!) -> 3 blocks!!
      --         if C0 = {b_i, b_j, a_k}: the 4 remaining blocks are {b_k, a_i, a_j, D}, ALL FOUR hit C0 (b_k hits b_i, a_i hits b_j, a_j hits b_i, D hits a_k!) -> 4 blocks!!
      -- OH!! THAT'S SO CLEAN! Every single B ∈ C \ C0 that hits C0 is in `Hits := (C \ C0).filter (fun B => ∃ B0 ∈ C0, (B ∩ B0).Nonempty)`!
      -- Show `3 ≤ Hits.card`!
      have h2hits_false : ∀ B ∈ C, B ∉ C0 → ∀ B0 ∈ C0, ∀ B0' ∈ C0, B0 ≠ B0' →
          (B ∩ B0).Nonempty → (B ∩ B0').Nonempty → False := by
        intro B hBC hBn0 B0 hB0 B0' hB0' hB0ne ⟨x, hx⟩ ⟨x', hx'⟩
        have hv0nB : v0 ∉ B := fun h => hBn0 (mem_filter.mpr ⟨hBC, h⟩)
        have hB0C := (mem_filter.mp hB0).1; have hv0B0 := (mem_filter.mp hB0).2
        have hB0'C := (mem_filter.mp hB0').1; have hv0B0' := (mem_filter.mp hB0').2
        obtain ⟨x0, hx0⟩ := hKhit k0 hk0K B hBC
        obtain ⟨x1, hx1⟩ := hKhit k1 hk1K B hBC
        obtain ⟨x2, hx2⟩ := hKhit k2 hk2K B hBC
        have hx0v : x0 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx0).2)
        have hx1v : x1 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx1).2)
        have hx01 : x0 ≠ x1 := fun h => by
          have h2c : 2 ≤ (k0 ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx1).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_1⟩)))
            rw [card_pair hx0v] at this; exact this
          have := hlin k0 hk0L k1 hk1L hk01; omega
        have hx02 : x0 ≠ x2 := fun h => by
          have h2c : 2 ≤ (k0 ∩ k2).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx2).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_2⟩)))
            rw [card_pair hx0v] at this; exact this
          have := hlin k0 hk0L k2 hk2L hk02; omega
        have hx12 : x1 ≠ x2 := fun h => by
          have h2c : 2 ≤ (k1 ∩ k2).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx2).1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_1, hv0_2⟩)))
            rw [card_pair hx1v] at this; exact this
          have := hlin k1 hk1L k2 hk2L hk12; omega
        have hxv : x ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx).1)
        have hxx' : x ≠ x' := fun h => by
          have h2c : 2 ≤ (B0 ∩ B0').card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).2, h ▸ (mem_inter.mp hx').2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B0, hv0B0'⟩)))
            rw [card_pair hxv] at this; exact this
          have := hlin B0 (mem_filter.mp (hCL hB0C)).1 B0' (mem_filter.mp (hCL hB0'C)).1 hB0ne; omega
        have hx_nk : ∀ (z : Fin 13) (B_ : Block13) (hB_ : B_ ∈ C0), z ∈ B → z ∈ B_ → ∀ k ∈ K, v0 ∈ k → z ∉ k :=
          fun z B_ hB_ hzB hzB_ k hk hv0k hzk => by
            have hzv : z ≠ v0 := fun h => hv0nB (h ▸ hzB)
            have h2c : 2 ≤ (B_ ∩ k).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨hzB_, hzk⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hB_).2, hv0k⟩)))
              rw [card_pair hzv] at this; exact this
            have := hlin B_ (mem_filter.mp (hCL (mem_filter.mp hB_).1)).1 k (mem_filter.mp (hKL hk)).1
              (hKneC k hk B_ (mem_filter.mp hB_).1).symm; omega
        have hxx0 : x ≠ x0 := fun h => hx_nk x B0 hB0 (mem_inter.mp hx).1 (mem_inter.mp hx).2 k0 hk0K hv0_0 (h ▸ (mem_inter.mp hx0).1)
        have hxx1 : x ≠ x1 := fun h => hx_nk x B0 hB0 (mem_inter.mp hx).1 (mem_inter.mp hx).2 k1 hk1K hv0_1 (h ▸ (mem_inter.mp hx1).1)
        have hxx2 : x ≠ x2 := fun h => hx_nk x B0 hB0 (mem_inter.mp hx).1 (mem_inter.mp hx).2 k2 hk2K hv0_2 (h ▸ (mem_inter.mp hx2).1)
        have hx'x0 : x' ≠ x0 := fun h => hx_nk x' B0' hB0' (mem_inter.mp hx').1 (mem_inter.mp hx').2 k0 hk0K hv0_0 (h ▸ (mem_inter.mp hx0).1)
        have hx'x1 : x' ≠ x1 := fun h => hx_nk x' B0' hB0' (mem_inter.mp hx').1 (mem_inter.mp hx').2 k1 hk1K hv0_1 (h ▸ (mem_inter.mp hx1).1)
        have hx'x2 : x' ≠ x2 := fun h => hx_nk x' B0' hB0' (mem_inter.mp hx').1 (mem_inter.mp hx').2 k2 hk2K hv0_2 (h ▸ (mem_inter.mp hx2).1)
        have hsub5 : ({x, x', x0, x1, x2} : Block13) ⊆ B :=
          insert_subset (mem_inter.mp hx).1 (insert_subset (mem_inter.mp hx').1
            (insert_subset (mem_inter.mp hx0).2 (insert_subset (mem_inter.mp hx1).2
              (singleton_subset_iff.mpr (mem_inter.mp hx2).2))))
        have h5c := card_le_card hsub5
        rw [card_insert_of_notMem (by simp [hxx', hxx0, hxx1, hxx2]),
            card_insert_of_notMem (by simp [hx'x0, hx'x1, hx'x2]),
            card_insert_of_notMem (by simp [hx01, hx02]), card_pair hx12] at h5c
        have hle := hb4 B (mem_filter.mp (hCL hBC)).1; omega
      have hC0_ge2 : 2 ≤ C0.card := by dsimp only [C0]; rcases hsizes with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
      have hmemC : ∀ j : Fin 3, a j ∈ C ∧ b j ∈ C := fun j => by fin_cases j <;> simp [C]
      by_cases hDC0 : D ∈ C0
      · have hC0_2 : C0.card = 2 := le_antisymm ((hclique_struct v0).2.1 hDC0) hC0_ge2
        have hbi_nC0 : ∀ i : Fin 3, b i ∉ C0 := fun i h =>
          disjoint_left.mp (hD_disj_b i) (mem_filter.mp hDC0).2 (mem_filter.mp h).2
        obtain ⟨B1, hB1, hB1D⟩ := exists_mem_ne (by omega : 1 < C0.card) D
        have hB1a : ∃ i : Fin 3, B1 = a i := by
          have hB1C := (mem_filter.mp hB1).1
          dsimp only [C] at hB1C; simp only [mem_insert, mem_singleton] at hB1C
          rcases hB1C with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hB1 (hbi_nC0 0)
          · exact absurd hB1 (hbi_nC0 1)
          · exact absurd hB1 (hbi_nC0 2)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact absurd rfl hB1D
        obtain ⟨i0, rfl⟩ := hB1a
        let j : Fin 3 := i0 + 1; let l : Fin 3 := i0 + 2
        have hij : i0 ≠ j := by dsimp only [j]; fin_cases i0 <;> decide
        have hil : i0 ≠ l := by dsimp only [l]; fin_cases i0 <;> decide
        have hjl : j ≠ l := by dsimp only [j, l]; fin_cases i0 <;> decide
        have haj_nC0 : a j ∉ C0 := fun h => disjoint_left.mp (ha_disj i0 j hij) (mem_filter.mp hB1).2 (mem_filter.mp h).2
        have hal_nC0 : a l ∉ C0 := fun h => disjoint_left.mp (ha_disj i0 l hil) (mem_filter.mp hB1).2 (mem_filter.mp h).2
        let H4 : Finset Block13 := {b j, b l, a j, a l}
        have hH4_card : H4.card = 4 := by
          dsimp only [H4]
          rw [card_insert_of_notMem (by simp [hb_inj.ne hjl, (hab_ne _ _).symm]),
              card_insert_of_notMem (by simp [(hab_ne _ _).symm]), card_pair (ha_inj.ne hjl)]
        have hH4_sub4 : H4 ⊆ L.filter fun B => B.card = 4 := fun B hB => by
          dsimp only [H4] at hB; simp only [mem_insert, mem_singleton] at hB
          rcases hB with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨(mem_filter.mp (hbL j)).1, hhit_C0_is_4 (b j) (hmemC j).2 (hbi_nC0 j)
              ⟨a i0, hB1, let ⟨x, hx⟩ := ha_hit_b i0 j hij; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (hbL l)).1, hhit_C0_is_4 (b l) (hmemC l).2 (hbi_nC0 l)
              ⟨a i0, hB1, let ⟨x, hx⟩ := ha_hit_b i0 l hil; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (haL j)).1, hhit_C0_is_4 (a j) (hmemC j).1 haj_nC0
              ⟨D, hDC0, let ⟨x, hx⟩ := hD_hit_a j; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩
          · exact mem_filter.mpr ⟨(mem_filter.mp (haL l)).1, hhit_C0_is_4 (a l) (hmemC l).1 hal_nC0
              ⟨D, hDC0, let ⟨x, hx⟩ := hD_hit_a l; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩
        have hK_card3 : ∀ k ∈ K, k.card = 3 := fun k hk => by
          have hk3 := (mem_filter.mp (hKL hk)).2; have hk4 := hb4 k (mem_filter.mp (hKL hk)).1
          by_contra hne3
          have hk4' : k.card = 4 := by omega
          have hknH4 : k ∉ H4 := fun h => by
            dsimp only [H4] at h; simp only [mem_insert, mem_singleton] at h
            rcases h with h1 | h1 | h1 | h1
            · exact hK_ne_b k hk j h1
            · exact hK_ne_b k hk l h1
            · exact hK_ne_a k hk j h1
            · exact hK_ne_a k hk l h1
          have h5 : (insert k H4).card ≤ 4 := (card_le_card (insert_subset (mem_filter.mpr ⟨(mem_filter.mp (hKL hk)).1, hk4'⟩) hH4_sub4)).trans hn4
          rw [card_insert_of_notMem hknH4, hH4_card] at h5; omega
        have hhit_ker : ∀ k ∈ K, ∀ B ∈ H4, ∃ x ∈ k.erase v0, x ∈ B := fun k hk B hB => by
          have hBC : B ∈ C := by
            dsimp only [H4] at hB; simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl | rfl
            · exact (hmemC j).2
            · exact (hmemC l).2
            · exact (hmemC j).1
            · exact (hmemC l).1
          have hBn0 : B ∉ C0 := by
            dsimp only [H4] at hB; simp only [mem_insert, mem_singleton] at hB
            rcases hB with rfl | rfl | rfl | rfl
            · exact hbi_nC0 j
            · exact hbi_nC0 l
            · exact haj_nC0
            · exact hal_nC0
          obtain ⟨x, hx⟩ := hKhit k hk B hBC
          exact ⟨x, mem_erase.mpr ⟨fun h => hBn0 (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩), (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
        by_cases hshare : ∃ k ∈ K, ∃ x ∈ k.erase v0, x ∈ b j ∧ x ∈ b l
        · obtain ⟨k, hk, x, hxk, hxbj, hxbl⟩ := hshare
          have hke2 : (k.erase v0).card = 2 := by
            have hv0k : v0 ∈ k := by
              have hKeq : K = {k0, k1, k2} := by
                rw [← insert_erase hk2K, hKe_eq]; ext z; simp only [mem_insert, mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [hKeq] at hk; simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl | rfl <;> assumption
            rw [card_erase_of_mem hv0k, hK_card3 k hk]
          obtain ⟨y, hyk, hyx⟩ := exists_mem_ne (by omega : 1 < (k.erase v0).card) x
          have hpair : k.erase v0 = {x, y} := (eq_of_subset_of_card_le
            (insert_subset hxk (singleton_subset_iff.mpr hyk)) (by rw [card_pair hyx.symm, hke2])).symm
          obtain ⟨xaj, hxajk, hxaj⟩ := hhit_ker k hk (a j) (by simp only [H4, mem_insert, mem_singleton, true_or, or_true])
          obtain ⟨xal, hxalk, hxal⟩ := hhit_ker k hk (a l) (by simp only [H4, mem_insert, mem_singleton, true_or, or_true])
          rw [hpair] at hxajk hxalk
          have h1 : xaj = y := by
            rcases mem_insert.mp hxajk with rfl | h'
            · exact absurd hxbj (disjoint_left.mp (ha_disj_b j) hxaj)
            · exact mem_singleton.mp h'
          have h2 : xal = y := by
            rcases mem_insert.mp hxalk with rfl | h'
            · exact absurd hxbl (disjoint_left.mp (ha_disj_b l) hxal)
            · exact mem_singleton.mp h'
          exact disjoint_left.mp (ha_disj j l hjl) (h1 ▸ hxaj) (h2 ▸ hxal)
        · push Not at hshare
          have hsame : ∀ k ∈ K, ∃ x ∈ k.erase v0, x ∈ a j ∧ x ∈ b l := fun k hk => by
            have hv0k : v0 ∈ k := by
              have hKeq : K = {k0, k1, k2} := by
                rw [← insert_erase hk2K, hKe_eq]; ext z; simp only [mem_insert, mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [hKeq] at hk; simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl | rfl <;> assumption
            have hke2 : (k.erase v0).card = 2 := by rw [card_erase_of_mem hv0k, hK_card3 k hk]
            obtain ⟨xbj, hxbjk, hxbj⟩ := hhit_ker k hk (b j) (by simp only [H4, mem_insert, mem_singleton, true_or, or_true])
            obtain ⟨xbl, hxblk, hxbl⟩ := hhit_ker k hk (b l) (by simp only [H4, mem_insert, mem_singleton, true_or, or_true])
            have hne : xbj ≠ xbl := fun h => hshare k hk xbj hxbjk hxbj (h ▸ hxbl)
            have hpair : k.erase v0 = {xbj, xbl} := (eq_of_subset_of_card_le
              (insert_subset hxbjk (singleton_subset_iff.mpr hxblk)) (by rw [card_pair hne, hke2])).symm
            obtain ⟨xaj, hxajk, hxaj⟩ := hhit_ker k hk (a j) (by simp only [H4, mem_insert, mem_singleton, true_or, or_true])
            rw [hpair] at hxajk
            rcases mem_insert.mp hxajk with rfl | h'
            · exact absurd hxbj (disjoint_left.mp (ha_disj_b j) hxaj)
            · exact ⟨xbl, hxblk, (mem_singleton.mp h') ▸ hxaj, hxbl⟩
          obtain ⟨y0, hy0k, hy0a, hy0b⟩ := hsame k0 hk0K
          obtain ⟨y1, hy1k, hy1a, hy1b⟩ := hsame k1 hk1K
          have hy01 : y0 ≠ y1 := fun h => by
            have h2c : 2 ≤ (k0 ∩ k1).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_erase.mp hy0k).2, h ▸ (mem_erase.mp hy1k).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_1⟩)))
              rw [card_pair (mem_erase.mp hy0k).1] at this; exact this
            have := hlin k0 hk0L k1 hk1L hk01; omega
          have h2c : 2 ≤ (a j ∩ b l).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hy0a, hy0b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1a, hy1b⟩)))
            rw [card_pair hy01] at this; exact this
          have := hlin (a j) (mem_filter.mp (haL j)).1 (b l) (mem_filter.mp (hbL l)).1 (hab_ne j l); omega
      · have hex_bi : ∃ i : Fin 3, b i ∈ C0 := by
          by_contra hnob; push Not at hnob
          have hsub : C0 ⊆ C0 ∩ {a 0, a 1, a 2} := fun B hB => by
            refine mem_inter.mpr ⟨hB, ?_⟩
            have hBC := (mem_filter.mp hB).1; dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
            rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hB (hnob 0)
            · exact absurd hB (hnob 1)
            · exact absurd hB (hnob 2)
            · simp
            · simp
            · simp
            · exact absurd hB hDC0
          have hle1 : (C0 ∩ {a 0, a 1, a 2}).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
            have hxa := (mem_inter.mp hx).2; have hya := (mem_inter.mp hy).2
            simp only [mem_insert, mem_singleton] at hxa hya
            rcases hxa with rfl | rfl | rfl <;> rcases hya with rfl | rfl | rfl
            all_goals first
              | rfl
              | exact absurd (mem_filter.mp (mem_inter.mp hy).1).2 (disjoint_left.mp (ha_disj _ _ (by decide)) (mem_filter.mp (mem_inter.mp hx).1).2)
          have := (card_le_card hsub).trans hle1; omega
        obtain ⟨i0, hi0⟩ := hex_bi
        obtain ⟨B1, hB1, hB1ne⟩ := exists_mem_ne (by omega : 1 < C0.card) (b i0)
        have hB1C := (mem_filter.mp hB1).1
        dsimp only [C] at hB1C; simp only [mem_insert, mem_singleton] at hB1C
        have hhit_pair : ∀ (i1 : Fin 3), i1 ≠ i0 → b i1 ∈ C0 → False := fun i1 hi1 hbi1 => by
          obtain ⟨i2, hi20, hi21⟩ : ∃ i2 : Fin 3, i2 ≠ i0 ∧ i2 ≠ i1 :=
            (by decide : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, z ≠ x ∧ z ≠ y) i0 i1 hi1.symm
          by_cases hbi2 : b i2 ∈ C0
          · have hai2_n : a i2 ∉ C0 := fun h => disjoint_left.mp (ha_disj_b i2) (mem_filter.mp h).2 (mem_filter.mp hbi2).2
            exact h2hits_false (a i2) (hmemC i2).1 hai2_n (b i0) hi0 (b i1) hbi1 (hb_inj.ne hi1.symm)
              (ha_hit_b i2 i0 hi20) (ha_hit_b i2 i1 hi21)
          · exact h2hits_false (b i2) (hmemC i2).2 hbi2 (b i0) hi0 (b i1) hbi1 (hb_inj.ne hi1.symm)
              (hb_int i2 i0 hi20) (hb_int i2 i1 hi21)
        have hhit_ba : ∀ (i1 : Fin 3), a i1 ∈ C0 → False := fun i1 hai1 => by
          have hi10 : i1 ≠ i0 := fun h => by subst h; exact disjoint_left.mp (ha_disj_b i1) (mem_filter.mp hai1).2 (mem_filter.mp hi0).2
          obtain ⟨i2, hi20, hi21⟩ : ∃ i2 : Fin 3, i2 ≠ i0 ∧ i2 ≠ i1 :=
            (by decide : ∀ x y : Fin 3, x ≠ y → ∃ z : Fin 3, z ≠ x ∧ z ≠ y) i0 i1 hi10.symm
          by_cases hbi2 : b i2 ∈ C0
          · exact hhit_pair i2 hi20 hbi2
          · exact h2hits_false (b i2) (hmemC i2).2 hbi2 (b i0) hi0 (a i1) hai1 (hab_ne i1 i0).symm
              (hb_int i2 i0 hi20) (let ⟨x, hx⟩ := ha_hit_b i1 i2 hi21.symm; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)
        rcases hB1C with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hhit_pair 0 (fun h => hB1ne (congrArg b h)) hB1
        · exact hhit_pair 1 (fun h => hB1ne (congrArg b h)) hB1
        · exact hhit_pair 2 (fun h => hB1ne (congrArg b h)) hB1
        · exact hhit_ba 0 hB1
        · exact hhit_ba 1 hB1
        · exact hhit_ba 2 hB1
        · exact absurd hB1 hDC0
    · -- CASE 2: TRIANGLE! k0 ∩ k1 = {v0}, k1 ∩ k2 = {y}, k2 ∩ k0 = {z}, k2 = {y, z, w}!
      obtain ⟨y, hy⟩ := hKint k1 hk1K k2 hk2K hk12
      obtain ⟨z, hz⟩ := hKint k2 hk2K k0 hk0K hk02.symm
      have hy1 : y ∈ k1 := (mem_inter.mp hy).1; have hy2 : y ∈ k2 := (mem_inter.mp hy).2
      have hz2 : z ∈ k2 := (mem_inter.mp hz).1; have hz0 : z ∈ k0 := (mem_inter.mp hz).2
      have hv0y : v0 ≠ y := fun h => hv0_2 (h ▸ hy2)
      have hv0z : v0 ≠ z := fun h => hv0_2 (h ▸ hz2)
      have hyz : y ≠ z := fun h => by
        have h2c : 2 ≤ (k0 ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hv0_0, hv0_1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hz0, hy1⟩)))
          rw [card_pair hv0y] at this; exact this
        have := hlin k0 hk0L k1 hk1L hk01; omega
      have hrem2 : ((k2.erase y).erase z).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hyz.symm, hz2⟩), card_erase_of_mem hy2, hk2_3]
      obtain ⟨w, hweq⟩ := card_eq_one.mp hrem2
      have hwm : w ∈ (k2.erase y).erase z := hweq ▸ mem_singleton_self w
      have hw2 : w ∈ k2 := mem_of_mem_erase (mem_of_mem_erase hwm)
      have hwz : w ≠ z := ne_of_mem_erase hwm
      have hwy : w ≠ y := ne_of_mem_erase (mem_of_mem_erase hwm)
      have hwv0 : w ≠ v0 := fun h => hv0_2 (h ▸ hw2)
      have hk2eq : k2 = {y, z, w} := (eq_of_subset_of_card_le
        (insert_subset hy2 (insert_subset hz2 (singleton_subset_iff.mpr hw2)))
        (by rw [card_insert_of_notMem (by simp [hyz, hwy.symm]), card_pair hwz.symm, hk2_3])).symm
      have hy_n0 : y ∉ k0 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hy2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz0, hz2⟩)))
          rw [card_pair hyz] at this; exact this
        have := hlin k0 hk0L k2 hk2L hk02; omega
      have hz_n1 : z ∉ k1 := fun h => by
        have h2c : 2 ≤ (k1 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hy1, hy2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hz2⟩)))
          rw [card_pair hyz] at this; exact this
        have := hlin k1 hk1L k2 hk2L hk12; omega
      have hw_n0 : w ∉ k0 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hw2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz0, hz2⟩)))
          rw [card_pair hwz] at this; exact this
        have := hlin k0 hk0L k2 hk2L hk02; omega
      have hw_n1 : w ∉ k1 := fun h => by
        have h2c : 2 ≤ (k1 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hw2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy1, hy2⟩)))
          rw [card_pair hwy] at this; exact this
        have := hlin k1 hk1L k2 hk2L hk12; omega
      obtain ⟨hdyz, hdyw, hdzw, huC, hsum7, hsizes⟩ := hpart_k2 y z w hyz hwy.symm hwz.symm hk2eq
      let Cy := C.filter fun B => y ∈ B
      let Cz := C.filter fun B => z ∈ B
      let Cw := C.filter fun B => w ∈ B
      have hCpair_le1 : ∀ u1 u2 : Fin 13, u1 ≠ u2 → (C.filter fun B => u1 ∈ B ∧ u2 ∈ B).card ≤ 1 := fun u1 u2 hne =>
        card_le_one.mpr fun B1 h1 B2 h2 => by
          by_contra hBne
          have h2c : 2 ≤ (B1 ∩ B2).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩)))
            rw [card_pair hne] at this; exact this
          have := hlin B1 (mem_filter.mp (hCL (mem_filter.mp h1).1)).1 B2 (mem_filter.mp (hCL (mem_filter.mp h2).1)).1 hBne; omega
      -- Bound Cy.card <= k0.card - 2 and Cz.card <= k1.card - 2!
      have hCy_le : Cy.card ≤ k0.card - 2 := by
        have hsub : Cy ⊆ ((k0.erase v0).erase z).biUnion fun x => C.filter fun B => y ∈ B ∧ x ∈ B := fun B hB => by
          have hBC := (mem_filter.mp hB).1; have hyB := (mem_filter.mp hB).2
          obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
          have hxv : x ≠ v0 := fun h => by
            have h2c : 2 ≤ (B ∩ k1).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyB, hy1⟩)))
              rw [card_pair hv0y] at this; exact this
            have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hKneC k1 hk1K B hBC).symm; omega
          have hxz : x ≠ z := fun h => disjoint_left.mp hdyz hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩)
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩,
            mem_filter.mpr ⟨hBC, hyB, (mem_inter.mp hx).2⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        exact (sum_le_sum fun x hx => hCpair_le1 y x (fun h => hy_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))).trans
          (by rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hv0z.symm, hz0⟩), card_erase_of_mem hv0_0, smul_eq_mul, mul_one]; omega)
      have hCz_le : Cz.card ≤ k1.card - 2 := by
        have hsub : Cz ⊆ ((k1.erase v0).erase y).biUnion fun x => C.filter fun B => z ∈ B ∧ x ∈ B := fun B hB => by
          have hBC := (mem_filter.mp hB).1; have hzB := (mem_filter.mp hB).2
          obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
          have hxv : x ≠ v0 := fun h => by
            have h2c : 2 ≤ (B ∩ k0).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_0⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hz0⟩)))
              rw [card_pair hv0z] at this; exact this
            have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hKneC k0 hk0K B hBC).symm; omega
          have hxy : x ≠ y := fun h => disjoint_left.mp hdyz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hB
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩,
            mem_filter.mpr ⟨hBC, hzB, (mem_inter.mp hx).2⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        exact (sum_le_sum fun x hx => hCpair_le1 z x (fun h => hz_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))).trans
          (by rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hv0y.symm, hy1⟩), card_erase_of_mem hv0_1, smul_eq_mul, mul_one]; omega)
      have hk0_le := hb4 k0 hk0L; have hk1_le := hb4 k1 hk1L
      have hCw_le3 : Cw.card ≤ 3 := (hclique_struct w).1
      change Cy.card + Cz.card + Cw.card = 7 at hsum7
      have hk0_4 : k0.card = 4 := by omega
      have hk1_4 : k1.card = 4 := by omega
      have hCy2 : Cy.card = 2 := by omega
      have hCz2 : Cz.card = 2 := by omega
      have hCw3 : Cw.card = 3 := by omega
      -- Cw has card 3, Cy has card 2, Cz has card 2!
      -- Therefore D ∈ Cy ∪ Cz (since D cannot be in a card-3 clique Cw!)!
      -- Moreover, let Cwout = Cw.filter (v0 ∉ ·): since |Cw.filter (v0 ∈ ·)| <= 1, |Cwout| >= 2!
      -- Every B ∈ Cwout hits BOTH (k0 \ {v0, z}) AND (k1 \ {v0, y}), so Cwout has card 2 (exact bijection with k0\{v0,z} AND k1\{v0,y})!
      -- AND every B ∈ Cy hits k0\{v0, z}, so EVERY B ∈ Cy hits SOME B' ∈ Cwout (in bijection with Cwout)!
      -- AND every B ∈ Cz hits k1\{v0, y}, so EVERY B ∈ Cz hits SOME B' ∈ Cwout (in bijection with Cwout)!
      let Cwout := Cw.filter fun B => v0 ∉ B
      have hCwout_ge2 : 2 ≤ Cwout.card := by
        have h1 : (Cw.filter fun B => v0 ∈ B).card ≤ 1 := by
          have hsub : Cw.filter (fun B => v0 ∈ B) ⊆ C.filter fun B => w ∈ B ∧ v0 ∈ B := fun B hB =>
            mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, (mem_filter.mp (mem_filter.mp hB).1).2, (mem_filter.mp hB).2⟩
          exact (card_le_card hsub).trans (hCpair_le1 w v0 hwv0)
        have hd : Disjoint (Cw.filter fun B => v0 ∈ B) Cwout := disjoint_left.mpr fun B h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
        have hu : (Cw.filter fun B => v0 ∈ B) ∪ Cwout = Cw := by
          ext B; simp only [Cwout, mem_union, mem_filter]
          by_cases h : v0 ∈ B <;> simp [h]
        have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hCw3] at hc; omega
      -- Every B ∈ Cwout hits a unique u ∈ (k0.erase v0).erase z AND a unique v ∈ (k1.erase v0).erase y!
      have h0rem : ((k0.erase v0).erase z).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hv0z.symm, hz0⟩), card_erase_of_mem hv0_0, hk0_4]
      have h1rem : ((k1.erase v0).erase y).card = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hv0y.symm, hy1⟩), card_erase_of_mem hv0_1, hk1_4]
      have hCwout_hits_u : ∀ u ∈ (k0.erase v0).erase z, ∃ B ∈ Cwout, u ∈ B := by
        intro u hu; by_contra hno; push Not at hno
        have hsub : Cwout ⊆ (((k0.erase v0).erase z).erase u).biUnion fun x => C.filter fun B => w ∈ B ∧ x ∈ B := fun B hB => by
          have hBw := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
          have hBC := (mem_filter.mp hBw).1; have hwB := (mem_filter.mp hBw).2
          obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
          have hxv : x ≠ v0 := fun h => hv0B (h ▸ (mem_inter.mp hx).2)
          have hxz : x ≠ z := fun h => disjoint_left.mp hdzw (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hBw
          have hxu : x ≠ u := fun h => hno B hB (h ▸ (mem_inter.mp hx).2)
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxu, mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩⟩,
            mem_filter.mpr ⟨hBC, hwB, (mem_inter.mp hx).2⟩⟩
        have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
          ((sum_le_sum fun x hx => hCpair_le1 w x (fun h => hw_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
            (by rw [sum_const, card_erase_of_mem hu, h0rem, smul_eq_mul, mul_one])))
        omega
      have hCwout_hits_v : ∀ v ∈ (k1.erase v0).erase y, ∃ B ∈ Cwout, v ∈ B := by
        intro v hv; by_contra hno; push Not at hno
        have hsub : Cwout ⊆ (((k1.erase v0).erase y).erase v).biUnion fun x => C.filter fun B => w ∈ B ∧ x ∈ B := fun B hB => by
          have hBw := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
          have hBC := (mem_filter.mp hBw).1; have hwB := (mem_filter.mp hBw).2
          obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
          have hxv : x ≠ v0 := fun h => hv0B (h ▸ (mem_inter.mp hx).2)
          have hxy : x ≠ y := fun h => disjoint_left.mp hdyw (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hBw
          have hxv' : x ≠ v := fun h => hno B hB (h ▸ (mem_inter.mp hx).2)
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxv', mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩⟩,
            mem_filter.mpr ⟨hBC, hwB, (mem_inter.mp hx).2⟩⟩
        have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
          ((sum_le_sum fun x hx => hCpair_le1 w x (fun h => hw_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
            (by rw [sum_const, card_erase_of_mem hv, h1rem, smul_eq_mul, mul_one])))
        omega
      -- Therefore: EVERY B ∈ Cy hits SOME B' ∈ Cwout, AND EVERY B' ∈ Cwout hits SOME B ∈ Cz (AND symmetrically Cy <-> Cz)!
      have hCy_hits_Cwout : ∀ B ∈ Cy, ∃ B' ∈ Cwout, (B ∩ B').Nonempty := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hyB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
        have hxv : x ≠ v0 := fun h => by
          have h2c : 2 ≤ (B ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyB, hy1⟩)))
            rw [card_pair hv0y] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hKneC k1 hk1K B hBC).symm; omega
        have hxz : x ≠ z := fun h => disjoint_left.mp hdyz hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩)
        obtain ⟨B', hB', hxB'⟩ := hCwout_hits_u x (mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩)
        exact ⟨B', hB', ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxB'⟩⟩⟩
      have hCz_hits_Cwout : ∀ B ∈ Cz, ∃ B' ∈ Cwout, (B ∩ B').Nonempty := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hzB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
        have hxv : x ≠ v0 := fun h => by
          have h2c : 2 ≤ (B ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, hv0_0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hz0⟩)))
            rw [card_pair hv0z] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hKneC k0 hk0K B hBC).symm; omega
        have hxy : x ≠ y := fun h => disjoint_left.mp hdyz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hB
        obtain ⟨B', hB', hxB'⟩ := hCwout_hits_v x (mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩)
        exact ⟨B', hB', ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, hxB'⟩⟩⟩
      -- And EVERY B' ∈ Cwout hits SOME B ∈ Cy AND SOME B ∈ Cz!
      have hCwout_hits_Cy : ∀ B' ∈ Cwout, ∃ B ∈ Cy, (B' ∩ B).Nonempty := by
        intro B' hB'
        have hB'w := (mem_filter.mp hB').1; have hB'C := (mem_filter.mp hB'w).1
        obtain ⟨x, hx⟩ := hKhit k0 hk0K B' hB'C
        have hxv : x ≠ v0 := fun h => (mem_filter.mp hB').2 (h ▸ (mem_inter.mp hx).2)
        have hxz : x ≠ z := fun h => disjoint_left.mp hdzw (mem_filter.mpr ⟨hB'C, h ▸ (mem_inter.mp hx).2⟩) hB'w
        have hxm : x ∈ (k0.erase v0).erase z := mem_erase.mpr ⟨hxz, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩
        -- Since Cy.card = 2 and each hits (k0.erase v0).erase z (card 2) at a distinct point, SOME B ∈ Cy contains x!
        by_contra hno; push Not at hno
        have hsub : Cy ⊆ (((k0.erase v0).erase z).erase x).biUnion fun u => C.filter fun B => y ∈ B ∧ u ∈ B := fun B hB => by
          have hBC := (mem_filter.mp hB).1; have hyB := (mem_filter.mp hB).2
          obtain ⟨u, hu⟩ := hKhit k0 hk0K B hBC
          have huv : u ≠ v0 := fun h => by
            have h2c : 2 ≤ (B ∩ k1).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hu).2, hv0_1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyB, hy1⟩)))
              rw [card_pair hv0y] at this; exact this
            have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hKneC k1 hk1K B hBC).symm; omega
          have huz : u ≠ z := fun h => disjoint_left.mp hdyz hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hu).2⟩)
          have hux : u ≠ x := fun h => notMem_empty x ((hno B hB) ▸ mem_inter.mpr ⟨(mem_inter.mp hx).2, h ▸ (mem_inter.mp hu).2⟩)
          exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hux, mem_erase.mpr ⟨huz, mem_erase.mpr ⟨huv, (mem_inter.mp hu).1⟩⟩⟩,
            mem_filter.mpr ⟨hBC, hyB, (mem_inter.mp hu).2⟩⟩
        have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
          ((sum_le_sum fun u hu => hCpair_le1 y u (fun h => hy_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu))))).trans
            (by rw [sum_const, card_erase_of_mem hxm, h0rem, smul_eq_mul, mul_one])))
        omega
      have hCwout_hits_Cz : ∀ B' ∈ Cwout, ∃ B ∈ Cz, (B' ∩ B).Nonempty := by
        intro B' hB'
        have hB'w := (mem_filter.mp hB').1; have hB'C := (mem_filter.mp hB'w).1
        obtain ⟨x, hx⟩ := hKhit k1 hk1K B' hB'C
        have hxv : x ≠ v0 := fun h => (mem_filter.mp hB').2 (h ▸ (mem_inter.mp hx).2)
        have hxy : x ≠ y := fun h => disjoint_left.mp hdyw (mem_filter.mpr ⟨hB'C, h ▸ (mem_inter.mp hx).2⟩) hB'w
        have hxm : x ∈ (k1.erase v0).erase y := mem_erase.mpr ⟨hxy, mem_erase.mpr ⟨hxv, (mem_inter.mp hx).1⟩⟩
        by_contra hno; push Not at hno
        have hsub : Cz ⊆ (((k1.erase v0).erase y).erase x).biUnion fun u => C.filter fun B => z ∈ B ∧ u ∈ B := fun B hB => by
          have hBC := (mem_filter.mp hB).1; have hzB := (mem_filter.mp hB).2
          obtain ⟨u, hu⟩ := hKhit k1 hk1K B hBC
          have huv : u ≠ v0 := fun h => by
            have h2c : 2 ≤ (B ∩ k0).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hu).2, hv0_0⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hz0⟩)))
              rw [card_pair hv0z] at this; exact this
            have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hKneC k0 hk0K B hBC).symm; omega
          have huy : u ≠ y := fun h => disjoint_left.mp hdyz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hu).2⟩) hB
          have hux : u ≠ x := fun h => notMem_empty x ((hno B hB) ▸ mem_inter.mpr ⟨(mem_inter.mp hx).2, h ▸ (mem_inter.mp hu).2⟩)
          exact mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hux, mem_erase.mpr ⟨huy, mem_erase.mpr ⟨huv, (mem_inter.mp hu).1⟩⟩⟩,
            mem_filter.mpr ⟨hBC, hzB, (mem_inter.mp hu).2⟩⟩
        have hle1 := (card_le_card hsub).trans (card_biUnion_le.trans
          ((sum_le_sum fun u hu => hCpair_le1 z u (fun h => hz_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu))))).trans
            (by rw [sum_const, card_erase_of_mem hxm, h1rem, smul_eq_mul, mul_one])))
        omega
      -- NOW THE 5-LINE KILLER!
      -- D ∉ Cw (since Cw.card = 3), so D ∈ Cy ∨ D ∈ Cz!
      -- Say D ∈ Cy (symmetric for Cz!):
      --   1. By hCy_hits_Cwout, D hits SOME B' ∈ Cwout!
      --   2. Since D avoids b0, b1, b2, B' MUST be some a i0 (a i0 ∈ Cwout ⊆ Cw)!
      --   3. Since a i0 ∈ Cw, b i0 ∉ Cw (as a i0 and b i0 are disjoint)!
      --   4. Since Cw.card = 3, Cw contains the OTHER TWO b's: b (i0+1) and b (i0+2), so Cw = {a i0, b (i0+1), b (i0+2)}!
      --   5. Since D ∈ Cy, D avoids b i0, so b i0 ∉ Cy -> THEREFORE b i0 ∈ Cz!!
      --   6. Since Cy ∪ Cz = {D, a (i0+1), a (i0+2), b i0}: and b i0 ∈ Cz, the other block of Cz MUST be a (i0+1) or a (i0+2) —
      --      Wait: Cz has card 2, contains b i0, so its other block CANNOT be a i0 (in Cw) or D (in Cy), so Cz = {b i0, a j} (j ≠ i0)!
      --   7. NOW APPLY hCwout_hits_Cz to a i0 ∈ Cwout!!
      --      a i0 MUST hit SOME block of Cz = {b i0, a j}!!
      --      IMPOSSIBLE: a i0 is DISJOINT from b i0 AND DISJOINT from a j (j ≠ i0)!! BOOM!!
      have hDnCw : D ∉ Cw := fun h => by have h2 : Cw.card ≤ 2 := (hclique_struct w).2.1 h; omega
      have hDC : D ∈ C := by simp [C]
      have hD_yz : D ∈ Cy ∨ D ∈ Cz := by
        have hm := huC ▸ hDC
        rcases mem_union.mp hm with hy' | hzw
        · exact Or.inl hy'
        · rcases mem_union.mp hzw with hz' | hw'
          · exact Or.inr hz'
          · exact absurd hw' hDnCw
      -- Helper: symmetric killer given (C_D, C_other) ∈ {(Cy, Cz), (Cz, Cy)}!
      have hkill_D : ∀ (CD CO : Finset Block13),
          D ∈ CD → Disjoint CD CO → Disjoint CD Cw → Disjoint CO Cw →
          CD ∪ (CO ∪ Cw) = C → CO.card = 2 →
          (∃ B' ∈ Cwout, (D ∩ B').Nonempty) →
          (∀ B' ∈ Cwout, ∃ B ∈ CO, (B' ∩ B).Nonempty) → False := by
        intro CD CO hDCD hdDO hdDw hdOw hu' hCO2 ⟨B', hB'out, hDB'⟩ hhitO
        have hB'w := (mem_filter.mp hB'out).1
        have hB'C := (mem_filter.mp hB'w).1
        -- Since (D ∩ B').Nonempty and D ∉ Cw, B' = a i0 for some i0 : Fin 3!
        have hex_i0 : ∃ i0 : Fin 3, B' = a i0 := by
          dsimp only [C] at hB'C; simp only [mem_insert, mem_singleton] at hB'C
          rcases hB'C with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨x, hx⟩ := hDB'; exact absurd (mem_inter.mp hx).2 (disjoint_left.mp (hD_disj_b 0) (mem_inter.mp hx).1)
          · obtain ⟨x, hx⟩ := hDB'; exact absurd (mem_inter.mp hx).2 (disjoint_left.mp (hD_disj_b 1) (mem_inter.mp hx).1)
          · obtain ⟨x, hx⟩ := hDB'; exact absurd (mem_inter.mp hx).2 (disjoint_left.mp (hD_disj_b 2) (mem_inter.mp hx).1)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact absurd hB'w hDnCw
        obtain ⟨i0, rfl⟩ := hex_i0
        -- Since a i0 ∈ Cw, Cw cannot contain b i0, a (i0+1), a (i0+2), or D; so Cw ⊆ {a i0, b (i0+1), b (i0+2)}!
        -- Since Cw.card = 3, BOTH b (i0+1) and b (i0+2) ARE IN Cw!!
        have hCw_sub : Cw ⊆ {a i0, b (i0 + 1), b (i0 + 2)} := fun B hB => by
          have hBC := (mem_filter.mp hB).1; have hwB := (mem_filter.mp hB).2; have hwa := (mem_filter.mp hB'w).2
          have hbi_cases : ∀ i : Fin 3, i = i0 ∨ i = i0 + 1 ∨ i = i0 + 2 := fun i => (by decide : ∀ x y : Fin 3, x = y ∨ x = y + 1 ∨ x = y + 2) i i0
          dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
          rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rcases hbi_cases 0 with h | h | h
            · exact absurd (h ▸ hwB) (disjoint_left.mp (ha_disj_b i0) hwa)
            · rw [h]; exact mem_insert_of_mem (mem_insert_self _ _)
            · rw [h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · rcases hbi_cases 1 with h | h | h
            · exact absurd (h ▸ hwB) (disjoint_left.mp (ha_disj_b i0) hwa)
            · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _)
            · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · rcases hbi_cases 2 with h | h | h
            · exact absurd (h ▸ hwB) (disjoint_left.mp (ha_disj_b i0) hwa)
            · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _)
            · exact (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
          · by_cases h0 : (0 : Fin 3) = i0
            · rw [h0]; exact mem_insert_self _ _
            · exact absurd hwB (disjoint_left.mp (ha_disj i0 0 (Ne.symm h0)) hwa)
          · by_cases h1 : (1 : Fin 3) = i0
            · rw [h1]; exact mem_insert_self _ _
            · exact absurd hwB (disjoint_left.mp (ha_disj i0 1 (Ne.symm h1)) hwa)
          · by_cases h2 : (2 : Fin 3) = i0
            · rw [h2]; exact mem_insert_self _ _
            · exact absurd hwB (disjoint_left.mp (ha_disj i0 2 (Ne.symm h2)) hwa)
          · exact absurd hB hDnCw
        have hCw_eq : Cw = {a i0, b (i0 + 1), b (i0 + 2)} := eq_of_subset_of_card_le hCw_sub (by
          rw [hCw3]; exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by rw [card_singleton])) _))
        -- Now apply hhitO to a i0 ∈ Cwout: ∃ B ∈ CO with (a i0 ∩ B).Nonempty!
        obtain ⟨B, hBCO, x, hx⟩ := hhitO (a i0) hB'out
        have hBC : B ∈ C := hu' ▸ mem_union_right _ (mem_union_left _ hBCO)
        have hBnCw : B ∉ Cw := fun h => disjoint_left.mp hdOw hBCO h
        have hBnCD : B ∉ CD := fun h => disjoint_left.mp hdDO h hBCO
        have hbi_cases : ∀ i : Fin 3, i = i0 ∨ i = i0 + 1 ∨ i = i0 + 2 := fun i => (by decide : ∀ x y : Fin 3, x = y ∨ x = y + 1 ∨ x = y + 2) i i0
        dsimp only [C] at hBC; simp only [mem_insert, mem_singleton] at hBC
        rcases hBC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hbi_cases 0 with h | h | h
          · exact disjoint_left.mp (ha_disj_b i0) (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hx).2)
          · exact hBnCw (hCw_eq ▸ by rw [h]; exact mem_insert_of_mem (mem_insert_self _ _))
          · exact hBnCw (hCw_eq ▸ by rw [h]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · rcases hbi_cases 1 with h | h | h
          · exact disjoint_left.mp (ha_disj_b i0) (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hx).2)
          · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _))
          · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · rcases hbi_cases 2 with h | h | h
          · exact disjoint_left.mp (ha_disj_b i0) (mem_inter.mp hx).1 (h ▸ (mem_inter.mp hx).2)
          · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_self _ _))
          · exact hBnCw (hCw_eq ▸ (congrArg b h).symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        · by_cases h0 : (0 : Fin 3) = i0
          · exact hBnCw (hCw_eq ▸ by rw [h0]; exact mem_insert_self _ _)
          · exact disjoint_left.mp (ha_disj i0 0 (Ne.symm h0)) (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · by_cases h1 : (1 : Fin 3) = i0
          · exact hBnCw (hCw_eq ▸ by rw [h1]; exact mem_insert_self _ _)
          · exact disjoint_left.mp (ha_disj i0 1 (Ne.symm h1)) (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · by_cases h2 : (2 : Fin 3) = i0
          · exact hBnCw (hCw_eq ▸ by rw [h2]; exact mem_insert_self _ _)
          · exact disjoint_left.mp (ha_disj i0 2 (Ne.symm h2)) (mem_inter.mp hx).1 (mem_inter.mp hx).2
        · exact hBnCD hDCD
      rcases hD_yz with hDy | hDz
      · exact hkill_D Cy Cz hDy hdyz hdyw hdzw huC hCz2 (hCy_hits_Cwout D hDy) hCwout_hits_Cz
      · have hu_sw : Cz ∪ (Cy ∪ Cw) = C := by
          rw [← huC]; ext B; simp only [mem_union]
          exact ⟨fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3))),
                 fun h => h.elim (fun h1 => Or.inr (Or.inl h1)) (fun h2 => h2.elim Or.inl (fun h3 => Or.inr (Or.inr h3)))⟩
        exact hkill_D Cz Cy hDz hdyz.symm hdzw hdyw hu_sw hCy2 (hCz_hits_Cwout D hDz) hCwout_hits_Cy
  · -- ALL 3 blocks of K have card = 4! So C has AT MOST ONE 4-block (since |K| = 3 and n_4 <= 4)!
    push Not at hex_k2
    have hK_all4 : ∀ k ∈ K, k.card = 4 := fun k hk => by
      have h3 := (mem_filter.mp (hKL hk)).2; have h4 := hb4 k (mem_filter.mp (hKL hk)).1
      have hne := hex_k2 k hk; omega
    have hC4_le1 : (C.filter fun B => B.card = 4).card ≤ 1 := by
      have hdisjKC : Disjoint K (C.filter fun B => B.card = 4) := disjoint_left.mpr fun k hk hB =>
        hKneC k hk k (mem_filter.mp hB).1 rfl
      have hsub : K ∪ (C.filter fun B => B.card = 4) ⊆ L.filter fun x => x.card = 4 :=
        union_subset (fun k hk => mem_filter.mpr ⟨(mem_filter.mp (hKL hk)).1, hK_all4 k hk⟩)
          (fun B hB => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hB).1)).1, (mem_filter.mp hB).2⟩)
      have hle := (card_le_card hsub).trans hn4
      rw [card_union_of_disjoint hdisjKC, hK3] at hle; omega
    obtain ⟨k0, hk0K⟩ := card_pos.mp (by omega : 0 < K.card)
    have hKe2 : (K.erase k0).card = 2 := by rw [card_erase_of_mem hk0K, hK3]
    obtain ⟨k1, k2, hk12, hKeq⟩ := card_eq_two.mp hKe2
    have hk1K : k1 ∈ K := mem_of_mem_erase (hKeq ▸ mem_insert_self k1 {k2})
    have hk2K : k2 ∈ K := mem_of_mem_erase (hKeq ▸ mem_insert_of_mem (mem_singleton_self k2))
    have hk01 : k0 ≠ k1 := (ne_of_mem_erase (hKeq ▸ mem_insert_self k1 {k2})).symm
    have hk02 : k0 ≠ k2 := (ne_of_mem_erase (hKeq ▸ mem_insert_of_mem (mem_singleton_self k2))).symm
    have hk0L : k0 ∈ L := (mem_filter.mp (hKL hk0K)).1
    have hk1L : k1 ∈ L := (mem_filter.mp (hKL hk1K)).1
    have hk2L : k2 ∈ L := (mem_filter.mp (hKL hk2K)).1
    obtain ⟨v0, hv0⟩ := hKint k0 hk0K k1 hk1K hk01
    have hv0_0 : v0 ∈ k0 := (mem_inter.mp hv0).1; have hv0_1 : v0 ∈ k1 := (mem_inter.mp hv0).2
    by_cases hv0_2 : v0 ∈ k2
    · -- SUBCASE K={4,4,4} STAR at v0 ∈ k0 ∩ k1 ∩ k2!
      let C0 := C.filter fun B => v0 ∈ B
      by_cases hC0ne : C0.Nonempty
      · -- Pick B0 ∈ C0; B0 has >= 3 neighbors in C! Wait: every B ∈ C \ C0 hitting B0 has card = 4!
        -- Since |C4| <= 1, AT MOST ONE neighbor of B0 lies in C \ C0, so >= 2 neighbors lie in C0 -> |C0| >= 3!
        -- And every B ∈ C \ C0 hitting C0 has card 4 (<= 1), impossible since |Hits| >= 3!
        have hhit_C0_is_4 : ∀ B ∈ C, B ∉ C0 → (∃ B0 ∈ C0, (B ∩ B0).Nonempty) → B.card = 4 := by
          intro B hBC hBn0 ⟨B0, hB0, x, hx⟩
          have hv0nB : v0 ∉ B := fun h => hBn0 (mem_filter.mpr ⟨hBC, h⟩)
          have hB0C := (mem_filter.mp hB0).1; have hv0B0 := (mem_filter.mp hB0).2
          obtain ⟨x0, hx0⟩ := hKhit k0 hk0K B hBC
          obtain ⟨x1, hx1⟩ := hKhit k1 hk1K B hBC
          obtain ⟨x2, hx2⟩ := hKhit k2 hk2K B hBC
          have hx0v : x0 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx0).2)
          have hx1v : x1 ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx1).2)
          have hx01 : x0 ≠ x1 := fun h => by
            have h2c : 2 ≤ (k0 ∩ k1).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx1).1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_1⟩)))
              rw [card_pair hx0v] at this; exact this
            have := hlin k0 hk0L k1 hk1L hk01; omega
          have hx02 : x0 ≠ x2 := fun h => by
            have h2c : 2 ≤ (k0 ∩ k2).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx2).1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_0, hv0_2⟩)))
              rw [card_pair hx0v] at this; exact this
            have := hlin k0 hk0L k2 hk2L hk02; omega
          have hx12 : x1 ≠ x2 := fun h => by
            have h2c : 2 ≤ (k1 ∩ k2).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx2).1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0_1, hv0_2⟩)))
              rw [card_pair hx1v] at this; exact this
            have := hlin k1 hk1L k2 hk2L hk12; omega
          have hxv : x ≠ v0 := fun h => hv0nB (h ▸ (mem_inter.mp hx).1)
          have hx_not_k : ∀ k ∈ K, v0 ∈ k → x ∉ k := fun k hk hv0k hxk => by
            have h2c : 2 ≤ (B0 ∩ k).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx).2, hxk⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B0, hv0k⟩)))
              rw [card_pair hxv] at this; exact this
            have := hlin B0 (mem_filter.mp (hCL hB0C)).1 k (mem_filter.mp (hKL hk)).1 (hKneC k hk B0 hB0C).symm; omega
          have hxx0 : x ≠ x0 := fun h => hx_not_k k0 hk0K hv0_0 (h ▸ (mem_inter.mp hx0).1)
          have hxx1 : x ≠ x1 := fun h => hx_not_k k1 hk1K hv0_1 (h ▸ (mem_inter.mp hx1).1)
          have hxx2 : x ≠ x2 := fun h => hx_not_k k2 hk2K hv0_2 (h ▸ (mem_inter.mp hx2).1)
          have hsub4 : ({x, x0, x1, x2} : Block13) ⊆ B :=
            insert_subset (mem_inter.mp hx).1 (insert_subset (mem_inter.mp hx0).2
              (insert_subset (mem_inter.mp hx1).2 (singleton_subset_iff.mpr (mem_inter.mp hx2).2)))
          have h4c := card_le_card hsub4
          rw [card_insert_of_notMem (by simp [hxx0, hxx1, hxx2]),
              card_insert_of_notMem (by simp [hx01, hx02]), card_pair hx12] at h4c
          have hle := hb4 B (mem_filter.mp (hCL hBC)).1; omega
        let Hits := (C \ C0).filter fun B => ∃ B0 ∈ C0, (B ∩ B0).Nonempty
        have hHits_le1 : Hits.card ≤ 1 := by
          have hsub : Hits ⊆ C.filter fun B => B.card = 4 := fun B hB =>
            mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hB).1).1,
              hhit_C0_is_4 B (mem_sdiff.mp (mem_filter.mp hB).1).1 (mem_sdiff.mp (mem_filter.mp hB).1).2 (mem_filter.mp hB).2⟩
          exact (card_le_card hsub).trans hC4_le1
        -- Every B0 ∈ C has >= 3 neighbors in C! Check |Hits| >= 2!
        obtain ⟨B0, hB0⟩ := hC0ne
        have hdeg3 : ∀ X ∈ C, 3 ≤ ((C.erase X).filter fun Y => (X ∩ Y).Nonempty).card := fun X hX => by
          dsimp only [C] at hX; simp only [mem_insert, mem_singleton] at hX
          rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hsub : ({b 1, b 2, a 1} : Finset Block13) ⊆ (C.erase (b 0)).filter fun Y => (b 0 ∩ Y).Nonempty :=
              insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne (by decide), by simp [C]⟩, hb_int 0 1 (by decide)⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne (by decide), by simp [C]⟩, hb_int 0 2 (by decide)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hab_ne 1 0, by simp [C]⟩,
                    let ⟨x, hx⟩ := ha_hit_b 1 0 (by decide); ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hb_inj.ne, (hab_ne _ _).symm]), card_pair (hab_ne 1 2).symm] at h3; exact h3
          · have hsub : ({b 0, b 2, a 0} : Finset Block13) ⊆ (C.erase (b 1)).filter fun Y => (b 1 ∩ Y).Nonempty :=
              insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne (by decide), by simp [C]⟩, hb_int 1 0 (by decide)⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne (by decide), by simp [C]⟩, hb_int 1 2 (by decide)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hab_ne 0 1, by simp [C]⟩,
                    let ⟨x, hx⟩ := ha_hit_b 0 1 (by decide); ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hb_inj.ne, (hab_ne _ _).symm]), card_pair (hab_ne 0 2).symm] at h3; exact h3
          · have hsub : ({b 0, b 1, a 0} : Finset Block13) ⊆ (C.erase (b 2)).filter fun Y => (b 2 ∩ Y).Nonempty :=
              insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne (by decide), by simp [C]⟩, hb_int 2 0 (by decide)⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne (by decide), by simp [C]⟩, hb_int 2 1 (by decide)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hab_ne 0 2, by simp [C]⟩,
                    let ⟨x, hx⟩ := ha_hit_b 0 2 (by decide); ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hb_inj.ne, (hab_ne _ _).symm]), card_pair (hab_ne 0 1).symm] at h3; exact h3
          · have hsub : ({b 1, b 2, D} : Finset Block13) ⊆ (C.erase (a 0)).filter fun Y => (a 0 ∩ Y).Nonempty :=
              insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hab_ne 0 1).symm, by simp [C]⟩, ha_hit_b 0 1 (by decide)⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hab_ne 0 2).symm, by simp [C]⟩, ha_hit_b 0 2 (by decide)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hDa_ne 0, by simp [C]⟩,
                    let ⟨x, hx⟩ := hD_hit_a 0; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hb_inj.ne, (hDb_ne _).symm]), card_pair (hDb_ne 2).symm] at h3; exact h3
          · have hsub : ({b 0, b 2, D} : Finset Block13) ⊆ (C.erase (a 1)).filter fun Y => (a 1 ∩ Y).Nonempty :=
              insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hab_ne 1 0).symm, by simp [C]⟩, ha_hit_b 1 0 (by decide)⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hab_ne 1 2).symm, by simp [C]⟩, ha_hit_b 1 2 (by decide)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hDa_ne 1, by simp [C]⟩,
                    let ⟨x, hx⟩ := hD_hit_a 1; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hb_inj.ne, (hDb_ne _).symm]), card_pair (hDb_ne 2).symm] at h3; exact h3
          · have hsub : ({b 0, b 1, D} : Finset Block13) ⊆ (C.erase (a 2)).filter fun Y => (a 2 ∩ Y).Nonempty :=
              insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hab_ne 2 0).symm, by simp [C]⟩, ha_hit_b 2 0 (by decide)⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hab_ne 2 1).symm, by simp [C]⟩, ha_hit_b 2 1 (by decide)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hDa_ne 2, by simp [C]⟩,
                    let ⟨x, hx⟩ := hD_hit_a 2; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hb_inj.ne, (hDb_ne _).symm]), card_pair (hDb_ne 1).symm] at h3; exact h3
          · have hsub : ({a 0, a 1, a 2} : Finset Block13) ⊆ (C.erase X).filter fun Y => (X ∩ Y).Nonempty :=
              insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hDa_ne 0).symm, by simp [C]⟩, hD_hit_a 0⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨(hDa_ne 1).symm, by simp [C]⟩, hD_hit_a 1⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨(hDa_ne 2).symm, by simp [C]⟩, hD_hit_a 2⟩)))
            have h3 := card_le_card hsub
            rw [card_insert_of_notMem (by simp [ha_inj.ne]), card_pair (ha_inj.ne (by decide))] at h3; exact h3
        -- For every B0 ∈ C0, ((C.erase B0).filter (hits B0)) ⊆ (C0.erase B0) ∪ Hits, so 3 <= (C0.card - 1) + Hits.card => C0.card >= 3!
        have hC0_3 : C0.card = 3 := by
          have hsub : (C.erase B0).filter (fun Y => (B0 ∩ Y).Nonempty) ⊆ (C0.erase B0) ∪ Hits := fun Y hY => by
            by_cases hYC0 : Y ∈ C0
            · exact mem_union_left _ (mem_erase.mpr ⟨ne_of_mem_erase (mem_filter.mp hY).1, hYC0⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp hY).1, hYC0⟩,
                ⟨B0, hB0, let ⟨x, hx⟩ := (mem_filter.mp hY).2; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩)
          have hle := (hdeg3 B0 (mem_filter.mp hB0).1).trans ((card_le_card hsub).trans (card_union_le _ _))
          rw [card_erase_of_mem hB0] at hle
          have h3 := (hclique_struct v0).1; dsimp only [C0] at hle ⊢; omega
        -- Since C0.card = 3, by hclique_struct D ∉ C0 and >= 2 of {b 0, b 1, b 2} are in C0!
        -- Every b_i has 4 neighbors in C, at most 2 in C0, so >= 2 in Hits, contradicting hHits_le1!
        have h2b := (hclique_struct v0).2.2 hC0_3
        obtain ⟨X, hX⟩ := card_pos.mp (by dsimp only [C0] at h2b ⊢; omega : 0 < (C0 ∩ {b 0, b 1, b 2}).card)
        have hXC0 := (mem_inter.mp hX).1; have hXb := (mem_inter.mp hX).2
        simp only [mem_insert, mem_singleton] at hXb
        have hdeg4 : ∀ i : Fin 3, b i ∈ C0 → 4 ≤ ((C.erase (b i)).filter fun Y => (b i ∩ Y).Nonempty).card := fun i _ => by
          let j : Fin 3 := i + 1; let l : Fin 3 := i + 2
          have hij : i ≠ j := by dsimp only [j]; fin_cases i <;> decide
          have hil : i ≠ l := by dsimp only [l]; fin_cases i <;> decide
          have hjl : j ≠ l := by dsimp only [j, l]; fin_cases i <;> decide
          have hmb : ∀ r : Fin 3, b r ∈ C := fun r => by fin_cases r <;> simp [C]
          have hma : ∀ r : Fin 3, a r ∈ C := fun r => by fin_cases r <;> simp [C]
          have hsub : ({b j, b l, a j, a l} : Finset Block13) ⊆ (C.erase (b i)).filter fun Y => (b i ∩ Y).Nonempty :=
            insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne hij.symm, hmb j⟩, hb_int i j hij⟩)
              (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hb_inj.ne hil.symm, hmb l⟩, hb_int i l hil⟩)
                (insert_subset (mem_filter.mpr ⟨mem_erase.mpr ⟨hab_ne j i, hma j⟩,
                  let ⟨x, hx⟩ := ha_hit_b j i hij.symm; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_erase.mpr ⟨hab_ne l i, hma l⟩,
                    let ⟨x, hx⟩ := ha_hit_b l i hil.symm; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩))))
          have h4 := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hb_inj.ne hjl, (hab_ne _ _).symm]),
              card_insert_of_notMem (by simp [(hab_ne _ _).symm]), card_pair (ha_inj.ne hjl)] at h4; exact h4
        have hbi_hit : ∀ i : Fin 3, b i ∈ C0 → False := fun i hbi => by
          have hsub : (C.erase (b i)).filter (fun Y => (b i ∩ Y).Nonempty) ⊆ (C0.erase (b i)) ∪ Hits := fun Y hY => by
            by_cases hYC0 : Y ∈ C0
            · exact mem_union_left _ (mem_erase.mpr ⟨ne_of_mem_erase (mem_filter.mp hY).1, hYC0⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp hY).1, hYC0⟩,
                ⟨b i, hbi, let ⟨x, hx⟩ := (mem_filter.mp hY).2; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩⟩⟩)
          have hle := (hdeg4 i hbi).trans ((card_le_card hsub).trans (card_union_le _ _))
          rw [card_erase_of_mem hbi, hC0_3] at hle; omega
        rcases hXb with rfl | rfl | rfl
        · exact hbi_hit 0 hXC0
        · exact hbi_hit 1 hXC0
        · exact hbi_hit 2 hXC0
      · -- C0 = ∅! All 7 blocks of C avoid v0 and live in P0 x P1 x P2 (|P_r| = 3)!
        rw [not_nonempty_iff_eq_empty] at hC0ne
        have hv0_nC : ∀ B ∈ C, v0 ∉ B := fun B hBC h => by
          have : B ∈ C0 := mem_filter.mpr ⟨hBC, h⟩; rw [hC0ne] at this; exact notMem_empty B this
        let P : Fin 3 → Block13 := fun r => match r.1 with | 0 => k0.erase v0 | 1 => k1.erase v0 | _ => k2.erase v0
        have hP_card : ∀ r : Fin 3, (P r).card = 3 := fun r => by
          fin_cases r <;> simp only [P]
          · rw [card_erase_of_mem hv0_0, hK_all4 k0 hk0K]
          · rw [card_erase_of_mem hv0_1, hK_all4 k1 hk1K]
          · rw [card_erase_of_mem hv0_2, hK_all4 k2 hk2K]
        have hP_disj : ∀ r s : Fin 3, r ≠ s → Disjoint (P r) (P s) := fun r s hrs => by
          refine disjoint_left.mpr fun x hxr hxs => ?_
          have hpair_bad : ∀ (ka kb : Block13), ka ∈ K → kb ∈ K → ka ≠ kb → v0 ∈ ka → v0 ∈ kb → x ∈ ka.erase v0 → x ∈ kb.erase v0 → False :=
            fun ka kb hka hkb hne hvka hvkb hxa hxb => by
              have h2c : 2 ≤ (ka ∩ kb).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvka, hvkb⟩)))
                rw [card_pair (mem_erase.mp hxa).1] at this; exact this
              have := hlin ka (mem_filter.mp (hKL hka)).1 kb (mem_filter.mp (hKL hkb)).1 hne; omega
          fin_cases r <;> fin_cases s <;> simp only [P] at hxr hxs
          all_goals first
            | exact absurd rfl hrs
            | exact hpair_bad k0 k1 hk0K hk1K hk01 hv0_0 hv0_1 hxr hxs
            | exact hpair_bad k0 k2 hk0K hk2K hk02 hv0_0 hv0_2 hxr hxs
            | exact hpair_bad k1 k0 hk1K hk0K hk01.symm hv0_1 hv0_0 hxr hxs
            | exact hpair_bad k1 k2 hk1K hk2K hk12 hv0_1 hv0_2 hxr hxs
            | exact hpair_bad k2 k0 hk2K hk0K hk02.symm hv0_2 hv0_0 hxr hxs
            | exact hpair_bad k2 k1 hk2K hk1K hk12.symm hv0_2 hv0_1 hxr hxs
        have hhitP : ∀ (r : Fin 3) (B : Block13), B ∈ C → ∃ x ∈ P r, x ∈ B := fun r B hBC => by
          fin_cases r <;> simp only [P]
          · obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
            exact ⟨x, mem_erase.mpr ⟨fun h => hv0_nC B hBC (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
          · obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
            exact ⟨x, mem_erase.mpr ⟨fun h => hv0_nC B hBC (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
          · obtain ⟨x, hx⟩ := hKhit k2 hk2K B hBC
            exact ⟨x, mem_erase.mpr ⟨fun h => hv0_nC B hBC (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩, (mem_inter.mp hx).2⟩
        let coord (r : Fin 3) (B : Block13) (hBC : B ∈ C) : Fin 13 := (hhitP r B hBC).choose
        have hcoord_P : ∀ r B (hBC : B ∈ C), coord r B hBC ∈ P r := fun r B hBC => (hhitP r B hBC).choose_spec.1
        have hcoord_B : ∀ r B (hBC : B ∈ C), coord r B hBC ∈ B := fun r B hBC => (hhitP r B hBC).choose_spec.2
        have hcoord_ne : ∀ r s B (hBC : B ∈ C), r ≠ s → coord r B hBC ≠ coord s B hBC := fun r s B hBC hrs h =>
          disjoint_left.mp (hP_disj r s hrs) (hcoord_P r B hBC) (h ▸ hcoord_P s B hBC)
        -- Every B ∈ C with B.card = 3 equals {coord 0 B, coord 1 B, coord 2 B}!
        have hB3_eq : ∀ B (hBC : B ∈ C), B.card = 3 → B = {coord 0 B hBC, coord 1 B hBC, coord 2 B hBC} := fun B hBC h3 =>
          (eq_of_subset_of_card_le
            (insert_subset (hcoord_B 0 B hBC) (insert_subset (hcoord_B 1 B hBC) (singleton_subset_iff.mpr (hcoord_B 2 B hBC))))
            (by rw [card_insert_of_notMem (by simp [hcoord_ne 0 1 B hBC (by decide), hcoord_ne 0 2 B hBC (by decide)]),
                    card_pair (hcoord_ne 1 2 B hBC (by decide)), h3])).symm
        -- Since at most ONE block of C has card = 4, ANY two distinct intersecting blocks B1, B2 ∈ C share a coordinate!
        have hinter_coord : ∀ B1 (h1 : B1 ∈ C) B2 (h2 : B2 ∈ C), B1 ≠ B2 → (B1 ∩ B2).Nonempty →
            ∃ r : Fin 3, coord r B1 h1 = coord r B2 h2 := by
          intro B1 h1 B2 h2 hne ⟨x, hx⟩
          have h13_or_23 : B1.card = 3 ∨ B2.card = 3 := by
            by_contra hno; push Not at hno
            have hB1_4 : B1.card = 4 := by have := (mem_filter.mp (hCL h1)).2; have := hb4 B1 (mem_filter.mp (hCL h1)).1; omega
            have hB2_4 : B2.card = 4 := by have := (mem_filter.mp (hCL h2)).2; have := hb4 B2 (mem_filter.mp (hCL h2)).1; omega
            have hsub : ({B1, B2} : Finset Block13) ⊆ C.filter fun B => B.card = 4 :=
              insert_subset (mem_filter.mpr ⟨h1, hB1_4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2, hB2_4⟩))
            have := (card_le_card hsub).trans hC4_le1; rw [card_pair hne] at this; omega
          have hmem_coord : ∀ (X : Block13) (hX : X ∈ C) (r : Fin 3), coord r X hX = x → ∀ (Y : Block13) (hY : Y ∈ C), x ∈ Y → coord r Y hY = x := by
            intro X hX r hrx Y hY hxY
            by_contra hne'
            have hkr_bad : ∀ k ∈ K, coord r Y hY ∈ k → x ∈ k → False := fun k hk h1k h2k => by
              have h2c : 2 ≤ (Y ∩ k).card := by
                have := card_le_card (insert_subset (mem_inter.mpr ⟨hcoord_B r Y hY, h1k⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxY, h2k⟩)))
                rw [card_pair hne'] at this; exact this
              have := hlin Y (mem_filter.mp (hCL hY)).1 k (mem_filter.mp (hKL hk)).1 (hKneC k hk Y hY).symm; omega
            have h1P := hcoord_P r Y hY; have h2P : x ∈ P r := hrx ▸ hcoord_P r X hX
            fin_cases r <;> simp only [P] at h1P h2P
            · exact hkr_bad k0 hk0K (mem_erase.mp h1P).2 (mem_erase.mp h2P).2
            · exact hkr_bad k1 hk1K (mem_erase.mp h1P).2 (mem_erase.mp h2P).2
            · exact hkr_bad k2 hk2K (mem_erase.mp h1P).2 (mem_erase.mp h2P).2
          rcases h13_or_23 with h3 | h3
          · have hx1 := (mem_inter.mp hx).1; rw [hB3_eq B1 h1 h3] at hx1
            simp only [mem_insert, mem_singleton] at hx1
            rcases hx1 with rfl | rfl | rfl
            · exact ⟨0, (hmem_coord B1 h1 0 rfl B2 h2 (mem_inter.mp hx).2).symm⟩
            · exact ⟨1, (hmem_coord B1 h1 1 rfl B2 h2 (mem_inter.mp hx).2).symm⟩
            · exact ⟨2, (hmem_coord B1 h1 2 rfl B2 h2 (mem_inter.mp hx).2).symm⟩
          · have hx2 := (mem_inter.mp hx).2; rw [hB3_eq B2 h2 h3] at hx2
            simp only [mem_insert, mem_singleton] at hx2
            rcases hx2 with rfl | rfl | rfl
            · exact ⟨0, hmem_coord B2 h2 0 rfl B1 h1 (mem_inter.mp hx).1⟩
            · exact ⟨1, hmem_coord B2 h2 1 rfl B1 h1 (mem_inter.mp hx).1⟩
            · exact ⟨2, hmem_coord B2 h2 2 rfl B1 h1 (mem_inter.mp hx).1⟩
        have hmemC_a : ∀ i : Fin 3, a i ∈ C := fun i => by fin_cases i <;> simp [C]
        have hmemC_b : ∀ i : Fin 3, b i ∈ C := fun i => by fin_cases i <;> simp [C]
        have hDC : D ∈ C := by simp [C]
        -- In each coord r, {coord r (a 0), coord r (a 1), coord r (a 2)} = P r!
        have hP_eq_a : ∀ r : Fin 3, P r = {coord r (a 0) (hmemC_a 0), coord r (a 1) (hmemC_a 1), coord r (a 2) (hmemC_a 2)} := fun r => by
          have ha_cne : ∀ i j : Fin 3, i ≠ j → coord r (a i) (hmemC_a i) ≠ coord r (a j) (hmemC_a j) := fun i j hij h =>
            disjoint_left.mp (ha_disj i j hij) (hcoord_B r (a i) (hmemC_a i)) (h ▸ hcoord_B r (a j) (hmemC_a j))
          exact (eq_of_subset_of_card_le
            (insert_subset (hcoord_P r (a 0) (hmemC_a 0)) (insert_subset (hcoord_P r (a 1) (hmemC_a 1))
              (singleton_subset_iff.mpr (hcoord_P r (a 2) (hmemC_a 2)))))
            (by rw [card_insert_of_notMem (by simp [ha_cne 0 1 (by decide), ha_cne 0 2 (by decide)]),
                    card_pair (ha_cne 1 2 (by decide)), hP_card r])).symm
        -- D hits a 0, a 1, a 2 at 3 distinct coordinates r0, r1, r2!
        obtain ⟨r0, hr0⟩ := hinter_coord D hDC (a 0) (hmemC_a 0) (hDa_ne 0) (hD_hit_a 0)
        obtain ⟨r1, hr1⟩ := hinter_coord D hDC (a 1) (hmemC_a 1) (hDa_ne 1) (hD_hit_a 1)
        obtain ⟨r2, hr2⟩ := hinter_coord D hDC (a 2) (hmemC_a 2) (hDa_ne 2) (hD_hit_a 2)
        have hr01 : r0 ≠ r1 := fun h => by
          subst h; exact disjoint_left.mp (ha_disj 0 1 (by decide)) (hcoord_B r0 (a 0) (hmemC_a 0)) ((hr0.symm.trans hr1) ▸ hcoord_B r0 (a 1) (hmemC_a 1))
        have hr02 : r0 ≠ r2 := fun h => by
          subst h; exact disjoint_left.mp (ha_disj 0 2 (by decide)) (hcoord_B r0 (a 0) (hmemC_a 0)) ((hr0.symm.trans hr2) ▸ hcoord_B r0 (a 2) (hmemC_a 2))
        have hr12 : r1 ≠ r2 := fun h => by
          subst h; exact disjoint_left.mp (ha_disj 1 2 (by decide)) (hcoord_B r1 (a 1) (hmemC_a 1)) ((hr1.symm.trans hr2) ▸ hcoord_B r1 (a 2) (hmemC_a 2))
        -- Now look at b 0: disjoint from a 0 and D!
        have hb0_r1 : coord r1 (b 0) (hmemC_b 0) = coord r1 (a 2) (hmemC_a 2) := by
          have hm := hcoord_P r1 (b 0) (hmemC_b 0); rw [hP_eq_a r1] at hm
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd (hcoord_B r1 (b 0) (hmemC_b 0)) (by rw [h]; exact disjoint_left.mp (ha_disj_b 0) (hcoord_B r1 (a 0) (hmemC_a 0)))
          · exact absurd ((h.trans hr1.symm) ▸ hcoord_B r1 (b 0) (hmemC_b 0)) (disjoint_left.mp (hD_disj_b 0) (hcoord_B r1 D hDC)) |> False.elim
          · exact h
        have hb0_r2 : coord r2 (b 0) (hmemC_b 0) = coord r2 (a 1) (hmemC_a 1) := by
          have hm := hcoord_P r2 (b 0) (hmemC_b 0); rw [hP_eq_a r2] at hm
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact absurd (hcoord_B r2 (b 0) (hmemC_b 0)) (by rw [h]; exact disjoint_left.mp (ha_disj_b 0) (hcoord_B r2 (a 0) (hmemC_a 0)))
          · exact h
          · exact absurd ((h.trans hr2.symm) ▸ hcoord_B r2 (b 0) (hmemC_b 0)) (disjoint_left.mp (hD_disj_b 0) (hcoord_B r2 D hDC)) |> False.elim
        have hm0 := hcoord_P r0 (b 0) (hmemC_b 0); rw [hP_eq_a r0] at hm0
        simp only [mem_insert, mem_singleton] at hm0
        rcases hm0 with h | h | h
        · exact disjoint_left.mp (ha_disj_b 0) (hcoord_B r0 (a 0) (hmemC_a 0)) (h ▸ hcoord_B r0 (b 0) (hmemC_b 0))
        · -- b 0 and a 1 share BOTH coord r0 AND coord r2!
          have h2c : 2 ≤ (b 0 ∩ a 1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hcoord_B r0 (b 0) (hmemC_b 0), h ▸ hcoord_B r0 (a 1) (hmemC_a 1)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcoord_B r2 (b 0) (hmemC_b 0), hb0_r2 ▸ hcoord_B r2 (a 1) (hmemC_a 1)⟩)))
            rw [card_pair (hcoord_ne r0 r2 (b 0) (hmemC_b 0) hr02)] at this; exact this
          have := hlin (b 0) (mem_filter.mp (hbL 0)).1 (a 1) (mem_filter.mp (haL 1)).1 (hab_ne 1 0).symm; omega
        · -- b 0 and a 2 share BOTH coord r0 AND coord r1!
          have h2c : 2 ≤ (b 0 ∩ a 2).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hcoord_B r0 (b 0) (hmemC_b 0), h ▸ hcoord_B r0 (a 2) (hmemC_a 2)⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcoord_B r1 (b 0) (hmemC_b 0), hb0_r1 ▸ hcoord_B r1 (a 2) (hmemC_a 2)⟩)))
            rw [card_pair (hcoord_ne r0 r1 (b 0) (hmemC_b 0) hr01)] at this; exact this
          have := hlin (b 0) (mem_filter.mp (hbL 0)).1 (a 2) (mem_filter.mp (haL 2)).1 (hab_ne 2 0).symm; omega
    · -- SUBCASE K={4,4,4} TRIANGLE! Normalize K = {k0, k1, k2} + D via exists_perm_of_9 -> no_K6DI2_norm_tri444!
      obtain ⟨w1, hw1⟩ := hKint k1 hk1K k2 hk2K hk12
      obtain ⟨w2, hw2⟩ := hKint k2 hk2K k0 hk0K hk02.symm
      -- Triangle intersections: v0 ∈ k0 ∩ k1, w1 ∈ k1 ∩ k2, w2 ∈ k2 ∩ k0 (all 3 distinct!)
      have hv0w1 : v0 ≠ w1 := fun h => hv0_2 (h ▸ (mem_inter.mp hw1).2)
      have hv0w2 : v0 ≠ w2 := fun h => hv0_2 (h ▸ (mem_inter.mp hw2).1)
      have hw1w2 : w1 ≠ w2 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hv0_0, hv0_1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ (mem_inter.mp hw2).2, (mem_inter.mp hw1).1⟩)))
          rw [card_pair hv0w1] at this; exact this
        have := hlin k0 hk0L k1 hk1L hk01; omega
      -- Normalize so that if D contains any of {v0, w1, w2}, that vertex is labeled 0!
      have htri_sym : ∀ (ka kb kc : Block13) (hka : ka ∈ K) (hkb : kb ∈ K) (hkc : kc ∈ K),
          ka ≠ kb → ka ≠ kc → kb ≠ kc →
          ∀ (p0 p1 p2 : Fin 13), p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
          p0 ∈ ka → p0 ∈ kc → p1 ∈ ka → p1 ∈ kb → p2 ∈ kb → p2 ∈ kc →
          (p1 ∉ D ∧ p2 ∉ D) → False := by
        intro ka kb kc hka hkb hkc hkab hkac hkbc p0 p1 p2 hp01 hp02 hp12 hp0a hp0c hp1a hp1b hp2b hp2c ⟨hp1nD, hp2nD⟩
        have hkaL := (mem_filter.mp (hKL hka)).1
        have hkbL := (mem_filter.mp (hKL hkb)).1
        have hkcL := (mem_filter.mp (hKL hkc)).1
        have hp0nb : p0 ∉ kb := fun h => by
          have h2c : 2 ≤ (ka ∩ kb).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hp0a, h⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1a, hp1b⟩)))
            rw [card_pair hp01] at this; exact this
          have := hlin ka hkaL kb hkbL hkab; omega
        have hp1nc : p1 ∉ kc := fun h => by
          have h2c : 2 ≤ (ka ∩ kc).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hp0a, hp0c⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1a, h⟩)))
            rw [card_pair hp01] at this; exact this
          have := hlin ka hkaL kc hkcL hkac; omega
        have hp2na : p2 ∉ ka := fun h => by
          have h2c : 2 ≤ (ka ∩ kb).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hp1a, hp1b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hp2b⟩)))
            rw [card_pair hp12] at this; exact this
          have := hlin ka hkaL kb hkbL hkab; omega
        -- Extract pairs {p3,p4} = ka\{p0,p1}, {p5,p6} = kb\{p1,p2}, {p7,p8} = kc\{p2,p0} aligned to D!
        have hka2 : ((ka.erase p0).erase p1).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hp01.symm, hp1a⟩), card_erase_of_mem hp0a, hK_all4 ka hka]
        have hkb2 : ((kb.erase p1).erase p2).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hp12.symm, hp2b⟩), card_erase_of_mem hp1b, hK_all4 kb hkb]
        have hkc2 : ((kc.erase p2).erase p0).card = 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hp02, hp0c⟩), card_erase_of_mem hp2c, hK_all4 kc hkc]
        -- Helper to order a 2-element finset so that any element in D comes first!
        have hord2 : ∀ (S : Block13), S.card = 2 → ∃ x y, x ≠ y ∧ S = {x, y} ∧ (y ∈ D → x ∈ D) := fun S hS2 => by
          obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hS2
          by_cases hxD : x ∈ D
          · exact ⟨x, y, hxy, rfl, fun _ => hxD⟩
          · by_cases hyD : y ∈ D
            · exact ⟨y, x, hxy.symm, by ext z; simp [or_comm], fun _ => hyD⟩
            · exact ⟨x, y, hxy, rfl, fun h => absurd h hyD⟩
        obtain ⟨p3, p4, hp34, hka_rem, hp3D⟩ := hord2 _ hka2
        obtain ⟨p5, p6, hp56, hkb_rem, hp5D⟩ := hord2 _ hkb2
        obtain ⟨p7, p8, hp78, hkc_rem, hp7D⟩ := hord2 _ hkc2
        have hp3_mem : p3 ∈ (ka.erase p0).erase p1 := hka_rem ▸ mem_insert_self _ _
        have hp4_mem : p4 ∈ (ka.erase p0).erase p1 := hka_rem ▸ mem_insert_of_mem (mem_singleton_self _)
        have hp5_mem : p5 ∈ (kb.erase p1).erase p2 := hkb_rem ▸ mem_insert_self _ _
        have hp6_mem : p6 ∈ (kb.erase p1).erase p2 := hkb_rem ▸ mem_insert_of_mem (mem_singleton_self _)
        have hp7_mem : p7 ∈ (kc.erase p2).erase p0 := hkc_rem ▸ mem_insert_self _ _
        have hp8_mem : p8 ∈ (kc.erase p2).erase p0 := hkc_rem ▸ mem_insert_of_mem (mem_singleton_self _)
        have hka_eq : ka = {p0, p1, p3, p4} := (eq_of_subset_of_card_le
          (insert_subset hp0a (insert_subset hp1a (insert_subset (mem_of_mem_erase (mem_of_mem_erase hp3_mem))
            (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hp4_mem))))))
          (by rw [card_insert_of_notMem (by simp [hp01, (ne_of_mem_erase (mem_of_mem_erase hp3_mem)).symm, (ne_of_mem_erase (mem_of_mem_erase hp4_mem)).symm]),
                  card_insert_of_notMem (by simp [(ne_of_mem_erase hp3_mem).symm, (ne_of_mem_erase hp4_mem).symm]),
                  card_pair hp34, hK_all4 ka hka])).symm
        have hkb_eq : kb = {p1, p2, p5, p6} := (eq_of_subset_of_card_le
          (insert_subset hp1b (insert_subset hp2b (insert_subset (mem_of_mem_erase (mem_of_mem_erase hp5_mem))
            (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hp6_mem))))))
          (by rw [card_insert_of_notMem (by simp [hp12, (ne_of_mem_erase (mem_of_mem_erase hp5_mem)).symm, (ne_of_mem_erase (mem_of_mem_erase hp6_mem)).symm]),
                  card_insert_of_notMem (by simp [(ne_of_mem_erase hp5_mem).symm, (ne_of_mem_erase hp6_mem).symm]),
                  card_pair hp56, hK_all4 kb hkb])).symm
        have hkc_eq : kc = {p2, p0, p7, p8} := (eq_of_subset_of_card_le
          (insert_subset hp2c (insert_subset hp0c (insert_subset (mem_of_mem_erase (mem_of_mem_erase hp7_mem))
            (singleton_subset_iff.mpr (mem_of_mem_erase (mem_of_mem_erase hp8_mem))))))
          (by rw [card_insert_of_notMem (by simp [hp02.symm, (ne_of_mem_erase (mem_of_mem_erase hp7_mem)).symm, (ne_of_mem_erase (mem_of_mem_erase hp8_mem)).symm]),
                  card_insert_of_notMem (by simp [(ne_of_mem_erase hp7_mem).symm, (ne_of_mem_erase hp8_mem).symm]),
                  card_pair hp78, hK_all4 kc hkc])).symm
        -- All 9 vertices p0..p8 are pairwise distinct!
        let v9 : Fin 9 → Fin 13 := fun i => match i.1 with
          | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | 6 => p6 | 7 => p7 | _ => p8
        have hv9_inj : Function.Injective v9 := by
          have hdisj_ab : ∀ x ∈ (ka.erase p0).erase p1, x ∉ kb := fun x hx hxb => by
            have h2c : 2 ≤ (ka ∩ kb).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hx), hxb⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1a, hp1b⟩)))
              rw [card_pair (ne_of_mem_erase hx)] at this; exact this
            have := hlin ka hkaL kb hkbL hkab; omega
          have hdisj_ac : ∀ x ∈ (ka.erase p0).erase p1, x ∉ kc := fun x hx hxc => by
            have h2c : 2 ≤ (ka ∩ kc).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hx), hxc⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp0a, hp0c⟩)))
              rw [card_pair (ne_of_mem_erase (mem_of_mem_erase hx))] at this; exact this
            have := hlin ka hkaL kc hkcL hkac; omega
          have hdisj_bc : ∀ x ∈ (kb.erase p1).erase p2, x ∉ kc := fun x hx hxc => by
            have h2c : 2 ≤ (kb ∩ kc).card := by
              have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hx), hxc⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2b, hp2c⟩)))
              rw [card_pair (ne_of_mem_erase hx)] at this; exact this
            have := hlin kb hkbL kc hkcL hkbc; omega
          have h3ne0 := ne_of_mem_erase (mem_of_mem_erase hp3_mem); have h3ne1 := ne_of_mem_erase hp3_mem
          have h4ne0 := ne_of_mem_erase (mem_of_mem_erase hp4_mem); have h4ne1 := ne_of_mem_erase hp4_mem
          have h5ne1 := ne_of_mem_erase (mem_of_mem_erase hp5_mem); have h5ne2 := ne_of_mem_erase hp5_mem
          have h6ne1 := ne_of_mem_erase (mem_of_mem_erase hp6_mem); have h6ne2 := ne_of_mem_erase hp6_mem
          have h7ne2 := ne_of_mem_erase (mem_of_mem_erase hp7_mem); have h7ne0 := ne_of_mem_erase hp7_mem
          have h8ne2 := ne_of_mem_erase (mem_of_mem_erase hp8_mem); have h8ne0 := ne_of_mem_erase hp8_mem
          have h5b := mem_of_mem_erase (mem_of_mem_erase hp5_mem); have h6b := mem_of_mem_erase (mem_of_mem_erase hp6_mem)
          have h7c := mem_of_mem_erase (mem_of_mem_erase hp7_mem); have h8c := mem_of_mem_erase (mem_of_mem_erase hp8_mem)
          let L9 : List (Fin 13) := [p0, p1, p2, p3, p4, p5, p6, p7, p8]
          have hL9_len : L9.length = 9 := rfl
          have hL9_eq : ∀ i : Fin 9, v9 i = L9[i.1]'(by omega) := fun i => by fin_cases i <;> rfl
          have hnd9 : L9.Nodup := by
            simp only [L9, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
            refine ⟨⟨hp01, hp02, h3ne0.symm, h4ne0.symm, fun h => hp0nb (h ▸ h5b), fun h => hp0nb (h ▸ h6b), h7ne0.symm, h8ne0.symm⟩,
              ⟨hp12, h3ne1.symm, h4ne1.symm, h5ne1.symm, h6ne1.symm, fun h => hp1nc (h ▸ h7c), fun h => hp1nc (h ▸ h8c)⟩,
              ⟨fun h => hdisj_ab _ hp3_mem (h ▸ hp2b), fun h => hdisj_ab _ hp4_mem (h ▸ hp2b), h5ne2.symm, h6ne2.symm, h7ne2.symm, h8ne2.symm⟩,
              ⟨hp34, fun h => hdisj_ab _ hp3_mem (h ▸ h5b), fun h => hdisj_ab _ hp3_mem (h ▸ h6b), fun h => hdisj_ac _ hp3_mem (h ▸ h7c), fun h => hdisj_ac _ hp3_mem (h ▸ h8c)⟩,
              ⟨fun h => hdisj_ab _ hp4_mem (h ▸ h5b), fun h => hdisj_ab _ hp4_mem (h ▸ h6b), fun h => hdisj_ac _ hp4_mem (h ▸ h7c), fun h => hdisj_ac _ hp4_mem (h ▸ h8c)⟩,
              ⟨hp56, fun h => hdisj_bc _ hp5_mem (h ▸ h7c), fun h => hdisj_bc _ hp5_mem (h ▸ h8c)⟩,
              ⟨fun h => hdisj_bc _ hp6_mem (h ▸ h7c), fun h => hdisj_bc _ hp6_mem (h ▸ h8c)⟩,
              ⟨hp78, not_false⟩⟩
          intro i j hij
          rw [hL9_eq i, hL9_eq j] at hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd9).mp hij)
        let S_rem := Finset.univ \ Finset.univ.image v9
        let DR := D ∩ S_rem
        obtain ⟨σ, hσ9, hσR⟩ := exists_perm_of_9 v9 hv9_inj S_rem rfl DR.toList
          (fun x hx => (mem_inter.mp (Finset.mem_toList.mp hx)).2) (Finset.nodup_toList _)
        -- Pull back every block via σ.symm!
        let pull (S : Block13) : Block13 := S.image σ.symm
        have hpull_card : ∀ S, (pull S).card = S.card := fun S => card_image_of_injective S σ.symm.injective
        have hpull_inter : ∀ S T, pull S ∩ pull T = pull (S ∩ T) := fun S T => (image_inter S T σ.symm.injective).symm
        have hpull_disj : ∀ S T, Disjoint S T → Disjoint (pull S) (pull T) := fun S T h =>
          disjoint_left.mpr fun x h1 h2 => by
            obtain ⟨y1, hy1, rfl⟩ := mem_image.mp h1; obtain ⟨y2, hy2, heq⟩ := mem_image.mp h2
            exact disjoint_left.mp h hy1 (σ.symm.injective heq ▸ hy2)
        have hpull_v : ∀ i : Fin 9, σ.symm (v9 i) = ⟨i.1, by omega⟩ := fun i => by
          rw [← hσ9 i]; exact σ.symm_apply_apply _
        have hka_n : pull ka = {0, 1, 3, 4} := by
          dsimp only [pull]; rw [hka_eq, image_insert, image_insert, image_insert, image_singleton]
          exact congrArg₂ insert (hpull_v 0) (congrArg₂ insert (hpull_v 1) (congrArg₂ insert (hpull_v 3) (congrArg singleton (hpull_v 4))))
        have hkb_n : pull kb = {1, 2, 5, 6} := by
          dsimp only [pull]; rw [hkb_eq, image_insert, image_insert, image_insert, image_singleton]
          exact congrArg₂ insert (hpull_v 1) (congrArg₂ insert (hpull_v 2) (congrArg₂ insert (hpull_v 5) (congrArg singleton (hpull_v 6))))
        have hkc_n : pull kc = {2, 0, 7, 8} := by
          dsimp only [pull]; rw [hkc_eq, image_insert, image_insert, image_insert, image_singleton]
          exact congrArg₂ insert (hpull_v 2) (congrArg₂ insert (hpull_v 0) (congrArg₂ insert (hpull_v 7) (congrArg singleton (hpull_v 8))))
        have hhit_one : ∀ (X : Block13), X ∈ L → ∀ (Y : Block13), Y ∈ L → X ≠ Y → (X ∩ Y).Nonempty → (pull X ∩ pull Y).card = 1 :=
          fun X hXL Y hYL hne hne' => by
            rw [hpull_inter, hpull_card]
            have h1 := card_pos.mpr hne'; have h2 := hlin X hXL Y hYL hne; omega
        -- Determine pull D ∈ {{0,5,9}, {0,5,9,10}, {3,5,7}, {3,5,7,9}}!
        have hD_k0 := hhit_one D (mem_filter.mp hDL).1 ka hkaL (hK_ne_D ka hka).symm (let ⟨x, hx⟩ := hK_hit_D ka hka; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)
        have hD_k1 := hhit_one D (mem_filter.mp hDL).1 kb hkbL (hK_ne_D kb hkb).symm (let ⟨x, hx⟩ := hK_hit_D kb hkb; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)
        have hD_k2 := hhit_one D (mem_filter.mp hDL).1 kc hkcL (hK_ne_D kc hkc).symm (let ⟨x, hx⟩ := hK_hit_D kc hkc; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)
        rw [hka_n] at hD_k0; rw [hkb_n] at hD_k1; rw [hkc_n] at hD_k2
        have hD_mem_pull : ∀ x, x ∈ D ↔ σ.symm x ∈ pull D := fun x =>
          ⟨fun hx => mem_image.mpr ⟨x, hx, rfl⟩, fun hx => by obtain ⟨y, hy, heq⟩ := mem_image.mp hx; exact σ.symm.injective heq ▸ hy⟩
        have hDR_eq : pull DR = pull D ∩ {9, 10, 11, 12} := by
          ext u; simp only [pull, DR, S_rem, mem_image, mem_inter, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨x, ⟨hxD, hxn⟩, rfl⟩
            refine ⟨⟨x, hxD, rfl⟩, ?_⟩
            by_contra hnot
            have hlt9 : (σ.symm x).1 < 9 := (by decide : ∀ u : Fin 13, ¬ (u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12) → u.1 < 9) (σ.symm x) hnot
            have hx_eq : x = v9 ⟨(σ.symm x).1, hlt9⟩ := by
              rw [← hσ9 ⟨(σ.symm x).1, hlt9⟩]; simp
            exact hxn ⟨⟨(σ.symm x).1, hlt9⟩, hx_eq.symm⟩
          · rintro ⟨⟨x, hxD, rfl⟩, hu9⟩
            refine ⟨x, ⟨hxD, ?_⟩, rfl⟩
            rintro ⟨i, rfl⟩
            rw [hpull_v i] at hu9
            fin_cases i <;> simp at hu9
        have hDR_prefix : ∀ (j : ℕ) (hj : j < DR.card), (⟨9 + j, by
            have hS4 : S_rem.card = 4 := by
              rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
                  card_image_of_injective _ hv9_inj, card_univ, Fintype.card_fin]
            have : DR.card ≤ S_rem.card := card_le_card inter_subset_right; omega⟩ : Fin 13) ∈ pull DR := by
          intro j hj
          have hj' : j < DR.toList.length := by rwa [Finset.length_toList]
          have hmem : DR.toList[j] ∈ DR := Finset.mem_toList.mp (List.getElem_mem hj')
          have heq := hσR j hj'
          refine mem_image.mpr ⟨DR.toList[j], hmem, ?_⟩
          rw [← heq]; exact σ.symm_apply_apply _
        have hD3 := (mem_filter.mp hDL).2; have hD4 := hb4 D (mem_filter.mp hDL).1
        have hD_cases : pull D = {0, 5, 9} ∨ pull D = {0, 5, 9, 10} ∨ pull D = {3, 5, 7} ∨ pull D = {3, 5, 7, 9} := by
          have h1n : (1 : Fin 13) ∉ pull D := fun h => hp1nD ((hD_mem_pull p1).mpr (by rwa [show σ.symm p1 = 1 from hpull_v 1]))
          have h2n : (2 : Fin 13) ∉ pull D := fun h => hp2nD ((hD_mem_pull p2).mpr (by rwa [show σ.symm p2 = 2 from hpull_v 2]))
          have h5_of_6 : (6 : Fin 13) ∈ pull D → (5 : Fin 13) ∈ pull D := fun h =>
            (hD_mem_pull p5).mp (hp5D ((hD_mem_pull p6).mpr (by rwa [show σ.symm p6 = 6 from hpull_v 6]))) |> fun h' => by rwa [show σ.symm p5 = 5 from hpull_v 5] at h'
          have h3_of_4 : (4 : Fin 13) ∈ pull D → (3 : Fin 13) ∈ pull D := fun h =>
            (hD_mem_pull p3).mp (hp3D ((hD_mem_pull p4).mpr (by rwa [show σ.symm p4 = 4 from hpull_v 4]))) |> fun h' => by rwa [show σ.symm p3 = 3 from hpull_v 3] at h'
          have h7_of_8 : (8 : Fin 13) ∈ pull D → (7 : Fin 13) ∈ pull D := fun h =>
            (hD_mem_pull p7).mp (hp7D ((hD_mem_pull p8).mpr (by rwa [show σ.symm p8 = 8 from hpull_v 8]))) |> fun h' => by rwa [show σ.symm p7 = 7 from hpull_v 7] at h'
          have h5in : (5 : Fin 13) ∈ pull D := by
            obtain ⟨y, hy⟩ := card_eq_one.mp hD_k1
            have hyD : y ∈ pull D := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
            have hyK : y ∈ ({1, 2, 5, 6} : Block13) := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
            simp only [mem_insert, mem_singleton] at hyK
            rcases hyK with rfl | rfl | rfl | rfl
            · exact absurd hyD h1n
            · exact absurd hyD h2n
            · exact hyD
            · exact h5_of_6 hyD
          have h6n : (6 : Fin 13) ∉ pull D := fun h => by
            have := card_le_one.mp hD_k1.le 5 (mem_inter.mpr ⟨h5in, by decide⟩) 6 (mem_inter.mpr ⟨h, by decide⟩); exact absurd this (by decide)
          by_cases h0in : (0 : Fin 13) ∈ pull D
          · have h3n : (3 : Fin 13) ∉ pull D := fun h => absurd (card_le_one.mp hD_k0.le 0 (mem_inter.mpr ⟨h0in, by decide⟩) 3 (mem_inter.mpr ⟨h, by decide⟩)) (by decide)
            have h4n : (4 : Fin 13) ∉ pull D := fun h => absurd (card_le_one.mp hD_k0.le 0 (mem_inter.mpr ⟨h0in, by decide⟩) 4 (mem_inter.mpr ⟨h, by decide⟩)) (by decide)
            have h7n : (7 : Fin 13) ∉ pull D := fun h => absurd (card_le_one.mp hD_k2.le 0 (mem_inter.mpr ⟨h0in, by decide⟩) 7 (mem_inter.mpr ⟨h, by decide⟩)) (by decide)
            have h8n : (8 : Fin 13) ∉ pull D := fun h => absurd (card_le_one.mp hD_k2.le 0 (mem_inter.mpr ⟨h0in, by decide⟩) 8 (mem_inter.mpr ⟨h, by decide⟩)) (by decide)
            have hun : ({0, 5} : Block13) ∪ pull DR = pull D := by
              rw [hDR_eq]; ext u; simp only [mem_union, mem_insert, mem_singleton, mem_inter]
              constructor
              · rintro ((rfl | rfl) | ⟨hu, _⟩) <;> assumption
              · intro hu; fin_cases u
                all_goals first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr rfl) | exact Or.inr ⟨hu, by decide⟩ | exact absurd hu h1n | exact absurd hu h2n | exact absurd hu h3n | exact absurd hu h4n | exact absurd hu h6n | exact absurd hu h7n | exact absurd hu h8n
            have hdisj : Disjoint ({0, 5} : Block13) (pull DR) := by
              rw [hDR_eq]; exact disjoint_left.mpr fun u h1 h2 => by
                have := (mem_inter.mp h2).2; simp only [mem_insert, mem_singleton] at h1 this
                rcases h1 with rfl | rfl <;> simp at this
            have hDRc : DR.card = D.card - 2 := by
              have hc := congrArg Finset.card hun
              rw [card_union_of_disjoint hdisj, hpull_card, hpull_card] at hc
              have : ({0, 5} : Block13).card = 2 := by decide
              omega
            by_cases hD3' : D.card = 3
            · left
              have h9m : (9 : Fin 13) ∈ pull DR := hDR_prefix 0 (by omega)
              have hDR1 : (pull DR).card = 1 := by rw [hpull_card]; omega
              have hDReq : pull DR = {9} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h9m) (by rw [card_singleton, hDR1])).symm
              rw [← hun, hDReq]; ext u; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl)|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
            · right; left
              have h9m : (9 : Fin 13) ∈ pull DR := hDR_prefix 0 (by omega)
              have h10m : (10 : Fin 13) ∈ pull DR := hDR_prefix 1 (by omega)
              have hDR2 : (pull DR).card = 2 := by rw [hpull_card]; omega
              have hDReq : pull DR = {9, 10} := (eq_of_subset_of_card_le (insert_subset h9m (singleton_subset_iff.mpr h10m))
                (by rw [card_pair (by decide), hDR2])).symm
              rw [← hun, hDReq]; ext u; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl)|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
          · have h3in : (3 : Fin 13) ∈ pull D := by
              obtain ⟨y, hy⟩ := card_eq_one.mp hD_k0
              have hyD := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
              have hyK := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
              simp only [mem_insert, mem_singleton] at hyK
              rcases hyK with rfl | rfl | rfl | rfl
              · exact absurd hyD h0in
              · exact absurd hyD h1n
              · exact hyD
              · exact h3_of_4 hyD
            have h4n : (4 : Fin 13) ∉ pull D := fun h => absurd (card_le_one.mp hD_k0.le 3 (mem_inter.mpr ⟨h3in, by decide⟩) 4 (mem_inter.mpr ⟨h, by decide⟩)) (by decide)
            have h7in : (7 : Fin 13) ∈ pull D := by
              obtain ⟨y, hy⟩ := card_eq_one.mp hD_k2
              have hyD := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
              have hyK := (mem_inter.mp (hy ▸ mem_singleton_self y)).2
              simp only [mem_insert, mem_singleton] at hyK
              rcases hyK with rfl | rfl | rfl | rfl
              · exact absurd hyD h2n
              · exact absurd hyD h0in
              · exact hyD
              · exact h7_of_8 hyD
            have h8n : (8 : Fin 13) ∉ pull D := fun h => absurd (card_le_one.mp hD_k2.le 7 (mem_inter.mpr ⟨h7in, by decide⟩) 8 (mem_inter.mpr ⟨h, by decide⟩)) (by decide)
            have hun : ({3, 5, 7} : Block13) ∪ pull DR = pull D := by
              rw [hDR_eq]; ext u; simp only [mem_union, mem_insert, mem_singleton, mem_inter]
              constructor
              · rintro ((rfl | rfl | rfl) | ⟨hu, _⟩) <;> assumption
              · intro hu; fin_cases u
                all_goals first | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr (Or.inl rfl)) | exact Or.inl (Or.inr (Or.inr rfl)) | exact Or.inr ⟨hu, by decide⟩ | exact absurd hu h0in | exact absurd hu h1n | exact absurd hu h2n | exact absurd hu h4n | exact absurd hu h6n | exact absurd hu h8n
            have hdisj : Disjoint ({3, 5, 7} : Block13) (pull DR) := by
              rw [hDR_eq]; exact disjoint_left.mpr fun u h1 h2 => by
                have := (mem_inter.mp h2).2; simp only [mem_insert, mem_singleton] at h1 this
                rcases h1 with rfl | rfl | rfl <;> simp at this
            have hDRc : DR.card = D.card - 3 := by
              have hc := congrArg Finset.card hun
              rw [card_union_of_disjoint hdisj, hpull_card, hpull_card] at hc
              have : ({3, 5, 7} : Block13).card = 3 := by decide
              omega
            by_cases hD3' : D.card = 3
            · right; right; left
              have hDR0 : pull DR = ∅ := card_eq_zero.mp (by rw [hpull_card]; omega)
              rw [← hun, hDR0, union_empty]
            · right; right; right
              have h9m : (9 : Fin 13) ∈ pull DR := hDR_prefix 0 (by omega)
              have hDR1 : (pull DR).card = 1 := by rw [hpull_card]; omega
              have hDReq : pull DR = {9} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr h9m) (by rw [card_singleton, hDR1])).symm
              rw [← hun, hDReq]; ext u; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro ((rfl|rfl|rfl)|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        have h4sum_eq : (if (pull D).card = 4 then 1 else 0) + (∑ i : Fin 3, if (pull (b i)).card = 4 then 1 else 0) +
            (∑ i : Fin 3, if (pull (a i)).card = 4 then 1 else 0) ≤ 1 := by
          simp_rw [hpull_card]
          have hCeq : (C.filter fun B => B.card = 4).card =
              (if D.card = 4 then 1 else 0) + (∑ i : Fin 3, if (b i).card = 4 then 1 else 0) +
              (∑ i : Fin 3, if (a i).card = 4 then 1 else 0) := by
            rw [card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
            dsimp only [C]
            rw [sum_insert (by simp [hb_inj.ne, (hab_ne _ _).symm, (hDb_ne _).symm]),
                sum_insert (by simp [hb_inj.ne, (hab_ne _ _).symm, (hDb_ne _).symm]),
                sum_insert (by simp [(hab_ne _ _).symm, (hDb_ne _).symm]),
                sum_insert (by simp [ha_inj.ne, (hDa_ne _).symm]),
                sum_insert (by simp [ha_inj.ne, (hDa_ne _).symm]),
                sum_pair (hDa_ne 2).symm]
            omega
          omega
        exact no_K6DI2_norm_tri444 (fun i => pull (b i)) (fun i => pull (a i)) (pull D)
          (fun i => by rw [hpull_card]; exact (mem_filter.mp (hbL i)).2)
          (fun i => by rw [hpull_card]; exact hb4 (b i) (mem_filter.mp (hbL i)).1)
          (fun i => by rw [hpull_card]; exact (mem_filter.mp (haL i)).2)
          (fun i => by rw [hpull_card]; exact hb4 (a i) (mem_filter.mp (haL i)).1)
          hD_cases
          (fun i => ⟨hka_n ▸ hhit_one (b i) (mem_filter.mp (hbL i)).1 ka hkaL (hK_ne_b ka hka i).symm (let ⟨x, hx⟩ := hK_hit_b ka hka i; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩),
                     hkb_n ▸ hhit_one (b i) (mem_filter.mp (hbL i)).1 kb hkbL (hK_ne_b kb hkb i).symm (let ⟨x, hx⟩ := hK_hit_b kb hkb i; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩),
                     hkc_n ▸ hhit_one (b i) (mem_filter.mp (hbL i)).1 kc hkcL (hK_ne_b kc hkc i).symm (let ⟨x, hx⟩ := hK_hit_b kc hkc i; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)⟩)
          (fun i => ⟨hka_n ▸ hhit_one (a i) (mem_filter.mp (haL i)).1 ka hkaL (hK_ne_a ka hka i).symm (let ⟨x, hx⟩ := hK_hit_a ka hka i; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩),
                     hkb_n ▸ hhit_one (a i) (mem_filter.mp (haL i)).1 kb hkbL (hK_ne_a kb hkb i).symm (let ⟨x, hx⟩ := hK_hit_a kb hkb i; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩),
                     hkc_n ▸ hhit_one (a i) (mem_filter.mp (haL i)).1 kc hkcL (hK_ne_a kc hkc i).symm (let ⟨x, hx⟩ := hK_hit_a kc hkc i; ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).2, (mem_inter.mp hx).1⟩⟩)⟩)
          (fun i j hij => hhit_one (b i) (mem_filter.mp (hbL i)).1 (b j) (mem_filter.mp (hbL j)).1 (hb_inj.ne hij) (hb_int i j hij))
          (fun i j hij => hpull_disj _ _ (ha_disj i j hij))
          (fun i => hpull_disj _ _ (hD_disj_b i))
          (fun i => hhit_one D (mem_filter.mp hDL).1 (a i) (mem_filter.mp (haL i)).1 (hDa_ne i) (hD_hit_a i))
          (fun i => hpull_disj _ _ (ha_disj_b i))
          (fun i j hij => hhit_one (a i) (mem_filter.mp (haL i)).1 (b j) (mem_filter.mp (hbL j)).1 (hab_ne i j) (ha_hit_b i j hij))
          (fun i j h => hb_inj (Finset.image_injective σ.symm.injective h))
          h4sum_eq
      -- Note: D can contain AT MOST ONE of {v0, w1, w2} (since any two lie in a common block of K!)
      have hnot_v0w1 : ¬ (v0 ∈ D ∧ w1 ∈ D) := fun ⟨h1, h2⟩ => by
        have h2c : 2 ≤ (D ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h1, hv0_1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_inter.mp hw1).1⟩)))
          rw [card_pair hv0w1] at this; exact this
        have := hlin D (mem_filter.mp hDL).1 k1 hk1L (hK_ne_D k1 hk1K).symm; omega
      have hnot_v0w2 : ¬ (v0 ∈ D ∧ w2 ∈ D) := fun ⟨h1, h2⟩ => by
        have h2c : 2 ≤ (D ∩ k0).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h1, hv0_0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_inter.mp hw2).2⟩)))
          rw [card_pair hv0w2] at this; exact this
        have := hlin D (mem_filter.mp hDL).1 k0 hk0L (hK_ne_D k0 hk0K).symm; omega
      have hnot_w1w2 : ¬ (w1 ∈ D ∧ w2 ∈ D) := fun ⟨h1, h2⟩ => by
        have h2c : 2 ≤ (D ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨h1, (mem_inter.mp hw1).2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2, (mem_inter.mp hw2).1⟩)))
          rw [card_pair hw1w2] at this; exact this
        have := hlin D (mem_filter.mp hDL).1 k2 hk2L (hK_ne_D k2 hk2K).symm; omega
      by_cases hv0D : v0 ∈ D
      · exact htri_sym k0 k2 k1 hk0K hk2K hk1K hk02 hk01 hk12.symm v0 w2 w1 hv0w2 hv0w1 hw1w2.symm
          hv0_0 hv0_1 (mem_inter.mp hw2).2 (mem_inter.mp hw2).1 (mem_inter.mp hw1).2 (mem_inter.mp hw1).1
          ⟨fun h => hnot_v0w2 ⟨hv0D, h⟩, fun h => hnot_v0w1 ⟨hv0D, h⟩⟩
      · by_cases hw1D : w1 ∈ D
        · exact htri_sym k1 k0 k2 hk1K hk0K hk2K hk01.symm hk12 hk02 w1 v0 w2 hv0w1.symm hw1w2 hv0w2
            (mem_inter.mp hw1).1 (mem_inter.mp hw1).2 hv0_1 hv0_0 (mem_inter.mp hw2).2 (mem_inter.mp hw2).1
            ⟨hv0D, fun h => hnot_w1w2 ⟨hw1D, h⟩⟩
        · exact htri_sym k0 k1 k2 hk0K hk1K hk2K hk01 hk02 hk12 w2 v0 w1 hv0w2.symm hw1w2.symm hv0w1
            (mem_inter.mp hw2).2 (mem_inter.mp hw2).1 hv0_0 hv0_1 (mem_inter.mp hw1).1 (mem_inter.mp hw1).2
            ⟨hv0D, hw1D⟩



-- Pure 3x3 grid lemma for no_11comp_K2_of_n4_le_4:
-- A 9-bit mask m represents a subset of Fin 3 × Fin 3 (idx = 3*r + c).
-- Non-adjacent: r1 ≠ r2 ∧ c1 ≠ c2.
private def gNonAdj (i j : ℕ) : Bool := (i / 3 != j / 3) && (i % 3 != j % 3)

private def gNonAdjMask : ℕ → ℕ
  | 0 => 432 | 1 => 360 | 2 => 216
  | 3 => 390 | 4 => 325 | 5 => 195
  | 6 => 54  | 7 => 45  | _ => 27

private lemma gNonAdjMask_bit :
    (List.range 9).all (fun i => (List.range 9).all fun j => (gNonAdjMask i).testBit j == gNonAdj i j) = true := by decide

private def gReachStep (m : ℕ) (cur : ℕ) : ℕ :=
  let next := (List.range 9).foldl (fun acc i =>
    if (cur >>> i) &&& 1 == 1 then acc ||| gNonAdjMask i else acc) cur
  next &&& m

private def gCompMask (m : ℕ) (start : ℕ) : ℕ :=
  let s1 := gReachStep m (1 <<< start)
  let s2 := gReachStep m s1
  let s3 := gReachStep m s2
  let s4 := gReachStep m s3
  gReachStep m s4

private def gPop9 (m : ℕ) : ℕ :=
  (List.range 9).foldl (fun acc i => acc + ((m >>> i) &&& 1)) 0

private def all512 (f : ℕ → Bool) : Bool :=
  (List.range 16).all fun a => (List.range 32).all fun b => f (32 * a + b)

private lemma all512_spec {f : ℕ → Bool} (h : all512 f = true) {m : ℕ} (hm : m < 512) : f m = true := by
  have h1 := List.all_eq_true.mp h (m / 32) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 32) (List.mem_range.mpr (by omega))
  have heq : 32 * (m / 32) + m % 32 = m := by omega
  rwa [heq] at h2

-- Check: every >=6-subset of the 3x3 grid has ALL vertices in the same non-adj connected component!
private def checkGrid6Conn : Bool :=
  all512 fun m =>
    if gPop9 m < 6 then true
    else
      let first := ((List.range 9).find? fun i => (m >>> i) &&& 1 == 1).getD 0
      gCompMask m first == m

private lemma grid6_conn_ok : checkGrid6Conn = true := by decide

-- Check: is a subset s ⊆ 3x3 grid valid as a single color class (every non-adj component is a partial perm,
-- i.e. no two elements of a component share row or col)?
private def gIsPartPerm (c : ℕ) : Bool :=
  (List.range 9).all fun i =>
    if (c >>> i) &&& 1 == 0 then true
    else ((c ^^^ (1 <<< i)) &&& gNonAdjMask i) == (c ^^^ (1 <<< i))

private def gValidSi (s : ℕ) : Bool :=
  (List.range 9).all fun i =>
    if (s >>> i) &&& 1 == 0 then true
    else gIsPartPerm (gCompMask s i)

-- Number of distinct non-adj components in s: count i in s that is the min index of its component!
private def gNumComps (s : ℕ) : ℕ :=
  (List.range 9).foldl (fun acc i =>
    if (s >>> i) &&& 1 == 0 then acc
    else
      let cm := gCompMask s i
      if (List.range i).all fun j => (cm >>> j) &&& 1 == 0 then acc + 1 else acc) 0

private def gHitsAllComps (s : ℕ) (x : ℕ) : Bool :=
  (List.range 9).all fun i =>
    if (s >>> i) &&& 1 == 0 then true
    else
      let cm := gCompMask s i
      (cm &&& (511 ^^^ gNonAdjMask x)) != 0

private def validGridMasks : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 32, 33, 34, 36, 37, 38, 40, 41, 44, 45, 48, 50, 52, 54, 56, 64, 65, 66, 67, 68, 69, 72, 73, 80, 84, 88, 96, 98, 104, 128, 129, 130, 131, 132, 134, 136, 140, 144, 146, 152, 160, 161, 176, 192, 193, 194, 195, 200, 208, 216, 256, 257, 258, 260, 261, 262, 264, 266, 272, 273, 288, 292, 296, 304, 320, 321, 324, 325, 328, 352, 360, 384, 386, 388, 390, 400, 416, 432, 448]

private lemma validGridMasks_complete :
    all512 (fun s => !gValidSi s || validGridMasks.contains s) = true := by decide

private def checkGrid78 : Bool :=
  validGridMasks.all fun s0 =>
    validGridMasks.all fun s1 =>
      if (s0 &&& s1) != 0 then true
      else
        let p := gPop9 (s0 ||| s1)
        if p >= 8 then false
        else if p != 7 then true
        else if gNumComps s0 > 2 || gNumComps s1 > 2 then true
        else
          (gNumComps s0 == 2) && (gNumComps s1 == 2) &&
          (List.range 9).all fun x =>
            if ((s0 ||| s1) >>> x) &&& 1 == 1 then true
            else gHitsAllComps s0 x && gHitsAllComps s1 x

set_option maxRecDepth 2000 in
private lemma grid78_ok : checkGrid78 = true := by decide

private lemma shr_and1_eq_testBit (x k : ℕ) : ((x >>> k) &&& 1 == 1) = x.testBit k := by
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]

private lemma testBit_sum_shl {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    (∑ i ∈ S, 1 <<< i.1).testBit k.1 = decide (k ∈ S) := by
  have hsum : ∑ i ∈ S, (1 <<< i.1) =
      (∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1) +
      (if k ∈ S then 2 ^ k.1 else 0) +
      (∑ i ∈ S.filter (fun i => k.1 < i.1), 2 ^ i.1) := by
    have h1 : ∑ i ∈ S, (1 <<< i.1) = ∑ i ∈ S, 2 ^ i.1 :=
      sum_congr rfl fun i _ => by rw [Nat.shiftLeft_eq, one_mul]
    rw [h1]
    have hpart : S = S.filter (fun i => i.1 < k.1) ∪ (S.filter (fun i => i = k) ∪ S.filter (fun i => k.1 < i.1)) := by
      ext i; simp only [mem_union, mem_filter]
      constructor
      · intro hi
        rcases lt_trichotomy i.1 k.1 with hlt | heq | hgt
        · exact Or.inl ⟨hi, hlt⟩
        · exact Or.inr (Or.inl ⟨hi, Fin.ext heq⟩)
        · exact Or.inr (Or.inr ⟨hi, hgt⟩)
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hd1 : Disjoint (S.filter fun i => i.1 < k.1) (S.filter (fun i => i = k) ∪ S.filter (fun i => k.1 < i.1)) :=
      disjoint_left.mpr fun i h1 h2 => by
        have hlt := (mem_filter.mp h1).2
        rcases mem_union.mp h2 with hm | hm
        · have heq := (mem_filter.mp hm).2; subst heq; omega
        · have hgt := (mem_filter.mp hm).2; omega
    have hd2 : Disjoint (S.filter fun i => i = k) (S.filter fun i => k.1 < i.1) :=
      disjoint_left.mpr fun i h1 h2 => by
        have heq := (mem_filter.mp h1).2; subst heq; have hgt := (mem_filter.mp h2).2; omega
    conv_lhs => rw [hpart]
    rw [sum_union hd1, sum_union hd2, ← add_assoc]
    congr 1; congr 1
    by_cases hk : k ∈ S
    · have hfeq : S.filter (fun i => i = k) = {k} := by
        ext i; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hk, h⟩⟩
      rw [hfeq, sum_singleton, if_pos hk]
    · have hfeq : S.filter (fun i => i = k) = ∅ := by
        ext i; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hi heq; exact hk (heq ▸ hi)
      rw [hfeq, sum_empty, if_neg hk]
  have hlo : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 < 2 ^ k.1 := by
    have hsub : (S.filter fun i => i.1 < k.1).image Fin.val ⊆ Finset.range k.1 := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact mem_range.mpr (mem_filter.mp hi).2
    have h1 : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 =
        ∑ x ∈ (S.filter fun i => i.1 < k.1).image Fin.val, 2 ^ x := by
      rw [sum_image (fun a _ b _ h => Fin.ext h)]
    have h2 : ∑ x ∈ (S.filter fun i => i.1 < k.1).image Fin.val, 2 ^ x ≤ ∑ x ∈ Finset.range k.1, 2 ^ x :=
      sum_le_sum_of_subset hsub
    have hgeom : ∀ m : ℕ, ∑ x ∈ Finset.range m, 2 ^ x < 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, pow_succ]; omega
    exact lt_of_le_of_lt (h1 ▸ h2) (hgeom k.1)
  have hhi : 2 ^ (k.1 + 1) ∣ ∑ i ∈ S.filter (fun i => k.1 < i.1), 2 ^ i.1 :=
    Finset.dvd_sum fun i hi => Nat.pow_dvd_pow 2 (by have := (mem_filter.mp hi).2; omega)
  obtain ⟨Q, hQ⟩ := hhi
  rw [Nat.testBit_eq_decide_div_mod_eq, hsum, hQ, pow_succ]
  by_cases hk : k ∈ S <;> simp only [hk, ↓reduceIte, decide_true, decide_false]
  · have hdiv : (∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 + 2 ^ k.1 * 2 * Q) / 2 ^ k.1 = 1 + 2 * Q := by
      have : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 + 2 ^ k.1 * 2 * Q =
          ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 * (1 + 2 * Q) := by ring
      rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.1), Nat.div_eq_of_lt hlo, zero_add]
    rw [hdiv]; apply decide_eq_true; omega
  · have hdiv : (∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 0 + 2 ^ k.1 * 2 * Q) / 2 ^ k.1 = 2 * Q := by
      have : ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 0 + 2 ^ k.1 * 2 * Q =
          ∑ i ∈ S.filter (fun i => i.1 < k.1), 2 ^ i.1 + 2 ^ k.1 * (2 * Q) := by ring
      rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k.1), Nat.div_eq_of_lt hlo, zero_add]
    rw [hdiv]; apply decide_eq_false; omega

-- Soundness bridges for gCompMask, gPop9, gValidSi, gNumComps!
private lemma gReachStep_const (m : ℕ) (z0 : Fin 13) (f : Fin 9 → Fin 13)
    (hstep : ∀ i j : Fin 9, (m >>> i.1) &&& 1 = 1 → (m >>> j.1) &&& 1 = 1 → gNonAdj i.1 j.1 = true → f i = f j)
    (cur : ℕ)
    (hcur : ∀ i : Fin 9, (cur >>> i.1) &&& 1 = 1 → (m >>> i.1) &&& 1 = 1 ∧ f i = z0) :
    ∀ i : Fin 9, (gReachStep m cur >>> i.1) &&& 1 = 1 → (m >>> i.1) &&& 1 = 1 ∧ f i = z0 := by
  have hbit := shr_and1_eq_testBit
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      (∀ idx ∈ l, idx < 9) →
      (∀ q : Fin 9, init.testBit q.1 = true → (m >>> q.1) &&& 1 = 1 → f q = z0) →
      ∀ q : Fin 9, (l.foldl (fun acc j =>
        if (cur >>> j) &&& 1 == 1 then acc ||| gNonAdjMask j else acc) init).testBit q.1 = true →
        (m >>> q.1) &&& 1 = 1 → f q = z0 := by
    intro l
    induction l with
    | nil => intro init _ hinit q hq hmq; exact hinit q hq hmq
    | cons a t ih =>
      intro init hlt hinit q hq hmq
      simp only [List.foldl_cons] at hq
      refine ih _ (fun x hx => hlt x (List.mem_cons_of_mem a hx)) ?_ q hq hmq
      intro r hr hmr
      split_ifs at hr with hcond
      · rw [Nat.testBit_or, Bool.or_eq_true] at hr
        rcases hr with hr1 | hr2
        · exact hinit r hr1 hmr
        · have ha9 : a < 9 := hlt a (List.mem_cons_self ..)
          have hna_eq := List.all_eq_true.mp (List.all_eq_true.mp gNonAdjMask_bit a (List.mem_range.mpr ha9)) r.1 (List.mem_range.mpr r.2)
          have hna : gNonAdj a r.1 = true := by rw [beq_iff_eq] at hna_eq; exact hna_eq.symm.trans hr2
          have h1 := hcur ⟨a, ha9⟩ (beq_iff_eq.mp hcond)
          exact (hstep ⟨a, ha9⟩ r h1.1 hmr hna).symm.trans h1.2
      · exact hinit r hr hmr
  intro i hi
  have hi' : (gReachStep m cur).testBit i.1 = true := by rw [← hbit]; exact beq_iff_eq.mpr hi
  unfold gReachStep at hi'
  rw [Nat.testBit_and, Bool.and_eq_true] at hi'
  have hmi : (m >>> i.1) &&& 1 = 1 := beq_iff_eq.mp (by rw [hbit]; exact hi'.2)
  refine ⟨hmi, hfold (List.range 9) cur (fun x hx => List.mem_range.mp hx) ?_ i hi'.1 hmi⟩
  intro q hq _
  exact (hcur q (beq_iff_eq.mp (by rwa [hbit]))).2

private lemma gCompMask_const (m : ℕ) (start : Fin 9) (hm : (m >>> start.1) &&& 1 = 1) (f : Fin 9 → Fin 13)
    (hstep : ∀ i j : Fin 9, (m >>> i.1) &&& 1 = 1 → (m >>> j.1) &&& 1 = 1 → gNonAdj i.1 j.1 = true → f i = f j) :
    ∀ i : Fin 9, (gCompMask m start.1 >>> i.1) &&& 1 = 1 → (m >>> i.1) &&& 1 = 1 ∧ f i = f start := by
  have h0 : ∀ i : Fin 9, ((1 <<< start.1) >>> i.1) &&& 1 = 1 → (m >>> i.1) &&& 1 = 1 ∧ f i = f start := fun i hi => by
    have ht : (1 <<< start.1).testBit i.1 = true := by
      rw [← shr_and1_eq_testBit]; exact beq_iff_eq.mpr hi
    rw [testBit_one_shl] at ht
    have heq : start = i := Fin.ext (of_decide_eq_true ht)
    subst heq; exact ⟨hm, rfl⟩
  unfold gCompMask
  exact gReachStep_const m (f start) f hstep _
    (gReachStep_const m (f start) f hstep _
      (gReachStep_const m (f start) f hstep _
        (gReachStep_const m (f start) f hstep _
          (gReachStep_const m (f start) f hstep _ h0))))

private lemma gCompMask_self (m : ℕ) (start : Fin 9) (hm : (m >>> start.1) &&& 1 = 1) :
    (gCompMask m start.1 >>> start.1) &&& 1 = 1 := by
  have hbit := shr_and1_eq_testBit
  have hms : m.testBit start.1 = true := by rw [← hbit]; exact beq_iff_eq.mpr hm
  have hmono : ∀ (cur : ℕ), cur.testBit start.1 = true → (gReachStep m cur).testBit start.1 = true := by
    intro cur hk
    unfold gReachStep
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨?_, hms⟩
    have hfl : ∀ (l : List ℕ) (init : ℕ), init.testBit start.1 = true →
        (l.foldl (fun acc j =>
          if (cur >>> j) &&& 1 == 1 then acc ||| gNonAdjMask j else acc) init).testBit start.1 = true := by
      intro l; induction l with
      | nil => intro init h; exact h
      | cons a t ih =>
        intro init h; simp only [List.foldl_cons]
        refine ih _ ?_; split_ifs
        · rw [Nat.testBit_or, h]; rfl
        · exact h
    exact hfl (List.range 9) cur hk
  have h0 : (1 <<< start.1).testBit start.1 = true := by rw [testBit_one_shl]; simp
  have h5 := hmono _ (hmono _ (hmono _ (hmono _ (hmono _ h0))))
  exact beq_iff_eq.mp ((hbit (gCompMask m start.1) start.1).trans h5)

private lemma gCompMask_step (m : ℕ) (a' b' : Fin 9)
    (hb' : (m >>> b'.1) &&& 1 = 1) (hna' : gNonAdj a'.1 b'.1 = true) :
    (gCompMask m a'.1 >>> b'.1) &&& 1 = 1 := by
  have hmb : m.testBit b'.1 = true := by rw [← shr_and1_eq_testBit]; exact beq_iff_eq.mpr hb'
  have hmono : ∀ (cur : ℕ), cur.testBit b'.1 = true → (gReachStep m cur).testBit b'.1 = true := by
    intro cur hk
    unfold gReachStep
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨?_, hmb⟩
    have hfl : ∀ (l : List ℕ) (init : ℕ), init.testBit b'.1 = true →
        (l.foldl (fun acc j =>
          if (cur >>> j) &&& 1 == 1 then acc ||| gNonAdjMask j else acc) init).testBit b'.1 = true := by
      intro l; induction l with
      | nil => intro init h; exact h
      | cons x xs ih =>
        intro init h; simp only [List.foldl_cons]
        refine ih _ ?_; split_ifs
        · rw [Nat.testBit_or, h]; rfl
        · exact h
    exact hfl (List.range 9) cur hk
  have hstep1 : (gReachStep m (1 <<< a'.1)).testBit b'.1 = true := by
    unfold gReachStep
    rw [Nat.testBit_and, Bool.and_eq_true]
    refine ⟨?_, hmb⟩
    have hcond : (((1 <<< a'.1) >>> a'.1) &&& 1 == 1) = true := by
      rw [shr_and1_eq_testBit, testBit_one_shl]; simp
    have hnab : (gNonAdjMask a'.1).testBit b'.1 = true := by
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp gNonAdjMask_bit a'.1 (List.mem_range.mpr a'.2)) b'.1 (List.mem_range.mpr b'.2)
      rw [beq_iff_eq] at h1; exact h1.trans hna'
    have hfl_hit : ∀ (l : List ℕ) (init : ℕ), a'.1 ∈ l →
        (l.foldl (fun acc j =>
          if ((1 <<< a'.1) >>> j) &&& 1 == 1 then acc ||| gNonAdjMask j else acc) init).testBit b'.1 = true := by
      intro l; induction l with
      | nil => intro _ h; exact absurd h List.not_mem_nil
      | cons x xs ih =>
        intro init hx; simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hxs
        · rw [if_pos hcond]
          have hstay : ∀ (t : List ℕ) (acc : ℕ), acc.testBit b'.1 = true →
              (t.foldl (fun acc j =>
                if ((1 <<< a'.1) >>> j) &&& 1 == 1 then acc ||| gNonAdjMask j else acc) acc).testBit b'.1 = true := by
            intro t; induction t with
            | nil => intro acc h; exact h
            | cons y ys ihy =>
              intro acc h; simp only [List.foldl_cons]; refine ihy _ ?_; split_ifs
              · rw [Nat.testBit_or, h]; rfl
              · exact h
          exact hstay xs _ (by rw [Nat.testBit_or, hnab]; simp)
        · exact ih _ hxs
    exact hfl_hit (List.range 9) (1 <<< a'.1) (List.mem_range.mpr a'.2)
  have h5 := hmono _ (hmono _ (hmono _ (hmono _ hstep1)))
  exact beq_iff_eq.mp ((shr_and1_eq_testBit (gCompMask m a'.1) b'.1).trans h5)

private lemma gPop9_eq_card (S : Finset (Fin 9)) :
    gPop9 (∑ i ∈ S, 1 <<< i.1) = S.card := by
  set m := ∑ i ∈ S, 1 <<< i.1
  have hbit : ∀ i : Fin 9, (m >>> i.1) &&& 1 = if i ∈ S then 1 else 0 := by
    intro i
    have htest : m.testBit i.1 = decide (i ∈ S) := testBit_sum_shl S i
    have h1 := shr_and1_eq_testBit m i.1
    have h2 : (m >>> i.1) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
    by_cases hi : i ∈ S
    · rw [decide_eq_true hi] at htest; rw [if_pos hi]; exact beq_iff_eq.mp (h1.trans htest)
    · rw [decide_eq_false hi] at htest; rw [if_neg hi]
      have hne1 : (m >>> i.1) &&& 1 ≠ 1 := fun h => Bool.noConfusion ((beq_iff_eq.mpr h).symm.trans (h1.trans htest))
      omega
  unfold gPop9
  have hfl : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a i => a + ((m >>> i) &&& 1)) acc = acc + (l.map fun i => (m >>> i) &&& 1).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfl, zero_add]
  have hr : List.range 9 = (List.finRange 9).map Fin.val := by decide
  rw [hr, List.map_map]
  have hcomp : ((fun i => (m >>> i) &&& 1) ∘ Fin.val) = fun x : Fin 9 => if x ∈ S then 1 else 0 := funext hbit
  rw [hcomp, ← Fin.sum_univ_def, sum_boole, Nat.cast_id]; simp

set_option maxHeartbeats 1600000 in
private lemma no_11comp_K2_of_n4_le_4 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC11 : C.card = 11) (hCfree : Ind3Free C) (hCno5 : ¬ HasClique C 5)
    (a b : Block13) (haL : a ∈ L.filter fun x => 3 ≤ x.card) (hbL : b ∈ L.filter fun x => 3 ≤ x.card)
    (hab_ne : a ≠ b) (haC : a ∉ C) (hbC : b ∉ C) (hab_int : (a ∩ b).Nonempty)
    (ha_hit : ∀ B ∈ C, (a ∩ B).Nonempty) (hb_hit : ∀ B ∈ C, (b ∩ B).Nonempty) : False := by
  have hCv_le4 : ∀ v : Fin 13, (C.filter fun B => v ∈ B).card ≤ 4 := fun v => by
    by_contra h5; push Not at h5
    obtain ⟨Q, hQsub, hQ5⟩ := exists_subset_card_eq h5
    exact hCno5 ⟨Q, fun B hB => (mem_filter.mp (hQsub hB)).1, hQ5, fun x hx y hy _ =>
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp (hQsub hx)).2, (mem_filter.mp (hQsub hy)).2⟩⟩⟩
  have hCpair_le1 : ∀ u w : Fin 13, u ≠ w → (C.filter fun B => u ∈ B ∧ w ∈ B).card ≤ 1 := fun u w huw =>
    card_le_one.mpr fun x hx y hy => by
      by_contra hne
      have hsub : ({u, w} : Block13) ⊆ x ∩ y :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hy).2.1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hx).2.2, (mem_filter.mp hy).2.2⟩))
      have h2c : 2 ≤ (x ∩ y).card := by have := card_le_card hsub; rw [card_pair huw] at this; exact this
      have h1c := hlin x (mem_filter.mp (hCL (mem_filter.mp hx).1)).1 y (mem_filter.mp (hCL (mem_filter.mp hy).1)).1 hne
      omega
  obtain ⟨v0, hv0⟩ := hab_int
  have hv0a : v0 ∈ a := (mem_inter.mp hv0).1; have hv0b : v0 ∈ b := (mem_inter.mp hv0).2
  let C0 := C.filter fun B => v0 ∈ B
  let Cg := C.filter fun B => v0 ∉ B
  have hC_part : C0.card + Cg.card = 11 := by
    have hd : Disjoint C0 Cg := disjoint_left.mpr fun B h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hu : C0 ∪ Cg = C := by ext B; simp only [C0, Cg, mem_union, mem_filter]; by_cases h : v0 ∈ B <;> simp [h]
    have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hC11] at hc; exact hc
  have hCg_le : Cg.card ≤ (a.card - 1) * (b.card - 1) := by
    have hsub : Cg ⊆ ((a.erase v0).product (b.erase v0)).biUnion fun p => C.filter fun B => p.1 ∈ B ∧ p.2 ∈ B := by
      intro B hB
      have hBC := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
      obtain ⟨x, hx⟩ := ha_hit B hBC; obtain ⟨y, hy⟩ := hb_hit B hBC
      exact mem_biUnion.mpr ⟨(x, y), mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hv0B (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩,
        mem_erase.mpr ⟨fun h => hv0B (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩⟩, mem_filter.mpr ⟨hBC, (mem_inter.mp hx).2, (mem_inter.mp hy).2⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have hterm : ∀ p ∈ (a.erase v0).product (b.erase v0), (C.filter fun B => p.1 ∈ B ∧ p.2 ∈ B).card ≤ 1 := fun p hp => by
      have h1 := mem_product.mp hp
      refine hCpair_le1 p.1 p.2 fun heq => ?_
      have h2c : 2 ≤ (a ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase h1.1, heq ▸ mem_of_mem_erase h1.2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
        rw [card_pair (ne_of_mem_erase h1.1)] at this; exact this
      have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
    exact (sum_le_sum hterm).trans (by
      rw [sum_const, smul_eq_mul, mul_one, Finset.product_eq_sprod, Finset.card_product, card_erase_of_mem hv0a, card_erase_of_mem hv0b])
  have hC0_le4 : C0.card ≤ 4 := hCv_le4 v0
  have ha_ge := (mem_filter.mp haL).2; have hb_ge := (mem_filter.mp hbL).2
  have ha_le4 := hb4 a (mem_filter.mp haL).1; have hb_le4 := hb4 b (mem_filter.mp hbL).1
  have hprod_ge7 : 7 ≤ (a.card - 1) * (b.card - 1) := by omega
  have ha4 : a.card = 4 := by
    by_contra hne
    have h1 : a.card - 1 ≤ 2 := by omega
    have h2 : b.card - 1 ≤ 3 := by omega
    have := Nat.mul_le_mul h1 h2; omega
  have hb4' : b.card = 4 := by
    by_contra hne
    have h1 : a.card - 1 ≤ 3 := by omega
    have h2 : b.card - 1 ≤ 2 := by omega
    have := Nat.mul_le_mul h1 h2; omega
  -- C has at most TWO 4-blocks (since a, b ∉ C already use 2 of n_4 <= 4)!
  have hC4_le2 : (C.filter fun B => B.card = 4).card ≤ 2 := by
    have hdisj : Disjoint ({a, b} : Finset Block13) (C.filter fun B => B.card = 4) := disjoint_left.mpr fun B h1 h2 => by
      rcases mem_insert.mp h1 with rfl | h1'
      · exact haC (mem_filter.mp h2).1
      · rw [mem_singleton.mp h1'] at h2; exact hbC (mem_filter.mp h2).1
    have hsub : ({a, b} : Finset Block13) ∪ (C.filter fun B => B.card = 4) ⊆ L.filter fun x => x.card = 4 :=
      union_subset (insert_subset (mem_filter.mpr ⟨(mem_filter.mp haL).1, ha4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hbL).1, hb4'⟩)))
        (fun B hB => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hB).1)).1, (mem_filter.mp hB).2⟩)
    have hle := (card_le_card hsub).trans hn4
    rw [card_union_of_disjoint hdisj, card_pair hab_ne] at hle; omega
  let Z : Block13 := Finset.univ \ (a ∪ b)
  have hab_u7 : (a ∪ b).card = 7 := by
    have h1 := card_union_add_card_inter a b
    have h2 : (a ∩ b).card = 1 := le_antisymm (hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne)
      (card_pos.mpr ⟨v0, mem_inter.mpr ⟨hv0a, hv0b⟩⟩)
    omega
  have hZ6 : Z.card = 6 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hab_u7]
  have hC0_subZ : ∀ B ∈ C0, B.erase v0 ⊆ Z ∧ 2 ≤ (B.erase v0).card := fun B hB => by
    have hBC := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
    refine ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hu => ?_⟩, by rw [card_erase_of_mem hv0B]; have := (mem_filter.mp (hCL hBC)).2; omega⟩
    have hxv := ne_of_mem_erase hx; have hxB := mem_of_mem_erase hx
    rcases mem_union.mp hu with hxa | hxb
    · have h2c : 2 ≤ (B ∩ a).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxB, hxa⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B, hv0a⟩)))
        rw [card_pair hxv] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 a (mem_filter.mp haL).1 (fun h => haC (h ▸ hBC)); omega
    · have h2c : 2 ≤ (B ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxB, hxb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0B, hv0b⟩)))
        rw [card_pair hxv] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 b (mem_filter.mp hbL).1 (fun h => hbC (h ▸ hBC)); omega
  have hC0_disj : Set.PairwiseDisjoint (↑C0) (fun B : Block13 => B.erase v0) := by
    intro B1 h1 B2 h2 hne; rw [Function.onFun, disjoint_left]; intro x hx1 hx2
    have h2c : 2 ≤ (B1 ∩ B2).card := by
      have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hx1, mem_of_mem_erase hx2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)))
      rw [card_pair (ne_of_mem_erase hx1)] at this; exact this
    have := hlin B1 (mem_filter.mp (hCL (mem_filter.mp h1).1)).1 B2 (mem_filter.mp (hCL (mem_filter.mp h2).1)).1 hne; omega
  have hC0_le3 : C0.card ≤ 3 := by
    have hsub : C0.biUnion (fun B => B.erase v0) ⊆ Z := biUnion_subset.mpr fun B hB => (hC0_subZ B hB).1
    have hle := card_le_card hsub
    rw [card_biUnion hC0_disj, hZ6] at hle
    have h2le : 2 * C0.card ≤ ∑ B ∈ C0, (B.erase v0).card := by
      calc 2 * C0.card = ∑ _B ∈ C0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun B hB => (hC0_subZ B hB).2
    omega
  -- Enumerate a.erase v0 ≃ Fin 3 and b.erase v0 ≃ Fin 3!
  have ha3 : (a.erase v0).card = 3 := by rw [card_erase_of_mem hv0a, ha4]
  have hb3' : (b.erase v0).card = 3 := by rw [card_erase_of_mem hv0b, hb4']
  let ea : Fin 3 ≃ ↑(a.erase v0) := ((a.erase v0).equivFin.trans (finCongr ha3)).symm
  let eb : Fin 3 ≃ ↑(b.erase v0) := ((b.erase v0).equivFin.trans (finCongr hb3')).symm
  let rowV (r : Fin 3) : Fin 13 := (ea r).1
  let colV (c : Fin 3) : Fin 13 := (eb c).1
  have hrow_inj : Function.Injective rowV := fun r1 r2 h => ea.injective (Subtype.ext h)
  have hcol_inj : Function.Injective colV := fun c1 c2 h => eb.injective (Subtype.ext h)
  have hrc_ne : ∀ r c : Fin 3, rowV r ≠ colV c := fun r c h => by
    have h2c : 2 ≤ (a ∩ b).card := by
      have h' : (ea r).1 = (eb c).1 := h
      have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase (ea r).2, h' ▸ mem_of_mem_erase (eb c).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv0a, hv0b⟩)))
      rw [card_pair (ne_of_mem_erase (ea r).2)] at this; exact this
    have := hlin a (mem_filter.mp haL).1 b (mem_filter.mp hbL).1 hab_ne; omega
  -- Map each B ∈ Cg to its unique cell idx(B) : Fin 9 = 3*r + c with rowV r ∈ B ∧ colV c ∈ B!
  have hCg_cell : ∀ B ∈ Cg, ∃ p : Fin 9, rowV ⟨p.1 / 3, by omega⟩ ∈ B ∧ colV ⟨p.1 % 3, by omega⟩ ∈ B ∧
      B \ {rowV ⟨p.1 / 3, by omega⟩, colV ⟨p.1 % 3, by omega⟩} ⊆ Z := by
    intro B hB
    have hBC := (mem_filter.mp hB).1; have hv0B := (mem_filter.mp hB).2
    obtain ⟨x, hx⟩ := ha_hit B hBC; obtain ⟨y, hy⟩ := hb_hit B hBC
    have hxm : x ∈ a.erase v0 := mem_erase.mpr ⟨fun h => hv0B (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
    have hym : y ∈ b.erase v0 := mem_erase.mpr ⟨fun h => hv0B (h ▸ (mem_inter.mp hy).2), (mem_inter.mp hy).1⟩
    let r := ea.symm ⟨x, hxm⟩; let c := eb.symm ⟨y, hym⟩
    have hr_eq : rowV r = x := by simp [rowV, r]
    have hc_eq : colV c = y := by simp [colV, c]
    have hpr : (⟨(3 * r.1 + c.1) / 3, by omega⟩ : Fin 3) = r := Fin.ext (by dsimp; omega)
    have hpc : (⟨(3 * r.1 + c.1) % 3, by omega⟩ : Fin 3) = c := Fin.ext (by dsimp; omega)
    refine ⟨⟨3 * r.1 + c.1, by omega⟩, by dsimp only; rw [hpr, hr_eq]; exact (mem_inter.mp hx).2,
      by dsimp only; rw [hpc, hc_eq]; exact (mem_inter.mp hy).2, ?_⟩
    intro z hz
    have hzB := (mem_sdiff.mp hz).1; have hzn := (mem_sdiff.mp hz).2
    have h1 : (⟨(3 * r.1 + c.1) / 3, by omega⟩ : Fin 3) = r := Fin.ext (by dsimp; omega)
    have h2 : (⟨(3 * r.1 + c.1) % 3, by omega⟩ : Fin 3) = c := Fin.ext (by dsimp; omega)
    rw [h1, h2, hr_eq, hc_eq] at hzn
    have hzx : z ≠ x := fun h => hzn (h ▸ mem_insert_self _ _)
    have hzy : z ≠ y := fun h => hzn (h ▸ mem_insert_of_mem (mem_singleton_self _))
    refine mem_sdiff.mpr ⟨mem_univ z, fun hu => ?_⟩
    rcases mem_union.mp hu with hza | hzb
    · have h2c : 2 ≤ (B ∩ a).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hzB, hza⟩) (singleton_subset_iff.mpr (mem_inter.mpr (mem_inter.mp hx).symm)))
        rw [card_pair hzx] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 a (mem_filter.mp haL).1 (fun h => haC (h ▸ hBC)); omega
    · have h2c : 2 ≤ (B ∩ b).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hzB, hzb⟩) (singleton_subset_iff.mpr (mem_inter.mpr (mem_inter.mp hy).symm)))
        rw [card_pair hzy] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 b (mem_filter.mp hbL).1 (fun h => hbC (h ▸ hBC)); omega
  let Cg3 := Cg.filter fun B => B.card = 3
  have hCg3_card : Cg.card - 2 ≤ Cg3.card := by
    have hsub : Cg \ Cg3 ⊆ C.filter fun B => B.card = 4 := fun B hB => by
      have hBg := (mem_sdiff.mp hB).1; have hn3 := (mem_sdiff.mp hB).2
      have hBC := (mem_filter.mp hBg).1
      have hge := (mem_filter.mp (hCL hBC)).2; have hle := hb4 B (mem_filter.mp (hCL hBC)).1
      have hne3 : B.card ≠ 3 := fun h => hn3 (mem_filter.mpr ⟨hBg, h⟩)
      exact mem_filter.mpr ⟨hBC, by omega⟩
    have h1 : (Cg \ Cg3).card + Cg3.card = Cg.card := card_sdiff_add_card_eq_card (filter_subset (fun B : Block13 => B.card = 3) Cg)
    have h2 := (card_le_card hsub).trans hC4_le2; omega
  -- For each B ∈ Cg3, extract its unique zB ∈ Z with B = {rowV r, colV c, zB}!
  have hCg3_z : ∀ B ∈ Cg3, ∃ (p : Fin 9) (z : Fin 13), z ∈ Z ∧ B = {rowV ⟨p.1 / 3, by omega⟩, colV ⟨p.1 % 3, by omega⟩, z} := by
    intro B hB
    have hBg := (mem_filter.mp hB).1; have hB3 := (mem_filter.mp hB).2
    obtain ⟨p, hrB, hcB, hsubZ⟩ := hCg_cell B hBg
    let r : Fin 3 := ⟨p.1 / 3, by omega⟩; let c : Fin 3 := ⟨p.1 % 3, by omega⟩
    have hsub2 : ({rowV r, colV c} : Block13) ⊆ B := insert_subset hrB (singleton_subset_iff.mpr hcB)
    have h1 : (B \ {rowV r, colV c}).card = 1 := by
      rw [card_sdiff_of_subset hsub2, card_pair (hrc_ne r c), hB3]
    obtain ⟨z, hz⟩ := card_eq_one.mp h1
    have hzm : z ∈ B \ {rowV r, colV c} := hz ▸ mem_singleton_self z
    refine ⟨p, z, hsubZ hzm, ?_⟩
    rw [← sdiff_union_of_subset hsub2, hz]; dsimp only [r, c]; ext w; simp only [mem_union, mem_insert, mem_singleton]; exact ⟨by rintro (rfl|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
  -- Assign to each cell p ∈ T ⊆ Fin 9 its unique block B_of p ∈ Cg3 and z_of p ∈ Z!
  let cellOf (B : Block13) : Fin 9 := if h : B ∈ Cg then (hCg_cell B h).choose else 0
  have hcell_inj : Set.InjOn cellOf ↑Cg := fun B1 h1 B2 h2 heq => by
    have h1' : B1 ∈ Cg := mem_coe.mp h1; have h2' : B2 ∈ Cg := mem_coe.mp h2
    simp only [cellOf, dif_pos h1', dif_pos h2'] at heq
    have hs1 := (hCg_cell B1 h1').choose_spec; have hs2 := (hCg_cell B2 h2').choose_spec
    rw [heq] at hs1
    exact card_le_one.mp (hCpair_le1 (rowV ⟨(hCg_cell B2 h2').choose.1 / 3, by omega⟩)
      (colV ⟨(hCg_cell B2 h2').choose.1 % 3, by omega⟩) (hrc_ne _ _))
      B1 (mem_filter.mpr ⟨(mem_filter.mp h1').1, hs1.1, hs1.2.1⟩)
      B2 (mem_filter.mpr ⟨(mem_filter.mp h2').1, hs2.1, hs2.2.1⟩)
  let T : Finset (Fin 9) := Cg3.image cellOf
  have hT_card : T.card = Cg3.card := card_image_of_injOn (hcell_inj.mono (coe_subset.mpr (filter_subset _ _)))
  have hex_B3 : ∀ p ∈ T, ∃ B ∈ Cg3, ∃ z ∈ Z, B = {rowV ⟨p.1 / 3, by omega⟩, colV ⟨p.1 % 3, by omega⟩, z} := fun p hp => by
    obtain ⟨B, hB3, rfl⟩ := mem_image.mp hp
    have hBg := (mem_filter.mp hB3).1
    obtain ⟨q, z, hzZ, hBeq⟩ := hCg3_z B hB3
    have hq_eq : cellOf B = q := by
      simp only [cellOf, dif_pos hBg]
      have hs := (hCg_cell B hBg).choose_spec
      have hr1 : rowV ⟨(hCg_cell B hBg).choose.1 / 3, by omega⟩ = rowV ⟨q.1 / 3, by omega⟩ := by
        have hmem : rowV ⟨(hCg_cell B hBg).choose.1 / 3, by omega⟩ ∈ ({rowV ⟨q.1 / 3, by omega⟩, colV ⟨q.1 % 3, by omega⟩, z} : Block13) :=
          hBeq ▸ hs.1
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact h
        · exact absurd h (hrc_ne _ _)
        · exact absurd (h ▸ mem_of_mem_erase (ea _).2) (fun ha => (mem_sdiff.mp hzZ).2 (mem_union_left _ ha))
      have hc1 : colV ⟨(hCg_cell B hBg).choose.1 % 3, by omega⟩ = colV ⟨q.1 % 3, by omega⟩ := by
        have hmem : colV ⟨(hCg_cell B hBg).choose.1 % 3, by omega⟩ ∈ ({rowV ⟨q.1 / 3, by omega⟩, colV ⟨q.1 % 3, by omega⟩, z} : Block13) :=
          hBeq ▸ hs.2.1
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact absurd h.symm (hrc_ne _ _)
        · exact h
        · exact absurd (h ▸ mem_of_mem_erase (eb _).2) (fun hb => (mem_sdiff.mp hzZ).2 (mem_union_right _ hb))
      have hreq := congrArg Fin.val (hrow_inj hr1); have hceq := congrArg Fin.val (hcol_inj hc1)
      dsimp at hreq hceq; exact Fin.ext (by omega)
    exact ⟨B, hB3, z, hzZ, hq_eq ▸ hBeq⟩
  let zf (p : Fin 9) : Fin 13 := if hp : p ∈ T then (hex_B3 p hp).choose_spec.2.choose else v0
  let Bf (p : Fin 9) : Block13 := if hp : p ∈ T then (hex_B3 p hp).choose else ∅
  have hBf_spec : ∀ p (hp : p ∈ T), Bf p ∈ Cg3 ∧ zf p ∈ Z ∧ Bf p = {rowV ⟨p.1 / 3, by omega⟩, colV ⟨p.1 % 3, by omega⟩, zf p} := fun p hp => by
    simp only [Bf, zf, dif_pos hp]
    exact ⟨(hex_B3 p hp).choose_spec.1, (hex_B3 p hp).choose_spec.2.choose_spec.1, (hex_B3 p hp).choose_spec.2.choose_spec.2⟩
  -- Key property 1 (Linearity): two distinct cells p, q ∈ T sharing a row OR col MUST have zf p ≠ zf q!
  have hzf_ne_adj : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (p.1 / 3 = q.1 / 3 ∨ p.1 % 3 = q.1 % 3) → zf p ≠ zf q := by
    intro p hp q hq hpq hadj heq
    have hsp := hBf_spec p hp; have hsq := hBf_spec q hq
    have hBne : Bf p ≠ Bf q := fun h => by
      have h1 : cellOf (Bf p) = p := by
        have hp' : ∃ B ∈ Cg3, cellOf B = p := mem_image.mp hp
        obtain ⟨B, hB, hcp⟩ := hp'
        have hBeq' : Bf p = B := by
          have h1s := hBf_spec p hp
          have h2s := (hCg_cell B (mem_filter.mp hB).1).choose_spec
          have hcB : (hCg_cell B (mem_filter.mp hB).1).choose = p := by simpa [cellOf, dif_pos (mem_filter.mp hB).1] using hcp
          rw [hcB] at h2s
          exact card_le_one.mp (hCpair_le1 (rowV ⟨p.1 / 3, by omega⟩) (colV ⟨p.1 % 3, by omega⟩) (hrc_ne _ _))
            (Bf p) (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h1s.1).1).1, h1s.2.2 ▸ mem_insert_self _ _, h1s.2.2 ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)
            B (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, h2s.1, h2s.2.1⟩)
        rw [hBeq', hcp]
      have h2 : cellOf (Bf q) = q := by
        obtain ⟨B, hB, hcq⟩ := mem_image.mp hq
        have hBeq' : Bf q = B := by
          have h1s := hBf_spec q hq
          have h2s := (hCg_cell B (mem_filter.mp hB).1).choose_spec
          have hcB : (hCg_cell B (mem_filter.mp hB).1).choose = q := by simpa [cellOf, dif_pos (mem_filter.mp hB).1] using hcq
          rw [hcB] at h2s
          exact card_le_one.mp (hCpair_le1 (rowV ⟨q.1 / 3, by omega⟩) (colV ⟨q.1 % 3, by omega⟩) (hrc_ne _ _))
            (Bf q) (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h1s.1).1).1, h1s.2.2 ▸ mem_insert_self _ _, h1s.2.2 ▸ mem_insert_of_mem (mem_insert_self _ _)⟩)
            B (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, h2s.1, h2s.2.1⟩)
        rw [hBeq', hcq]
      exact hpq (h1.symm.trans ((congrArg cellOf h).trans h2))
    rcases hadj with hr | hc
    · have hreq : (⟨p.1 / 3, by omega⟩ : Fin 3) = ⟨q.1 / 3, by omega⟩ := Fin.ext hr
      have hne_rz : rowV ⟨p.1 / 3, by omega⟩ ≠ zf p := fun h => (mem_sdiff.mp hsp.2.1).2 (mem_union_left _ (h ▸ mem_of_mem_erase (ea _).2))
      have h2c : 2 ≤ (Bf p ∩ Bf q).card := by
        have hsub : ({rowV ⟨p.1 / 3, by omega⟩, zf p} : Block13) ⊆ Bf p ∩ Bf q :=
          insert_subset (mem_inter.mpr ⟨hsp.2.2 ▸ mem_insert_self _ _, hsq.2.2 ▸ (hreq ▸ mem_insert_self _ _)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hsp.2.2 ▸ by simp, hsq.2.2 ▸ (heq ▸ by simp)⟩))
        have := card_le_card hsub; rw [card_pair hne_rz] at this; exact this
      have := hlin (Bf p) (mem_filter.mp (hCL (mem_filter.mp (mem_filter.mp hsp.1).1).1)).1
        (Bf q) (mem_filter.mp (hCL (mem_filter.mp (mem_filter.mp hsq.1).1).1)).1 hBne; omega
    · have hceq : (⟨p.1 % 3, by omega⟩ : Fin 3) = ⟨q.1 % 3, by omega⟩ := Fin.ext hc
      have hne_cz : colV ⟨p.1 % 3, by omega⟩ ≠ zf p := fun h => (mem_sdiff.mp hsp.2.1).2 (mem_union_right _ (h ▸ mem_of_mem_erase (eb _).2))
      have h2c : 2 ≤ (Bf p ∩ Bf q).card := by
        have hsub : ({colV ⟨p.1 % 3, by omega⟩, zf p} : Block13) ⊆ Bf p ∩ Bf q :=
          insert_subset (mem_inter.mpr ⟨hsp.2.2 ▸ by simp, hsq.2.2 ▸ (hceq ▸ by simp)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hsp.2.2 ▸ by simp, hsq.2.2 ▸ (heq ▸ by simp)⟩))
        have := card_le_card hsub; rw [card_pair hne_cz] at this; exact this
      have := hlin (Bf p) (mem_filter.mp (hCL (mem_filter.mp (mem_filter.mp hsp.1).1).1)).1
        (Bf q) (mem_filter.mp (hCL (mem_filter.mp (mem_filter.mp hsq.1).1).1)).1 hBne; omega
  -- Key property 2 (Ind3Free): if p, q ∈ T are non-adjacent and zf p ≠ zf q, then EVERY D ∈ C0 contains zf p or zf q!
  have hnonadj_hit : ∀ p ∈ T, ∀ q ∈ T, gNonAdj p.1 q.1 = true → zf p ≠ zf q → ∀ D ∈ C0, zf p ∈ D ∨ zf q ∈ D := by
    intro p hp q hq hna hzne D hD
    have hsp := hBf_spec p hp; have hsq := hBf_spec q hq
    have hDC := (mem_filter.mp hD).1; have hBpC := (mem_filter.mp (mem_filter.mp hsp.1).1).1
    have hBqC := (mem_filter.mp (mem_filter.mp hsq.1).1).1
    simp only [gNonAdj, Bool.and_eq_true, bne_iff_ne] at hna
    have hBpq_disj : Disjoint (Bf p) (Bf q) := disjoint_left.mpr fun w hw1 hw2 => by
      rw [hsp.2.2] at hw1; rw [hsq.2.2] at hw2
      simp only [mem_insert, mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
      · exact hna.1 (by have := congrArg Fin.val (hrow_inj h); dsimp at this; exact this)
      · exact hrc_ne _ _ h
      · exact (mem_sdiff.mp hsq.2.1).2 (mem_union_left _ (h ▸ mem_of_mem_erase (ea _).2))
      · exact hrc_ne _ _ h.symm
      · exact hna.2 (by have := congrArg Fin.val (hcol_inj h); dsimp at this; exact this)
      · exact (mem_sdiff.mp hsq.2.1).2 (mem_union_right _ (h ▸ mem_of_mem_erase (eb _).2))
      · exact (mem_sdiff.mp hsp.2.1).2 (mem_union_left _ (h.symm ▸ mem_of_mem_erase (ea _).2))
      · exact (mem_sdiff.mp hsp.2.1).2 (mem_union_right _ (h.symm ▸ mem_of_mem_erase (eb _).2))
      · exact hzne h
    have hDBp_ne : D ≠ Bf p := fun h => (mem_filter.mp (mem_filter.mp hsp.1).1).2 (h ▸ (mem_filter.mp hD).2)
    have hDBq_ne : D ≠ Bf q := fun h => (mem_filter.mp (mem_filter.mp hsq.1).1).2 (h ▸ (mem_filter.mp hD).2)
    have hBpq_ne : Bf p ≠ Bf q := fun h => by
      have : rowV ⟨p.1 / 3, by omega⟩ ∈ Bf q := h ▸ (hsp.2.2 ▸ mem_insert_self _ _)
      exact disjoint_left.mp hBpq_disj (hsp.2.2 ▸ mem_insert_self _ _) this
    by_contra hno; push Not at hno
    have hD_disj_p : Disjoint D (Bf p) := disjoint_left.mpr fun w hwD hwB => by
      have hwne : w ≠ v0 := fun h => (mem_filter.mp (mem_filter.mp hsp.1).1).2 (h ▸ hwB)
      have hwZ := (hC0_subZ D hD).1 (mem_erase.mpr ⟨hwne, hwD⟩)
      rw [hsp.2.2] at hwB; simp only [mem_insert, mem_singleton] at hwB
      rcases hwB with rfl | rfl | rfl
      · exact (mem_sdiff.mp hwZ).2 (mem_union_left _ (mem_of_mem_erase (ea _).2))
      · exact (mem_sdiff.mp hwZ).2 (mem_union_right _ (mem_of_mem_erase (eb _).2))
      · exact hno.1 hwD
    have hD_disj_q : Disjoint D (Bf q) := disjoint_left.mpr fun w hwD hwB => by
      have hwne : w ≠ v0 := fun h => (mem_filter.mp (mem_filter.mp hsq.1).1).2 (h ▸ hwB)
      have hwZ := (hC0_subZ D hD).1 (mem_erase.mpr ⟨hwne, hwD⟩)
      rw [hsq.2.2] at hwB; simp only [mem_insert, mem_singleton] at hwB
      rcases hwB with rfl | rfl | rfl
      · exact (mem_sdiff.mp hwZ).2 (mem_union_left _ (mem_of_mem_erase (ea _).2))
      · exact (mem_sdiff.mp hwZ).2 (mem_union_right _ (mem_of_mem_erase (eb _).2))
      · exact hno.2 hwD
    exact hCfree D hDC (Bf p) hBpC (Bf q) hBqC hDBp_ne hDBq_ne hBpq_ne hD_disj_p hD_disj_q hBpq_disj
  -- Helper: mask bit membership for a subset S ⊆ Fin 9
  have hmask_bit : ∀ (S : Finset (Fin 9)) (i : Fin 9), (((∑ j ∈ S, 1 <<< j.1) >>> i.1) &&& 1 = 1) ↔ i ∈ S := by
    intro S i
    rw [← beq_iff_eq, shr_and1_eq_testBit, testBit_sum_shl S i, decide_eq_true_eq]
  have hmask_lt512 : ∀ (S : Finset (Fin 9)), (∑ j ∈ S, 1 <<< j.1) < 512 := fun S => by
    have hle : ∑ j ∈ S, 1 <<< j.1 ≤ ∑ j : Fin 9, 1 <<< j.1 := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h511 : ∑ j : Fin 9, 1 <<< j.1 = 511 := by decide
    omega
  -- Split on C0.card = 3 vs C0.card = 2!
  by_cases hC0_3 : C0.card = 3
  · -- C0 has 3 pairwise disjoint blocks on Z, so ANY non-adj pair in T MUST share zf!
    -- Since |T| = |Cg3| >= 6, by grid6_conn_ok ALL of T is in ONE component => two adjacent cells in T share zf, contradiction!
    have hstep : ∀ p q : Fin 9, (((∑ j ∈ T, 1 <<< j.1) >>> p.1) &&& 1 = 1) → (((∑ j ∈ T, 1 <<< j.1) >>> q.1) &&& 1 = 1) →
        gNonAdj p.1 q.1 = true → zf p = zf q := by
      intro p q hp hq hna
      have hpT := (hmask_bit T p).mp hp; have hqT := (hmask_bit T q).mp hq
      by_contra hzne
      -- Every D ∈ C0 hits {zf p, zf q} (size <= 2), impossible since C0 has 3 blocks pairwise disjoint on Z!
      have hsub : C0 ⊆ ({zf p, zf q} : Block13).biUnion fun z => C0.filter fun D => z ∈ D.erase v0 := fun D hD => by
        have hzv : ∀ z ∈ Z, z ≠ v0 := fun z hz h => (mem_sdiff.mp hz).2 (mem_union_left _ (h ▸ hv0a))
        rcases hnonadj_hit p hpT q hqT hna hzne D hD with h1 | h2
        · exact mem_biUnion.mpr ⟨zf p, mem_insert_self _ _, mem_filter.mpr ⟨hD, mem_erase.mpr ⟨hzv _ (hBf_spec p hpT).2.1, h1⟩⟩⟩
        · exact mem_biUnion.mpr ⟨zf q, mem_insert_of_mem (mem_singleton_self _), mem_filter.mpr ⟨hD, mem_erase.mpr ⟨hzv _ (hBf_spec q hqT).2.1, h2⟩⟩⟩
      have hterm : ∀ z ∈ ({zf p, zf q} : Block13), (C0.filter fun D => z ∈ D.erase v0).card ≤ 1 := fun z _ =>
        card_le_one.mpr fun D1 h1 D2 h2 => by
          by_contra hne
          exact disjoint_left.mp (hC0_disj (mem_filter.mp h1).1 (mem_filter.mp h2).1 hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hle := (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul, mul_one])))
      have h2 : ({zf p, zf q} : Block13).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
      omega
    let m := ∑ j ∈ T, 1 <<< j.1
    have hT6 : 6 ≤ T.card := by omega
    have hpop : gPop9 m = T.card := gPop9_eq_card T
    have hconn := all512_spec grid6_conn_ok (hmask_lt512 T)
    have hnotlt : ¬ gPop9 m < 6 := by omega
    rw [if_neg hnotlt, beq_iff_eq] at hconn
    -- Pick the starting element `first` of T; EVERY p ∈ T has zf p = zf first!
    obtain ⟨p0, hp0T⟩ := card_pos.mp (by omega : 0 < T.card)
    have hfind : ∃ f0 ∈ List.range 9, ((m >>> f0) &&& 1 == 1) = true :=
      ⟨p0.1, List.mem_range.mpr p0.2, beq_iff_eq.mpr ((hmask_bit T p0).mpr hp0T)⟩
    obtain ⟨f0, hf0_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hfind)
    have hf0_lt : f0 < 9 := List.mem_range.mp (List.mem_of_find?_eq_some hf0_eq)
    have hf0_bit : (m >>> f0) &&& 1 = 1 := beq_iff_eq.mp (List.find?_some (p := fun i => (m >>> i) &&& 1 == 1) hf0_eq)
    rw [hf0_eq, Option.getD_some] at hconn
    have hall_eq : ∀ p ∈ T, zf p = zf ⟨f0, hf0_lt⟩ := fun p hp => by
      have hp_bit : (gCompMask m f0 >>> p.1) &&& 1 = 1 := by rw [hconn]; exact (hmask_bit T p).mpr hp
      exact (gCompMask_const m ⟨f0, hf0_lt⟩ hf0_bit zf hstep p hp_bit).2
    -- Since |T| >= 6 > 3, two distinct elements of T share a row (pigeonhole on Fin 3), contradicting hzf_ne_adj!
    have hex_same_row : ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p.1 / 3 = q.1 / 3 := by
      by_contra hno; push Not at hno
      have hinj : Set.InjOn (fun p : Fin 9 => (⟨p.1 / 3, by omega⟩ : Fin 3)) ↑T := fun p hp q hq h => by
        by_contra hne; exact hno p (mem_coe.mp hp) q (mem_coe.mp hq) hne (congrArg Fin.val h)
      have hle := card_le_card_of_injOn (fun p : Fin 9 => (⟨p.1 / 3, by omega⟩ : Fin 3)) (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
      rw [card_univ, Fintype.card_fin] at hle; omega
    obtain ⟨p, hpT, q, hqT, hpq, hrow⟩ := hex_same_row
    exact hzf_ne_adj p hpT q hqT hpq (Or.inl hrow) ((hall_eq p hpT).trans (hall_eq q hqT).symm)
  · -- C0.card = 2 (C0 = {D1, D2}) and Cg.card = 9!
    have hCg_le9 : Cg.card ≤ 9 := by rw [ha4, hb4'] at hCg_le; omega
    have hC0_2 : C0.card = 2 := by omega
    have hCg_9 : Cg.card = 9 := by omega
    obtain ⟨D1, D2, hD12, hC0_eq⟩ := card_eq_two.mp hC0_2
    have hD1m : D1 ∈ C0 := hC0_eq ▸ mem_insert_self _ _
    have hD2m : D2 ∈ C0 := hC0_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hD12_disj : Disjoint (D1.erase v0) (D2.erase v0) := hC0_disj hD1m hD2m hD12
    have hT7 : 7 ≤ T.card := by omega
    -- First show EVERY p ∈ T has zf p ∈ D1 ∪ D2! (Else by grid6_conn_ok, ALL of T would share zf p!)
    have hall_in_D12 : ∀ p ∈ T, zf p ∈ D1 ∨ zf p ∈ D2 := by
      by_contra hno; push Not at hno
      obtain ⟨p0, hp0T, hn1, hn2⟩ := hno
      -- For any q ∈ T non-adj to p0: zf q = zf p0 (since zf p0 ∉ D1 and zf p0 ∉ D2, zf q cannot hit both D1 and D2!)
      -- Wait: if zf q ≠ zf p0, then D1 hits {zf p0, zf q} => zf q ∈ D1, AND D2 hits {zf p0, zf q} => zf q ∈ D2, impossible since D1 ∩ D2 = {v0}!
      have hstep_z : ∀ p q : Fin 9, p ∈ T → q ∈ T → gNonAdj p.1 q.1 = true → zf p = zf p0 → zf q = zf p0 := by
        intro p q hp hq hna hpeq
        by_contra hne
        have h1 := hnonadj_hit p hp q hq hna (hpeq.symm ▸ fun h => hne h.symm) D1 hD1m
        have h2 := hnonadj_hit p hp q hq hna (hpeq.symm ▸ fun h => hne h.symm) D2 hD2m
        rw [hpeq] at h1 h2
        have hq1 : zf q ∈ D1 := h1.resolve_left hn1
        have hq2 : zf q ∈ D2 := h2.resolve_left hn2
        have hzv : zf q ≠ v0 := fun h => (mem_sdiff.mp (hBf_spec q hq).2.1).2 (mem_union_left _ (h ▸ hv0a))
        exact disjoint_left.mp hD12_disj (mem_erase.mpr ⟨hzv, hq1⟩) (mem_erase.mpr ⟨hzv, hq2⟩)
      -- By grid6_conn_ok on m = ∑ j ∈ T, ALL of T is reached from p0, so ALL of T has zf = zf p0!
      let m := ∑ j ∈ T, 1 <<< j.1
      have hconn := all512_spec grid6_conn_ok (hmask_lt512 T)
      rw [gPop9_eq_card T, if_neg (by omega : ¬ T.card < 6), beq_iff_eq] at hconn
      -- Notice gCompMask m p0.1 = m (since any two vertices in a connected graph have the same component; use gCompMask_const with f = (fun i => if zf i = zf p0 then 0 else 1)!)
      have hstep_b : ∀ i j : Fin 9, (m >>> i.1) &&& 1 = 1 → (m >>> j.1) &&& 1 = 1 → gNonAdj i.1 j.1 = true →
          (if zf i = zf p0 then (0 : Fin 13) else 1) = (if zf j = zf p0 then 0 else 1) := by
        intro i j hi hj hna
        have hiT := (hmask_bit T i).mp hi; have hjT := (hmask_bit T j).mp hj
        by_cases h1 : zf i = zf p0
        · rw [if_pos h1, if_pos (hstep_z i j hiT hjT hna h1)]
        · by_cases h2 : zf j = zf p0
          · exact absurd (hstep_z j i hjT hiT (by simp only [gNonAdj, Bool.and_eq_true, bne_iff_ne] at hna ⊢; exact ⟨hna.1.symm, hna.2.symm⟩) h2) h1
          · rw [if_neg h1, if_neg h2]
      have hfind : ∃ f0 ∈ List.range 9, ((m >>> f0) &&& 1 == 1) = true :=
        ⟨p0.1, List.mem_range.mpr p0.2, beq_iff_eq.mpr ((hmask_bit T p0).mpr hp0T)⟩
      obtain ⟨f0, hf0_eq⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hfind)
      have hf0_lt : f0 < 9 := List.mem_range.mp (List.mem_of_find?_eq_some hf0_eq)
      have hf0_bit : (m >>> f0) &&& 1 = 1 := beq_iff_eq.mp (List.find?_some (p := fun i => (m >>> i) &&& 1 == 1) hf0_eq)
      rw [hf0_eq, Option.getD_some] at hconn
      have hp0_eq := (gCompMask_const m ⟨f0, hf0_lt⟩ hf0_bit (fun i => if zf i = zf p0 then 0 else 1) hstep_b p0 (by rw [hconn]; exact (hmask_bit T p0).mpr hp0T)).2
      simp only [↓reduceIte] at hp0_eq
      have hall0 : ∀ q ∈ T, zf q = zf p0 := fun q hq => by
        have hq_eq := (gCompMask_const m ⟨f0, hf0_lt⟩ hf0_bit (fun i => if zf i = zf p0 then 0 else 1) hstep_b q (by rw [hconn]; exact (hmask_bit T q).mpr hq)).2
        rw [← hp0_eq] at hq_eq; by_contra hne; rw [if_neg hne] at hq_eq; exact absurd hq_eq (by decide)
      have hex_same_row : ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p.1 / 3 = q.1 / 3 := by
        by_contra hnr; push Not at hnr
        have hinj : Set.InjOn (fun p : Fin 9 => (⟨p.1 / 3, by omega⟩ : Fin 3)) ↑T := fun p hp q hq h => by
          by_contra hne; exact hnr p (mem_coe.mp hp) q (mem_coe.mp hq) hne (congrArg Fin.val h)
        have hle := card_le_card_of_injOn (fun p : Fin 9 => (⟨p.1 / 3, by omega⟩ : Fin 3)) (fun _ _ => mem_coe.mpr (mem_univ _)) hinj
        rw [card_univ, Fintype.card_fin] at hle; omega
      obtain ⟨p, hpT, q, hqT, hpq, hrow⟩ := hex_same_row
      exact hzf_ne_adj p hpT q hqT hpq (Or.inl hrow) ((hall0 p hpT).trans (hall0 q hqT).symm)
    -- Partition T into S0 = {p ∈ T : zf p ∈ D1} and S1 = {p ∈ T : zf p ∈ D2}!
    let S0 := T.filter fun p => zf p ∈ D1
    let S1 := T.filter fun p => zf p ∈ D2
    have hS01_disj : Disjoint S0 S1 := disjoint_left.mpr fun p h1 h2 => by
      have hpT := (mem_filter.mp h1).1
      have hzv : zf p ≠ v0 := fun h => (mem_sdiff.mp (hBf_spec p hpT).2.1).2 (mem_union_left _ (h ▸ hv0a))
      exact disjoint_left.mp hD12_disj (mem_erase.mpr ⟨hzv, (mem_filter.mp h1).2⟩) (mem_erase.mpr ⟨hzv, (mem_filter.mp h2).2⟩)
    have hS01_un : S0 ∪ S1 = T := by
      ext p; simp only [S0, S1, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp; rcases hall_in_D12 p hp with h1 | h2 <;> [exact Or.inl ⟨hp, h1⟩; exact Or.inr ⟨hp, h2⟩]
    let mT := ∑ j ∈ T, 1 <<< j.1
    let m0 := ∑ j ∈ S0, 1 <<< j.1
    let m1 := ∑ j ∈ S1, 1 <<< j.1
    have hm0_sub : (m0 &&& mT) = m0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and]
      by_cases hk9 : k < 9
      · have hb0 : m0.testBit k = decide ((⟨k, hk9⟩ : Fin 9) ∈ S0) := testBit_sum_shl S0 ⟨k, hk9⟩
        have hbT : mT.testBit k = decide ((⟨k, hk9⟩ : Fin 9) ∈ T) := testBit_sum_shl T ⟨k, hk9⟩
        rw [hb0, hbT]; by_cases h : (⟨k, hk9⟩ : Fin 9) ∈ S0
        · simp [h, (mem_filter.mp h).1]
        · simp [h]
      · have h0 : m0.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m0 < 2 ^ 9 from hmask_lt512 S0) (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h0]; simp
    have hm1_eq : mT ^^^ m0 = m1 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor]
      by_cases hk9 : k < 9
      · have hb : ∀ (U : Finset (Fin 9)), (∑ j ∈ U, 1 <<< j.1).testBit k = decide ((⟨k, hk9⟩ : Fin 9) ∈ U) := fun U =>
          testBit_sum_shl U ⟨k, hk9⟩
        rw [hb T, hb S0, hb S1]
        by_cases h0 : (⟨k, hk9⟩ : Fin 9) ∈ S0
        · have hT : (⟨k, hk9⟩ : Fin 9) ∈ T := (mem_filter.mp h0).1
          have h1 : (⟨k, hk9⟩ : Fin 9) ∉ S1 := fun h1 => disjoint_left.mp hS01_disj h0 h1
          simp [h0, hT, h1]
        · by_cases hT : (⟨k, hk9⟩ : Fin 9) ∈ T
          · have h1 : (⟨k, hk9⟩ : Fin 9) ∈ S1 := by
              rw [← hS01_un] at hT; exact (mem_union.mp hT).resolve_left h0
            simp [h0, hT, h1]
          · have h1 : (⟨k, hk9⟩ : Fin 9) ∉ S1 := fun h1 => hT (mem_filter.mp h1).1
            simp [h0, hT, h1]
      · have h0 : m0.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m0 < 2 ^ 9 from hmask_lt512 S0) (Nat.pow_le_pow_right (by omega) (by omega)))
        have h1 : m1.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show m1 < 2 ^ 9 from hmask_lt512 S1) (Nat.pow_le_pow_right (by omega) (by omega)))
        have hT : mT.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show mT < 2 ^ 9 from hmask_lt512 T) (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hT, h0, h1]; rfl
    -- Prove gValidSi m0 = true and gValidSi m1 = true!
    have hvalid_part : ∀ (U : Finset (Fin 9)) (D_ : Block13), U ⊆ T → (∀ p ∈ U, zf p ∈ D_) → (D_ = D1 ∨ D_ = D2) →
        gValidSi (∑ j ∈ U, 1 <<< j.1) = true ∧ (∀ (s : Fin 9), s ∈ U → ∀ p : Fin 9, (gCompMask (∑ j ∈ U, 1 <<< j.1) s.1 >>> p.1) &&& 1 = 1 → p ∈ U ∧ zf p = zf s) := by
      intro U D_ hUT hUD hD_eq
      let mU := ∑ j ∈ U, 1 <<< j.1
      have hstepU : ∀ i j : Fin 9, (mU >>> i.1) &&& 1 = 1 → (mU >>> j.1) &&& 1 = 1 → gNonAdj i.1 j.1 = true → zf i = zf j := by
        intro i j hi hj hna
        have hiU := (hmask_bit U i).mp hi; have hjU := (hmask_bit U j).mp hj
        by_contra hne
        have hzv : ∀ q ∈ U, zf q ≠ v0 := fun q hq h => (mem_sdiff.mp (hBf_spec q (hUT hq)).2.1).2 (mem_union_left _ (h ▸ hv0a))
        rcases hD_eq with rfl | rfl
        · rcases hnonadj_hit i (hUT hiU) j (hUT hjU) hna hne D2 hD2m with h1 | h2
          · exact disjoint_left.mp hD12_disj (mem_erase.mpr ⟨hzv i hiU, hUD i hiU⟩) (mem_erase.mpr ⟨hzv i hiU, h1⟩)
          · exact disjoint_left.mp hD12_disj (mem_erase.mpr ⟨hzv j hjU, hUD j hjU⟩) (mem_erase.mpr ⟨hzv j hjU, h2⟩)
        · rcases hnonadj_hit i (hUT hiU) j (hUT hjU) hna hne D1 hD1m with h1 | h2
          · exact disjoint_left.mp hD12_disj (mem_erase.mpr ⟨hzv i hiU, h1⟩) (mem_erase.mpr ⟨hzv i hiU, hUD i hiU⟩)
          · exact disjoint_left.mp hD12_disj (mem_erase.mpr ⟨hzv j hjU, h2⟩) (mem_erase.mpr ⟨hzv j hjU, hUD j hjU⟩)
      have hcomp_const : ∀ (s : Fin 9), s ∈ U → ∀ p : Fin 9, (gCompMask mU s.1 >>> p.1) &&& 1 = 1 → p ∈ U ∧ zf p = zf s := fun s hs p hp => by
        have h1 := gCompMask_const mU s ((hmask_bit U s).mpr hs) zf hstepU p hp
        exact ⟨(hmask_bit U p).mp h1.1, h1.2⟩
      refine ⟨?_, hcomp_const⟩
      unfold gValidSi; rw [List.all_eq_true]; intro i hi9
      have hi9' := List.mem_range.mp hi9
      split_ifs with h0
      · rfl
      · have hiU : (⟨i, hi9'⟩ : Fin 9) ∈ U := (hmask_bit U ⟨i, hi9'⟩).mp (by
          have hle1 : (mU >>> i) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
          have hne0 : (mU >>> i) &&& 1 ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
          dsimp only [mU] at hle1 hne0 ⊢; omega)
        unfold gIsPartPerm; rw [List.all_eq_true]; intro a ha9
        have ha9' := List.mem_range.mp ha9
        split_ifs with ha0
        · rfl
        · rw [beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.testBit_and, Nat.testBit_xor, testBit_one_shl]
          have hcm_lt : gCompMask mU i < 512 := by
            have hle : gCompMask mU i ≤ mU := by
              unfold gCompMask gReachStep; exact Nat.and_le_right
            exact lt_of_le_of_lt hle (hmask_lt512 U)
          by_cases hb9 : b < 9
          · by_cases hba : a = b
            · subst hba
              have ha_bit : (gCompMask mU i).testBit a = true := by
                have hle1 : (gCompMask mU i >>> a) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
                have hne0 : (gCompMask mU i >>> a) &&& 1 ≠ 0 := fun h => ha0 (beq_iff_eq.mpr h)
                rw [← shr_and1_eq_testBit]; exact beq_iff_eq.mpr (by omega)
              dsimp only [mU] at ha_bit; simp [ha_bit]
            · simp only [hba, decide_false, Bool.xor_false]
              cases hcb : (gCompMask mU i).testBit b
              · simp
              · have ha_bit : (gCompMask mU i >>> a) &&& 1 = 1 := by
                  have hle1 : (gCompMask mU i >>> a) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
                  have hne0 : (gCompMask mU i >>> a) &&& 1 ≠ 0 := fun h => ha0 (beq_iff_eq.mpr h)
                  omega
                have hb_bit : (gCompMask mU i >>> b) &&& 1 = 1 :=
                  beq_iff_eq.mp ((shr_and1_eq_testBit _ _).trans hcb)
                have ha' := hcomp_const ⟨i, hi9'⟩ hiU ⟨a, ha9'⟩ ha_bit
                have hb' := hcomp_const ⟨i, hi9'⟩ hiU ⟨b, hb9⟩ hb_bit
                have hab : (⟨a, ha9'⟩ : Fin 9) ≠ ⟨b, hb9⟩ := fun h => hba (Fin.ext_iff.mp h)
                have hna : gNonAdj a b = true := by
                  by_contra hna
                  have hna' : a / 3 = b / 3 ∨ a % 3 = b % 3 := by
                    unfold gNonAdj at hna; simp only [Bool.and_eq_true, bne_iff_ne, not_and, not_not] at hna
                    by_cases h1 : a / 3 = b / 3
                    · exact Or.inl h1
                    · exact Or.inr (hna h1)
                  exact hzf_ne_adj ⟨a, ha9'⟩ (hUT ha'.1) ⟨b, hb9⟩ (hUT hb'.1) hab hna' (ha'.2.trans hb'.2.symm)
                have hmask_eq := List.all_eq_true.mp (List.all_eq_true.mp gNonAdjMask_bit a (List.mem_range.mpr ha9')) b (List.mem_range.mpr hb9)
                rw [beq_iff_eq] at hmask_eq
                rw [hmask_eq, hna]; rfl
          · have hlt2b : gCompMask mU i < 2 ^ b := lt_of_lt_of_le (show gCompMask mU i < 2 ^ 9 from hcm_lt) (Nat.pow_le_pow_right (by omega) (by omega))
            have hc0 : (gCompMask mU i).testBit b = false := Nat.testBit_lt_two_pow hlt2b
            have hba : a ≠ b := by omega
            dsimp only [mU] at hc0; simp [hc0, hba]
    obtain ⟨hval0, hcc0⟩ := hvalid_part S0 D1 (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2) (Or.inl rfl)
    obtain ⟨hval1, hcc1⟩ := hvalid_part S1 D2 (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2) (Or.inr rfl)
    have hm0_mem : m0 ∈ validGridMasks := by
      have hc := all512_spec validGridMasks_complete (hmask_lt512 S0)
      rw [hval0] at hc; simpa using hc
    have hm1_mem : m1 ∈ validGridMasks := by
      have hc := all512_spec validGridMasks_complete (hmask_lt512 S1)
      rw [hval1] at hc; simpa using hc
    have hm01_and : m0 &&& m1 = 0 := by
      rw [← hm1_eq]; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      have hsub := congrArg (fun x => x.testBit k) hm0_sub
      rw [Nat.testBit_and] at hsub
      cases h0 : m0.testBit k <;> cases hT : mT.testBit k <;> simp_all
    have hm01_or : m0 ||| m1 = mT := by
      rw [← hm1_eq]; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_xor]
      have hsub := congrArg (fun x => x.testBit k) hm0_sub
      rw [Nat.testBit_and] at hsub
      cases h0 : m0.testBit k <;> cases hT : mT.testBit k <;> simp_all
    have h78 := List.all_eq_true.mp (List.all_eq_true.mp grid78_ok m0 hm0_mem) m1 hm1_mem
    rw [if_neg (by simp [hm01_and]), hm01_or, gPop9_eq_card T] at h78
    -- If T.card >= 8: immediate contradiction from grid78_ok!
    by_cases hT8 : 8 ≤ T.card
    · rw [if_pos hT8] at h78; exact Bool.noConfusion h78
    · -- T.card = 7! So Cg3.card = 7, meaning Cg \ Cg3 has TWO 4-blocks!
      -- Thus D1, D2 MUST be 3-blocks (|D1.erase v0| = |D2.erase v0| = 2)!
      have hT7eq : T.card = 7 := by omega
      have hCg4_2 : (Cg \ Cg3).card = 2 := by
        have h1 : (Cg \ Cg3).card + Cg3.card = Cg.card := card_sdiff_add_card_eq_card (filter_subset (fun B : Block13 => B.card = 3) Cg)
        omega
      have hCg4_sub : Cg \ Cg3 ⊆ C.filter fun B => B.card = 4 := fun B hB => by
        have hBg := (mem_sdiff.mp hB).1; have hn3 := (mem_sdiff.mp hB).2; have hBC := (mem_filter.mp hBg).1
        have hge := (mem_filter.mp (hCL hBC)).2; have hle := hb4 B (mem_filter.mp (hCL hBC)).1
        exact mem_filter.mpr ⟨hBC, by have : B.card ≠ 3 := fun h => hn3 (mem_filter.mpr ⟨hBg, h⟩); omega⟩
      have hC0_card3 : ∀ D ∈ C0, D.card = 3 := fun D hD => by
        have hDC := (mem_filter.mp hD).1; have hge := (mem_filter.mp (hCL hDC)).2; have hle := hb4 D (mem_filter.mp (hCL hDC)).1
        by_contra hne3
        have hDn : D ∉ Cg \ Cg3 := fun h => (mem_filter.mp (mem_sdiff.mp h).1).2 (mem_filter.mp hD).2
        have hle2 := (card_le_card (insert_subset (mem_filter.mpr ⟨hDC, by omega⟩) hCg4_sub)).trans hC4_le2
        rw [card_insert_of_notMem hDn, hCg4_2] at hle2; omega
      have hD1e2 : (D1.erase v0).card = 2 := by rw [card_erase_of_mem (mem_filter.mp hD1m).2, hC0_card3 D1 hD1m]
      have hD2e2 : (D2.erase v0).card = 2 := by rw [card_erase_of_mem (mem_filter.mp hD2m).2, hC0_card3 D2 hD2m]
      -- Bound gNumComps m0 <= |D1.erase v0| = 2 and gNumComps m1 <= |D2.erase v0| = 2!
      have hnc_le : ∀ (U : Finset (Fin 9)) (D_ : Block13) (hUT : U ⊆ T) (hUD : ∀ p ∈ U, zf p ∈ D_)
          (hD_eq : D_ = D1 ∨ D_ = D2)
          (hcc : ∀ (s : Fin 9), s ∈ U → ∀ p : Fin 9, (gCompMask (∑ j ∈ U, 1 <<< j.1) s.1 >>> p.1) &&& 1 = 1 → p ∈ U ∧ zf p = zf s),
          gNumComps (∑ j ∈ U, 1 <<< j.1) ≤ (D_.erase v0).card := by
        intro U D_ hUT hUD hD_eq hcc
        let mU := ∑ j ∈ U, 1 <<< j.1
        -- The min-index representatives `Reps` map injectively via `zf` into `D_.erase v0`!
        let Reps : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 =>
          ((mU >>> i.1) &&& 1 = 1) ∧ ∀ j : Fin 9, j.1 < i.1 → (gCompMask mU i.1 >>> j.1) &&& 1 = 0
        have hnc_eq : gNumComps mU = Reps.card := by
          unfold gNumComps
          have hfl : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a i =>
              if (mU >>> i) &&& 1 == 0 then a
              else if (List.range i).all fun j => (gCompMask mU i >>> j) &&& 1 == 0 then a + 1 else a) acc =
              acc + (l.map fun i => if (mU >>> i) &&& 1 == 0 then 0 else if (List.range i).all fun j => (gCompMask mU i >>> j) &&& 1 == 0 then 1 else 0).sum := by
            intro l; induction l with
            | nil => intro acc; simp
            | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
          rw [hfl, zero_add]
          have hr : List.range 9 = (List.finRange 9).map Fin.val := by decide
          rw [hr, List.map_map, ← Fin.sum_univ_def, card_filter]
          refine sum_congr rfl fun i _ => ?_
          dsimp only [Function.comp_apply]
          have hle1 : (mU >>> i.1) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
          by_cases hm0' : (mU >>> i.1) &&& 1 = 0
          · simp [hm0']
          · have hm1' : (mU >>> i.1) &&& 1 = 1 := by omega
            have hall_iff : ((List.range i.1).all fun j => (gCompMask mU i.1 >>> j) &&& 1 == 0) = true ↔
                ∀ j : Fin 9, j.1 < i.1 → (gCompMask mU i.1 >>> j.1) &&& 1 = 0 := by
              rw [List.all_eq_true]; constructor
              · intro h j hj; exact beq_iff_eq.mp (h j.1 (List.mem_range.mpr hj))
              · intro h j hj; have hjlt := List.mem_range.mp hj; exact beq_iff_eq.mpr (h ⟨j, by omega⟩ hjlt)
            by_cases hall : ∀ j : Fin 9, j.1 < i.1 → (gCompMask mU i.1 >>> j.1) &&& 1 = 0
            · rw [if_neg (by rw [hm1']; decide), if_pos (hall_iff.mpr hall), if_pos ⟨hm1', hall⟩]
            · have hfal : ((List.range i.1).all fun j => (gCompMask mU i.1 >>> j) &&& 1 == 0) = false := by
                cases h : ((List.range i.1).all fun j => (gCompMask mU i.1 >>> j) &&& 1 == 0)
                · rfl
                · exact absurd (hall_iff.mp h) hall
              rw [if_neg (by rw [hm1']; decide), if_neg (by rw [hfal]; decide), if_neg (fun h => hall h.2)]
        rw [hnc_eq]
        -- Wait: can two distinct Reps i1 < i2 have zf i1 = zf i2?
        -- If zf i1 = zf i2, then i1 and i2 are in DIFFERENT rows and DIFFERENT cols (by hzf_ne_adj!),
        -- so gNonAdj i2 i1 = true, so i1 is in gCompMask mU i2, contradicting i2 ∈ Reps!!
        refine card_le_card_of_injOn zf (fun i hi => by
          have hiU := (hmask_bit U i).mp (mem_filter.mp (mem_coe.mp hi)).2.1
          have hzv : zf i ≠ v0 := fun h => (mem_sdiff.mp (hBf_spec i (hUT hiU)).2.1).2 (mem_union_left _ (h ▸ hv0a))
          exact mem_coe.mpr (mem_erase.mpr ⟨hzv, hUD i hiU⟩)) ?_
        intro i1 h1 i2 h2 heq
        by_contra hne
        have hi1m := (mem_filter.mp (mem_coe.mp h1)).2; have hi2m := (mem_filter.mp (mem_coe.mp h2)).2
        have hi1U := (hmask_bit U i1).mp hi1m.1; have hi2U := (hmask_bit U i2).mp hi2m.1
        have hna : gNonAdj i1.1 i2.1 = true := by
          unfold gNonAdj; simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun hr => hzf_ne_adj i1 (hUT hi1U) i2 (hUT hi2U) hne (Or.inl hr) heq,
                 fun hc => hzf_ne_adj i1 (hUT hi1U) i2 (hUT hi2U) hne (Or.inr hc) heq⟩
        -- One of i1, i2 has smaller index; that one lies in gCompMask of the larger!
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hi2m.2 i1 hlt
          have h1 := gCompMask_step mU i2 i1 hi1m.1 (by unfold gNonAdj at hna ⊢; simp only [Bool.and_eq_true, bne_iff_ne] at hna ⊢; exact ⟨hna.1.symm, hna.2.symm⟩)
          omega
        · have := hi1m.2 i2 hgt
          have h1 := gCompMask_step mU i1 i2 hi2m.1 hna
          omega
      have hnc0 : gNumComps m0 ≤ 2 := (hnc_le S0 D1 (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2) (Or.inl rfl) hcc0).trans hD1e2.le
      have hnc1 : gNumComps m1 ≤ 2 := (hnc_le S1 D2 (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2) (Or.inr rfl) hcc1).trans hD2e2.le
      -- Apply grid78_ok!
      rw [if_neg (by omega : ¬ T.card ≥ 8), hT7eq, if_neg (by decide : (7 != 7) ≠ true),
        if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega)] at h78
      have hgf2 := h78
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hgf2
      obtain ⟨⟨hnc0_eq2, hnc1_eq2⟩, hmiss_hit⟩ := hgf2
      -- Pick the two 4-blocks B1, B2 ∈ Cg \ Cg3! Their cells p1, p2 ∉ T!
      obtain ⟨B1, B2, hB12, hCg4_eq⟩ := card_eq_two.mp hCg4_2
      have hB1m : B1 ∈ Cg \ Cg3 := hCg4_eq ▸ mem_insert_self _ _
      have hB2m : B2 ∈ Cg \ Cg3 := hCg4_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      -- Every B ∈ Cg \ Cg3 avoids ALL z ∈ (D1.erase v0) ∪ (D2.erase v0)!
      have hB4_avoids_D : ∀ B ∈ Cg \ Cg3, ∀ z ∈ D1.erase v0 ∪ D2.erase v0, z ∉ B := by
        intro B hBm z hz hzB
        have hBg := (mem_sdiff.mp hBm).1; have hBC := (mem_filter.mp hBg).1
        let p := cellOf B
        have hp_nT : p ∉ T := fun hpT => by
          obtain ⟨B', hB'3, hce⟩ := mem_image.mp hpT
          have heq : B' = B := hcell_inj (mem_coe.mpr (mem_filter.mp hB'3).1) (mem_coe.mpr hBg) hce
          exact (mem_sdiff.mp hBm).2 (heq ▸ hB'3)
        have hpm0 : ((mT >>> p.1) &&& 1 == 1) = false := by
          cases h : ((mT >>> p.1) &&& 1 == 1)
          · rfl
          · exact absurd ((hmask_bit T p).mp (beq_iff_eq.mp h)) hp_nT
        have hphit := hmiss_hit p.1 p.2
        rw [if_neg (fun h => hp_nT ((hmask_bit T p).mp h)), Bool.and_eq_true] at hphit
        -- z ∈ D1.erase v0 (or D2.erase v0): since gNumComps m0 = 2 = |D1.erase v0|, z = zf i for some i ∈ S0!
        have h_in_image : ∀ (U : Finset (Fin 9)) (D_ : Block13) (hUT : U ⊆ T) (hUD : ∀ q ∈ U, zf q ∈ D_)
            (hD_eq : D_ = D1 ∨ D_ = D2) (hDe2 : (D_.erase v0).card = 2)
            (hcc : ∀ (s : Fin 9), s ∈ U → ∀ q : Fin 9, (gCompMask (∑ j ∈ U, 1 <<< j.1) s.1 >>> q.1) &&& 1 = 1 → q ∈ U ∧ zf q = zf s)
            (hnc2 : gNumComps (∑ j ∈ U, 1 <<< j.1) = 2) (hph : gHitsAllComps (∑ j ∈ U, 1 <<< j.1) p.1 = true),
            z ∈ D_.erase v0 → False := by
          intro U D_ hUT hUD hD_eq hDe2 hcc hnc2 hph hzD
          let mU := ∑ j ∈ U, 1 <<< j.1
          -- Since Reps.card = 2 = (D_.erase v0).card and zf maps Reps injectively into D_.erase v0, z = zf i for some i ∈ U!
          let Reps : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 =>
            ((mU >>> i.1) &&& 1 = 1) ∧ ∀ j : Fin 9, j.1 < i.1 → (gCompMask mU i.1 >>> j.1) &&& 1 = 0
          have hUimg : (U.image zf) = D_.erase v0 := by
            have hsub : U.image zf ⊆ D_.erase v0 := fun y hy => by
              obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
              have hzv : zf q ≠ v0 := fun h => (mem_sdiff.mp (hBf_spec q (hUT hq)).2.1).2 (mem_union_left _ (h ▸ hv0a))
              exact mem_erase.mpr ⟨hzv, hUD q hq⟩
            -- Reps ⊆ U and Reps.card = 2 (same proof as hnc_le!), and zf is injective on Reps => (U.image zf).card >= 2!
            -- Wait: re-prove Reps.card = gNumComps mU = 2 cleanly:
            have hR2 : 2 ≤ (U.image zf).card := by
              have hle_nc : gNumComps mU ≤ (U.image zf).card := by
                have hfl : ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a i =>
                    if (mU >>> i) &&& 1 == 0 then a
                    else if (List.range i).all fun j => (gCompMask mU i >>> j) &&& 1 == 0 then a + 1 else a) acc =
                    acc + (l.map fun i => if (mU >>> i) &&& 1 == 0 then 0 else if (List.range i).all fun j => (gCompMask mU i >>> j) &&& 1 == 0 then 1 else 0).sum := by
                  intro l; induction l with
                  | nil => intro acc; simp
                  | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> omega
                have hReq : gNumComps mU = Reps.card := by
                  unfold gNumComps; rw [hfl, zero_add]
                  have hr : List.range 9 = (List.finRange 9).map Fin.val := by decide
                  rw [hr, List.map_map, ← Fin.sum_univ_def, card_filter]
                  refine sum_congr rfl fun i _ => ?_
                  dsimp only [Function.comp_apply]
                  have hle1 : (mU >>> i.1) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
                  by_cases hm0' : (mU >>> i.1) &&& 1 = 0
                  · simp [hm0']
                  · have hm1' : (mU >>> i.1) &&& 1 = 1 := by omega
                    have hall_iff : ((List.range i.1).all fun j => (gCompMask mU i.1 >>> j) &&& 1 == 0) = true ↔
                        ∀ j : Fin 9, j.1 < i.1 → (gCompMask mU i.1 >>> j.1) &&& 1 = 0 := by
                      rw [List.all_eq_true]; constructor
                      · intro h j hj; exact beq_iff_eq.mp (h j.1 (List.mem_range.mpr hj))
                      · intro h j hj; have hjlt := List.mem_range.mp hj; exact beq_iff_eq.mpr (h ⟨j, by omega⟩ hjlt)
                    by_cases hall : ∀ j : Fin 9, j.1 < i.1 → (gCompMask mU i.1 >>> j.1) &&& 1 = 0
                    · rw [if_neg (by rw [hm1']; decide), if_pos (hall_iff.mpr hall), if_pos ⟨hm1', hall⟩]
                    · have hfal : ((List.range i.1).all fun j => (gCompMask mU i.1 >>> j) &&& 1 == 0) = false := by
                        cases h : ((List.range i.1).all fun j => (gCompMask mU i.1 >>> j) &&& 1 == 0)
                        · rfl
                        · exact absurd (hall_iff.mp h) hall
                      rw [if_neg (by rw [hm1']; decide), if_neg (by rw [hfal]; decide), if_neg (fun h => hall h.2)]
                rw [hReq]
                refine card_le_card_of_injOn zf (fun i hi => mem_coe.mpr (mem_image.mpr ⟨i, (hmask_bit U i).mp (mem_filter.mp (mem_coe.mp hi)).2.1, rfl⟩)) ?_
                intro i1 h1 i2 h2 heq
                by_contra hne
                have hi1m := (mem_filter.mp (mem_coe.mp h1)).2; have hi2m := (mem_filter.mp (mem_coe.mp h2)).2
                have hi1U := (hmask_bit U i1).mp hi1m.1; have hi2U := (hmask_bit U i2).mp hi2m.1
                have hna : gNonAdj i1.1 i2.1 = true := by
                  unfold gNonAdj; simp only [Bool.and_eq_true, bne_iff_ne]
                  exact ⟨fun hr => hzf_ne_adj i1 (hUT hi1U) i2 (hUT hi2U) hne (Or.inl hr) heq,
                         fun hc => hzf_ne_adj i1 (hUT hi1U) i2 (hUT hi2U) hne (Or.inr hc) heq⟩
                rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
                · have := hi2m.2 i1 hlt
                  have h1 := gCompMask_step mU i2 i1 hi1m.1 (by unfold gNonAdj at hna ⊢; simp only [Bool.and_eq_true, bne_iff_ne] at hna ⊢; exact ⟨hna.1.symm, hna.2.symm⟩)
                  omega
                · have := hi1m.2 i2 hgt
                  have h1 := gCompMask_step mU i1 i2 hi2m.1 hna
                  omega
              have hnc2' : gNumComps mU = 2 := hnc2
              omega
            exact eq_of_subset_of_card_le hsub (by omega)
          rw [← hUimg] at hzD
          obtain ⟨i, hiU, hzi⟩ := mem_image.mp hzD
          unfold gHitsAllComps at hph
          have hi_hit := List.all_eq_true.mp hph i.1 (List.mem_range.mpr i.2)
          have him1 : (mU >>> i.1) &&& 1 = 1 := (hmask_bit U i).mpr hiU
          rw [if_neg (by rw [him1]; decide)] at hi_hit
          have hne0 : (gCompMask mU i.1 &&& (511 ^^^ gNonAdjMask p.1)) ≠ 0 := bne_iff_ne.mp hi_hit
          have hex_j : ∃ j : Fin 9, (gCompMask mU i.1 &&& (511 ^^^ gNonAdjMask p.1)).testBit j.1 = true := by
            by_contra hall; push Not at hall
            apply hne0; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
            by_cases hk : k < 9
            · exact Bool.eq_false_iff.mpr (hall ⟨k, hk⟩)
            · rw [Nat.testBit_and, Nat.testBit_xor]
              have h511 : (511 : ℕ).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 511 < 2 ^ 9) (Nat.pow_le_pow_right (by omega) (by omega)))
              have hna0 : (gNonAdjMask p.1).testBit k = false :=
                Nat.testBit_lt_two_pow (lt_of_lt_of_le ((fun q : Fin 9 => by fin_cases q <;> decide : ∀ q : Fin 9, gNonAdjMask q.1 < 2 ^ 9) p) (Nat.pow_le_pow_right (by omega) (by omega)))
              rw [h511, hna0]; simp
          obtain ⟨j, hj⟩ := hex_j
          rw [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true] at hj
          have hj_bit : (gCompMask mU i.1 >>> j.1) &&& 1 = 1 := beq_iff_eq.mp ((shr_and1_eq_testBit _ _).trans hj.1)
          have h511j : (511 : ℕ).testBit j.1 = true := by fin_cases j <;> decide
          have hna_f : gNonAdj p.1 j.1 = false := by
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp gNonAdjMask_bit p.1 (List.mem_range.mpr p.2)) j.1 (List.mem_range.mpr j.2)
            rw [beq_iff_eq] at h1
            have h2 := hj.2; rw [h511j, Bool.true_xor, Bool.not_eq_true'] at h2
            exact h1.symm.trans h2
          have hjc := hcc i hiU j hj_bit
          have hzj : zf j = z := hjc.2.trans hzi
          have hsj := hBf_spec j (hUT hjc.1)
          have hBsp := (hCg_cell B hBg).choose_spec
          have hp_def : (hCg_cell B hBg).choose = p := by simp [p, cellOf, dif_pos hBg]
          rw [hp_def] at hBsp
          have hBne : B ≠ Bf j := fun h => (mem_sdiff.mp hBm).2 (h ▸ hsj.1)
          have hjadj : j.1 / 3 = p.1 / 3 ∨ j.1 % 3 = p.1 % 3 := by
            unfold gNonAdj at hna_f; simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hna_f
            exact hna_f.imp Eq.symm Eq.symm
          rcases hjadj with hr | hc
          · have hreq : (⟨j.1 / 3, by omega⟩ : Fin 3) = ⟨p.1 / 3, by omega⟩ := Fin.ext hr
            have hrz : rowV ⟨p.1 / 3, by omega⟩ ≠ z := fun h => (mem_sdiff.mp (hzj ▸ hsj.2.1)).2 (mem_union_left _ (h ▸ mem_of_mem_erase (ea _).2))
            have h2c : 2 ≤ (B ∩ Bf j).card := by
              have hsub : ({rowV ⟨p.1 / 3, by omega⟩, z} : Block13) ⊆ B ∩ Bf j :=
                insert_subset (mem_inter.mpr ⟨hBsp.1, hsj.2.2 ▸ (hreq ▸ mem_insert_self _ _)⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hsj.2.2 ▸ (hzj ▸ by simp)⟩))
              have := card_le_card hsub; rw [card_pair hrz] at this; exact this
            have := hlin B (mem_filter.mp (hCL hBC)).1 (Bf j) (mem_filter.mp (hCL (mem_filter.mp (mem_filter.mp hsj.1).1).1)).1 hBne; omega
          · have hceq : (⟨j.1 % 3, by omega⟩ : Fin 3) = ⟨p.1 % 3, by omega⟩ := Fin.ext hc
            have hcz : colV ⟨p.1 % 3, by omega⟩ ≠ z := fun h => (mem_sdiff.mp (hzj ▸ hsj.2.1)).2 (mem_union_right _ (h ▸ mem_of_mem_erase (eb _).2))
            have h2c : 2 ≤ (B ∩ Bf j).card := by
              have hsub : ({colV ⟨p.1 % 3, by omega⟩, z} : Block13) ⊆ B ∩ Bf j :=
                insert_subset (mem_inter.mpr ⟨hBsp.2.1, hsj.2.2 ▸ (hceq ▸ by simp)⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hsj.2.2 ▸ (hzj ▸ by simp)⟩))
              have := card_le_card hsub; rw [card_pair hcz] at this; exact this
            have := hlin B (mem_filter.mp (hCL hBC)).1 (Bf j) (mem_filter.mp (hCL (mem_filter.mp (mem_filter.mp hsj.1).1).1)).1 hBne; omega
        rcases mem_union.mp hz with h1 | h2
        · exact h_in_image S0 D1 (filter_subset _ _) (fun q hq => (mem_filter.mp hq).2) (Or.inl rfl) hD1e2 hcc0 hnc0_eq2 hphit.1 h1
        · exact h_in_image S1 D2 (filter_subset _ _) (fun q hq => (mem_filter.mp hq).2) (Or.inr rfl) hD2e2 hcc1 hnc1_eq2 hphit.2 h2
      -- Now BOTH B1 ∩ Z (card 2) and B2 ∩ Z (card 2) lie in Z \ (D1.erase v0 ∪ D2.erase v0) (card 2)!
      let Zrem := Z \ (D1.erase v0 ∪ D2.erase v0)
      have hZrem2 : Zrem.card = 2 := by
        have hsub : D1.erase v0 ∪ D2.erase v0 ⊆ Z := union_subset (hC0_subZ D1 hD1m).1 (hC0_subZ D2 hD2m).1
        rw [card_sdiff_of_subset hsub, card_union_of_disjoint hD12_disj, hZ6, hD1e2, hD2e2]
      have hB_eq_Zrem : ∀ B ∈ Cg \ Cg3, Zrem ⊆ B := fun B hBm => by
        have hBg := (mem_sdiff.mp hBm).1
        have hB4 : B.card = 4 := (mem_filter.mp (hCg4_sub hBm)).2
        obtain ⟨p, hrB, hcB, hsubZ⟩ := hCg_cell B hBg
        let r : Fin 3 := ⟨p.1 / 3, by omega⟩; let c : Fin 3 := ⟨p.1 % 3, by omega⟩
        have hsub2 : ({rowV r, colV c} : Block13) ⊆ B := insert_subset hrB (singleton_subset_iff.mpr hcB)
        have hBZ_sub : B \ {rowV r, colV c} ⊆ Zrem := fun z hz =>
          mem_sdiff.mpr ⟨hsubZ hz, fun hd => hB4_avoids_D B hBm z hd (mem_sdiff.mp hz).1⟩
        have hBZ2 : (B \ {rowV r, colV c}).card = 2 := by rw [card_sdiff_of_subset hsub2, card_pair (hrc_ne r c), hB4]
        have heq : B \ {rowV r, colV c} = Zrem := eq_of_subset_of_card_le hBZ_sub (by omega)
        rw [← heq]; exact sdiff_subset
      have h2c : 2 ≤ (B1 ∩ B2).card := by
        have hsub : Zrem ⊆ B1 ∩ B2 := subset_inter (hB_eq_Zrem B1 hB1m) (hB_eq_Zrem B2 hB2m)
        have := card_le_card hsub; omega
      have := hlin B1 (mem_filter.mp (hCL (mem_filter.mp (mem_sdiff.mp hB1m).1).1)).1
        B2 (mem_filter.mp (hCL (mem_filter.mp (mem_sdiff.mp hB2m).1).1)).1 hB12; omega


end E19H4Obs

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H4 := by
  intro L L3 hlin hb4 hn4 hor
  rcases hor with ⟨b, a, D, K, hbL, haL, hDL, hb_int, ha_disj, hD_db, hD_ha, ha_db, ha_hb, hKL, hK3, hKint, hKb, hKa, hKD, hKnb, hKna, hKnD⟩ |
    ⟨C, a, b, hCL, hC11, hCfree, hCno5, haL, hbL, hab, hanC, hbnC, hab_int, ha_hit, hb_hit⟩
  · exact E19H4Obs.no_K6_D_I2_av3_of_n4_le_4 L hlin hb4 hn4 b a D hbL haL hDL hb_int ha_disj hD_db hD_ha ha_db ha_hb
      K hKL hK3 hKint hKb hKa hKD hKnb hKna hKnD
  · exact E19H4Obs.no_11comp_K2_of_n4_le_4 L hlin hb4 hn4 C hCL hC11 hCfree hCno5 a b haL hbL hab hanC hbnC hab_int ha_hit hb_hit
