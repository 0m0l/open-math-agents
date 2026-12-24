import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1

open Finset
open scoped Classical

private lemma list_nodup_of_toFinset_card {α : Type*} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    simp only [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t
    · rw [insert_eq_of_mem (List.mem_toFinset.mpr ha)] at h
      have := List.toFinset_card_le t; omega
    · rw [card_insert_of_notMem (by simpa using ha)] at h
      exact List.nodup_cons.mpr ⟨ha, ih (by omega)⟩

private def pc5 (m : ℕ) : ℕ :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0)

private def m01Lit : List ℕ := [0, 1, 2, 4, 8, 16]
private def m12Lit : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16, 17, 18, 20, 24]

private lemma mem_m01Lit (m : ℕ) (hlt : m < 32) (hpc : pc5 m ≤ 1) : m ∈ m01Lit := by
  have : ∀ n : Fin 32, pc5 n.1 ≤ 1 → n.1 ∈ m01Lit := by decide
  exact this ⟨m, hlt⟩ hpc

private lemma mem_m12Lit (m : ℕ) (hlt : m < 32) (h1 : 1 ≤ pc5 m) (h2 : pc5 m ≤ 2) : m ∈ m12Lit := by
  have : ∀ n : Fin 32, 1 ≤ pc5 n.1 → pc5 n.1 ≤ 2 → n.1 ∈ m12Lit := by decide
  exact this ⟨m, hlt⟩ h1 h2

private lemma pc5_eq_zero_iff (m : ℕ) (hlt : m < 32) : pc5 m = 0 ↔ m = 0 := by
  have : ∀ n : Fin 32, pc5 n.1 = 0 ↔ n.1 = 0 := by decide
  exact this ⟨m, hlt⟩

private def tri443Check (ba : ℕ) : Bool :=
  let c0 := pc5 ba
  m12Lit.all fun db1 =>
    if pc5 (ba &&& db1) > 1 || c0 + pc5 db1 > 4 then true
    else
      let c1 := c0 + pc5 db1
      m12Lit.all fun db2 =>
        if (db1 &&& db2) != 0 || pc5 (ba &&& db2) > 1 || c1 + pc5 db2 > 5 then true
        else
          let c2 := c1 + pc5 db2
          m12Lit.all fun dc1 =>
            if pc5 (ba &&& dc1) > 1 || pc5 (db1 &&& dc1) > 1 || pc5 (db2 &&& dc1) > 1 || c2 + pc5 dc1 > 6 then true
            else if ((ba &&& db1) == 0 && (ba &&& dc1) == 0 && (db1 &&& dc1) == 0) then true
            else if ((ba &&& db2) == 0 && (ba &&& dc1) == 0 && (db2 &&& dc1) == 0) then true
            else if ((ba &&& db1) != 0 && (ba &&& dc1) != 0 && (db1 &&& dc1) != 0) then true
            else
              let c3 := c2 + pc5 dc1
              m12Lit.all fun dc2 =>
                if (dc1 &&& dc2) != 0 || pc5 (ba &&& dc2) > 1 || pc5 (db1 &&& dc2) > 1 || pc5 (db2 &&& dc2) > 1 || c3 + pc5 dc2 > 7 then true
                else if ((ba &&& db1) == 0 && (ba &&& dc2) == 0 && (db1 &&& dc2) == 0) then true
                else if ((ba &&& db2) == 0 && (ba &&& dc2) == 0 && (db2 &&& dc2) == 0) then true
                else if ((ba &&& db2) != 0 && (ba &&& dc2) != 0 && (db2 &&& dc2) != 0) then true
                else
                  let c4 := c3 + pc5 dc2
                  m01Lit.all fun b1 =>
                    if c4 + pc5 b1 > 7 || (b1 &&& (ba ||| db1 ||| dc1)) != 0 then true
                    else if ((b1 &&& db2) == 0 && (b1 &&& dc2) == 0 && (db2 &&& dc2) == 0) then true
                    else
                      m01Lit.all fun b2 =>
                        if c4 + pc5 b1 + pc5 b2 > 7 || (b2 &&& (ba ||| b1 ||| db2 ||| dc2)) != 0 then true
                        else if ((b2 &&& db1) == 0 && (b2 &&& dc1) == 0 && (db1 &&& dc1) == 0) then true
                        else false

set_option maxHeartbeats 800000 in
private lemma tri443_ok_1 : tri443Check 1 = true := by decide
set_option maxHeartbeats 800000 in
private lemma tri443_ok_3 : tri443Check 3 = true := by decide

private lemma tri443_unsat (ba db1 db2 dc1 dc2 b1 b2 : ℕ)
    (hba : ba = 1 ∨ ba = 3)
    (hdb1 : db1 ∈ m12Lit) (hdb2 : db2 ∈ m12Lit) (hdc1 : dc1 ∈ m12Lit) (hdc2 : dc2 ∈ m12Lit)
    (hb1 : b1 ∈ m01Lit) (hb2 : b2 ∈ m01Lit)
    (hsum : pc5 ba + pc5 db1 + pc5 db2 + pc5 dc1 + pc5 dc2 + pc5 b1 + pc5 b2 ≤ 7)
    (hdb12 : db1 &&& db2 = 0) (hdc12 : dc1 &&& dc2 = 0)
    (hb1d : b1 &&& (ba ||| db1 ||| dc1) = 0) (hb2d : b2 &&& (ba ||| b1 ||| db2 ||| dc2) = 0)
    (hl1 : pc5 (ba &&& db1) ≤ 1) (hl2 : pc5 (ba &&& db2) ≤ 1)
    (hl3 : pc5 (ba &&& dc1) ≤ 1) (hl4 : pc5 (ba &&& dc2) ≤ 1)
    (hl5 : pc5 (db1 &&& dc1) ≤ 1) (hl6 : pc5 (db1 &&& dc2) ≤ 1)
    (hl7 : pc5 (db2 &&& dc1) ≤ 1) (hl8 : pc5 (db2 &&& dc2) ≤ 1)
    (hi1 : ¬ (ba &&& db1 = 0 ∧ ba &&& dc1 = 0 ∧ db1 &&& dc1 = 0))
    (hi2 : ¬ (ba &&& db2 = 0 ∧ ba &&& dc1 = 0 ∧ db2 &&& dc1 = 0))
    (hi3 : ¬ (ba &&& db1 = 0 ∧ ba &&& dc2 = 0 ∧ db1 &&& dc2 = 0))
    (hi4 : ¬ (ba &&& db2 = 0 ∧ ba &&& dc2 = 0 ∧ db2 &&& dc2 = 0))
    (hi5 : ¬ (b1 &&& db2 = 0 ∧ b1 &&& dc2 = 0 ∧ db2 &&& dc2 = 0))
    (hi6 : ¬ (b2 &&& db1 = 0 ∧ b2 &&& dc1 = 0 ∧ db1 &&& dc1 = 0))
    (hk1 : ¬ (ba &&& db1 ≠ 0 ∧ ba &&& dc1 ≠ 0 ∧ db1 &&& dc1 ≠ 0))
    (hk2 : ¬ (ba &&& db2 ≠ 0 ∧ ba &&& dc2 ≠ 0 ∧ db2 &&& dc2 ≠ 0)) : False := by
  have hge1 : ∀ m ∈ m12Lit, 1 ≤ pc5 m := fun m hm => by
    have : m12Lit.all (fun x => 1 ≤ pc5 x) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this m hm)
  have h1db2 := hge1 db2 hdb2; have h1dc1 := hge1 dc1 hdc1; have h1dc2 := hge1 dc2 hdc2
  have hchk : tri443Check ba = true := by rcases hba with rfl | rfl; exact tri443_ok_1; exact tri443_ok_3
  unfold tri443Check at hchk
  have t1 := List.all_eq_true.mp hchk db1 hdb1
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)] at t1
  have t2 := List.all_eq_true.mp t1 db2 hdb2
  rw [if_neg (by simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, hdb12]; omega)] at t2
  have t3 := List.all_eq_true.mp t2 dc1 hdc1
  rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega),
      if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨⟨a, b⟩, c⟩ => hi1 ⟨a, b, c⟩),
      if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨⟨a, b⟩, c⟩ => hi2 ⟨a, b, c⟩),
      if_neg (by simp only [Bool.and_eq_true, bne_iff_ne]; exact fun ⟨⟨a, b⟩, c⟩ => hk1 ⟨a, b, c⟩)] at t3
  have t4 := List.all_eq_true.mp t3 dc2 hdc2
  rw [if_neg (by simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, hdc12]; omega),
      if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨⟨a, b⟩, c⟩ => hi3 ⟨a, b, c⟩),
      if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨⟨a, b⟩, c⟩ => hi4 ⟨a, b, c⟩),
      if_neg (by simp only [Bool.and_eq_true, bne_iff_ne]; exact fun ⟨⟨a, b⟩, c⟩ => hk2 ⟨a, b, c⟩)] at t4
  have t5 := List.all_eq_true.mp t4 b1 hb1
  rw [if_neg (by simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, hb1d]; omega),
      if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨⟨a, b⟩, c⟩ => hi5 ⟨a, b, c⟩)] at t5
  have t6 := List.all_eq_true.mp t5 b2 hb2
  rw [if_neg (by simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, hb2d]; omega),
      if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun ⟨⟨a, b⟩, c⟩ => hi6 ⟨a, b, c⟩)] at t6
  exact Bool.noConfusion t6

private abbrev Block13 := Finset (Fin 13)

private def Ind3Free (C : Finset Block13) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c →
    Disjoint a b → Disjoint a c → Disjoint b c → False

private def HasClique (C : Finset Block13) (r : ℕ) : Prop :=
  ∃ K ⊆ C, K.card = r ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

private def maskOf (S : Block13) : ℕ :=
  (List.finRange 13).foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) 0

private lemma testBit_one_shl (n k : ℕ) : (1 <<< n).testBit k = decide (n = k) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma shr_and1_eq_testBit (x k : ℕ) : ((x >>> k) &&& 1 == 1) = x.testBit k := by
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h]

private lemma maskOf_testBit_aux : ∀ (l : List (Fin 13)) (S : Block13) (k : ℕ),
    (l.foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) 0).testBit k =
      decide (∃ x ∈ l, x ∈ S ∧ x.1 = k) := by
  have hgen : ∀ (l : List (Fin 13)) (S : Block13) (init : ℕ) (k : ℕ),
      (l.foldl (fun acc x => if x ∈ S then acc ||| (1 <<< x.1) else acc) init).testBit k =
        (init.testBit k || decide (∃ x ∈ l, x ∈ S ∧ x.1 = k)) := by
    intro l S init k
    induction l generalizing init with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, ih]
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceIte, Nat.testBit_or, testBit_one_shl]
        cases h1 : init.testBit k <;> by_cases h2 : a.1 = k <;> by_cases h3 : ∃ x ∈ t, x ∈ S ∧ x.1 = k <;>
          simp_all [List.mem_cons]
      · simp only [ha, ↓reduceIte]
        cases h1 : init.testBit k <;> by_cases h3 : ∃ x ∈ t, x ∈ S ∧ x.1 = k <;>
          simp_all [List.mem_cons]
  intro l S k
  rw [hgen l S 0 k, Nat.zero_testBit, Bool.false_or]

private lemma maskOf_testBit (S : Block13) (k : ℕ) :
    (maskOf S).testBit k = decide (∃ h : k < 13, (⟨k, h⟩ : Fin 13) ∈ S) := by
  unfold maskOf
  rw [maskOf_testBit_aux]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨x, _, hxS, rfl⟩; exact ⟨x.2, hxS⟩
  · rintro ⟨hk, hxS⟩; exact ⟨⟨k, hk⟩, List.mem_finRange _, hxS, rfl⟩

private lemma maskOf_inj : Function.Injective maskOf := by
  intro A B h
  ext x
  have ht := congrArg (fun m => m.testBit x.1) h
  rw [maskOf_testBit, maskOf_testBit] at ht
  have hiff := decide_eq_decide.mp ht
  constructor
  · intro hx; exact (hiff.mp ⟨x.2, hx⟩).2
  · intro hx; exact (hiff.mpr ⟨x.2, hx⟩).2

private def bDisj (m1 m2 : ℕ) : Bool := (m1 &&& m2) == 0

private def bHit1 (m1 m2 : ℕ) : Bool :=
  let x := m1 &&& m2
  x != 0 && (x &&& (x - 1)) == 0

private def bLin (m1 m2 : ℕ) : Bool :=
  let x := m1 &&& m2
  (x &&& (x - 1)) == 0

private lemma maskOf_bDisj {A B : Block13} (h : Disjoint A B) : bDisj (maskOf A) (maskOf B) = true := by
  unfold bDisj; rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.zero_testBit, maskOf_testBit, maskOf_testBit]
  by_cases h1 : ∃ hk : k < 13, (⟨k, hk⟩ : Fin 13) ∈ A
  · obtain ⟨hk, hA⟩ := h1
    have hB : ¬ (⟨k, hk⟩ : Fin 13) ∈ B := fun hb => disjoint_left.mp h hA hb
    have h2 : ¬ ∃ hk : k < 13, (⟨k, hk⟩ : Fin 13) ∈ B := fun ⟨_, hb⟩ => hB hb
    simp [h2]
  · simp [h1]

private lemma maskOf_bHit1 {A B : Block13} (h : (A ∩ B).card = 1) : bHit1 (maskOf A) (maskOf B) = true := by
  obtain ⟨x, hx⟩ := card_eq_one.mp h
  have hAB : maskOf A &&& maskOf B = 1 <<< x.1 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit, testBit_one_shl]
    by_cases hk : x.1 = k
    · subst hk
      have hxm : x ∈ A ∩ B := hx ▸ mem_singleton_self x
      simp [(mem_inter.mp hxm).1, (mem_inter.mp hxm).2]
    · simp only [hk, decide_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra hboth; push Not at hboth
      obtain ⟨⟨hk13, hA⟩, ⟨_, hB⟩⟩ := hboth
      have hm : (⟨k, hk13⟩ : Fin 13) ∈ A ∩ B := mem_inter.mpr ⟨hA, hB⟩
      rw [hx, mem_singleton] at hm
      exact hk (congrArg Fin.val hm.symm)
  unfold bHit1; rw [hAB]
  have hne : (1 <<< x.1) != 0 := by fin_cases x <;> decide
  have hand : ((1 <<< x.1) &&& ((1 <<< x.1) - 1)) == 0 := by fin_cases x <;> decide
  simp [hne, hand]

private lemma maskOf_bLin {A B : Block13} (h : (A ∩ B).card ≤ 1) : bLin (maskOf A) (maskOf B) = true := by
  rcases (by omega : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1) with h0 | h1
  · have hd : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
    have h0' := maskOf_bDisj hd
    unfold bDisj at h0'; rw [beq_iff_eq] at h0'
    unfold bLin; rw [h0']; decide
  · have h1' := maskOf_bHit1 h1
    unfold bHit1 at h1'; simp only [Bool.and_eq_true] at h1'
    exact h1'.2

private lemma bDisj_of_maskOf {A B : Block13} (h : bDisj (maskOf A) (maskOf B) = true) : Disjoint A B := by
  unfold bDisj at h; rw [beq_iff_eq] at h
  rw [disjoint_left]; intro x hxA hxB
  have ht := congrArg (fun m => m.testBit x.1) h
  rw [Nat.testBit_and, Nat.zero_testBit, maskOf_testBit, maskOf_testBit] at ht
  have h1 : decide (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ A) = true := decide_eq_true ⟨x.2, hxA⟩
  have h2 : decide (∃ h : x.1 < 13, (⟨x.1, h⟩ : Fin 13) ∈ B) = true := decide_eq_true ⟨x.2, hxB⟩
  rw [h1, h2] at ht; exact Bool.noConfusion ht

private lemma maskOf_not_bDisj {A B : Block13} (h : (A ∩ B).Nonempty) : bDisj (maskOf A) (maskOf B) = false := by
  cases hb : bDisj (maskOf A) (maskOf B)
  · rfl
  · exfalso; obtain ⟨x, hx⟩ := h; exact disjoint_left.mp (bDisj_of_maskOf hb) (mem_inter.mp hx).1 (mem_inter.mp hx).2

private def mk3 (a b c : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
private def mk4 (a b c d : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)

private lemma maskOf_mk3 (a b c : Fin 13) :
    maskOf ({a, b, c} : Block13) = mk3 a.1 b.1 c.1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit]; unfold mk3
  rw [Nat.testBit_or, Nat.testBit_or, testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases hk : k < 13
  · simp only [hk, exists_true_left, mem_insert, mem_singleton]
    by_cases h1 : a.1 = k <;> by_cases h2 : b.1 = k <;> by_cases h3 : c.1 = k <;>
      simp [h1, h2, h3, Fin.ext_iff, eq_comm]
  · have ha : a.1 ≠ k := fun h => hk (h ▸ a.2)
    have hb : b.1 ≠ k := fun h => hk (h ▸ b.2)
    have hc : c.1 ≠ k := fun h => hk (h ▸ c.2)
    simp [hk, ha, hb, hc]

private lemma maskOf_mk4 (a b c d : Fin 13) :
    maskOf ({a, b, c, d} : Block13) = mk4 a.1 b.1 c.1 d.1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [maskOf_testBit]; unfold mk4
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    testBit_one_shl, testBit_one_shl, testBit_one_shl, testBit_one_shl]
  by_cases hk : k < 13
  · simp only [hk, exists_true_left, mem_insert, mem_singleton]
    by_cases h1 : a.1 = k <;> by_cases h2 : b.1 = k <;> by_cases h3 : c.1 = k <;> by_cases h4 : d.1 = k <;>
      simp [h1, h2, h3, h4, Fin.ext_iff, eq_comm]
  · have ha : a.1 ≠ k := fun h => hk (h ▸ a.2)
    have hb : b.1 ≠ k := fun h => hk (h ▸ b.2)
    have hc : c.1 ≠ k := fun h => hk (h ▸ c.2)
    have hd : d.1 ≠ k := fun h => hk (h ▸ d.2)
    simp [hk, ha, hb, hc, hd]

private def allBlocks3 : List ℕ :=
  (List.range 13).flatMap fun a =>
    ((List.range 13).filter fun b => a < b).flatMap fun b =>
      ((List.range 13).filter fun c => b < c).map fun c => mk3 a b c

private lemma mem_allBlocks3_of_card3 (B : Block13) (h3 : B.card = 3) : maskOf B ∈ allBlocks3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
  have hsort : ∀ (u v w : Fin 13), u ≠ v → u ≠ w → v ≠ w →
      ∃ a b c : Fin 13, a.1 < b.1 ∧ b.1 < c.1 ∧ ({u, v, w} : Block13) = {a, b, c} := by
    intro u v w huv huw hvw
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h1 | h1
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw) with h2 | h2
      · exact ⟨u, v, w, h1, h2, rfl⟩
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw) with h3 | h3
        · exact ⟨u, w, v, h3, h2, by ext q; simp; tauto⟩
        · exact ⟨w, u, v, h3, h1, by ext q; simp; tauto⟩
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw) with h2 | h2
      · exact ⟨v, u, w, h1, h2, by ext q; simp; tauto⟩
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw) with h3 | h3
        · exact ⟨v, w, u, h3, h2, by ext q; simp; tauto⟩
        · exact ⟨w, v, u, h3, h1, by ext q; simp; tauto⟩
  obtain ⟨a, b, c, hab, hbc, heq⟩ := hsort x y z hxy hxz hyz
  rw [heq, maskOf_mk3]
  unfold allBlocks3
  refine List.mem_flatMap.mpr ⟨a.1, List.mem_range.mpr a.2, List.mem_flatMap.mpr ⟨b.1, ?_, List.mem_map.mpr ⟨c.1, ?_, rfl⟩⟩⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr b.2, decide_eq_true hab⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr c.2, decide_eq_true hbc⟩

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

private def pop7 (u : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i => acc + ((u >>> i) &&& 1)) 0

private lemma pop7_eq_card (U : Finset (Fin 7)) : pop7 (∑ c ∈ U, 1 <<< c.1) = U.card := by
  set u := ∑ c ∈ U, 1 <<< c.1
  have hu_bit : ∀ c : Fin 7, (u >>> c.1) &&& 1 = if c ∈ U then 1 else 0 := by
    intro c
    have htest : u.testBit c.1 = decide (c ∈ U) := testBit_sum_shl U c
    have h1 := shr_and1_eq_testBit u c.1
    have h2 : (u >>> c.1) &&& 1 ≤ 1 := by rw [Nat.and_one_is_mod]; omega
    by_cases hc : c ∈ U
    · rw [decide_eq_true hc] at htest; rw [if_pos hc]; exact beq_iff_eq.mp (h1.trans htest)
    · rw [decide_eq_false hc] at htest; rw [if_neg hc]
      have hne1 : (u >>> c.1) &&& 1 ≠ 1 := fun h => Bool.noConfusion ((beq_iff_eq.mpr h).symm.trans (h1.trans htest))
      omega
  unfold pop7
  have hsum : (List.range 7).foldl (fun acc i => acc + ((u >>> i) &&& 1)) 0 =
      ∑ c : Fin 7, ((u >>> c.1) &&& 1) := by
    rw [Fin.sum_univ_seven]; simp [List.range_succ]
  rw [hsum]
  calc ∑ c : Fin 7, ((u >>> c.1) &&& 1)
      = ∑ c : Fin 7, (if c ∈ U then 1 else 0) := sum_congr rfl fun c _ => hu_bit c
    _ = U.card := by simp

private lemma exists_perm_of_inj {k : ℕ} (hk : k ≤ 13) (v : Fin k → Fin 13) (hv : Function.Injective v) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin k, σ ⟨i.1, lt_of_lt_of_le i.2 hk⟩ = v i := by
  let S : Block13 := Finset.univ.image v
  let rest : List (Fin 13) := (List.finRange 13).filter fun x => !decide (x ∈ S)
  have hS_card : S.card = k := by rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  have hrest_nd : rest.Nodup := (List.nodup_finRange 13).filter _
  have hrest_len : rest.length = 13 - k := by
    have hto : rest.toFinset = Finset.univ \ S := by
      ext x; simp only [rest, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.not_eq_true', decide_eq_false_iff_not, mem_sdiff, mem_univ]
    have h1 := List.toFinset_card_of_nodup hrest_nd
    rw [hto, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS_card] at h1
    omega
  let f : Fin 13 → Fin 13 := fun x =>
    if h : x.1 < k then v ⟨x.1, h⟩
    else rest[x.1 - k]'(by omega)
  have hf_inj : Function.Injective f := by
    intro x y hxy; apply Fin.ext
    dsimp only [f] at hxy
    by_cases hx : x.1 < k <;> by_cases hy : y.1 < k
    · simp only [hx, hy, ↓reduceDIte] at hxy; exact congrArg (fun z : Fin k => z.1) (hv hxy)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm : rest[y.1 - k]'(by omega) ∈ rest := List.getElem_mem _
      have hnotS := (List.mem_filter.mp hm).2
      rw [← hxy] at hnotS
      have hinS : v ⟨x.1, hx⟩ ∈ S := mem_image.mpr ⟨⟨x.1, hx⟩, mem_univ _, rfl⟩
      simp [hinS] at hnotS
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      have hm : rest[x.1 - k]'(by omega) ∈ rest := List.getElem_mem _
      have hnotS := (List.mem_filter.mp hm).2
      rw [hxy] at hnotS
      have hinS : v ⟨y.1, hy⟩ ∈ S := mem_image.mpr ⟨⟨y.1, hy⟩, mem_univ _, rfl⟩
      simp [hinS] at hnotS
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have heq := (List.Nodup.getElem_inj_iff hrest_nd).mp hxy
      omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i => ?_⟩
  simp [Equiv.ofBijective_apply, f, i.2]

private lemma transport_7col (P Q : Finset Block13) (σ : Fin 13 ≃ Fin 13)
    (hQ : ∀ b ∈ P, b.image σ.symm ∈ Q)
    (hcol : ∃ c3 : ↑Q → Fin 7, ∀ A B : ↑Q, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ c3 : ↑P → Fin 7, ∀ A B : ↑P, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  obtain ⟨c3, hc3⟩ := hcol
  refine ⟨fun X => c3 ⟨X.1.image σ.symm, hQ X.1 X.2⟩, fun A B hne hint => ?_⟩
  refine hc3 ⟨A.1.image σ.symm, hQ A.1 A.2⟩ ⟨B.1.image σ.symm, hQ B.1 B.2⟩ ?_ ?_
  · intro heq; apply hne; apply Subtype.ext
    have h1 := congrArg Subtype.val heq; dsimp only at h1
    ext x
    constructor
    · intro hx
      have : σ.symm x ∈ B.1.image σ.symm := h1 ▸ mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
    · intro hx
      have : σ.symm x ∈ A.1.image σ.symm := h1.symm ▸ mem_image.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := mem_image.mp this; rwa [σ.symm.injective hyx] at hy
  · obtain ⟨x, hx⟩ := hint
    exact ⟨σ.symm x, mem_inter.mpr ⟨mem_image.mpr ⟨x, (mem_inter.mp hx).1, rfl⟩,
      mem_image.mpr ⟨x, (mem_inter.mp hx).2, rfl⟩⟩⟩

-- Unified Ind3-free K4-free backtracker for ALL 5 K={4,4,4} cases (Star + 4 Triangle cases)!
private def canAddBlock (chosen : List ℕ) (m : ℕ) : Bool :=
  let ds := chosen.filter fun a => bDisj m a
  let noInd3 := ds.all fun a => ds.all fun b => a == b || !bDisj a b
  let ins := chosen.filter fun a => !bDisj m a
  let noK4 := ins.all fun a => ins.all fun b =>
    if a == b || bDisj a b then true
    else ins.all fun c => c == a || c == b || bDisj a c || bDisj b c
  noInd3 && noK4

private def check6ExtAux (step : List ℕ → List ℕ → Bool) (rem1 : ℕ) (chosen : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    if xs.length + 1 < rem1 then true
    else
      let okWith :=
        if canAddBlock chosen x then step (x :: chosen) (xs.filter fun y => bLin x y)
        else true
      okWith && check6ExtAux step rem1 chosen xs

private def check6Ext (sols : List (List ℕ)) : ℕ → List ℕ → List ℕ → Bool
  | 0, chosen, _ => sols.any fun s => chosen.all fun m => s.contains m
  | rem + 1, chosen, avail => check6ExtAux (check6Ext sols rem) (rem + 1) chosen avail

private lemma canAddBlock_true_of_valid (chosen : List ℕ) (m : ℕ) (hm_not : m ∉ chosen)
    (hfree : ∀ a ∈ m :: chosen, ∀ b ∈ m :: chosen, ∀ c ∈ m :: chosen,
      a ≠ b → a ≠ c → b ≠ c → bDisj a b = true → bDisj a c = true → bDisj b c = true → False)
    (hno4 : ∀ a ∈ m :: chosen, ∀ b ∈ m :: chosen, ∀ c ∈ m :: chosen, ∀ d ∈ m :: chosen,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      bDisj a b = false → bDisj a c = false → bDisj a d = false →
      bDisj b c = false → bDisj b d = false → bDisj c d = false → False) :
    canAddBlock chosen m = true := by
  unfold canAddBlock
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]; intro a ha
    rw [List.all_eq_true]; intro b hb
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    by_cases hab : a = b
    · simp [hab]
    · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
      right; cases hd : bDisj a b
      · rfl
      · exfalso
        have hma : m ≠ a := fun h => hm_not (h ▸ ha'.1)
        have hmb : m ≠ b := fun h => hm_not (h ▸ hb'.1)
        exact hfree m (by simp) a (List.mem_cons_of_mem m ha'.1) b (List.mem_cons_of_mem m hb'.1)
          hma hmb hab ha'.2 hb'.2 hd
  · rw [List.all_eq_true]; intro a ha
    rw [List.all_eq_true]; intro b hb
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    split_ifs with hcond
    · rfl
    · rw [List.all_eq_true]; intro c hc
      have hc' := List.mem_filter.mp hc
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcond
      have hab : a ≠ b := hcond.1
      have hdab : bDisj a b = false := Bool.eq_false_iff.mpr hcond.2
      by_cases hca : c = a; · simp [hca]
      by_cases hcb : c = b; · simp [hcb]
      cases hdac : bDisj a c; swap; · simp [hdac]
      cases hdbc : bDisj b c; swap; · simp [hdbc]
      exfalso
      have hma : m ≠ a := fun h => hm_not (h ▸ ha'.1)
      have hmb : m ≠ b := fun h => hm_not (h ▸ hb'.1)
      have hmc : m ≠ c := fun h => hm_not (h ▸ hc'.1)
      have hdma : bDisj m a = false := Bool.eq_false_iff.mpr (by simpa using ha'.2)
      have hdmb : bDisj m b = false := Bool.eq_false_iff.mpr (by simpa using hb'.2)
      have hdmc : bDisj m c = false := Bool.eq_false_iff.mpr (by simpa using hc'.2)
      exact hno4 m (by simp) a (List.mem_cons_of_mem m ha'.1) b (List.mem_cons_of_mem m hb'.1) c (List.mem_cons_of_mem m hc'.1)
        hma hmb hmc hab (Ne.symm hca) (Ne.symm hcb) hdma hdmb hdmc hdab hdac hdbc

private lemma check6Ext_sound (sols : List (List ℕ)) :
    ∀ (rem : ℕ) (avail : List ℕ) (chosen : List ℕ),
      check6Ext sols rem chosen avail = true →
      ∀ (S : List ℕ), S.length = rem → S.Nodup → (∀ x ∈ S, x ∈ avail) → (∀ x ∈ S, x ∉ chosen) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → bLin x y = true) →
        (∀ a ∈ chosen ++ S, ∀ b ∈ chosen ++ S, ∀ c ∈ chosen ++ S,
          a ≠ b → a ≠ c → b ≠ c → bDisj a b = true → bDisj a c = true → bDisj b c = true → False) →
        (∀ a ∈ chosen ++ S, ∀ b ∈ chosen ++ S, ∀ c ∈ chosen ++ S, ∀ d ∈ chosen ++ S,
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          bDisj a b = false → bDisj a c = false → bDisj a d = false →
          bDisj b c = false → bDisj b d = false → bDisj c d = false → False) →
        ∃ s ∈ sols, ∀ m ∈ chosen ++ S, m ∈ s := by
  intro rem
  induction rem with
  | zero =>
    intro avail chosen hchk S hlen _ _ _ _ _ _
    have hSnil : S = [] := List.eq_nil_of_length_eq_zero hlen
    subst hSnil; simp only [List.append_nil]
    simp only [check6Ext, List.any_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hchk
    exact hchk
  | succ r ihr =>
    intro avail
    induction avail with
    | nil =>
      intro chosen _ S hlen _ hsub _ _ _ _
      cases S with
      | nil => simp at hlen
      | cons a _ => exact absurd (hsub a (by simp)) List.not_mem_nil
    | cons x xs ihxs =>
      intro chosen hchk S hlen hnd hsub hnotc hlinS hfree hno4
      have hlen_le : r + 1 ≤ xs.length + 1 := by
        have h1 : S.toFinset.card ≤ (x :: xs).toFinset.card :=
          card_le_card fun z hz => List.mem_toFinset.mpr (hsub z (List.mem_toFinset.mp hz))
        rw [List.toFinset_card_of_nodup hnd, hlen] at h1
        have h2 : (x :: xs).toFinset.card ≤ (x :: xs).length := List.toFinset_card_le _
        simp only [List.length_cons] at h2; omega
      simp only [check6Ext, check6ExtAux] at hchk
      rw [if_neg (by omega), Bool.and_eq_true] at hchk
      by_cases hxS : x ∈ S
      · -- x ∈ S: use okWith with S' = S.erase x!
        have hxnotc : x ∉ chosen := hnotc x hxS
        have hmem_sub : ∀ y, y ∈ x :: chosen → y ∈ chosen ++ S := fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hc
          · exact List.mem_append_right _ hxS
          · exact List.mem_append_left _ hc
        have hcan : canAddBlock chosen x = true := canAddBlock_true_of_valid chosen x hxnotc
          (fun a ha b hb c hc => hfree a (hmem_sub a ha) b (hmem_sub b hb) c (hmem_sub c hc))
          (fun a ha b hb c hc d hd => hno4 a (hmem_sub a ha) b (hmem_sub b hb) c (hmem_sub c hc) d (hmem_sub d hd))
        have hok := hchk.1
        rw [if_pos hcan] at hok
        let S' := S.erase x
        have hS'_len : S'.length = r := by rw [List.length_erase_of_mem hxS, hlen]; omega
        have hS'_nd : S'.Nodup := hnd.erase x
        have hS'_sub_S : ∀ y ∈ S', y ∈ S ∧ y ≠ x := fun y hy =>
          ⟨List.mem_of_mem_erase hy, fun heq => by subst heq; exact (hnd.not_mem_erase) hy⟩
        have hS'_avail : ∀ y ∈ S', y ∈ xs.filter fun z => bLin x z := fun y hy => by
          obtain ⟨hyS, hyne⟩ := hS'_sub_S y hy
          have hyxs : y ∈ xs := by rcases List.mem_cons.mp (hsub y hyS) with rfl | h; exact absurd rfl hyne; exact h
          exact List.mem_filter.mpr ⟨hyxs, hlinS x hxS y hyS hyne.symm⟩
        have hS'_notc : ∀ y ∈ S', y ∉ x :: chosen := fun y hy h => by
          obtain ⟨hyS, hyne⟩ := hS'_sub_S y hy
          rcases List.mem_cons.mp h with rfl | hc
          · exact hyne rfl
          · exact hnotc y hyS hc
        have hmem_eq : ∀ y, y ∈ (x :: chosen) ++ S' ↔ y ∈ chosen ++ S := fun y => by
          simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro ((rfl | hc) | h')
            · exact Or.inr hxS
            · exact Or.inl hc
            · exact Or.inr (hS'_sub_S y h').1
          · rintro (hc | hyS)
            · exact Or.inl (Or.inr hc)
            · by_cases hyx : y = x
              · subst hyx; exact Or.inl (Or.inl rfl)
              · exact Or.inr ((List.mem_erase_of_ne hyx).mpr hyS)
        obtain ⟨s, hs, hall⟩ := ihr (xs.filter fun z => bLin x z) (x :: chosen) hok S' hS'_len hS'_nd hS'_avail hS'_notc
          (fun a ha b hb hne => hlinS a (hS'_sub_S a ha).1 b (hS'_sub_S b hb).1 hne)
          (fun a ha b hb c hc => hfree a ((hmem_eq a).mp ha) b ((hmem_eq b).mp hb) c ((hmem_eq c).mp hc))
          (fun a ha b hb c hc d hd => hno4 a ((hmem_eq a).mp ha) b ((hmem_eq b).mp hb) c ((hmem_eq c).mp hc) d ((hmem_eq d).mp hd))
        exact ⟨s, hs, fun m hm => hall m ((hmem_eq m).mpr hm)⟩
      · -- x ∉ S: every y ∈ S is in xs!
        refine ihxs chosen hchk.2 S hlen hnd ?_ hnotc hlinS hfree hno4
        intro y hy; rcases List.mem_cons.mp (hsub y hy) with rfl | h; exact absurd hy hxS; exact h

-- Concrete K={4,4,4} bases & pools!
private def kStarMasks : List ℕ := [mk4 0 1 2 3, mk4 0 4 5 6, mk4 0 7 8 9]
private def kTriMasks : List ℕ := [mk4 0 1 3 4, mk4 0 2 5 6, mk4 1 2 7 8]

private def c3Star : List ℕ := allBlocks3.filter fun m => kStarMasks.all fun km => bHit1 m km
private def c3Tri : List ℕ := allBlocks3.filter fun m => kTriMasks.all fun km => bHit1 m km

private def allBlocks3Lit : List ℕ := [7, 11, 19, 35, 67, 131, 259, 515, 1027, 2051, 4099, 13, 21, 37, 69, 133, 261, 517, 1029, 2053, 4101, 25, 41, 73, 137, 265, 521, 1033, 2057, 4105, 49, 81, 145, 273, 529, 1041, 2065, 4113, 97, 161, 289, 545, 1057, 2081, 4129, 193, 321, 577, 1089, 2113, 4161, 385, 641, 1153, 2177, 4225, 769, 1281, 2305, 4353, 1537, 2561, 4609, 3073, 5121, 6145, 14, 22, 38, 70, 134, 262, 518, 1030, 2054, 4102, 26, 42, 74, 138, 266, 522, 1034, 2058, 4106, 50, 82, 146, 274, 530, 1042, 2066, 4114, 98, 162, 290, 546, 1058, 2082, 4130, 194, 322, 578, 1090, 2114, 4162, 386, 642, 1154, 2178, 4226, 770, 1282, 2306, 4354, 1538, 2562, 4610, 3074, 5122, 6146, 28, 44, 76, 140, 268, 524, 1036, 2060, 4108, 52, 84, 148, 276, 532, 1044, 2068, 4116, 100, 164, 292, 548, 1060, 2084, 4132, 196, 324, 580, 1092, 2116, 4164, 388, 644, 1156, 2180, 4228, 772, 1284, 2308, 4356, 1540, 2564, 4612, 3076, 5124, 6148, 56, 88, 152, 280, 536, 1048, 2072, 4120, 104, 168, 296, 552, 1064, 2088, 4136, 200, 328, 584, 1096, 2120, 4168, 392, 648, 1160, 2184, 4232, 776, 1288, 2312, 4360, 1544, 2568, 4616, 3080, 5128, 6152, 112, 176, 304, 560, 1072, 2096, 4144, 208, 336, 592, 1104, 2128, 4176, 400, 656, 1168, 2192, 4240, 784, 1296, 2320, 4368, 1552, 2576, 4624, 3088, 5136, 6160, 224, 352, 608, 1120, 2144, 4192, 416, 672, 1184, 2208, 4256, 800, 1312, 2336, 4384, 1568, 2592, 4640, 3104, 5152, 6176, 448, 704, 1216, 2240, 4288, 832, 1344, 2368, 4416, 1600, 2624, 4672, 3136, 5184, 6208, 896, 1408, 2432, 4480, 1664, 2688, 4736, 3200, 5248, 6272, 1792, 2816, 4864, 3328, 5376, 6400, 3584, 5632, 6656, 7168]
private def c3StarLit : List ℕ := [3073, 5121, 6145, 146, 274, 530, 162, 290, 546, 194, 322, 578, 148, 276, 532, 164, 292, 548, 196, 324, 580, 152, 280, 536, 168, 296, 552, 200, 328, 584]
private def c3TriLit : List ℕ := [641, 1153, 2177, 4225, 769, 1281, 2305, 4353, 546, 1058, 2082, 4130, 578, 1090, 2114, 4162, 524, 1036, 2060, 4108, 532, 1044, 2068, 4116, 168, 296, 200, 328, 176, 304, 208, 336]

set_option maxRecDepth 2000 in
private lemma allBlocks3_eq : allBlocks3 = allBlocks3Lit := by decide
private lemma c3Star_eq : c3Star = c3StarLit := by rw [c3Star, allBlocks3_eq]; decide
private lemma c3Tri_eq : c3Tri = c3TriLit := by rw [c3Tri, allBlocks3_eq]; decide

private def bStar0 : ℕ := mk3 1 4 7
private def bTri3a : ℕ := mk3 3 5 7
private def bTri3b : ℕ := mk3 0 7 9
private def bTri4A : ℕ := mk4 0 7 9 10
private def bTri4B : ℕ := mk4 3 5 7 9

private def solsTriA_data : List (List ℕ × List (Fin 7)) :=
[
  ([1665, 546, 1090, 524, 1044, 296, 336], [3, 4, 5, 5, 4, 3, 6]),
  ([1665, 546, 1090, 524, 296, 200, 336], [3, 4, 5, 5, 3, 4, 6]),
  ([1665, 546, 1090, 1036, 532, 328, 304], [3, 4, 5, 4, 5, 3, 6]),
  ([1665, 546, 1090, 1036, 168, 328, 304], [3, 4, 5, 4, 5, 3, 6]),
  ([1665, 546, 1090, 532, 328, 304, 208], [3, 4, 5, 5, 3, 6, 4]),
  ([1665, 546, 1090, 1044, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]),
  ([1665, 546, 524, 1044, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]),
  ([1665, 546, 1036, 532, 168, 328, 304], [3, 4, 4, 5, 5, 3, 6]),
  ([1665, 1058, 578, 524, 1044, 328, 304], [3, 4, 5, 4, 5, 3, 6]),
  ([1665, 1058, 578, 524, 168, 328, 304], [3, 4, 5, 4, 5, 3, 6]),
  ([1665, 1058, 578, 1036, 532, 296, 336], [3, 4, 5, 5, 4, 3, 6]),
  ([1665, 1058, 578, 1036, 296, 200, 336], [3, 4, 5, 5, 3, 4, 6]),
  ([1665, 1058, 578, 532, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]),
  ([1665, 1058, 578, 1044, 328, 304, 208], [3, 4, 5, 5, 3, 6, 4]),
  ([1665, 1058, 524, 1044, 168, 328, 304], [3, 4, 4, 5, 5, 3, 6]),
  ([1665, 1058, 1036, 532, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]),
  ([1665, 578, 524, 1044, 328, 304, 208], [3, 4, 5, 4, 3, 5, 6]),
  ([1665, 578, 1036, 532, 296, 200, 336], [3, 4, 4, 5, 3, 5, 6]),
  ([1665, 1090, 524, 1044, 296, 200, 336], [3, 4, 4, 5, 3, 5, 6]),
  ([1665, 1090, 1036, 532, 328, 304, 208], [3, 4, 5, 4, 3, 5, 6])
]

private def solsTriB_data : List (List ℕ × List (Fin 7)) :=
[
  ([680, 1153, 769, 1058, 578, 1044, 336], [3, 4, 5, 5, 4, 3, 6]),
  ([680, 1153, 769, 1090, 1036, 532, 336], [3, 4, 5, 3, 5, 4, 6]),
  ([680, 2177, 769, 2082, 578, 2068, 336], [3, 4, 5, 5, 4, 3, 6]),
  ([680, 2177, 769, 2114, 2060, 532, 336], [3, 4, 5, 3, 5, 4, 6]),
  ([680, 4225, 769, 4130, 578, 4116, 336], [3, 4, 5, 5, 4, 3, 6]),
  ([680, 4225, 769, 4162, 4108, 532, 336], [3, 4, 5, 3, 5, 4, 6]),
  ([680, 1281, 1058, 578, 1036, 532, 336], [3, 3, 4, 5, 5, 4, 6]),
  ([680, 2305, 2082, 578, 2060, 532, 336], [3, 3, 4, 5, 5, 4, 6]),
  ([680, 4353, 4130, 578, 4108, 532, 336], [3, 3, 4, 5, 5, 4, 6])
]

private def solsTriA_masks : List (List ℕ) := solsTriA_data.map Prod.fst
private def solsTriB_masks : List (List ℕ) := solsTriB_data.map Prod.fst

private def c3Star_b0Lit : List ℕ := [3073, 5121, 6145, 290, 546, 322, 578, 276, 532, 164, 292, 548, 196, 324, 580, 280, 536, 168, 296, 552, 200, 328, 584]
private def c3Tri_3aLit : List ℕ := [641, 1153, 2177, 4225, 769, 1281, 2305, 4353, 546, 1058, 2082, 4130, 578, 1090, 2114, 4162, 524, 1036, 2060, 4108, 532, 1044, 2068, 4116, 328, 304, 208, 336]
private def c3Tri_3bLit : List ℕ := [1281, 2305, 4353, 546, 1058, 2082, 4130, 578, 1090, 2114, 4162, 524, 1036, 2060, 4108, 532, 1044, 2068, 4116, 168, 296, 200, 328, 176, 304, 208, 336]
private def c3Tri_4ALit : List ℕ := [2305, 4353, 546, 1058, 2082, 4130, 578, 1090, 2114, 4162, 524, 1036, 2060, 4108, 532, 1044, 2068, 4116, 168, 296, 200, 328, 176, 304, 208, 336]
private def c3Tri_4BLit : List ℕ := [1153, 2177, 4225, 769, 1281, 2305, 4353, 1058, 2082, 4130, 578, 1090, 2114, 4162, 1036, 2060, 4108, 532, 1044, 2068, 4116, 328, 304, 208, 336]

private lemma c3Star_b0_eq : (c3Star.filter fun m => m != bStar0 && bLin m bStar0) = c3Star_b0Lit := by rw [c3Star_eq]; decide
private lemma c3Tri_3a_eq : (c3Tri.filter fun m => m != bTri3a && bLin m bTri3a) = c3Tri_3aLit := by rw [c3Tri_eq]; decide
private lemma c3Tri_3b_eq : (c3Tri.filter fun m => m != bTri3b && bLin m bTri3b) = c3Tri_3bLit := by rw [c3Tri_eq]; decide
private lemma c3Tri_4A_eq : (c3Tri.filter fun m => m != bTri4A && bLin m bTri4A) = c3Tri_4ALit := by rw [c3Tri_eq]; decide
private lemma c3Tri_4B_eq : (c3Tri.filter fun m => m != bTri4B && bLin m bTri4B) = c3Tri_4BLit := by rw [c3Tri_eq]; decide

set_option maxHeartbeats 2000000 in
private lemma star444_ok :
    check6Ext [] 6 [bStar0] (c3Star.filter fun m => m != bStar0 && bLin m bStar0) = true := by rw [c3Star_b0_eq]; decide

set_option maxHeartbeats 2000000 in
private lemma tri444_3a_ok :
    check6Ext [] 6 [bTri3a] (c3Tri.filter fun m => m != bTri3a && bLin m bTri3a) = true := by rw [c3Tri_3a_eq]; decide

set_option maxHeartbeats 2000000 in
private lemma tri444_3b_ok :
    check6Ext [] 6 [bTri3b] (c3Tri.filter fun m => m != bTri3b && bLin m bTri3b) = true := by rw [c3Tri_3b_eq]; decide

set_option maxHeartbeats 2000000 in
private lemma tri444_4A_ok :
    check6Ext solsTriA_masks 6 [bTri4A] (c3Tri.filter fun m => m != bTri4A && bLin m bTri4A) = true := by rw [c3Tri_4A_eq]; decide

set_option maxHeartbeats 2000000 in
private lemma tri444_4B_ok :
    check6Ext solsTriB_masks 6 [bTri4B] (c3Tri.filter fun m => m != bTri4B && bLin m bTri4B) = true := by rw [c3Tri_4B_eq]; decide

-- Uniform 7-coloring checker for ALL 29 Triangle K={4,4,4} solutions!
private def makeBaseTri (entry : List ℕ × List (Fin 7)) : List (ℕ × Fin 7) :=
  [(mk4 0 1 3 4, 0), (mk4 0 2 5 6, 1), (mk4 1 2 7 8, 2)] ++ List.zip entry.1 entry.2

private def avMaskBase (base : List (ℕ × Fin 7)) (m : ℕ) : ℕ :=
  base.foldl (fun acc p => if (m &&& p.1) != 0 then acc &&& (127 ^^^ (1 <<< p.2.1)) else acc) 127

private def canColTriple (base : List (ℕ × Fin 7)) (a b c : ℕ) : Bool :=
  let va := avMaskBase base a
  let vb := avMaskBase base b
  let vc := avMaskBase base c
  (List.finRange 7).any fun c0 =>
    va.testBit c0.1 &&
    (List.finRange 7).any fun c1 =>
      vb.testBit c1.1 && (c1 != c0 || bDisj a b) &&
      (List.finRange 7).any fun c2 =>
        vc.testBit c2.1 && (c2 != c0 || bDisj a c) && (c2 != c1 || bDisj b c)

private def checkBaseTriSolWith (entry : List ℕ × List (Fin 7)) (ext3 : List ℕ) : Bool :=
  let base := makeBaseTri entry
  let baseProper := (base.length == 10) &&
    base.all fun p => base.all fun q => if p.1 == q.1 || (p.1 &&& q.1) == 0 then true else p.2 != q.2
  let hallOk := (List.range 128).all fun u =>
    let r := pop7 u
    if r > 2 then true
    else
      let cand := ext3.filter fun m => (avMaskBase base m &&& (127 ^^^ u)) == 0
      match r with
      | 0 => cand.isEmpty
      | 1 => cand.all fun a => cand.all fun b => a >= b || !bLin a b
      | _ => cand.all fun a => cand.all fun b =>
          if a >= b || !bLin a b then true
          else cand.all fun c =>
            if b >= c || !bLin a c || !bLin b c then true
            else canColTriple base a b c
  baseProper && hallOk

private def checkBaseTriSol (entry : List ℕ × List (Fin 7)) : Bool :=
  checkBaseTriSolWith entry (allBlocks3.filter fun m => ((makeBaseTri entry).map Prod.fst).all fun bm => bLin m bm)

private def allTriSols : List (List ℕ × List (Fin 7)) := solsTriA_data ++ solsTriB_data

private def allTriSolsWithExt3Av : List ((List ℕ × List (Fin 7)) × List (ℕ × ℕ)) :=
[
  (([1665, 546, 1090, 524, 1044, 296, 336], [3, 4, 5, 5, 4, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (6148, 73), (200, 16), (2120, 20), (4168, 20), (2184, 82), (4232, 82), (3080, 70), (5128, 70), (6152, 86), (176, 32), (2096, 36), (4144, 36), (2192, 34), (4240, 34), (2576, 6), (4624, 6), (6160, 46), (2208, 97), (4256, 97), (3104, 69), (5152, 69), (6176, 101), (2240, 17), (4288, 17), (2624, 5), (4672, 5), (6208, 29), (6272, 115), (2816, 3), (4864, 3), (3328, 3), (5376, 3), (6400, 51), (6656, 71), (7168, 71)]),
  (([1665, 546, 1090, 524, 296, 200, 336], [3, 4, 5, 5, 3, 4, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (1044, 16), (2068, 24), (4116, 24), (3076, 81), (5124, 81), (6148, 89), (3080, 70), (5128, 70), (6152, 70), (176, 32), (1072, 4), (2096, 36), (4144, 36), (2192, 34), (4240, 34), (2576, 6), (4624, 6), (3088, 22), (5136, 22), (6160, 62), (2208, 97), (4256, 97), (3104, 69), (5152, 69), (6176, 101), (2624, 5), (4672, 5), (6208, 13), (6272, 99), (2816, 3), (4864, 3), (3328, 19), (5376, 19), (6400, 51), (6656, 71), (7168, 87)]),
  (([1665, 546, 1090, 1036, 532, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (6148, 73), (168, 32), (2088, 36), (4136, 36), (2184, 98), (4232, 98), (2568, 70), (4616, 70), (6152, 102), (208, 16), (2128, 20), (4176, 20), (2192, 18), (4240, 18), (3088, 6), (5136, 6), (6160, 30), (2208, 33), (4256, 33), (3104, 5), (5152, 5), (6176, 45), (2240, 81), (4288, 81), (2624, 69), (4672, 69), (6208, 85), (6272, 115), (2816, 3), (4864, 3), (3328, 3), (5376, 3), (6400, 51), (6656, 71), (7168, 71)]),
  (([1665, 546, 1090, 1036, 168, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (532, 32), (2068, 40), (4116, 40), (2564, 97), (4612, 97), (6148, 105), (2568, 70), (4616, 70), (6152, 70), (208, 16), (592, 4), (2128, 20), (4176, 20), (2192, 18), (4240, 18), (2576, 38), (4624, 38), (3088, 6), (5136, 6), (6160, 62), (3104, 5), (5152, 5), (6176, 13), (2240, 81), (4288, 81), (2624, 69), (4672, 69), (6208, 85), (6272, 83), (2816, 35), (4864, 35), (3328, 3), (5376, 3), (6400, 51), (6656, 103), (7168, 71)]),
  (([1665, 546, 1090, 532, 328, 304, 208], [3, 4, 5, 5, 3, 6, 4]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (1036, 80), (2060, 80), (4108, 80), (3076, 81), (5124, 81), (6148, 89), (168, 32), (1064, 4), (2088, 36), (4136, 36), (2184, 98), (4232, 98), (2568, 70), (4616, 70), (3080, 86), (5128, 86), (6152, 118), (3088, 6), (5136, 6), (6160, 14), (2208, 33), (4256, 33), (3104, 5), (5152, 5), (6176, 45), (2624, 69), (4672, 69), (6208, 69), (6272, 99), (2816, 3), (4864, 3), (3328, 19), (5376, 19), (6400, 51), (6656, 71), (7168, 87)]),
  (([1665, 546, 1090, 1044, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (524, 96), (2060, 96), (4108, 96), (2564, 97), (4612, 97), (6148, 105), (200, 16), (584, 4), (2120, 20), (4168, 20), (2184, 82), (4232, 82), (2568, 102), (4616, 102), (3080, 70), (5128, 70), (6152, 118), (2576, 6), (4624, 6), (6160, 14), (3104, 69), (5152, 69), (6176, 69), (2240, 17), (4288, 17), (2624, 5), (4672, 5), (6208, 29), (6272, 83), (2816, 35), (4864, 35), (3328, 3), (5376, 3), (6400, 51), (6656, 103), (7168, 71)]),
  (([1665, 546, 524, 1044, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(2305, 48), (4353, 48), (6145, 116), (1090, 32), (2114, 40), (4162, 40), (3074, 98), (5122, 98), (6146, 106), (6148, 73), (200, 16), (1096, 4), (2120, 20), (4168, 20), (2184, 82), (4232, 82), (3080, 70), (5128, 70), (6152, 86), (2576, 6), (4624, 6), (6160, 14), (3104, 69), (5152, 69), (6176, 69), (2240, 17), (4288, 17), (2624, 5), (4672, 5), (3136, 37), (5184, 37), (6208, 61), (6272, 83), (2816, 3), (4864, 3), (3328, 35), (5376, 35), (6400, 51), (6656, 71), (7168, 103)]),
  (([1665, 546, 1036, 532, 168, 328, 304], [3, 4, 4, 5, 5, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (1090, 96), (2114, 96), (4162, 96), (3074, 98), (5122, 98), (6146, 106), (6148, 73), (2568, 70), (4616, 70), (6152, 70), (208, 16), (1104, 4), (2128, 20), (4176, 20), (2192, 18), (4240, 18), (3088, 6), (5136, 6), (6160, 30), (3104, 5), (5152, 5), (6176, 13), (2240, 81), (4288, 81), (2624, 69), (4672, 69), (3136, 101), (5184, 101), (6208, 117), (6272, 83), (2816, 3), (4864, 3), (3328, 35), (5376, 35), (6400, 51), (6656, 71), (7168, 103)]),
  (([1665, 1058, 578, 524, 1044, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (6148, 73), (168, 32), (2088, 36), (4136, 36), (2184, 98), (4232, 98), (3080, 70), (5128, 70), (6152, 102), (208, 16), (2128, 20), (4176, 20), (2192, 18), (4240, 18), (2576, 6), (4624, 6), (6160, 30), (2208, 33), (4256, 33), (2592, 5), (4640, 5), (6176, 45), (2240, 81), (4288, 81), (3136, 69), (5184, 69), (6208, 85), (6272, 115), (2816, 3), (4864, 3), (3328, 3), (5376, 3), (6400, 51), (6656, 71), (7168, 71)]),
  (([1665, 1058, 578, 524, 168, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (1044, 32), (2068, 40), (4116, 40), (3076, 97), (5124, 97), (6148, 105), (3080, 70), (5128, 70), (6152, 70), (208, 16), (1104, 4), (2128, 20), (4176, 20), (2192, 18), (4240, 18), (2576, 6), (4624, 6), (3088, 38), (5136, 38), (6160, 62), (2592, 5), (4640, 5), (6176, 13), (2240, 81), (4288, 81), (3136, 69), (5184, 69), (6208, 85), (6272, 83), (2816, 3), (4864, 3), (3328, 35), (5376, 35), (6400, 51), (6656, 71), (7168, 103)]),
  (([1665, 1058, 578, 1036, 532, 296, 336], [3, 4, 5, 5, 4, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (6148, 73), (200, 16), (2120, 20), (4168, 20), (2184, 82), (4232, 82), (2568, 70), (4616, 70), (6152, 86), (176, 32), (2096, 36), (4144, 36), (2192, 34), (4240, 34), (3088, 6), (5136, 6), (6160, 46), (2208, 97), (4256, 97), (2592, 69), (4640, 69), (6176, 101), (2240, 17), (4288, 17), (3136, 5), (5184, 5), (6208, 29), (6272, 115), (2816, 3), (4864, 3), (3328, 3), (5376, 3), (6400, 51), (6656, 71), (7168, 71)]),
  (([1665, 1058, 578, 1036, 296, 200, 336], [3, 4, 5, 5, 3, 4, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (532, 16), (2068, 24), (4116, 24), (2564, 81), (4612, 81), (6148, 89), (2568, 70), (4616, 70), (6152, 70), (176, 32), (560, 4), (2096, 36), (4144, 36), (2192, 34), (4240, 34), (2576, 22), (4624, 22), (3088, 6), (5136, 6), (6160, 62), (2208, 97), (4256, 97), (2592, 69), (4640, 69), (6176, 101), (3136, 5), (5184, 5), (6208, 13), (6272, 99), (2816, 19), (4864, 19), (3328, 3), (5376, 3), (6400, 51), (6656, 87), (7168, 71)]),
  (([1665, 1058, 578, 532, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (1036, 96), (2060, 96), (4108, 96), (3076, 97), (5124, 97), (6148, 105), (200, 16), (1096, 4), (2120, 20), (4168, 20), (2184, 82), (4232, 82), (2568, 70), (4616, 70), (3080, 102), (5128, 102), (6152, 118), (3088, 6), (5136, 6), (6160, 14), (2592, 69), (4640, 69), (6176, 69), (2240, 17), (4288, 17), (3136, 5), (5184, 5), (6208, 29), (6272, 83), (2816, 3), (4864, 3), (3328, 35), (5376, 35), (6400, 51), (6656, 71), (7168, 103)]),
  (([1665, 1058, 578, 1044, 328, 304, 208], [3, 4, 5, 5, 3, 6, 4]), [(2305, 48), (4353, 48), (6145, 116), (6146, 74), (524, 80), (2060, 80), (4108, 80), (2564, 81), (4612, 81), (6148, 89), (168, 32), (552, 4), (2088, 36), (4136, 36), (2184, 98), (4232, 98), (2568, 86), (4616, 86), (3080, 70), (5128, 70), (6152, 118), (2576, 6), (4624, 6), (6160, 14), (2208, 33), (4256, 33), (2592, 5), (4640, 5), (6176, 45), (3136, 69), (5184, 69), (6208, 69), (6272, 99), (2816, 19), (4864, 19), (3328, 3), (5376, 3), (6400, 51), (6656, 87), (7168, 71)]),
  (([1665, 1058, 524, 1044, 168, 328, 304], [3, 4, 4, 5, 5, 3, 6]), [(2305, 48), (4353, 48), (6145, 116), (578, 96), (2114, 96), (4162, 96), (2562, 98), (4610, 98), (6146, 106), (6148, 73), (3080, 70), (5128, 70), (6152, 70), (208, 16), (592, 4), (2128, 20), (4176, 20), (2192, 18), (4240, 18), (2576, 6), (4624, 6), (6160, 30), (2592, 5), (4640, 5), (6176, 13), (2240, 81), (4288, 81), (2624, 101), (4672, 101), (3136, 69), (5184, 69), (6208, 117), (6272, 83), (2816, 35), (4864, 35), (3328, 3), (5376, 3), (6400, 51), (6656, 103), (7168, 71)]),
  (([1665, 1058, 1036, 532, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(2305, 48), (4353, 48), (6145, 116), (578, 32), (2114, 40), (4162, 40), (2562, 98), (4610, 98), (6146, 106), (6148, 73), (200, 16), (584, 4), (2120, 20), (4168, 20), (2184, 82), (4232, 82), (2568, 70), (4616, 70), (6152, 86), (3088, 6), (5136, 6), (6160, 14), (2592, 69), (4640, 69), (6176, 69), (2240, 17), (4288, 17), (2624, 37), (4672, 37), (3136, 5), (5184, 5), (6208, 61), (6272, 83), (2816, 35), (4864, 35), (3328, 3), (5376, 3), (6400, 51), (6656, 103), (7168, 71)]),
  (([1665, 578, 524, 1044, 328, 304, 208], [3, 4, 5, 4, 3, 5, 6]), [(2305, 80), (4353, 80), (6145, 116), (1058, 64), (2082, 72), (4130, 72), (3074, 98), (5122, 98), (6146, 106), (6148, 73), (168, 16), (1064, 68), (2088, 84), (4136, 84), (2184, 18), (4232, 18), (3080, 70), (5128, 70), (6152, 86), (2576, 6), (4624, 6), (6160, 14), (2208, 17), (4256, 17), (2592, 69), (4640, 69), (3104, 69), (5152, 69), (6176, 93), (3136, 37), (5184, 37), (6208, 37), (6272, 51), (2816, 67), (4864, 67), (3328, 67), (5376, 67), (6400, 83), (6656, 71), (7168, 103)]),
  (([1665, 578, 1036, 532, 296, 200, 336], [3, 4, 4, 5, 3, 5, 6]), [(2305, 48), (4353, 48), (6145, 116), (1058, 96), (2082, 96), (4130, 96), (3074, 98), (5122, 98), (6146, 106), (6148, 73), (2568, 70), (4616, 70), (6152, 70), (176, 16), (1072, 4), (2096, 20), (4144, 20), (2192, 18), (4240, 18), (3088, 6), (5136, 6), (6160, 30), (2208, 81), (4256, 81), (2592, 69), (4640, 69), (3104, 101), (5152, 101), (6176, 117), (3136, 5), (5184, 5), (6208, 13), (6272, 83), (2816, 3), (4864, 3), (3328, 35), (5376, 35), (6400, 51), (6656, 71), (7168, 103)]),
  (([1665, 1090, 524, 1044, 296, 200, 336], [3, 4, 4, 5, 3, 5, 6]), [(2305, 48), (4353, 48), (6145, 116), (546, 96), (2082, 96), (4130, 96), (2562, 98), (4610, 98), (6146, 106), (6148, 73), (3080, 70), (5128, 70), (6152, 70), (176, 16), (560, 4), (2096, 20), (4144, 20), (2192, 18), (4240, 18), (2576, 6), (4624, 6), (6160, 30), (2208, 81), (4256, 81), (2592, 101), (4640, 101), (3104, 69), (5152, 69), (6176, 117), (2624, 5), (4672, 5), (6208, 13), (6272, 83), (2816, 35), (4864, 35), (3328, 3), (5376, 3), (6400, 51), (6656, 103), (7168, 71)]),
  (([1665, 1090, 1036, 532, 328, 304, 208], [3, 4, 5, 4, 3, 5, 6]), [(2305, 80), (4353, 80), (6145, 116), (546, 64), (2082, 72), (4130, 72), (2562, 98), (4610, 98), (6146, 106), (6148, 73), (168, 16), (552, 68), (2088, 84), (4136, 84), (2184, 18), (4232, 18), (2568, 70), (4616, 70), (6152, 86), (3088, 6), (5136, 6), (6160, 14), (2208, 17), (4256, 17), (2592, 69), (4640, 69), (3104, 69), (5152, 69), (6176, 93), (2624, 37), (4672, 37), (6208, 37), (6272, 51), (2816, 67), (4864, 67), (3328, 67), (5376, 67), (6400, 83), (6656, 103), (7168, 71)]),
  (([680, 1153, 769, 1058, 578, 1044, 336], [3, 4, 5, 5, 4, 3, 6]), [(6145, 76), (6146, 74), (2060, 112), (4108, 112), (2564, 65), (4612, 65), (6148, 113), (1096, 4), (2120, 36), (4168, 36), (1288, 2), (2312, 18), (4360, 18), (3080, 70), (5128, 70), (6152, 118), (2096, 20), (4144, 20), (2192, 34), (4240, 34), (2576, 6), (4624, 6), (6160, 54), (2336, 17), (4384, 17), (6176, 85), (2240, 33), (4288, 33), (3136, 5), (5184, 5), (6208, 45), (6272, 99), (3328, 3), (5376, 3), (6400, 27), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 1153, 769, 1090, 1036, 532, 336], [3, 4, 5, 3, 5, 4, 6]), [(6145, 76), (2082, 112), (4130, 112), (2562, 66), (4610, 66), (6146, 114), (6148, 73), (2120, 20), (4168, 20), (2312, 18), (4360, 18), (6152, 86), (1072, 4), (2096, 36), (4144, 36), (2192, 34), (4240, 34), (3088, 6), (5136, 6), (6160, 46), (1312, 1), (2336, 17), (4384, 17), (3104, 69), (5152, 69), (6176, 117), (2240, 33), (4288, 33), (2624, 5), (4672, 5), (6208, 53), (6272, 99), (3328, 3), (5376, 3), (6400, 27), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 2177, 769, 2082, 578, 2068, 336], [3, 4, 5, 5, 4, 3, 6]), [(5121, 76), (5122, 74), (1036, 112), (4108, 112), (1540, 65), (4612, 65), (5124, 113), (1096, 36), (2120, 4), (4168, 36), (1288, 18), (2312, 2), (4360, 18), (3080, 70), (5128, 118), (6152, 70), (1072, 20), (4144, 20), (1168, 34), (4240, 34), (1552, 6), (4624, 6), (5136, 54), (1312, 17), (4384, 17), (5152, 85), (1216, 33), (4288, 33), (3136, 5), (5184, 45), (6208, 5), (5248, 99), (3328, 3), (5376, 27), (6400, 3), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 2177, 769, 2114, 2060, 532, 336], [3, 4, 5, 3, 5, 4, 6]), [(5121, 76), (1058, 112), (4130, 112), (1538, 66), (4610, 66), (5122, 114), (5124, 73), (1096, 20), (4168, 20), (1288, 18), (4360, 18), (5128, 86), (1072, 36), (2096, 4), (4144, 36), (1168, 34), (4240, 34), (3088, 6), (5136, 46), (6160, 6), (1312, 17), (2336, 1), (4384, 17), (3104, 69), (5152, 117), (6176, 69), (1216, 33), (4288, 33), (1600, 5), (4672, 5), (5184, 53), (5248, 99), (3328, 3), (5376, 27), (6400, 3), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 4225, 769, 4130, 578, 4116, 336], [3, 4, 5, 5, 4, 3, 6]), [(3073, 76), (3074, 74), (1036, 112), (2060, 112), (1540, 65), (2564, 65), (3076, 113), (1096, 36), (2120, 36), (4168, 4), (1288, 18), (2312, 18), (4360, 2), (3080, 118), (5128, 70), (6152, 70), (1072, 20), (2096, 20), (1168, 34), (2192, 34), (1552, 6), (2576, 6), (3088, 54), (1312, 17), (2336, 17), (3104, 85), (1216, 33), (2240, 33), (3136, 45), (5184, 5), (6208, 5), (3200, 99), (3328, 27), (5376, 3), (6400, 3), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 4225, 769, 4162, 4108, 532, 336], [3, 4, 5, 3, 5, 4, 6]), [(3073, 76), (1058, 112), (2082, 112), (1538, 66), (2562, 66), (3074, 114), (3076, 73), (1096, 20), (2120, 20), (1288, 18), (2312, 18), (3080, 86), (1072, 36), (2096, 36), (4144, 4), (1168, 34), (2192, 34), (3088, 46), (5136, 6), (6160, 6), (1312, 17), (2336, 17), (4384, 1), (3104, 117), (5152, 69), (6176, 69), (1216, 33), (2240, 33), (1600, 5), (2624, 5), (3136, 53), (3200, 99), (3328, 27), (5376, 3), (6400, 3), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 1281, 1058, 578, 1036, 532, 336], [3, 3, 4, 5, 5, 4, 6]), [(2177, 112), (4225, 112), (2561, 68), (4609, 68), (6145, 116), (6146, 74), (6148, 73), (2120, 20), (4168, 20), (2312, 18), (4360, 18), (6152, 86), (2096, 36), (4144, 36), (1168, 2), (2192, 34), (4240, 34), (3088, 6), (5136, 6), (6160, 46), (2336, 33), (4384, 33), (6176, 101), (1216, 1), (2240, 17), (4288, 17), (3136, 5), (5184, 5), (6208, 29), (3200, 67), (5248, 67), (6272, 115), (2816, 3), (4864, 3), (6400, 51), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 2305, 2082, 578, 2060, 532, 336], [3, 3, 4, 5, 5, 4, 6]), [(1153, 112), (4225, 112), (1537, 68), (4609, 68), (5121, 116), (5122, 74), (5124, 73), (1096, 20), (4168, 20), (1288, 18), (4360, 18), (5128, 86), (1072, 36), (4144, 36), (1168, 34), (2192, 2), (4240, 34), (3088, 6), (5136, 46), (6160, 6), (1312, 33), (4384, 33), (5152, 101), (1216, 17), (2240, 1), (4288, 17), (3136, 5), (5184, 29), (6208, 5), (3200, 67), (5248, 115), (6272, 67), (1792, 3), (4864, 3), (5376, 51), (3584, 71), (5632, 71), (6656, 71), (7168, 71)]),
  (([680, 4353, 4130, 578, 4108, 532, 336], [3, 3, 4, 5, 5, 4, 6]), [(1153, 112), (2177, 112), (1537, 68), (2561, 68), (3073, 116), (3074, 74), (3076, 73), (1096, 20), (2120, 20), (1288, 18), (2312, 18), (3080, 86), (1072, 36), (2096, 36), (1168, 34), (2192, 34), (4240, 2), (3088, 46), (5136, 6), (6160, 6), (1312, 33), (2336, 33), (3104, 101), (1216, 17), (2240, 17), (4288, 1), (3136, 29), (5184, 5), (6208, 5), (3200, 115), (5248, 67), (6272, 67), (1792, 3), (2816, 3), (3328, 51), (3584, 71), (5632, 71), (6656, 71), (7168, 71)])
]

private def allTriHallCandsLit : List ((List ℕ × List (Fin 7)) × List (ℕ × List ℕ)) :=
[
  (([1665, 546, 1090, 524, 1044, 296, 336], [3, 4, 5, 5, 4, 3, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864, 3328, 5376]), (4, []), (5, [2624, 4672]), (6, [2576, 4624]), (8, []), (9, []), (10, []), (12, []), (16, [200]), (17, [200, 2240, 4288]), (18, [200]), (20, [200, 2120, 4168]), (24, [200]), (32, [176]), (33, [176]), (34, [176, 2192, 4240]), (36, [176, 2096, 4144]), (40, [176]), (48, [2305, 4353, 200, 176]), (64, []), (65, []), (66, []), (68, []), (72, []), (80, [200]), (96, [176])]),
  (([1665, 546, 1090, 524, 296, 200, 336], [3, 4, 5, 5, 3, 4, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864]), (4, [1072]), (5, [1072, 2624, 4672]), (6, [1072, 2576, 4624]), (8, []), (9, []), (10, []), (12, [1072]), (16, [1044]), (17, [1044]), (18, [1044]), (20, [1044, 1072]), (24, [1044, 2068, 4116]), (32, [176]), (33, [176]), (34, [176, 2192, 4240]), (36, [176, 1072, 2096, 4144]), (40, [176]), (48, [2305, 4353, 1044, 176]), (64, []), (65, []), (66, []), (68, [1072]), (72, []), (80, [1044]), (96, [176])]),
  (([1665, 546, 1090, 1036, 532, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864, 3328, 5376]), (4, []), (5, [3104, 5152]), (6, [3088, 5136]), (8, []), (9, []), (10, []), (12, []), (16, [208]), (17, [208]), (18, [208, 2192, 4240]), (20, [208, 2128, 4176]), (24, [208]), (32, [168]), (33, [168, 2208, 4256]), (34, [168]), (36, [168, 2088, 4136]), (40, [168]), (48, [2305, 4353, 168, 208]), (64, []), (65, []), (66, []), (68, []), (72, []), (80, [208]), (96, [168])]),
  (([1665, 546, 1090, 1036, 168, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(0, []), (1, []), (2, []), (3, [3328, 5376]), (4, [592]), (5, [592, 3104, 5152]), (6, [592, 3088, 5136]), (8, []), (9, []), (10, []), (12, [592]), (16, [208]), (17, [208]), (18, [208, 2192, 4240]), (20, [208, 592, 2128, 4176]), (24, [208]), (32, [532]), (33, [532]), (34, [532]), (36, [532, 592]), (40, [532, 2068, 4116]), (48, [2305, 4353, 532, 208]), (64, []), (65, []), (66, []), (68, [592]), (72, []), (80, [208]), (96, [532])]),
  (([1665, 546, 1090, 532, 328, 304, 208], [3, 4, 5, 5, 3, 6, 4]), [(0, []), (1, []), (2, []), (3, [2816, 4864]), (4, [1064]), (5, [1064, 3104, 5152]), (6, [1064, 3088, 5136]), (8, []), (9, []), (10, []), (12, [1064]), (16, []), (17, []), (18, []), (20, [1064]), (24, []), (32, [168]), (33, [168, 2208, 4256]), (34, [168]), (36, [168, 1064, 2088, 4136]), (40, [168]), (48, [2305, 4353, 168]), (64, []), (65, []), (66, []), (68, [1064]), (72, []), (80, [1036, 2060, 4108]), (96, [168])]),
  (([1665, 546, 1090, 1044, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, [3328, 5376]), (4, [584]), (5, [584, 2624, 4672]), (6, [584, 2576, 4624]), (8, []), (9, []), (10, []), (12, [584]), (16, [200]), (17, [200, 2240, 4288]), (18, [200]), (20, [200, 584, 2120, 4168]), (24, [200]), (32, []), (33, []), (34, []), (36, [584]), (40, []), (48, [2305, 4353, 200]), (64, []), (65, []), (66, []), (68, [584]), (72, []), (80, [200]), (96, [524, 2060, 4108])]),
  (([1665, 546, 524, 1044, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864]), (4, [1096]), (5, [1096, 2624, 4672]), (6, [1096, 2576, 4624]), (8, []), (9, []), (10, []), (12, [1096]), (16, [200]), (17, [200, 2240, 4288]), (18, [200]), (20, [200, 1096, 2120, 4168]), (24, [200]), (32, [1090]), (33, [1090]), (34, [1090]), (36, [1090, 1096]), (40, [1090, 2114, 4162]), (48, [2305, 4353, 1090, 200]), (64, []), (65, []), (66, []), (68, [1096]), (72, []), (80, [200]), (96, [1090])]),
  (([1665, 546, 1036, 532, 168, 328, 304], [3, 4, 4, 5, 5, 3, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864]), (4, [1104]), (5, [1104, 3104, 5152]), (6, [1104, 3088, 5136]), (8, []), (9, []), (10, []), (12, [1104]), (16, [208]), (17, [208]), (18, [208, 2192, 4240]), (20, [208, 1104, 2128, 4176]), (24, [208]), (32, []), (33, []), (34, []), (36, [1104]), (40, []), (48, [2305, 4353, 208]), (64, []), (65, []), (66, []), (68, [1104]), (72, []), (80, [208]), (96, [1090, 2114, 4162])]),
  (([1665, 1058, 578, 524, 1044, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864, 3328, 5376]), (4, []), (5, [2592, 4640]), (6, [2576, 4624]), (8, []), (9, []), (10, []), (12, []), (16, [208]), (17, [208]), (18, [208, 2192, 4240]), (20, [208, 2128, 4176]), (24, [208]), (32, [168]), (33, [168, 2208, 4256]), (34, [168]), (36, [168, 2088, 4136]), (40, [168]), (48, [2305, 4353, 168, 208]), (64, []), (65, []), (66, []), (68, []), (72, []), (80, [208]), (96, [168])]),
  (([1665, 1058, 578, 524, 168, 328, 304], [3, 4, 5, 4, 5, 3, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864]), (4, [1104]), (5, [1104, 2592, 4640]), (6, [1104, 2576, 4624]), (8, []), (9, []), (10, []), (12, [1104]), (16, [208]), (17, [208]), (18, [208, 2192, 4240]), (20, [208, 1104, 2128, 4176]), (24, [208]), (32, [1044]), (33, [1044]), (34, [1044]), (36, [1044, 1104]), (40, [1044, 2068, 4116]), (48, [2305, 4353, 1044, 208]), (64, []), (65, []), (66, []), (68, [1104]), (72, []), (80, [208]), (96, [1044])]),
  (([1665, 1058, 578, 1036, 532, 296, 336], [3, 4, 5, 5, 4, 3, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864, 3328, 5376]), (4, []), (5, [3136, 5184]), (6, [3088, 5136]), (8, []), (9, []), (10, []), (12, []), (16, [200]), (17, [200, 2240, 4288]), (18, [200]), (20, [200, 2120, 4168]), (24, [200]), (32, [176]), (33, [176]), (34, [176, 2192, 4240]), (36, [176, 2096, 4144]), (40, [176]), (48, [2305, 4353, 200, 176]), (64, []), (65, []), (66, []), (68, []), (72, []), (80, [200]), (96, [176])]),
  (([1665, 1058, 578, 1036, 296, 200, 336], [3, 4, 5, 5, 3, 4, 6]), [(0, []), (1, []), (2, []), (3, [3328, 5376]), (4, [560]), (5, [560, 3136, 5184]), (6, [560, 3088, 5136]), (8, []), (9, []), (10, []), (12, [560]), (16, [532]), (17, [532]), (18, [532]), (20, [532, 560]), (24, [532, 2068, 4116]), (32, [176]), (33, [176]), (34, [176, 2192, 4240]), (36, [176, 560, 2096, 4144]), (40, [176]), (48, [2305, 4353, 532, 176]), (64, []), (65, []), (66, []), (68, [560]), (72, []), (80, [532]), (96, [176])]),
  (([1665, 1058, 578, 532, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864]), (4, [1096]), (5, [1096, 3136, 5184]), (6, [1096, 3088, 5136]), (8, []), (9, []), (10, []), (12, [1096]), (16, [200]), (17, [200, 2240, 4288]), (18, [200]), (20, [200, 1096, 2120, 4168]), (24, [200]), (32, []), (33, []), (34, []), (36, [1096]), (40, []), (48, [2305, 4353, 200]), (64, []), (65, []), (66, []), (68, [1096]), (72, []), (80, [200]), (96, [1036, 2060, 4108])]),
  (([1665, 1058, 578, 1044, 328, 304, 208], [3, 4, 5, 5, 3, 6, 4]), [(0, []), (1, []), (2, []), (3, [3328, 5376]), (4, [552]), (5, [552, 2592, 4640]), (6, [552, 2576, 4624]), (8, []), (9, []), (10, []), (12, [552]), (16, []), (17, []), (18, []), (20, [552]), (24, []), (32, [168]), (33, [168, 2208, 4256]), (34, [168]), (36, [168, 552, 2088, 4136]), (40, [168]), (48, [2305, 4353, 168]), (64, []), (65, []), (66, []), (68, [552]), (72, []), (80, [524, 2060, 4108]), (96, [168])]),
  (([1665, 1058, 524, 1044, 168, 328, 304], [3, 4, 4, 5, 5, 3, 6]), [(0, []), (1, []), (2, []), (3, [3328, 5376]), (4, [592]), (5, [592, 2592, 4640]), (6, [592, 2576, 4624]), (8, []), (9, []), (10, []), (12, [592]), (16, [208]), (17, [208]), (18, [208, 2192, 4240]), (20, [208, 592, 2128, 4176]), (24, [208]), (32, []), (33, []), (34, []), (36, [592]), (40, []), (48, [2305, 4353, 208]), (64, []), (65, []), (66, []), (68, [592]), (72, []), (80, [208]), (96, [578, 2114, 4162])]),
  (([1665, 1058, 1036, 532, 296, 176, 336], [3, 4, 5, 4, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, [3328, 5376]), (4, [584]), (5, [584, 3136, 5184]), (6, [584, 3088, 5136]), (8, []), (9, []), (10, []), (12, [584]), (16, [200]), (17, [200, 2240, 4288]), (18, [200]), (20, [200, 584, 2120, 4168]), (24, [200]), (32, [578]), (33, [578]), (34, [578]), (36, [578, 584]), (40, [578, 2114, 4162]), (48, [2305, 4353, 578, 200]), (64, []), (65, []), (66, []), (68, [584]), (72, []), (80, [200]), (96, [578])]),
  (([1665, 578, 524, 1044, 328, 304, 208], [3, 4, 5, 4, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, []), (4, []), (5, []), (6, [2576, 4624]), (8, []), (9, []), (10, []), (12, []), (16, [168]), (17, [168, 2208, 4256]), (18, [168, 2184, 4232]), (20, [168]), (24, [168]), (32, []), (33, []), (34, []), (36, []), (40, []), (48, [168]), (64, [1058]), (65, [1058]), (66, [1058]), (68, [1058, 1064]), (72, [1058, 2082, 4130]), (80, [2305, 4353, 1058, 168]), (96, [1058])]),
  (([1665, 578, 1036, 532, 296, 200, 336], [3, 4, 4, 5, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, [2816, 4864]), (4, [1072]), (5, [1072, 3136, 5184]), (6, [1072, 3088, 5136]), (8, []), (9, []), (10, []), (12, [1072]), (16, [176]), (17, [176]), (18, [176, 2192, 4240]), (20, [176, 1072, 2096, 4144]), (24, [176]), (32, []), (33, []), (34, []), (36, [1072]), (40, []), (48, [2305, 4353, 176]), (64, []), (65, []), (66, []), (68, [1072]), (72, []), (80, [176]), (96, [1058, 2082, 4130])]),
  (([1665, 1090, 524, 1044, 296, 200, 336], [3, 4, 4, 5, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, [3328, 5376]), (4, [560]), (5, [560, 2624, 4672]), (6, [560, 2576, 4624]), (8, []), (9, []), (10, []), (12, [560]), (16, [176]), (17, [176]), (18, [176, 2192, 4240]), (20, [176, 560, 2096, 4144]), (24, [176]), (32, []), (33, []), (34, []), (36, [560]), (40, []), (48, [2305, 4353, 176]), (64, []), (65, []), (66, []), (68, [560]), (72, []), (80, [176]), (96, [546, 2082, 4130])]),
  (([1665, 1090, 1036, 532, 328, 304, 208], [3, 4, 5, 4, 3, 5, 6]), [(0, []), (1, []), (2, []), (3, []), (4, []), (5, []), (6, [3088, 5136]), (8, []), (9, []), (10, []), (12, []), (16, [168]), (17, [168, 2208, 4256]), (18, [168, 2184, 4232]), (20, [168]), (24, [168]), (32, []), (33, []), (34, []), (36, []), (40, []), (48, [168]), (64, [546]), (65, [546]), (66, [546]), (68, [546, 552]), (72, [546, 2082, 4130]), (80, [2305, 4353, 546, 168]), (96, [546])]),
  (([680, 1153, 769, 1058, 578, 1044, 336], [3, 4, 5, 5, 4, 3, 6]), [(0, []), (1, []), (2, [1288]), (3, [1288, 3328, 5376]), (4, [1096]), (5, [1096, 3136, 5184]), (6, [1096, 1288, 2576, 4624]), (8, []), (9, []), (10, [1288]), (12, [1096]), (16, []), (17, [2336, 4384]), (18, [1288, 2312, 4360]), (20, [1096, 2096, 4144]), (24, []), (32, []), (33, [2240, 4288]), (34, [1288, 2192, 4240]), (36, [1096, 2120, 4168]), (40, []), (48, []), (64, []), (65, [2564, 4612]), (66, [1288]), (68, [1096]), (72, []), (80, []), (96, [])]),
  (([680, 1153, 769, 1090, 1036, 532, 336], [3, 4, 5, 3, 5, 4, 6]), [(0, []), (1, [1312]), (2, []), (3, [1312, 3328, 5376]), (4, [1072]), (5, [1072, 1312, 2624, 4672]), (6, [1072, 3088, 5136]), (8, []), (9, [1312]), (10, []), (12, [1072]), (16, []), (17, [1312, 2336, 4384]), (18, [2312, 4360]), (20, [2120, 4168, 1072]), (24, []), (32, []), (33, [1312, 2240, 4288]), (34, [2192, 4240]), (36, [1072, 2096, 4144]), (40, []), (48, []), (64, []), (65, [1312]), (66, [2562, 4610]), (68, [1072]), (72, []), (80, []), (96, [])]),
  (([680, 2177, 769, 2082, 578, 2068, 336], [3, 4, 5, 5, 4, 3, 6]), [(0, []), (1, []), (2, [2312]), (3, [2312, 3328, 6400]), (4, [2120]), (5, [2120, 3136, 6208]), (6, [2120, 2312, 1552, 4624]), (8, []), (9, []), (10, [2312]), (12, [2120]), (16, []), (17, [1312, 4384]), (18, [1288, 2312, 4360]), (20, [2120, 1072, 4144]), (24, []), (32, []), (33, [1216, 4288]), (34, [2312, 1168, 4240]), (36, [1096, 2120, 4168]), (40, []), (48, []), (64, []), (65, [1540, 4612]), (66, [2312]), (68, [2120]), (72, []), (80, []), (96, [])]),
  (([680, 2177, 769, 2114, 2060, 532, 336], [3, 4, 5, 3, 5, 4, 6]), [(0, []), (1, [2336]), (2, []), (3, [2336, 3328, 6400]), (4, [2096]), (5, [2096, 2336, 1600, 4672]), (6, [2096, 3088, 6160]), (8, []), (9, [2336]), (10, []), (12, [2096]), (16, []), (17, [1312, 2336, 4384]), (18, [1288, 4360]), (20, [1096, 4168, 2096]), (24, []), (32, []), (33, [2336, 1216, 4288]), (34, [1168, 4240]), (36, [1072, 2096, 4144]), (40, []), (48, []), (64, []), (65, [2336]), (66, [1538, 4610]), (68, [2096]), (72, []), (80, []), (96, [])]),
  (([680, 4225, 769, 4130, 578, 4116, 336], [3, 4, 5, 5, 4, 3, 6]), [(0, []), (1, []), (2, [4360]), (3, [4360, 5376, 6400]), (4, [4168]), (5, [4168, 5184, 6208]), (6, [4168, 4360, 1552, 2576]), (8, []), (9, []), (10, [4360]), (12, [4168]), (16, []), (17, [1312, 2336]), (18, [1288, 2312, 4360]), (20, [4168, 1072, 2096]), (24, []), (32, []), (33, [1216, 2240]), (34, [4360, 1168, 2192]), (36, [1096, 2120, 4168]), (40, []), (48, []), (64, []), (65, [1540, 2564]), (66, [4360]), (68, [4168]), (72, []), (80, []), (96, [])]),
  (([680, 4225, 769, 4162, 4108, 532, 336], [3, 4, 5, 3, 5, 4, 6]), [(0, []), (1, [4384]), (2, []), (3, [4384, 5376, 6400]), (4, [4144]), (5, [4144, 4384, 1600, 2624]), (6, [4144, 5136, 6160]), (8, []), (9, [4384]), (10, []), (12, [4144]), (16, []), (17, [1312, 2336, 4384]), (18, [1288, 2312]), (20, [1096, 2120, 4144]), (24, []), (32, []), (33, [4384, 1216, 2240]), (34, [1168, 2192]), (36, [1072, 2096, 4144]), (40, []), (48, []), (64, []), (65, [4384]), (66, [1538, 2562]), (68, [4144]), (72, []), (80, []), (96, [])]),
  (([680, 1281, 1058, 578, 1036, 532, 336], [3, 3, 4, 5, 5, 4, 6]), [(0, []), (1, [1216]), (2, [1168]), (3, [1168, 1216, 2816, 4864]), (4, []), (5, [1216, 3136, 5184]), (6, [1168, 3088, 5136]), (8, []), (9, [1216]), (10, [1168]), (12, []), (16, []), (17, [1216, 2240, 4288]), (18, [2312, 4360, 1168]), (20, [2120, 4168]), (24, []), (32, []), (33, [2336, 4384, 1216]), (34, [1168, 2192, 4240]), (36, [2096, 4144]), (40, []), (48, []), (64, []), (65, [1216]), (66, [1168]), (68, [2561, 4609]), (72, []), (80, []), (96, [])]),
  (([680, 2305, 2082, 578, 2060, 532, 336], [3, 3, 4, 5, 5, 4, 6]), [(0, []), (1, [2240]), (2, [2192]), (3, [2192, 2240, 1792, 4864]), (4, []), (5, [2240, 3136, 6208]), (6, [2192, 3088, 6160]), (8, []), (9, [2240]), (10, [2192]), (12, []), (16, []), (17, [1216, 2240, 4288]), (18, [1288, 4360, 2192]), (20, [1096, 4168]), (24, []), (32, []), (33, [1312, 4384, 2240]), (34, [1168, 2192, 4240]), (36, [1072, 4144]), (40, []), (48, []), (64, []), (65, [2240]), (66, [2192]), (68, [1537, 4609]), (72, []), (80, []), (96, [])]),
  (([680, 4353, 4130, 578, 4108, 532, 336], [3, 3, 4, 5, 5, 4, 6]), [(0, []), (1, [4288]), (2, [4240]), (3, [4240, 4288, 1792, 2816]), (4, []), (5, [4288, 5184, 6208]), (6, [4240, 5136, 6160]), (8, []), (9, [4288]), (10, [4240]), (12, []), (16, []), (17, [1216, 2240, 4288]), (18, [1288, 2312, 4240]), (20, [1096, 2120]), (24, []), (32, []), (33, [1312, 2336, 4288]), (34, [1168, 2192, 4240]), (36, [1072, 2096]), (40, []), (48, []), (64, []), (65, [4288]), (66, [4240]), (68, [1537, 2561]), (72, []), (80, []), (96, [])])
]

private def masksLe2_7 : List ℕ := (List.range 128).filter fun u => pop7 u <= 2

private lemma allTriExt3Av_eq :
    allTriSols.map (fun e =>
      (e, (allBlocks3Lit.filter fun m => ((makeBaseTri e).map Prod.fst).all fun bm => bLin m bm).map
          fun m => (m, avMaskBase (makeBaseTri e) m))) =
    allTriSolsWithExt3Av := by decide

private lemma allTriHallCands_eq :
    allTriSolsWithExt3Av.map (fun p =>
      (p.1, masksLe2_7.map fun u => (u, (p.2.filter fun q => (q.2 &&& (127 ^^^ u)) == 0).map Prod.fst))) =
    allTriHallCandsLit := by decide

private def checkBaseProper (entry : List ℕ × List (Fin 7)) : Bool :=
  let base := makeBaseTri entry
  (base.length == 10) &&
    base.all fun p => base.all fun q => if p.1 == q.1 || (p.1 &&& q.1) == 0 then true else p.2 != q.2

private def checkTriCand (base : List (ℕ × Fin 7)) (r : ℕ) (cand : List ℕ) : Bool :=
  match r with
  | 0 => cand.isEmpty
  | 1 => cand.all fun a => cand.all fun b => a >= b || !bLin a b
  | _ => cand.all fun a => cand.all fun b =>
      if a >= b || !bLin a b then true
      else cand.all fun c =>
        if b >= c || !bLin a c || !bLin b c then true
        else canColTriple base a b c

set_option maxHeartbeats 2000000 in
private lemma allTriSols_7col_ok_lit :
    allTriHallCandsLit.all (fun p =>
      checkBaseProper p.1 && p.2.all fun uc => checkTriCand (makeBaseTri p.1) (pop7 uc.1) uc.2) = true := by decide

private lemma allTriSols_7col_ok : allTriSols.all checkBaseTriSol = true := by
  rw [List.all_eq_true]
  intro e he
  let ext3 := allBlocks3Lit.filter fun m => ((makeBaseTri e).map Prod.fst).all fun bm => bLin m bm
  let ext3Av := ext3.map fun m => (m, avMaskBase (makeBaseTri e) m)
  have hmem1 : (e, ext3Av) ∈ allTriSolsWithExt3Av := by
    rw [← allTriExt3Av_eq]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  let cands := masksLe2_7.map fun u => (u, (ext3Av.filter fun q => (q.2 &&& (127 ^^^ u)) == 0).map Prod.fst)
  have hmem2 : (e, cands) ∈ allTriHallCandsLit := by
    rw [← allTriHallCands_eq]; exact List.mem_map.mpr ⟨(e, ext3Av), hmem1, rfl⟩
  have hok := List.all_eq_true.mp allTriSols_7col_ok_lit _ hmem2
  rw [Bool.and_eq_true] at hok
  unfold checkBaseTriSol checkBaseTriSolWith
  rw [allBlocks3_eq, Bool.and_eq_true]
  refine ⟨hok.1, List.all_eq_true.mpr fun u hu => ?_⟩
  dsimp only
  split_ifs with hgt
  · rfl
  · have hu_le : u ∈ masksLe2_7 := List.mem_filter.mpr ⟨hu, decide_eq_true (by omega)⟩
    have huc := List.all_eq_true.mp hok.2 (u, (ext3Av.filter fun q => (q.2 &&& (127 ^^^ u)) == 0).map Prod.fst)
      (List.mem_map.mpr ⟨u, hu_le, rfl⟩)
    have hfilt : (ext3Av.filter fun q => (q.2 &&& (127 ^^^ u)) == 0).map Prod.fst =
        ext3.filter fun m => (avMaskBase (makeBaseTri e) m &&& (127 ^^^ u)) == 0 := by
      dsimp only [ext3Av]
      rw [List.filter_map, List.map_map]
      simp [Function.comp_def]
    rw [hfilt] at huc
    exact huc

private lemma avMaskBase_spec (base : List (ℕ × Fin 7)) (m : ℕ) (c : Fin 7) :
    (avMaskBase base m).testBit c.1 = true ↔ ∀ p ∈ base, (m &&& p.1) ≠ 0 → p.2 ≠ c := by
  have hfold : ∀ (l : List (ℕ × Fin 7)) (init : ℕ),
      (l.foldl (fun acc p => if (m &&& p.1) != 0 then acc &&& (127 ^^^ (1 <<< p.2.1)) else acc) init).testBit c.1 = true ↔
      (init.testBit c.1 = true ∧ ∀ p ∈ l, (m &&& p.1) ≠ 0 → p.2 ≠ c) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, ih]
      have h127 : (127 : ℕ).testBit c.1 = true := by fin_cases c <;> decide
      by_cases hne : (m &&& a.1) = 0
      · simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp]; tauto
      · have hb : ((m &&& a.1) != 0) = true := bne_iff_ne.mpr hne
        simp only [hb, ↓reduceIte, Nat.testBit_and, Nat.testBit_xor, h127, testBit_one_shl,
          Bool.and_eq_true, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not,
          List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨⟨hi, hca⟩, ht⟩; refine ⟨hi, fun _ => fun heq => hca (congrArg Fin.val heq), ht⟩
        · rintro ⟨hi, ha, ht⟩; exact ⟨⟨hi, fun hval => ha hne (Fin.ext hval)⟩, ht⟩
  have h127 : (127 : ℕ).testBit c.1 = true := by fin_cases c <;> decide
  unfold avMaskBase; rw [hfold base 127]; simp [h127]

set_option maxHeartbeats 1200000 in
private lemma tri_sol_7col (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (entry : List ℕ × List (Fin 7)) (hentry : entry ∈ allTriSols)
    (hK_in : ∀ km ∈ kTriMasks, ∃ B ∈ L.filter fun b => 3 ≤ b.card, maskOf B = km)
    (hC_in : ∀ cm ∈ entry.1, ∃ B ∈ L.filter fun b => 3 ≤ b.card, maskOf B = cm)
    (hBase4 : (L.filter fun b => b.card = 4 ∧ (kTriMasks.contains (maskOf b) || entry.1.contains (maskOf b))).card = 4) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let base := makeBaseTri entry
  let bms := base.map Prod.fst
  have hchk := List.all_eq_true.mp allTriSols_7col_ok entry hentry
  unfold checkBaseTriSol checkBaseTriSolWith at hchk; dsimp only at hchk
  rw [Bool.and_eq_true] at hchk
  obtain ⟨hbaseP, hhall_ok⟩ := hchk
  rw [Bool.and_eq_true] at hbaseP
  obtain ⟨hlen10, hprop_base⟩ := hbaseP
  have hbms_eq : bms = kTriMasks ++ entry.1 := by
    have hall : allTriSols.all (fun e => (makeBaseTri e).map Prod.fst == kTriMasks ++ e.1) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall entry hentry)
  have hbms_card10 : bms.toFinset.card = 10 := by
    have hall : allTriSols.all (fun e => ((makeBaseTri e).map Prod.fst).toFinset.card == 10) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall entry hentry)
  have hbase_mem : ∀ bm ∈ bms, ∃ B ∈ L3, maskOf B = bm := by
    intro bm hbm; rw [hbms_eq, List.mem_append] at hbm
    rcases hbm with h1 | h2
    · exact hK_in bm h1
    · exact hC_in bm h2
  let BaseF : Finset Block13 := L3.filter fun B => bms.contains (maskOf B)
  have hBase_card : BaseF.card = 10 := by
    have himg : BaseF.image maskOf = bms.toFinset := by
      ext m; simp only [mem_image, BaseF, mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨B, ⟨_, hm⟩, rfl⟩; exact List.mem_of_elem_eq_true hm
      · intro hm; obtain ⟨B, hBL3, hBm⟩ := hbase_mem m hm; exact ⟨B, ⟨hBL3, by simp [hBm, hm]⟩, hBm⟩
    have hc := card_image_of_injOn (fun a _ b _ h => maskOf_inj h : Set.InjOn maskOf ↑BaseF)
    rw [himg, hbms_card10] at hc; exact hc.symm
  let E : Finset Block13 := L3 \ BaseF
  have hE_le3 : E.card ≤ 3 := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun B : Block13 => bms.contains (maskOf B)) L3)
    dsimp only [E, BaseF, L3] at *; omega
  have hE_card3 : ∀ B ∈ E, B.card = 3 := by
    intro B hBE
    have hBL3 := (mem_sdiff.mp hBE).1; have hBnB := (mem_sdiff.mp hBE).2
    have h3 := (mem_filter.mp hBL3).2; have h4 := hb4 B (mem_filter.mp hBL3).1
    by_contra hne3
    have hB4 : B.card = 4 := by omega
    have hnot : B ∉ L.filter fun b => b.card = 4 ∧ (kTriMasks.contains (maskOf b) || entry.1.contains (maskOf b)) := fun h => by
      have hm := (mem_filter.mp h).2.2
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm
      have hmb : maskOf B ∈ bms := by rw [hbms_eq, List.mem_append]; exact hm
      exact hBnB (mem_filter.mpr ⟨hBL3, by rw [List.contains_eq_mem, decide_eq_true_eq]; exact hmb⟩)
    have hsub : insert B (L.filter fun b => b.card = 4 ∧ (kTriMasks.contains (maskOf b) || entry.1.contains (maskOf b))) ⊆
        L.filter fun b => b.card = 4 :=
      insert_subset (mem_filter.mpr ⟨(mem_filter.mp hBL3).1, hB4⟩)
        (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩)
    have h5 := (card_le_card hsub).trans hn4; rw [card_insert_of_notMem hnot, hBase4] at h5; omega
  let ext3 := allBlocks3.filter fun m => bms.all fun bm => bLin m bm
  have hE_ext3 : ∀ B ∈ E, maskOf B ∈ ext3 := by
    intro B hBE
    have hBL3 := (mem_sdiff.mp hBE).1; have hBnB := (mem_sdiff.mp hBE).2
    refine List.mem_filter.mpr ⟨mem_allBlocks3_of_card3 B (hE_card3 B hBE), List.all_eq_true.mpr ?_⟩
    intro bm hbm
    obtain ⟨A, hAL3, hAm⟩ := hbase_mem bm hbm
    have hne : B ≠ A := fun h => hBnB (h ▸ mem_filter.mpr ⟨hAL3, by simp [hAm, hbm]⟩)
    rw [← hAm]; exact maskOf_bLin (hlin B (mem_filter.mp hBL3).1 A (mem_filter.mp hAL3).1 hne)
  let colB (B : Block13) : Fin 7 := ((base.find? fun p => p.1 == maskOf B).map Prod.snd).getD 0
  have hcolB_eq : ∀ p ∈ base, ∀ B : Block13, maskOf B = p.1 → colB B = p.2 := by
    intro p hp B hBm; dsimp only [colB]; rw [hBm]
    have hall : allTriSols.all (fun e => (makeBaseTri e).all fun q =>
        ((((makeBaseTri e).find? fun r => r.1 == q.1).map Prod.snd).getD 0) == q.2) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hall entry hentry) p hp)
  have hcolB_proper : ∀ A ∈ BaseF, ∀ B ∈ BaseF, A ≠ B → (A ∩ B).Nonempty → colB A ≠ colB B := by
    intro A hA B hB hne hint
    have hAm : maskOf A ∈ bms := List.mem_of_elem_eq_true (mem_filter.mp hA).2
    have hBm : maskOf B ∈ bms := List.mem_of_elem_eq_true (mem_filter.mp hB).2
    obtain ⟨pA, hpA, hAp⟩ := List.mem_map.mp hAm
    obtain ⟨pB, hpB, hBp⟩ := List.mem_map.mp hBm
    rw [hcolB_eq pA hpA A hAp.symm, hcolB_eq pB hpB B hBp.symm]
    have hAB_ne : pA.1 ≠ pB.1 := fun h => hne (maskOf_inj (hAp.symm.trans (h.trans hBp)))
    have hAB_int : (pA.1 &&& pB.1) ≠ 0 := fun h0 => by
      have hd : Disjoint A B := bDisj_of_maskOf (by unfold bDisj; rw [← hAp, ← hBp, h0]; rfl)
      obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).1 (mem_inter.mp hx).2
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hprop_base pA hpA) pB hpB
    rw [if_neg (by simp [hAB_ne, hAB_int])] at h1; exact bne_iff_ne.mp h1
  let avSet (B : Block13) : Finset (Fin 7) := Finset.univ.filter fun c => (avMaskBase base (maskOf B)).testBit c.1 = true
  have hav_ok : ∀ B ∈ E, ∀ c ∈ avSet B, ∀ A ∈ BaseF, (A ∩ B).Nonempty → colB A ≠ c := by
    intro B _ c hc A hA hint
    have hspec := (avMaskBase_spec base (maskOf B) c).mp (mem_filter.mp hc).2
    have hAm : maskOf A ∈ bms := List.mem_of_elem_eq_true (mem_filter.mp hA).2
    obtain ⟨pA, hpA, hAp⟩ := List.mem_map.mp hAm
    rw [hcolB_eq pA hpA A hAp.symm]
    refine hspec pA hpA fun h0 => ?_
    have hd : Disjoint B A := bDisj_of_maskOf (by unfold bDisj; rw [← hAp, h0]; rfl)
    obtain ⟨x, hx⟩ := hint; exact disjoint_left.mp hd (mem_inter.mp hx).2 (mem_inter.mp hx).1
  have hassemble : (∃ colE : Block13 → Fin 7,
      (∀ B ∈ E, colE B ∈ avSet B) ∧
      (∀ A ∈ E, ∀ B ∈ E, A ≠ B → (A ∩ B).Nonempty → colE A ≠ colE B)) →
      ∃ c3 : ↑L3 → Fin 7, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
    rintro ⟨colE, hEav, hEprop⟩
    refine ⟨fun X => if X.1 ∈ BaseF then colB X.1 else colE X.1, fun A B hne hint => ?_⟩
    have hne1 : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    by_cases hA : A.1 ∈ BaseF <;> by_cases hB : B.1 ∈ BaseF
    · simp only [hA, hB, ↓reduceIte]; exact hcolB_proper A.1 hA B.1 hB hne1 hint
    · simp only [hA, hB, ↓reduceIte]; exact hav_ok B.1 (mem_sdiff.mpr ⟨B.2, hB⟩) (colE B.1) (hEav B.1 (mem_sdiff.mpr ⟨B.2, hB⟩)) A.1 hA hint
    · simp only [hA, hB, ↓reduceIte]; exact (hav_ok A.1 (mem_sdiff.mpr ⟨A.2, hA⟩) (colE A.1) (hEav A.1 (mem_sdiff.mpr ⟨A.2, hA⟩)) B.1 hB (by rwa [inter_comm])).symm
    · simp only [hA, hB, ↓reduceIte]; exact hEprop A.1 (mem_sdiff.mpr ⟨A.2, hA⟩) B.1 (mem_sdiff.mpr ⟨B.2, hB⟩) hne1 hint
  apply hassemble
  by_cases hHall : ∀ S ⊆ E, S.card ≤ (S.biUnion avSet).card
  · have hHall' : ∀ s : Finset ↑E, s.card ≤ (s.biUnion fun B : ↑E => avSet B.1).card := fun s => by
      have h1 := hHall (s.image Subtype.val) (fun x hx => by obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact y.2)
      rw [card_image_of_injective s Subtype.val_injective] at h1
      have h2 : (s.image Subtype.val).biUnion avSet = s.biUnion (fun B : ↑E => avSet B.1) := by
        ext c; simp only [mem_biUnion, mem_image]; exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, hc⟩ => ⟨y, hy, hc⟩, fun ⟨y, hy, hc⟩ => ⟨y.1, ⟨y, hy, rfl⟩, hc⟩⟩
      rwa [h2] at h1
    obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun B : ↑E => avSet B.1)).mp hHall'
    exact ⟨fun B => if h : B ∈ E then f ⟨B, h⟩ else 0,
      fun B hB => by simp only [hB, ↓reduceDIte]; exact hfav ⟨B, hB⟩,
      fun A hA B hB hne _ => by simp only [hA, hB, ↓reduceDIte]; exact fun h => hne (congrArg Subtype.val (hfinj h))⟩
  · push Not at hHall
    obtain ⟨S, hSE, hSlt⟩ := hHall
    let U := S.biUnion avSet
    have hU_le2 : U.card ≤ 2 := by have := (card_le_card hSE).trans hE_le3; dsimp only [U]; omega
    let u := ∑ c ∈ U, 1 <<< c.1
    have hu_lt : u < 128 := by
      have hle : u ≤ ∑ c : Fin 7, 1 <<< c.1 := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h127 : ∑ c : Fin 7, 1 <<< c.1 = 127 := by decide
      omega
    have hu_pop : pop7 u = U.card := pop7_eq_card U
    let cand := ext3.filter fun m => (avMaskBase base m &&& (127 ^^^ u)) == 0
    have hS_cand : ∀ B ∈ S, maskOf B ∈ cand := fun B hBS => by
      refine List.mem_filter.mpr ⟨hE_ext3 B (hSE hBS), beq_iff_eq.mpr ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      by_cases hk : k < 7
      · have h127 : (127 : ℕ).testBit k = true := by
          have : (⟨k, hk⟩ : Fin 7).1 = k := rfl; rw [← this]; generalize (⟨k, hk⟩ : Fin 7) = q; fin_cases q <;> decide
        rw [h127, Bool.true_xor]
        cases hav : (avMaskBase base (maskOf B)).testBit k
        · simp
        · have hcU : (⟨k, hk⟩ : Fin 7) ∈ U := mem_biUnion.mpr ⟨B, hBS, mem_filter.mpr ⟨mem_univ _, hav⟩⟩
          have hub := testBit_sum_shl U ⟨k, hk⟩; simp [hcU] at hub; rw [hub]; simp
      · have h127 : (127 : ℕ).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 127 < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega)))
        have hu0 : u.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : u < 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [h127, hu0]; simp
    have hchk_u := List.all_eq_true.mp hhall_ok u (List.mem_range.mpr hu_lt)
    rw [hu_pop, if_neg (by omega : ¬ U.card > 2)] at hchk_u
    have hS_ge : U.card + 1 ≤ S.card := by dsimp only [U]; omega
    obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq hS_ge
    have hTm_card : (T.image maskOf).card = U.card + 1 := by
      rw [card_image_of_injOn (fun a _ b _ h => maskOf_inj h), hTcard]
    have hTm_sub : ∀ m ∈ T.image maskOf, m ∈ cand := fun m hm => by
      obtain ⟨B, hBT, rfl⟩ := mem_image.mp hm; exact hS_cand B (hTS hBT)
    have hTm_lin : ∀ m1 ∈ T.image maskOf, ∀ m2 ∈ T.image maskOf, m1 ≠ m2 → bLin m1 m2 = true := fun m1 h1 m2 h2 hne => by
      obtain ⟨A, hAT, rfl⟩ := mem_image.mp h1; obtain ⟨B, hBT, rfl⟩ := mem_image.mp h2
      exact maskOf_bLin (hlin A (mem_filter.mp (mem_sdiff.mp (hSE (hTS hAT))).1).1
        B (mem_filter.mp (mem_sdiff.mp (hSE (hTS hBT))).1).1 (fun h => hne (congrArg maskOf h)))
    have hlen : ((T.image maskOf).sort (· ≤ ·)).length = U.card + 1 := by rw [length_sort, hTm_card]
    have hnd : ((T.image maskOf).sort (· ≤ ·)).Pairwise (· < ·) :=
      (((T.image maskOf).pairwise_sort (· ≤ ·)).and ((T.image maskOf).sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
    have hmem_sort : ∀ x, x ∈ (T.image maskOf).sort (· ≤ ·) ↔ x ∈ T.image maskOf := fun x => mem_sort (· ≤ ·)
    rcases (by omega : U.card = 0 ∨ U.card = 1 ∨ U.card = 2) with h0 | h1 | h2
    · rw [h0] at hchk_u hlen
      match hs : (T.image maskOf).sort (· ≤ ·) with
      | [a] =>
        have ha := hTm_sub a ((hmem_sort a).mp (hs ▸ by simp))
        simp only [List.isEmpty_iff] at hchk_u; dsimp only [cand, ext3, base, bms] at ha; rw [hchk_u] at ha; simp at ha
      | [] => rw [hs] at hlen; simp at hlen
      | _ :: _ :: _ => rw [hs] at hlen; simp at hlen
    · rw [h1] at hchk_u hlen
      match hs : (T.image maskOf).sort (· ≤ ·) with
      | [a, b] =>
        rw [hs] at hnd
        have hab : a < b := List.pairwise_cons.mp hnd |>.1 b (by simp)
        have ha := hTm_sub a ((hmem_sort a).mp (hs ▸ by simp))
        have hb := hTm_sub b ((hmem_sort b).mp (hs ▸ by simp))
        have hlab := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) b ((hmem_sort b).mp (hs ▸ by simp)) (by omega)
        have hok := List.all_eq_true.mp (List.all_eq_true.mp hchk_u a ha) b hb
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', hlab, Bool.true_eq_false, or_false] at hok; omega
      | [] => rw [hs] at hlen; simp at hlen
      | [_] => rw [hs] at hlen; simp at hlen
      | _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen
    · -- U.card = 2 => T.card = 3 = E.card, so E = T = {B0, B1, B2} and canColTriple directly gives (c0, c1, c2)!
      rw [h2] at hchk_u hlen hTcard
      have hTE : T = E := eq_of_subset_of_card_le (hTS.trans hSE) (by omega)
      match hs : (T.image maskOf).sort (· ≤ ·) with
      | [a, b, c] =>
        rw [hs] at hnd
        have hab : a < b := List.pairwise_cons.mp hnd |>.1 b (by simp)
        have hbc : b < c := List.pairwise_cons.mp (List.pairwise_cons.mp hnd).2 |>.1 c (by simp)
        have ha := hTm_sub a ((hmem_sort a).mp (hs ▸ by simp))
        have hb := hTm_sub b ((hmem_sort b).mp (hs ▸ by simp))
        have hc := hTm_sub c ((hmem_sort c).mp (hs ▸ by simp))
        have hlab := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) b ((hmem_sort b).mp (hs ▸ by simp)) (by omega)
        have hlac := hTm_lin a ((hmem_sort a).mp (hs ▸ by simp)) c ((hmem_sort c).mp (hs ▸ by simp)) (by omega)
        have hlbc := hTm_lin b ((hmem_sort b).mp (hs ▸ by simp)) c ((hmem_sort c).mp (hs ▸ by simp)) (by omega)
        have h1' := List.all_eq_true.mp (List.all_eq_true.mp hchk_u a ha) b hb
        rw [if_neg (by simp [hlab]; omega)] at h1'
        have hok := List.all_eq_true.mp h1' c hc
        rw [if_neg (by simp [hlac, hlbc]; omega)] at hok
        unfold canColTriple at hok
        simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hok
        obtain ⟨c0, hc0av, c1, ⟨hc1av, hc10⟩, c2, ⟨hc2av, hc20⟩, hc21⟩ := hok
        let colE (B : Block13) : Fin 7 :=
          if maskOf B = a then c0 else if maskOf B = b then c1 else c2
        have hmem_abc : ∀ B ∈ E, maskOf B = a ∨ maskOf B = b ∨ maskOf B = c := fun B hBE => by
          have hm : maskOf B ∈ [a, b, c] := hs ▸ (hmem_sort (maskOf B)).mpr (mem_image.mpr ⟨B, hTE.symm ▸ hBE, rfl⟩)
          simpa using hm
        refine ⟨colE, ?_, ?_⟩
        · intro B hBE; dsimp only [colE]
          rcases hmem_abc B hBE with hBa | hBb | hBc
          · rw [if_pos hBa]; exact mem_filter.mpr ⟨mem_univ _, hBa ▸ hc0av⟩
          · rw [if_neg (by omega), if_pos hBb]; exact mem_filter.mpr ⟨mem_univ _, hBb ▸ hc1av⟩
          · rw [if_neg (by omega), if_neg (by omega)]; exact mem_filter.mpr ⟨mem_univ _, hBc ▸ hc2av⟩
        · intro X hX Y hY hne hint
          have hXY_ne : maskOf X ≠ maskOf Y := fun h => hne (maskOf_inj h)
          have hXY_nd : bDisj (maskOf X) (maskOf Y) = false := maskOf_not_bDisj hint
          dsimp only [colE]
          rcases hmem_abc X hX with hXa | hXb | hXc <;> rcases hmem_abc Y hY with hYa | hYb | hYc
          · exact absurd (hXa.trans hYa.symm) hXY_ne
          · rw [if_pos hXa, if_neg (by omega), if_pos hYb]
            rcases hc10 with h | h
            · exact h.symm
            · rw [hXa, hYb] at hXY_nd; rw [h] at hXY_nd; exact Bool.noConfusion hXY_nd
          · rw [if_pos hXa, if_neg (by omega), if_neg (by omega)]
            rcases hc20 with h | h
            · exact h.symm
            · rw [hXa, hYc] at hXY_nd; rw [h] at hXY_nd; exact Bool.noConfusion hXY_nd
          · rw [if_neg (by omega), if_pos hXb, if_pos hYa]
            rcases hc10 with h | h
            · exact h
            · rw [hXb, hYa] at hXY_nd; unfold bDisj at h hXY_nd; rw [Nat.and_comm] at hXY_nd; rw [h] at hXY_nd; exact Bool.noConfusion hXY_nd
          · exact absurd (hXb.trans hYb.symm) hXY_ne
          · rw [if_neg (by omega), if_pos hXb, if_neg (by omega), if_neg (by omega)]
            rcases hc21 with h | h
            · exact h.symm
            · rw [hXb, hYc] at hXY_nd; rw [h] at hXY_nd; exact Bool.noConfusion hXY_nd
          · rw [if_neg (by omega), if_neg (by omega), if_pos hYa]
            rcases hc20 with h | h
            · exact h
            · rw [hXc, hYa] at hXY_nd; unfold bDisj at h hXY_nd; rw [Nat.and_comm] at hXY_nd; rw [h] at hXY_nd; exact Bool.noConfusion hXY_nd
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hYb]
            rcases hc21 with h | h
            · exact h
            · rw [hXc, hYb] at hXY_nd; unfold bDisj at h hXY_nd; rw [Nat.and_comm] at hXY_nd; rw [h] at hXY_nd; exact Bool.noConfusion hXY_nd
          · exact absurd (hXc.trans hYc.symm) hXY_ne
      | [] => rw [hs] at hlen; simp at hlen
      | [_] => rw [hs] at hlen; simp at hlen
      | [_, _] => rw [hs] at hlen; simp at hlen
      | _ :: _ :: _ :: _ :: _ => rw [hs] at hlen; simp at hlen

set_option maxHeartbeats 2400000 in
private lemma no_7comp_K3_of_has3 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7) (hCfree : Ind3Free C) (hCno4 : ¬ HasClique C 4)
    (K : Finset Block13) (hKL : K ⊆ L.filter fun b => 3 ≤ b.card)
    (hK3 : K.card = 3) (hKCdisj : Disjoint K C)
    (hKint : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hKhit : ∀ k ∈ K, ∀ b ∈ C, (k ∩ b).Nonempty)
    (k2 : Block13) (hk2K : k2 ∈ K) (hk2_3 : k2.card = 3) : False := by
  have hKe : (K.erase k2).card = 2 := by rw [card_erase_of_mem hk2K, hK3]
  obtain ⟨k0, k1, hk01, hKe_eq⟩ := card_eq_two.mp hKe
  have hk0e : k0 ∈ K.erase k2 := hKe_eq ▸ mem_insert_self k0 {k1}
  have hk1e : k1 ∈ K.erase k2 := hKe_eq ▸ mem_insert_of_mem (mem_singleton_self k1)
  have hk0K : k0 ∈ K := mem_of_mem_erase hk0e
  have hk1K : k1 ∈ K := mem_of_mem_erase hk1e
  have hk02 : k0 ≠ k2 := ne_of_mem_erase hk0e
  have hk12 : k1 ≠ k2 := ne_of_mem_erase hk1e
  have hk0L : k0 ∈ L := (mem_filter.mp (hKL hk0K)).1
  have hk1L : k1 ∈ L := (mem_filter.mp (hKL hk1K)).1
  have hk2L : k2 ∈ L := (mem_filter.mp (hKL hk2K)).1
  -- Helper: any vertex v has at most 3 blocks of C containing v (since C.filter (v ∈ ·) is a clique and ¬ HasClique C 4!)
  have hCv_le3 : ∀ v : Fin 13, (C.filter fun b => v ∈ b).card ≤ 3 := fun v => by
    by_contra h4; push Not at h4
    obtain ⟨Q, hQsub, hQ4⟩ := exists_subset_card_eq h4
    exact hCno4 ⟨Q, fun b hb => (mem_filter.mp (hQsub hb)).1, hQ4, fun a ha b hb _ =>
      ⟨v, mem_inter.mpr ⟨(mem_filter.mp (hQsub ha)).2, (mem_filter.mp (hQsub hb)).2⟩⟩⟩
  -- Helper: for any two distinct vertices u, w, at most 1 block of C contains both
  have hCpair_le1 : ∀ u w : Fin 13, u ≠ w → (C.filter fun b => u ∈ b ∧ w ∈ b).card ≤ 1 := fun u w huw =>
    card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have hsub : ({u, w} : Block13) ⊆ a ∩ b := fun z hz => by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.1, (mem_filter.mp hb).2.1⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
      have h2c : 2 ≤ (a ∩ b).card := by have := card_le_card hsub; rw [card_pair huw] at this; exact this
      have h1c := hlin a (mem_filter.mp (hCL (mem_filter.mp ha).1)).1 b (mem_filter.mp (hCL (mem_filter.mp hb).1)).1 hne
      omega
  -- Helper: any b ∈ C hits each of k0, k1, k2 in at most 1 vertex (since K is disjoint from C)
  have hK_ne_C : ∀ k ∈ K, ∀ b ∈ C, k ≠ b := fun k hk b hb h => disjoint_left.mp hKCdisj hk (h ▸ hb)
  -- Split into Star (∃ v0 ∈ k0 ∩ k1 ∩ k2) vs Triangle!
  obtain ⟨a, ha⟩ := hKint k0 hk0K k1 hk1K hk01
  have ha0 : a ∈ k0 := (mem_inter.mp ha).1; have ha1 : a ∈ k1 := (mem_inter.mp ha).2
  by_cases ha2 : a ∈ k2
  · -- CASE 1: STAR at v0 = a ∈ k0 ∩ k1 ∩ k2!
    have hrem2 : (k2.erase a).card = 2 := by rw [card_erase_of_mem ha2, hk2_3]
    obtain ⟨p, q, hpq, hkeq⟩ := card_eq_two.mp hrem2
    have hpm : p ∈ k2.erase a := hkeq ▸ mem_insert_self p {q}
    have hqm : q ∈ k2.erase a := hkeq ▸ mem_insert_of_mem (mem_singleton_self q)
    have hp2 : p ∈ k2 := mem_of_mem_erase hpm; have hpa : p ≠ a := ne_of_mem_erase hpm
    have hq2 : q ∈ k2 := mem_of_mem_erase hqm; have hqa : q ≠ a := ne_of_mem_erase hqm
    have hk2eq : k2 = {a, p, q} := (eq_of_subset_of_card_le
      (insert_subset ha2 (insert_subset hp2 (singleton_subset_iff.mpr hq2)))
      (by rw [card_insert_of_notMem (by simp [hpa.symm, hqa.symm]), card_pair hpq, hk2_3])).symm
    -- p, q ∉ k0 and p, q ∉ k1 (by hlin with k2!)
    have hp_n0 : p ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha0, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hp2⟩)))
        rw [card_pair hpa.symm] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hp_n1 : p ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha1, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hp2⟩)))
        rw [card_pair hpa.symm] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    have hq_n0 : q ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha0, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hq2⟩)))
        rw [card_pair hqa.symm] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hq_n1 : q ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha1, ha2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hq2⟩)))
        rw [card_pair hqa.symm] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    -- Partition C into C0 (a ∈ b), Cp (p ∈ b), Cq (q ∈ b) (pairwise disjoint by hlin with k2!)
    let C0 := C.filter fun b => a ∈ b
    let Cp := C.filter fun b => p ∈ b
    let Cq := C.filter fun b => q ∈ b
    have hd0p : Disjoint C0 Cp := disjoint_left.mpr fun b h1 h2 => by
      have hbC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (b ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, ha2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hp2⟩)))
        rw [card_pair hpa.symm] at this; exact this
      have := hlin b (mem_filter.mp (hCL hbC)).1 k2 hk2L (hK_ne_C k2 hk2K b hbC).symm; omega
    have hd0q : Disjoint C0 Cq := disjoint_left.mpr fun b h1 h2 => by
      have hbC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (b ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, ha2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hq2⟩)))
        rw [card_pair hqa.symm] at this; exact this
      have := hlin b (mem_filter.mp (hCL hbC)).1 k2 hk2L (hK_ne_C k2 hk2K b hbC).symm; omega
    have hdpq : Disjoint Cp Cq := disjoint_left.mpr fun b h1 h2 => by
      have hbC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (b ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hp2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hq2⟩)))
        rw [card_pair hpq] at this; exact this
      have := hlin b (mem_filter.mp (hCL hbC)).1 k2 hk2L (hK_ne_C k2 hk2K b hbC).symm; omega
    have hCeq : C0 ∪ (Cp ∪ Cq) = C := by
      ext b; simp only [C0, Cp, Cq, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hbC; obtain ⟨x, hx⟩ := hKhit k2 hk2K b hbC
        have hxk := (mem_inter.mp hx).1; have hxb := (mem_inter.mp hx).2
        rw [hk2eq] at hxk
        rcases mem_insert.mp hxk with rfl | h1
        · exact Or.inl ⟨hbC, hxb⟩
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Or.inr (Or.inl ⟨hbC, hxb⟩)
          · exact Or.inr (Or.inr ⟨hbC, (mem_singleton.mp h2) ▸ hxb⟩)
    have hsum7 : C0.card + Cp.card + Cq.card = 7 := by
      have hc := congrArg Finset.card hCeq
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd0p, hd0q⟩), card_union_of_disjoint hdpq, hC7] at hc
      omega
    have h0le3 : C0.card ≤ 3 := hCv_le3 a
    have hple3 : Cp.card ≤ 3 := hCv_le3 p
    have hqle3 : Cq.card ≤ 3 := hCv_le3 q
    -- Bound Cp.card <= k0.card - 1 and Cp.card <= k1.card - 1 (same for Cq)!
    have hCp_le : ∀ k ∈ ({k0, k1} : Finset Block13), Cp.card ≤ k.card - 1 ∧ Cq.card ≤ k.card - 1 := by
      intro k hk
      have hkK : k ∈ K := by rcases mem_insert.mp hk with rfl | h; exact hk0K; rw [mem_singleton.mp h]; exact hk1K
      have hak : a ∈ k := by rcases mem_insert.mp hk with rfl | h; exact ha0; rw [mem_singleton.mp h]; exact ha1
      have hpnk : p ∉ k := by rcases mem_insert.mp hk with rfl | h; exact hp_n0; rw [mem_singleton.mp h]; exact hp_n1
      have hqnk : q ∉ k := by rcases mem_insert.mp hk with rfl | h; exact hq_n0; rw [mem_singleton.mp h]; exact hq_n1
      constructor
      · have hsub : Cp ⊆ (k.erase a).biUnion fun x => C.filter fun b => p ∈ b ∧ x ∈ b := fun b hb => by
          have hbC := (mem_filter.mp hb).1; have hpb := (mem_filter.mp hb).2
          obtain ⟨x, hx⟩ := hKhit k hkK b hbC
          have hxa : x ≠ a := fun h => disjoint_left.mp hd0p (mem_filter.mpr ⟨hbC, h ▸ (mem_inter.mp hx).2⟩) hb
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩, mem_filter.mpr ⟨hbC, hpb, (mem_inter.mp hx).2⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        have hterm : ∀ x ∈ k.erase a, (C.filter fun b => p ∈ b ∧ x ∈ b).card ≤ 1 := fun x hx =>
          hCpair_le1 p x (fun h => hpnk (h ▸ mem_of_mem_erase hx))
        exact (sum_le_sum hterm).trans (by rw [sum_const, card_erase_of_mem hak, smul_eq_mul, mul_one])
      · have hsub : Cq ⊆ (k.erase a).biUnion fun x => C.filter fun b => q ∈ b ∧ x ∈ b := fun b hb => by
          have hbC := (mem_filter.mp hb).1; have hqb := (mem_filter.mp hb).2
          obtain ⟨x, hx⟩ := hKhit k hkK b hbC
          have hxa : x ≠ a := fun h => disjoint_left.mp hd0q (mem_filter.mpr ⟨hbC, h ▸ (mem_inter.mp hx).2⟩) hb
          exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩, mem_filter.mpr ⟨hbC, hqb, (mem_inter.mp hx).2⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        have hterm : ∀ x ∈ k.erase a, (C.filter fun b => q ∈ b ∧ x ∈ b).card ≤ 1 := fun x hx =>
          hCpair_le1 q x (fun h => hqnk (h ▸ mem_of_mem_erase hx))
        exact (sum_le_sum hterm).trans (by rw [sum_const, card_erase_of_mem hak, smul_eq_mul, mul_one])
    -- Since |Cp ∪ Cq| = 7 - |C0| >= 4 and ¬ HasClique C 4, ∃ bp ∈ Cp, bq ∈ Cq with Disjoint bp bq!
    have hex_disj_pq : ∃ bp ∈ Cp, ∃ bq ∈ Cq, Disjoint bp bq := by
      by_contra hall; push Not at hall
      have hge4 : 4 ≤ (Cp ∪ Cq).card := by rw [card_union_of_disjoint hdpq]; omega
      obtain ⟨Q, hQsub, hQ4⟩ := exists_subset_card_eq hge4
      refine hCno4 ⟨Q, fun b hb => by rcases mem_union.mp (hQsub hb) with h | h <;> exact (mem_filter.mp h).1, hQ4, ?_⟩
      intro x hx y hy hxy
      rcases mem_union.mp (hQsub hx) with hx1 | hx2 <;> rcases mem_union.mp (hQsub hy) with hy1 | hy2
      · exact ⟨p, mem_inter.mpr ⟨(mem_filter.mp hx1).2, (mem_filter.mp hy1).2⟩⟩
      · by_contra hnd; exact hall x hx1 y hy2 (disjoint_left.mpr fun z h1 h2 => hnd ⟨z, mem_inter.mpr ⟨h1, h2⟩⟩)
      · by_contra hnd; exact hall y hy1 x hx2 (disjoint_left.mpr fun z h1 h2 => hnd ⟨z, mem_inter.mpr ⟨h2, h1⟩⟩)
      · exact ⟨q, mem_inter.mpr ⟨(mem_filter.mp hx2).2, (mem_filter.mp hy2).2⟩⟩
    obtain ⟨bp, hbp, bq, hbq, hdpqb⟩ := hex_disj_pq
    have hbpC := (mem_filter.mp hbp).1; have hbqC := (mem_filter.mp hbq).1
    -- Every b0 ∈ C0 is disjoint from (k0 ∪ k1 ∪ k2) \ {a}, AND must hit (bp ∪ bq) \ (k0 ∪ k1 ∪ k2) (else {b0, bp, bq} is ind3!)!
    let UK : Block13 := k0 ∪ (k1 ∪ k2)
    have hb0_disj_UK : ∀ b0 ∈ C0, ∀ x ∈ b0, x ∈ UK → x = a := fun b0 hb0 x hxb hxU => by
      by_contra hxa
      have hb0C := (mem_filter.mp hb0).1; have hab0 := (mem_filter.mp hb0).2
      have hmem : ∃ k ∈ L, x ∈ k ∧ a ∈ k ∧ b0 ≠ k := by
        rcases mem_union.mp hxU with h0 | h12
        · exact ⟨k0, hk0L, h0, ha0, (hK_ne_C k0 hk0K b0 hb0C).symm⟩
        · rcases mem_union.mp h12 with h1 | h2
          · exact ⟨k1, hk1L, h1, ha1, (hK_ne_C k1 hk1K b0 hb0C).symm⟩
          · exact ⟨k2, hk2L, h2, ha2, (hK_ne_C k2 hk2K b0 hb0C).symm⟩
      obtain ⟨k, hkL, hxk, hak, hne⟩ := hmem
      have h2c : 2 ≤ (b0 ∩ k).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxb, hxk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hab0, hak⟩)))
        rw [card_pair hxa] at this; exact this
      have := hlin b0 (mem_filter.mp (hCL hb0C)).1 k hkL hne; omega
    -- Every b ∈ Cp ∪ Cq has at least 3 vertices in UK (1 in k0\{a}, 1 in k1\{a}, 1 in {p, q} ⊆ k2\{a}), so |(b \ UK)| <= b.card - 3!
    have h_sdiff_UK : ∀ b ∈ C, b ∉ C0 → (b \ UK).card ≤ b.card - 3 := fun b hbC hbn0 => by
      have hab : a ∉ b := fun h => hbn0 (mem_filter.mpr ⟨hbC, h⟩)
      obtain ⟨x0, hx0⟩ := hKhit k0 hk0K b hbC
      obtain ⟨x1, hx1⟩ := hKhit k1 hk1K b hbC
      obtain ⟨x2, hx2⟩ := hKhit k2 hk2K b hbC
      have hx0a : x0 ≠ a := fun h => hab (h ▸ (mem_inter.mp hx0).2)
      have hx1a : x1 ≠ a := fun h => hab (h ▸ (mem_inter.mp hx1).2)
      have hx2a : x2 ≠ a := fun h => hab (h ▸ (mem_inter.mp hx2).2)
      -- x0, x1, x2 are distinct (since k0 ∩ k1 = {a}, k0 ∩ k2 = {a}, k1 ∩ k2 = {a}!)
      have hx01 : x0 ≠ x1 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k1).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx1).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha1⟩)))
          rw [card_pair hx0a] at this; exact this
        have := hlin k0 hk0L k1 hk1L hk01; omega
      have hx02 : x0 ≠ x2 := fun h => by
        have h2c : 2 ≤ (k0 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).1, h ▸ (mem_inter.mp hx2).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha2⟩)))
          rw [card_pair hx0a] at this; exact this
        have := hlin k0 hk0L k2 hk2L hk02; omega
      have hx12 : x1 ≠ x2 := fun h => by
        have h2c : 2 ≤ (k1 ∩ k2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).1, h ▸ (mem_inter.mp hx2).1⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha1, ha2⟩)))
          rw [card_pair hx1a] at this; exact this
        have := hlin k1 hk1L k2 hk2L hk12; omega
      have hsub3 : ({x0, x1, x2} : Block13) ⊆ b ∩ UK :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).2, mem_union_left _ (mem_inter.mp hx0).1⟩)
          (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).2, mem_union_right _ (mem_union_left _ (mem_inter.mp hx1).1)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx2).2, mem_union_right _ (mem_union_right _ (mem_inter.mp hx2).1)⟩)))
      have h3c : 3 ≤ (b ∩ UK).card := by
        have := card_le_card hsub3
        rw [card_insert_of_notMem (by simp [hx01, hx02]), card_pair hx12] at this; exact this
      have := card_sdiff_add_card_inter b UK; omega
    -- Every b0 ∈ C0 must contain some x ∈ (bp \ UK) ∪ (bq \ UK), and each such x lies in <= 1 block of C0!
    have hC0_le_out : C0.card ≤ (bp \ UK).card + (bq \ UK).card := by
      have hsub : C0 ⊆ ((bp \ UK) ∪ (bq \ UK)).biUnion fun x => C.filter fun b => a ∈ b ∧ x ∈ b := fun b0 hb0 => by
        have hb0C := (mem_filter.mp hb0).1; have hab0 := (mem_filter.mp hb0).2
        have hb0np : b0 ≠ bp := fun h => disjoint_left.mp hd0p hb0 (h ▸ hbp)
        have hb0nq : b0 ≠ bq := fun h => disjoint_left.mp hd0q hb0 (h ▸ hbq)
        have hbpnq : bp ≠ bq := fun h => disjoint_left.mp hdpq hbp (h ▸ hbq)
        have hhit : (b0 ∩ bp).Nonempty ∨ (b0 ∩ bq).Nonempty := by
          by_contra hno; rw [not_or] at hno
          exact hCfree b0 hb0C bp hbpC bq hbqC hb0np hb0nq hbpnq
            (disjoint_left.mpr fun x h1 h2 => hno.1 ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩)
            (disjoint_left.mpr fun x h1 h2 => hno.2 ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩) hdpqb
        rcases hhit with ⟨x, hx⟩ | ⟨x, hx⟩
        · have hxU : x ∉ UK := fun hu => disjoint_left.mp hd0p
            (mem_filter.mpr ⟨hbpC, hb0_disj_UK b0 hb0 x (mem_inter.mp hx).1 hu ▸ (mem_inter.mp hx).2⟩) hbp
          exact mem_biUnion.mpr ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxU⟩),
            mem_filter.mpr ⟨hb0C, hab0, (mem_inter.mp hx).1⟩⟩
        · have hxU : x ∉ UK := fun hu => disjoint_left.mp hd0q
            (mem_filter.mpr ⟨hbqC, hb0_disj_UK b0 hb0 x (mem_inter.mp hx).1 hu ▸ (mem_inter.mp hx).2⟩) hbq
          exact mem_biUnion.mpr ⟨x, mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxU⟩),
            mem_filter.mpr ⟨hb0C, hab0, (mem_inter.mp hx).1⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ x ∈ (bp \ UK) ∪ (bq \ UK), (C.filter fun b => a ∈ b ∧ x ∈ b).card ≤ 1 := fun x hx =>
        hCpair_le1 a x (fun h => by
          rcases mem_union.mp hx with h1 | h2 <;>
            exact (mem_sdiff.mp (by assumption)).2 (h ▸ mem_union_left _ ha0))
      exact (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul, mul_one]; exact card_union_le _ _)
    -- Count total 4-blocks among {k0, k1, bp, bq} (ALL 4 are distinct!):
    have hbp_n0 : bp ∉ C0 := fun h => disjoint_left.mp hd0p h hbp
    have hbq_n0 : bq ∉ C0 := fun h => disjoint_left.mp hd0q h hbq
    have hbp_out := h_sdiff_UK bp hbpC hbp_n0
    have hbq_out := h_sdiff_UK bq hbqC hbq_n0
    have hk0_ge := (mem_filter.mp (hKL hk0K)).2; have hk0_le := hb4 k0 hk0L
    have hk1_ge := (mem_filter.mp (hKL hk1K)).2; have hk1_le := hb4 k1 hk1L
    have hbp_ge := (mem_filter.mp (hCL hbpC)).2; have hbp_le := hb4 bp (mem_filter.mp (hCL hbpC)).1
    have hbq_ge := (mem_filter.mp (hCL hbqC)).2; have hbq_le := hb4 bq (mem_filter.mp (hCL hbqC)).1
    have hCp0 := hCp_le k0 (mem_insert_self _ _)
    have hCp1 := hCp_le k1 (mem_insert_of_mem (mem_singleton_self _))
    have h0le2 : C0.card ≤ 2 := by omega
    have hk0_4 : k0.card = 4 := by omega
    have hk1_4 : k1.card = 4 := by omega
    -- Since k0, k1 ∉ C are already 4-blocks and n_4 <= 4, C has at most TWO 4-blocks!
    let C4 := C.filter fun b => b.card = 4
    have hC4_le2 : C4.card ≤ 2 := by
      have hdisj : Disjoint ({k0, k1} : Finset Block13) C4 := disjoint_left.mpr fun b h1 h2 => by
        rcases mem_insert.mp h1 with h1' | h1'
        · rw [h1'] at h2; exact hK_ne_C k0 hk0K k0 (mem_filter.mp h2).1 rfl
        · rw [mem_singleton.mp h1'] at h2; exact hK_ne_C k1 hk1K k1 (mem_filter.mp h2).1 rfl
      have hsub : ({k0, k1} : Finset Block13) ∪ C4 ⊆ L.filter fun b => b.card = 4 :=
        union_subset (insert_subset (mem_filter.mpr ⟨hk0L, hk0_4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hk1L, hk1_4⟩)))
          (fun b hb => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hb).1)).1, (mem_filter.mp hb).2⟩)
      have hle := (card_le_card hsub).trans hn4
      rw [card_union_of_disjoint hdisj, card_pair hk01] at hle; omega
    -- Every b ∈ Cp ∪ Cq has unique u(b) ∈ k0.erase a and v(b) ∈ k1.erase a, and (b ∩ UK) = {p/q, u(b), v(b)}!
    have huv_of : ∀ b ∈ C, b ∉ C0 → ∃ u ∈ k0.erase a, ∃ v ∈ k1.erase a,
        u ∈ b ∧ v ∈ b ∧ ∀ x ∈ b ∩ UK, x = u ∨ x = v ∨ x = p ∨ x = q := by
      intro b hbC hbn0
      have hab : a ∉ b := fun h => hbn0 (mem_filter.mpr ⟨hbC, h⟩)
      obtain ⟨u, hu⟩ := hKhit k0 hk0K b hbC
      obtain ⟨v, hv⟩ := hKhit k1 hk1K b hbC
      have hua : u ≠ a := fun h => hab (h ▸ (mem_inter.mp hu).2)
      have hva : v ≠ a := fun h => hab (h ▸ (mem_inter.mp hv).2)
      refine ⟨u, mem_erase.mpr ⟨hua, (mem_inter.mp hu).1⟩, v, mem_erase.mpr ⟨hva, (mem_inter.mp hv).1⟩,
        (mem_inter.mp hu).2, (mem_inter.mp hv).2, fun x hx => ?_⟩
      have hxb := (mem_inter.mp hx).1; have hxU := (mem_inter.mp hx).2
      rcases mem_union.mp hxU with h0 | h12
      · left; by_contra hxu
        have h2c : 2 ≤ (b ∩ k0).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hxb, h0⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hu).2, (mem_inter.mp hu).1⟩)))
          rw [card_pair hxu] at this; exact this
        have := hlin b (mem_filter.mp (hCL hbC)).1 k0 hk0L (hK_ne_C k0 hk0K b hbC).symm; omega
      · rcases mem_union.mp h12 with h1 | h2
        · right; left; by_contra hxv
          have h2c : 2 ≤ (b ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hxb, h1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hv).2, (mem_inter.mp hv).1⟩)))
            rw [card_pair hxv] at this; exact this
          have := hlin b (mem_filter.mp (hCL hbC)).1 k1 hk1L (hK_ne_C k1 hk1K b hbC).symm; omega
        · rw [hk2eq] at h2; rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd hxb hab
          · rcases mem_insert.mp h2' with rfl | h2''
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (mem_singleton.mp h2'')))
    -- Every 3-block in Cp ∪ Cq is ⊆ UK, hence disjoint from every b0 ∈ C0!
    have h3_sub_UK : ∀ b ∈ C, b ∉ C0 → b.card = 3 → b ⊆ UK := fun b hbC hbn0 hb3 => by
      have h0 : (b \ UK).card = 0 := by have := h_sdiff_UK b hbC hbn0; omega
      exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
    have h3_disj_C0 : ∀ b0 ∈ C0, ∀ b ∈ C, b ∉ C0 → b.card = 3 → Disjoint b0 b := fun b0 hb0 b hbC hbn0 hb3 =>
      disjoint_left.mpr fun x hx0 hxb =>
        hbn0 (mem_filter.mpr ⟨hbC, hb0_disj_UK b0 hb0 x hx0 (h3_sub_UK b hbC hbn0 hb3 hxb) ▸ hxb⟩)
    -- Every x ∈ Cp and y ∈ Cq with (x ∩ y ∩ UK).Nonempty share u or v (never p or q since Cp ∩ Cq = ∅)!
    have hxy_UK_le2 : ∀ (S : Finset Block13) (y : Block13), (S ⊆ Cp ∧ y ∈ Cq ∨ S ⊆ Cq ∧ y ∈ Cp) →
        (S.filter fun x => (x ∩ y ∩ UK).Nonempty).card ≤ 2 := by
      intro S y hSy
      have hyC : y ∈ C := by rcases hSy with ⟨_, hy⟩ | ⟨_, hy⟩ <;> exact (mem_filter.mp hy).1
      have hyn0 : y ∉ C0 := by
        rcases hSy with ⟨_, hy⟩ | ⟨_, hy⟩
        · exact fun h => disjoint_left.mp hd0q h hy
        · exact fun h => disjoint_left.mp hd0p h hy
      obtain ⟨uy, huyK, vy, hvyK, huyy, hvyy, hyUK⟩ := huv_of y hyC hyn0
      have hsub : S.filter (fun x => (x ∩ y ∩ UK).Nonempty) ⊆
          ({uy, vy} : Block13).biUnion fun w => S.filter fun x => w ∈ x := by
        intro x hx; have hxS := (mem_filter.mp hx).1; obtain ⟨w, hw⟩ := (mem_filter.mp hx).2
        have hwx := (mem_inter.mp (mem_inter.mp hw).1).1
        have hwy := (mem_inter.mp (mem_inter.mp hw).1).2
        have hwU := (mem_inter.mp hw).2
        rcases hyUK w (mem_inter.mpr ⟨hwy, hwU⟩) with rfl | rfl | rfl | rfl
        · exact mem_biUnion.mpr ⟨w, mem_insert_self _ _, mem_filter.mpr ⟨hxS, hwx⟩⟩
        · exact mem_biUnion.mpr ⟨w, mem_insert_of_mem (mem_singleton_self _), mem_filter.mpr ⟨hxS, hwx⟩⟩
        · exfalso; rcases hSy with ⟨_, hy⟩ | ⟨hSq, _⟩
          · exact disjoint_left.mp hdpq (mem_filter.mpr ⟨hyC, hwy⟩) hy
          · exact disjoint_left.mp hdpq (mem_filter.mpr ⟨(mem_filter.mp (hSq hxS)).1, hwx⟩) (hSq hxS)
        · exfalso; rcases hSy with ⟨hSp, _⟩ | ⟨_, hy⟩
          · exact disjoint_left.mp hdpq (hSp hxS) (mem_filter.mpr ⟨(mem_filter.mp (hSp hxS)).1, hwx⟩)
          · exact disjoint_left.mp hdpq hy (mem_filter.mpr ⟨hyC, hwy⟩)
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ w ∈ ({uy, vy} : Block13), (S.filter fun x => w ∈ x).card ≤ 1 := fun w hw => by
        have hwne : w ≠ p ∧ w ≠ q := by
          rcases mem_insert.mp hw with rfl | hw'
          · exact ⟨fun h => hp_n0 (h ▸ mem_of_mem_erase huyK), fun h => hq_n0 (h ▸ mem_of_mem_erase huyK)⟩
          · rw [mem_singleton.mp hw']
            exact ⟨fun h => hp_n1 (h ▸ mem_of_mem_erase hvyK), fun h => hq_n1 (h ▸ mem_of_mem_erase hvyK)⟩
        rcases hSy with ⟨hSp, _⟩ | ⟨hSq, _⟩
        · exact (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp (hSp (mem_filter.mp hx).1)).1,
            (mem_filter.mp (hSp (mem_filter.mp hx).1)).2, (mem_filter.mp hx).2⟩).trans (hCpair_le1 p w hwne.1.symm)
        · exact (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp (hSq (mem_filter.mp hx).1)).1,
            (mem_filter.mp (hSq (mem_filter.mp hx).1)).2, (mem_filter.mp hx).2⟩).trans (hCpair_le1 q w hwne.2.symm)
      exact (sum_le_sum hterm).trans (by rw [sum_const, smul_eq_mul, mul_one]; exact (card_insert_le _ _).trans (by rw [card_singleton]))
    -- Key 2x2 subgrid lemma: if A ⊆ Cp (card 2), B ⊆ Cq (card 2) satisfy ∀ x ∈ A, ∀ y ∈ B, (x ∩ y ∩ UK).Nonempty,
    -- then any 3rd block xp ∈ Cp \ A is DISJOINT from UK ∩ (∪ B) (and shares {u3, v3} with any yq ∈ Cq \ B)!
    have h2x2_grid : ∀ (A B : Finset Block13), A ⊆ Cp → B ⊆ Cq → A.card = 2 → B.card = 2 →
        (∀ x ∈ A, ∀ y ∈ B, (x ∩ y ∩ UK).Nonempty) →
        ∀ xp ∈ Cp \ A, (∀ y ∈ B, Disjoint (xp ∩ UK) (y ∩ UK)) ∧
          (∀ yq ∈ Cq \ B, 2 ≤ (xp ∩ yq).card) := by
      intro A B hACp hBCq hA2 hB2 hall_hit xp hxp
      have hxpCp := (mem_sdiff.mp hxp).1; have hxpA := (mem_sdiff.mp hxp).2
      have hxpC := (mem_filter.mp hxpCp).1; have hxpn0 : xp ∉ C0 := fun h => disjoint_left.mp hd0p h hxpCp
      obtain ⟨ux, huxK, vx, hvxK, huxp, hvxp, hxpUK⟩ := huv_of xp hxpC hxpn0
      -- Show ux ∉ ∪_{y ∈ B} y and vx ∉ ∪_{y ∈ B} y!
      have hno_u : ∀ y ∈ B, ux ∉ y := by
        intro y hy huxy
        -- Since xp ∈ Cp \ A contains ux, NO x ∈ A contains ux (by hCpair_le1 p ux)!
        -- Hence every x ∈ A hitting y in UK must hit y at vy (the unique vertex of y in k1.erase a)!
        -- Impossible since A.card = 2 and at most 1 block of Cp contains vy!
        have hyC := (mem_filter.mp (hBCq hy)).1; have hyn0 : y ∉ C0 := fun h => disjoint_left.mp hd0q h (hBCq hy)
        obtain ⟨uy, huyK, vy, hvyK, huyy, hvyy, hyUK⟩ := huv_of y hyC hyn0
        have huy_eq : uy = ux := by
          by_contra hne
          have h2c : 2 ≤ (y ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨huyy, mem_of_mem_erase huyK⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨huxy, mem_of_mem_erase huxK⟩)))
            rw [card_pair hne] at this; exact this
          have := hlin y (mem_filter.mp (hCL hyC)).1 k0 hk0L (hK_ne_C k0 hk0K y hyC).symm; omega
        have hAsub : A ⊆ C.filter fun x => p ∈ x ∧ vy ∈ x := fun x hx => by
          have hxCp := hACp hx; have hxC := (mem_filter.mp hxCp).1; have hpx := (mem_filter.mp hxCp).2
          obtain ⟨w, hw⟩ := hall_hit x hx y hy
          have hwx := (mem_inter.mp (mem_inter.mp hw).1).1
          have hwy := (mem_inter.mp (mem_inter.mp hw).1).2
          have hwU := (mem_inter.mp hw).2
          rcases hyUK w (mem_inter.mpr ⟨hwy, hwU⟩) with rfl | rfl | rfl | rfl
          · exfalso
            have hne : x ≠ xp := fun h => hxpA (h ▸ hx)
            have h1 := hCpair_le1 p ux (fun h => hp_n0 (h ▸ mem_of_mem_erase huxK))
            have h2 := card_le_one.mp h1 x (mem_filter.mpr ⟨hxC, hpx, huy_eq ▸ hwx⟩)
              xp (mem_filter.mpr ⟨hxpC, (mem_filter.mp hxpCp).2, huxp⟩)
            exact hne h2
          · exact mem_filter.mpr ⟨hxC, hpx, hwx⟩
          · exact absurd (mem_filter.mpr ⟨hyC, hwy⟩) (fun h => disjoint_left.mp hdpq h (hBCq hy))
          · exact absurd (mem_filter.mpr ⟨hxC, hwx⟩) (fun h => disjoint_left.mp hdpq hxCp h)
        have hle := (card_le_card hAsub).trans (hCpair_le1 p vy (fun h => hp_n1 (h ▸ mem_of_mem_erase hvyK))); omega
      have hno_v : ∀ y ∈ B, vx ∉ y := by
        intro y hy hvxy
        have hyC := (mem_filter.mp (hBCq hy)).1; have hyn0 : y ∉ C0 := fun h => disjoint_left.mp hd0q h (hBCq hy)
        obtain ⟨uy, huyK, vy, hvyK, huyy, hvyy, hyUK⟩ := huv_of y hyC hyn0
        have hvy_eq : vy = vx := by
          by_contra hne
          have h2c : 2 ≤ (y ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨hvyy, mem_of_mem_erase hvyK⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvxy, mem_of_mem_erase hvxK⟩)))
            rw [card_pair hne] at this; exact this
          have := hlin y (mem_filter.mp (hCL hyC)).1 k1 hk1L (hK_ne_C k1 hk1K y hyC).symm; omega
        have hAsub : A ⊆ C.filter fun x => p ∈ x ∧ uy ∈ x := fun x hx => by
          have hxCp := hACp hx; have hxC := (mem_filter.mp hxCp).1; have hpx := (mem_filter.mp hxCp).2
          obtain ⟨w, hw⟩ := hall_hit x hx y hy
          have hwx := (mem_inter.mp (mem_inter.mp hw).1).1
          have hwy := (mem_inter.mp (mem_inter.mp hw).1).2
          have hwU := (mem_inter.mp hw).2
          rcases hyUK w (mem_inter.mpr ⟨hwy, hwU⟩) with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hxC, hpx, hwx⟩
          · exfalso
            have hne : x ≠ xp := fun h => hxpA (h ▸ hx)
            have h1 := hCpair_le1 p vx (fun h => hp_n1 (h ▸ mem_of_mem_erase hvxK))
            have h2 := card_le_one.mp h1 x (mem_filter.mpr ⟨hxC, hpx, hvy_eq ▸ hwx⟩)
              xp (mem_filter.mpr ⟨hxpC, (mem_filter.mp hxpCp).2, hvxp⟩)
            exact hne h2
          · exact absurd (mem_filter.mpr ⟨hyC, hwy⟩) (fun h => disjoint_left.mp hdpq h (hBCq hy))
          · exact absurd (mem_filter.mpr ⟨hxC, hwx⟩) (fun h => disjoint_left.mp hdpq hxCp h)
        have hle := (card_le_card hAsub).trans (hCpair_le1 p uy (fun h => hp_n0 (h ▸ mem_of_mem_erase huyK))); omega
      constructor
      · intro y hy; rw [disjoint_left]; intro w hw1 hw2
        have hwx := (mem_inter.mp hw1).1; have hwU := (mem_inter.mp hw1).2; have hwy := (mem_inter.mp hw2).1
        rcases hxpUK w (mem_inter.mpr ⟨hwx, hwU⟩) with rfl | rfl | rfl | rfl
        · exact hno_u y hy hwy
        · exact hno_v y hy hwy
        · exact disjoint_left.mp hdpq (mem_filter.mpr ⟨(mem_filter.mp (hBCq hy)).1, hwy⟩) (hBCq hy)
        · exact disjoint_left.mp hdpq hxpCp (mem_filter.mpr ⟨hxpC, hwx⟩)
      · intro yq hyq
        have hyqCq := (mem_sdiff.mp hyq).1; have hyqB := (mem_sdiff.mp hyq).2
        have hyqC := (mem_filter.mp hyqCq).1; have hyqn0 : yq ∉ C0 := fun h => disjoint_left.mp hd0q h hyqCq
        obtain ⟨uyq, huyqK, vyq, hvyqK, huyqy, hvyqy, _⟩ := huv_of yq hyqC hyqn0
        -- The 3 blocks of B ∪ {yq} hit k0.erase a (card 3) at 3 distinct vertices, and B avoids ux => uyq = ux!
        have huyq_eq : uyq = ux := by
          have hB_u : (B.biUnion fun y => y ∩ k0.erase a).card = 2 := by
            have hdisj_u : Set.PairwiseDisjoint (↑B) (fun y : Block13 => y ∩ k0.erase a) := fun y1 h1 y2 h2 hne => by
              rw [Function.onFun, disjoint_left]; intro w hw1 hw2
              have hwne : w ≠ q := fun h => hq_n0 (h ▸ mem_of_mem_erase (mem_inter.mp hw1).2)
              exact hne (card_le_one.mp (hCpair_le1 q w hwne.symm)
                y1 (mem_filter.mpr ⟨(mem_filter.mp (hBCq (mem_coe.mp h1))).1, (mem_filter.mp (hBCq (mem_coe.mp h1))).2, (mem_inter.mp hw1).1⟩)
                y2 (mem_filter.mpr ⟨(mem_filter.mp (hBCq (mem_coe.mp h2))).1, (mem_filter.mp (hBCq (mem_coe.mp h2))).2, (mem_inter.mp hw2).1⟩))
            rw [card_biUnion hdisj_u]
            have h1 : ∀ y ∈ B, (y ∩ k0.erase a).card = 1 := fun y hy => by
              obtain ⟨uy, huyK, _, _, huyy, _, _⟩ := huv_of y (mem_filter.mp (hBCq hy)).1 (fun h => disjoint_left.mp hd0q h (hBCq hy))
              have hge : 1 ≤ (y ∩ k0.erase a).card := card_pos.mpr ⟨uy, mem_inter.mpr ⟨huyy, huyK⟩⟩
              have hle : (y ∩ k0.erase a).card ≤ 1 := (card_le_card (inter_subset_inter (Subset.refl y) (erase_subset a k0))).trans
                (hlin y (mem_filter.mp (hCL (mem_filter.mp (hBCq hy)).1)).1 k0 hk0L (hK_ne_C k0 hk0K y (mem_filter.mp (hBCq hy)).1).symm)
              omega
            rw [sum_congr rfl h1, sum_const, hB2, smul_eq_mul, mul_one]
          have hsub_u : insert ux (B.biUnion fun y => y ∩ k0.erase a) ⊆ k0.erase a :=
            insert_subset huxK (biUnion_subset.mpr fun _ _ => inter_subset_right)
          have hnot_u : ux ∉ B.biUnion fun y => y ∩ k0.erase a := fun h => by
            obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp h; exact hno_u y hy (mem_inter.mp hwy).1
          have heq_k0 : insert ux (B.biUnion fun y => y ∩ k0.erase a) = k0.erase a :=
            eq_of_subset_of_card_le hsub_u (by rw [card_insert_of_notMem hnot_u, hB_u, card_erase_of_mem ha0, hk0_4])
          have hm := heq_k0.symm ▸ huyqK
          rcases mem_insert.mp hm with h | h
          · exact h
          · exfalso; obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp h
            have hne : y ≠ yq := fun h' => hyqB (h' ▸ hy)
            have hwne : uyq ≠ q := fun h' => hq_n0 (h' ▸ mem_of_mem_erase huyqK)
            exact hne (card_le_one.mp (hCpair_le1 q uyq hwne.symm)
              y (mem_filter.mpr ⟨(mem_filter.mp (hBCq hy)).1, (mem_filter.mp (hBCq hy)).2, (mem_inter.mp hwy).1⟩)
              yq (mem_filter.mpr ⟨hyqC, (mem_filter.mp hyqCq).2, huyqy⟩))
        have hvyq_eq : vyq = vx := by
          have hB_v : (B.biUnion fun y => y ∩ k1.erase a).card = 2 := by
            have hdisj_v : Set.PairwiseDisjoint (↑B) (fun y : Block13 => y ∩ k1.erase a) := fun y1 h1 y2 h2 hne => by
              rw [Function.onFun, disjoint_left]; intro w hw1 hw2
              have hwne : w ≠ q := fun h => hq_n1 (h ▸ mem_of_mem_erase (mem_inter.mp hw1).2)
              exact hne (card_le_one.mp (hCpair_le1 q w hwne.symm)
                y1 (mem_filter.mpr ⟨(mem_filter.mp (hBCq (mem_coe.mp h1))).1, (mem_filter.mp (hBCq (mem_coe.mp h1))).2, (mem_inter.mp hw1).1⟩)
                y2 (mem_filter.mpr ⟨(mem_filter.mp (hBCq (mem_coe.mp h2))).1, (mem_filter.mp (hBCq (mem_coe.mp h2))).2, (mem_inter.mp hw2).1⟩))
            rw [card_biUnion hdisj_v]
            have h1 : ∀ y ∈ B, (y ∩ k1.erase a).card = 1 := fun y hy => by
              obtain ⟨_, _, vy, hvyK, _, hvyy, _⟩ := huv_of y (mem_filter.mp (hBCq hy)).1 (fun h => disjoint_left.mp hd0q h (hBCq hy))
              have hge : 1 ≤ (y ∩ k1.erase a).card := card_pos.mpr ⟨vy, mem_inter.mpr ⟨hvyy, hvyK⟩⟩
              have hle : (y ∩ k1.erase a).card ≤ 1 := (card_le_card (inter_subset_inter (Subset.refl y) (erase_subset a k1))).trans
                (hlin y (mem_filter.mp (hCL (mem_filter.mp (hBCq hy)).1)).1 k1 hk1L (hK_ne_C k1 hk1K y (mem_filter.mp (hBCq hy)).1).symm)
              omega
            rw [sum_congr rfl h1, sum_const, hB2, smul_eq_mul, mul_one]
          have hsub_v : insert vx (B.biUnion fun y => y ∩ k1.erase a) ⊆ k1.erase a :=
            insert_subset hvxK (biUnion_subset.mpr fun _ _ => inter_subset_right)
          have hnot_v : vx ∉ B.biUnion fun y => y ∩ k1.erase a := fun h => by
            obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp h; exact hno_v y hy (mem_inter.mp hwy).1
          have heq_k1 : insert vx (B.biUnion fun y => y ∩ k1.erase a) = k1.erase a :=
            eq_of_subset_of_card_le hsub_v (by rw [card_insert_of_notMem hnot_v, hB_v, card_erase_of_mem ha1, hk1_4])
          have hm := heq_k1.symm ▸ hvyqK
          rcases mem_insert.mp hm with h | h
          · exact h
          · exfalso; obtain ⟨y, hy, hwy⟩ := mem_biUnion.mp h
            have hne : y ≠ yq := fun h' => hyqB (h' ▸ hy)
            have hwne : vyq ≠ q := fun h' => hq_n1 (h' ▸ mem_of_mem_erase hvyqK)
            exact hne (card_le_one.mp (hCpair_le1 q vyq hwne.symm)
              y (mem_filter.mpr ⟨(mem_filter.mp (hBCq hy)).1, (mem_filter.mp (hBCq hy)).2, (mem_inter.mp hwy).1⟩)
              yq (mem_filter.mpr ⟨hyqC, (mem_filter.mp hyqCq).2, hvyqy⟩))
        have huv_ne : ux ≠ vx := fun h => by
          have h2c : 2 ≤ (k0 ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase huxK, h ▸ mem_of_mem_erase hvxK⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha1⟩)))
            rw [card_pair (ne_of_mem_erase huxK)] at this; exact this
          have := hlin k0 hk0L k1 hk1L hk01; omega
        have hsub2 : ({ux, vx} : Block13) ⊆ xp ∩ yq :=
          insert_subset (mem_inter.mpr ⟨huxp, huyq_eq ▸ huyqy⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvxp, hvyq_eq ▸ hvyqy⟩))
        have := card_le_card hsub2; rw [card_pair huv_ne] at this; exact this
    -- Now split on C0.card = 1 vs C0.card = 2!
    rcases (by omega : C0.card = 1 ∨ C0.card = 2) with hC0_1 | hC0_2
    · obtain ⟨b0, hb0eq⟩ := card_eq_one.mp hC0_1
      have hb0 : b0 ∈ C0 := hb0eq ▸ mem_singleton_self b0
      have hb0C := (mem_filter.mp hb0).1
      have hCp3_c : Cp.card = 3 := by omega
      have hCq3_c : Cq.card = 3 := by omega
      let Cp3 := Cp.filter fun b => b.card = 3
      let Cq3 := Cq.filter fun b => b.card = 3
      have h3sum : 4 ≤ Cp3.card + Cq3.card := by
        have hsub : (Cp \ Cp3) ∪ (Cq \ Cq3) ⊆ C4 := fun b hb => by
          rcases mem_union.mp hb with h | h
          · have hbm := (mem_sdiff.mp h).1; have hn3 := (mem_sdiff.mp h).2; have hbC := (mem_filter.mp hbm).1
            have hge := (mem_filter.mp (hCL hbC)).2; have hle := hb4 b (mem_filter.mp (hCL hbC)).1
            have hne3 : b.card ≠ 3 := fun heq => hn3 (mem_filter.mpr ⟨hbm, heq⟩)
            exact mem_filter.mpr ⟨hbC, by omega⟩
          · have hbm := (mem_sdiff.mp h).1; have hn3 := (mem_sdiff.mp h).2; have hbC := (mem_filter.mp hbm).1
            have hge := (mem_filter.mp (hCL hbC)).2; have hle := hb4 b (mem_filter.mp (hCL hbC)).1
            have hne3 : b.card ≠ 3 := fun heq => hn3 (mem_filter.mpr ⟨hbm, heq⟩)
            exact mem_filter.mpr ⟨hbC, by omega⟩
        have hdj : Disjoint (Cp \ Cp3) (Cq \ Cq3) := hdpq.mono sdiff_subset sdiff_subset
        have hle := (card_le_card hsub).trans hC4_le2
        rw [card_union_of_disjoint hdj] at hle
        have h1 : (Cp \ Cp3).card + Cp3.card = Cp.card := card_sdiff_add_card_eq_card (filter_subset _ Cp)
        have h2 : (Cq \ Cq3).card + Cq3.card = Cq.card := card_sdiff_add_card_eq_card (filter_subset _ Cq)
        omega
      have hall_hit : ∀ x ∈ Cp3, ∀ y ∈ Cq3, (x ∩ y ∩ UK).Nonempty := fun x hx y hy => by
        have hxCp := (mem_filter.mp hx).1; have hx3 := (mem_filter.mp hx).2; have hxC := (mem_filter.mp hxCp).1
        have hyCq := (mem_filter.mp hy).1; have hy3 := (mem_filter.mp hy).2; have hyC := (mem_filter.mp hyCq).1
        have hxn0 : x ∉ C0 := fun h => disjoint_left.mp hd0p h hxCp
        have hyn0 : y ∉ C0 := fun h => disjoint_left.mp hd0q h hyCq
        have hdx : Disjoint b0 x := h3_disj_C0 b0 hb0 x hxC hxn0 hx3
        have hdy : Disjoint b0 y := h3_disj_C0 b0 hb0 y hyC hyn0 hy3
        by_contra hno
        have hdxy : Disjoint x y := disjoint_left.mpr fun w hwx hwy =>
          hno ⟨w, mem_inter.mpr ⟨mem_inter.mpr ⟨hwx, hwy⟩, h3_sub_UK x hxC hxn0 hx3 hwx⟩⟩
        exact hCfree b0 hb0C x hxC y hyC (fun h => hxn0 (h ▸ hb0)) (fun h => hyn0 (h ▸ hb0))
          (fun h => disjoint_left.mp hdpq hxCp (h ▸ hyCq)) hdx hdy hdxy
      have hCp3_le3 : Cp3.card ≤ 3 := (card_le_card (filter_subset _ Cp)).trans hCp3_c.le
      have hCq3_le3 : Cq3.card ≤ 3 := (card_le_card (filter_subset _ Cq)).trans hCq3_c.le
      by_cases hp3 : Cp3.card = 3
      · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < Cq3.card)
        have hfeq : Cp3.filter (fun x => (x ∩ y ∩ UK).Nonempty) = Cp3 := filter_true_of_mem fun x hx => hall_hit x hx y hy
        have hle := hxy_UK_le2 Cp3 y (Or.inl ⟨filter_subset _ Cp, (mem_filter.mp hy).1⟩)
        rw [hfeq, hp3] at hle; omega
      · by_cases hq3 : Cq3.card = 3
        · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < Cp3.card)
          have hfeq : Cq3.filter (fun y => (y ∩ x ∩ UK).Nonempty) = Cq3 := filter_true_of_mem fun y hy => by
            rw [inter_comm y x]; exact hall_hit x hx y hy
          have hle := hxy_UK_le2 Cq3 x (Or.inr ⟨filter_subset _ Cq, (mem_filter.mp hx).1⟩)
          rw [hfeq, hq3] at hle; omega
        · have hCp2 : Cp3.card = 2 := by omega
          have hCq2 : Cq3.card = 2 := by omega
          have hxp_pos : 0 < (Cp \ Cp3).card := by have := card_sdiff_add_card_eq_card (filter_subset (fun b : Block13 => b.card = 3) Cp); dsimp only [Cp3] at *; omega
          have hyq_pos : 0 < (Cq \ Cq3).card := by have := card_sdiff_add_card_eq_card (filter_subset (fun b : Block13 => b.card = 3) Cq); dsimp only [Cq3] at *; omega
          obtain ⟨xp, hxp⟩ := card_pos.mp hxp_pos
          obtain ⟨yq, hyq⟩ := card_pos.mp hyq_pos
          have h2c := (h2x2_grid Cp3 Cq3 (filter_subset _ Cp) (filter_subset _ Cq) hCp2 hCq2 hall_hit xp hxp).2 yq hyq
          have hne : xp ≠ yq := fun h => disjoint_left.mp hdpq (mem_sdiff.mp hxp).1 (h ▸ (mem_sdiff.mp hyq).1)
          have h1c := hlin xp (mem_filter.mp (hCL (mem_filter.mp (mem_sdiff.mp hxp).1).1)).1
            yq (mem_filter.mp (hCL (mem_filter.mp (mem_sdiff.mp hyq).1).1)).1 hne; omega
    · -- Case C0.card = 2: C0 = {b0_1, b0_2}, {Cp.card, Cq.card} = {3, 2}!
      obtain ⟨b1, b2, hb12, hC0eq⟩ := card_eq_two.mp hC0_2
      have hb1 : b1 ∈ C0 := hC0eq ▸ mem_insert_self _ _
      have hb2 : b2 ∈ C0 := hC0eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hb1C := (mem_filter.mp hb1).1; have hb2C := (mem_filter.mp hb2).1
      -- b1 \ {a} and b2 \ {a} are disjoint subsets of univ \ UK!
      have hb12_disj : Disjoint (b1.erase a) (b2.erase a) := disjoint_left.mpr fun x h1 h2 => by
        have h2c : 2 ≤ (b1 ∩ b2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase h1, mem_of_mem_erase h2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hb1).2, (mem_filter.mp hb2).2⟩)))
          rw [card_pair (ne_of_mem_erase h1)] at this; exact this
        have := hlin b1 (mem_filter.mp (hCL hb1C)).1 b2 (mem_filter.mp (hCL hb2C)).1 hb12; omega
      -- Every b ∈ Cp ∪ Cq has |(b \ UK)| <= 1, so b hits AT MOST ONE of {b1, b2}!
      have hhit_at_most_one : ∀ b ∈ Cp ∪ Cq, ¬ ((b1 ∩ b).Nonempty ∧ (b2 ∩ b).Nonempty) := by
        intro b hb ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩
        have hbC : b ∈ C := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp h).1
        have hbn0 : b ∉ C0 := by
          rcases mem_union.mp hb with h | h
          · exact fun h0 => disjoint_left.mp hd0p h0 h
          · exact fun h0 => disjoint_left.mp hd0q h0 h
        have hx1a : x1 ≠ a := fun h => hbn0 (mem_filter.mpr ⟨hbC, h ▸ (mem_inter.mp hx1).2⟩)
        have hx2a : x2 ≠ a := fun h => hbn0 (mem_filter.mpr ⟨hbC, h ▸ (mem_inter.mp hx2).2⟩)
        have hx1nU : x1 ∉ UK := fun h => hx1a (hb0_disj_UK b1 hb1 x1 (mem_inter.mp hx1).1 h)
        have hx2nU : x2 ∉ UK := fun h => hx2a (hb0_disj_UK b2 hb2 x2 (mem_inter.mp hx2).1 h)
        have hx12 : x1 ≠ x2 := fun h => disjoint_left.mp hb12_disj (mem_erase.mpr ⟨hx1a, (mem_inter.mp hx1).1⟩) (mem_erase.mpr ⟨hx1a, h ▸ (mem_inter.mp hx2).1⟩)
        have hsub : ({x1, x2} : Block13) ⊆ b \ UK :=
          insert_subset (mem_sdiff.mpr ⟨(mem_inter.mp hx1).2, hx1nU⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_inter.mp hx2).2, hx2nU⟩))
        have h2c : 2 ≤ (b \ UK).card := by have := card_le_card hsub; rw [card_pair hx12] at this; exact this
        have hle1 : (b \ UK).card ≤ 1 := by have := h_sdiff_UK b hbC hbn0; have := hb4 b (mem_filter.mp (hCL hbC)).1; omega
        omega
      -- Every b ∈ Cp ∪ Cq hitting b1 or b2 must be a 4-block (in C4)!
      have hhit_is4 : ∀ b0 ∈ C0, ∀ b ∈ Cp ∪ Cq, (b0 ∩ b).Nonempty → b ∈ C4 := fun b0 hb0 b hb ⟨x, hx⟩ => by
        have hbC : b ∈ C := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp h).1
        have hbn0 : b ∉ C0 := by rcases mem_union.mp hb with h | h; exact fun h0 => disjoint_left.mp hd0p h0 h; exact fun h0 => disjoint_left.mp hd0q h0 h
        have hxa : x ≠ a := fun h => hbn0 (mem_filter.mpr ⟨hbC, h ▸ (mem_inter.mp hx).2⟩)
        have hxnU : x ∉ UK := fun h => hxa (hb0_disj_UK b0 hb0 x (mem_inter.mp hx).1 h)
        have h1 : 1 ≤ (b \ UK).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxnU⟩⟩
        have hle := h_sdiff_UK b hbC hbn0; have h4 := hb4 b (mem_filter.mp (hCL hbC)).1
        exact mem_filter.mpr ⟨hbC, by omega⟩
      -- Pick b_lo ∈ {b1, b2} hit by <= 1 block of Cp ∪ Cq, and b_hi = the other!
      let H1 := (Cp ∪ Cq).filter fun b => (b1 ∩ b).Nonempty
      let H2 := (Cp ∪ Cq).filter fun b => (b2 ∩ b).Nonempty
      have hH_sum : H1.card + H2.card ≤ 2 := by
        have hdj : Disjoint H1 H2 := disjoint_left.mpr fun b h1 h2 => hhit_at_most_one b (mem_filter.mp h1).1 ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩
        have hsub : H1 ∪ H2 ⊆ C4 := union_subset (fun b hb => hhit_is4 b1 hb1 b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
          (fun b hb => hhit_is4 b2 hb2 b (mem_filter.mp hb).1 (mem_filter.mp hb).2)
        rw [← card_union_of_disjoint hdj]; exact (card_le_card hsub).trans hC4_le2
      have hkill_b0 : ∀ (blo bhi : Block13), blo ∈ C0 → bhi ∈ C0 → blo ≠ bhi →
          ((Cp ∪ Cq).filter fun b => (blo ∩ b).Nonempty).card ≤ 1 → False := by
        intro blo bhi hblo hbhi hlohi hHlo
        have hbloC := (mem_filter.mp hblo).1; have hbhiC := (mem_filter.mp hbhi).1
        have hne_both : ∀ b ∈ Cp ∪ Cq, (blo ∩ b).Nonempty → Disjoint bhi b := fun b hb hhit =>
          disjoint_left.mpr fun x h1 h2 => by
            have h12 : (blo = b1 ∧ bhi = b2) ∨ (blo = b2 ∧ bhi = b1) := by
              have m1 : blo ∈ ({b1, b2} : Finset Block13) := hC0eq ▸ hblo
              have m2 : bhi ∈ ({b1, b2} : Finset Block13) := hC0eq ▸ hbhi
              simp only [mem_insert, mem_singleton] at m1 m2
              rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> simp_all
            rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hhit_at_most_one b hb ⟨hhit, ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩
            · exact hhit_at_most_one b hb ⟨⟨x, mem_inter.mpr ⟨h1, h2⟩⟩, hhit⟩
        let Cpd := Cp.filter fun b => Disjoint blo b
        let Cqd := Cq.filter fun b => Disjoint blo b
        have hCd_sum : 4 ≤ Cpd.card + Cqd.card := by
          have hsub : (Cp \ Cpd) ∪ (Cq \ Cqd) ⊆ (Cp ∪ Cq).filter fun b => (blo ∩ b).Nonempty := fun b hb => by
            rcases mem_union.mp hb with h | h
            · have hbm := (mem_sdiff.mp h).1; have hnd := (mem_sdiff.mp h).2
              refine mem_filter.mpr ⟨mem_union_left _ hbm, ?_⟩
              by_contra hno; exact hnd (mem_filter.mpr ⟨hbm, disjoint_left.mpr fun x h1 h2 => hno ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩)
            · have hbm := (mem_sdiff.mp h).1; have hnd := (mem_sdiff.mp h).2
              refine mem_filter.mpr ⟨mem_union_right _ hbm, ?_⟩
              by_contra hno; exact hnd (mem_filter.mpr ⟨hbm, disjoint_left.mpr fun x h1 h2 => hno ⟨x, mem_inter.mpr ⟨h1, h2⟩⟩⟩)
          have hdj : Disjoint (Cp \ Cpd) (Cq \ Cqd) := hdpq.mono sdiff_subset sdiff_subset
          have hle := (card_le_card hsub).trans hHlo
          rw [card_union_of_disjoint hdj] at hle
          have h1 : (Cp \ Cpd).card + Cpd.card = Cp.card := card_sdiff_add_card_eq_card (filter_subset _ Cp)
          have h2 : (Cq \ Cqd).card + Cqd.card = Cq.card := card_sdiff_add_card_eq_card (filter_subset _ Cq)
          omega
        have hall_d : ∀ x ∈ Cpd, ∀ y ∈ Cqd, (x ∩ y).Nonempty := fun x hx y hy => by
          have hxCp := (mem_filter.mp hx).1; have hyCq := (mem_filter.mp hy).1
          by_contra hno
          exact hCfree blo hbloC x (mem_filter.mp hxCp).1 y (mem_filter.mp hyCq).1
            (fun h => disjoint_left.mp hd0p (h ▸ hblo) hxCp) (fun h => disjoint_left.mp hd0q (h ▸ hblo) hyCq)
            (fun h => disjoint_left.mp hdpq hxCp (h ▸ hyCq))
            (mem_filter.mp hx).2 (mem_filter.mp hy).2 (disjoint_left.mpr fun w h1 h2 => hno ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩)
        -- Helper: if S_big (card 3) and S_sm (card >= 1) in {Cpd, Cqd} all intersect, pick a 3-block y ∈ S_sm (impossible since y hits <= 2 of S_big in UK)!
        -- Wait: can ALL blocks of S_sm be 4-blocks? Only if S_sm.card = 1 AND S_big has a 4-block too -> then the OTHER side had 1 block hitting blo (also a 4-block!), total 3 four-blocks > 2!!
        have hno_3_1 : ∀ (Big Sm : Finset Block13),
            ((Big = Cpd ∧ Sm = Cqd) ∨ (Big = Cqd ∧ Sm = Cpd)) → Big.card = 3 → 1 ≤ Sm.card → False := by
          intro Big Sm hBS hBig3 hSm1
          have hBig_sub : (Big ⊆ Cp ∧ Sm ⊆ Cq) ∨ (Big ⊆ Cq ∧ Sm ⊆ Cp) := by
            rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨filter_subset _ Cp, filter_subset _ Cq⟩
            · exact Or.inr ⟨filter_subset _ Cq, filter_subset _ Cp⟩
          have hSm_all_hit : ∀ y ∈ Sm, ∀ x ∈ Big, (x ∩ y).Nonempty := fun y hy x hx => by
            rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hall_d x hx y hy
            · rw [inter_comm]; exact hall_d y hy x hx
          -- Can there exist y ∈ Sm that hits ALL 3 of Big inside UK? NO (hxy_UK_le2)!
          have hno_UK_all : ∀ y ∈ Sm, ¬ (∀ x ∈ Big, (x ∩ y ∩ UK).Nonempty) := fun y hy hall => by
            have hfeq : Big.filter (fun x => (x ∩ y ∩ UK).Nonempty) = Big := filter_true_of_mem hall
            have hle : (Big.filter fun x => (x ∩ y ∩ UK).Nonempty).card ≤ 2 := by
              rcases hBig_sub with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hxy_UK_le2 Big y (Or.inl ⟨h1, h2 hy⟩)
              · exact hxy_UK_le2 Big y (Or.inr ⟨h1, h2 hy⟩)
            rw [hfeq, hBig3] at hle; omega
          -- Therefore EVERY y ∈ Sm must be a 4-block AND have some 4-block x ∈ Big hitting y outside UK!
          have hSm_sub_C4 : Sm ⊆ C4 := fun y hy => by
            have hyC : y ∈ C := by rcases hBig_sub with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact (mem_filter.mp (h2 hy)).1
            have hyn0 : y ∉ C0 := by
              rcases hBig_sub with ⟨_, h2⟩ | ⟨_, h2⟩
              · exact fun h => disjoint_left.mp hd0q h (h2 hy)
              · exact fun h => disjoint_left.mp hd0p h (h2 hy)
            by_contra hnot4
            have hy3 : y.card = 3 := by
              have hge := (mem_filter.mp (hCL hyC)).2; have hle := hb4 y (mem_filter.mp (hCL hyC)).1
              have : y.card ≠ 4 := fun h => hnot4 (mem_filter.mpr ⟨hyC, h⟩); omega
            refine hno_UK_all y hy fun x hx => ?_
            obtain ⟨w, hw⟩ := hSm_all_hit y hy x hx
            exact ⟨w, mem_inter.mpr ⟨hw, h3_sub_UK y hyC hyn0 hy3 (mem_inter.mp hw).2⟩⟩
          obtain ⟨y0, hy0⟩ := card_pos.mp (by omega : 0 < Sm.card)
          have hex_x4 : ∃ x ∈ Big, x ∈ C4 := by
            by_contra hall3; push Not at hall3
            refine hno_UK_all y0 hy0 fun x hx => ?_
            have hxC : x ∈ C := by rcases hBig_sub with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (mem_filter.mp (h1 hx)).1
            have hxn0 : x ∉ C0 := by
              rcases hBig_sub with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact fun h => disjoint_left.mp hd0p h (h1 hx)
              · exact fun h => disjoint_left.mp hd0q h (h1 hx)
            have hx3 : x.card = 3 := by
              have hge := (mem_filter.mp (hCL hxC)).2; have hle := hb4 x (mem_filter.mp (hCL hxC)).1
              have : x.card ≠ 4 := fun h => hall3 x hx (mem_filter.mpr ⟨hxC, h⟩); omega
            obtain ⟨w, hw⟩ := hSm_all_hit y0 hy0 x hx
            exact ⟨w, mem_inter.mpr ⟨hw, h3_sub_UK x hxC hxn0 hx3 (mem_inter.mp hw).1⟩⟩
          obtain ⟨x0, hx0, hx04⟩ := hex_x4
          -- Now Big ∩ C4 >= 1, Sm ⊆ C4, AND any block in (Cp ∪ Cq) \ (Big ∪ Sm) hits blo -> ALSO in C4!
          -- Since |Cp ∪ Cq| = 5 and |Big| = 3:
          --   If |Sm| = 2: |Sm| + 1 = 3 four-blocks in C4, contradicting C4.card <= 2!
          --   If |Sm| = 1: there is 1 block z ∈ (Cp ∪ Cq) \ (Big ∪ Sm) hitting blo (hence z ∈ C4!), giving {x0, y0, z} ⊆ C4 (card 3 > 2)!
          have hdj_xy : x0 ∉ Sm := fun h => by
            rcases hBig_sub with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact disjoint_left.mp hdpq (h1 hx0) (h2 h)
            · exact disjoint_left.mp hdpq (h2 h) (h1 hx0)
          by_cases hSm2 : 2 ≤ Sm.card
          · have hsub : insert x0 Sm ⊆ C4 := insert_subset hx04 hSm_sub_C4
            have h3 := (card_le_card hsub).trans hC4_le2; rw [card_insert_of_notMem hdj_xy] at h3; omega
          · have hSm1eq : Sm.card = 1 := by omega
            have hdiff_pos : 0 < ((Cp ∪ Cq) \ (Cpd ∪ Cqd)).card := by
              have hsub_u : Cpd ∪ Cqd ⊆ Cp ∪ Cq := union_subset_union (filter_subset _ Cp) (filter_subset _ Cq)
              have h1 := card_sdiff_add_card_eq_card hsub_u
              have h2 : (Cp ∪ Cq).card = 5 := by rw [card_union_of_disjoint hdpq]; omega
              have h3 : (Cpd ∪ Cqd).card = 4 := by
                rw [card_union_of_disjoint (hdpq.mono (filter_subset _ Cp) (filter_subset _ Cq))]
                rcases hBS with ⟨hB, hS⟩ | ⟨hB, hS⟩
                · dsimp only [Cpd, Cqd] at hB hS; rw [← hB, ← hS]; omega
                · dsimp only [Cpd, Cqd] at hB hS; rw [← hB, ← hS]; omega
              omega
            obtain ⟨z, hz⟩ := card_pos.mp hdiff_pos
            have hzU := (mem_sdiff.mp hz).1; have hznD := (mem_sdiff.mp hz).2
            have hz_hit : (blo ∩ z).Nonempty := by
              by_contra hno
              have hdjz : Disjoint blo z := disjoint_left.mpr fun w h1 h2 => hno ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩
              rcases mem_union.mp hzU with hzp | hzq
              · exact hznD (mem_union_left _ (mem_filter.mpr ⟨hzp, hdjz⟩))
              · exact hznD (mem_union_right _ (mem_filter.mpr ⟨hzq, hdjz⟩))
            have hz4 : z ∈ C4 := hhit_is4 blo hblo z hzU hz_hit
            have hznx : z ≠ x0 := fun h => hznD (by rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact mem_union_left _ (h ▸ hx0); exact mem_union_right _ (h ▸ hx0))
            have hzns : z ∉ Sm := fun h => hznD (by rcases hBS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact mem_union_right _ h; exact mem_union_left _ h)
            have hsub : insert z (insert x0 Sm) ⊆ C4 := insert_subset hz4 (insert_subset hx04 hSm_sub_C4)
            have h3 := (card_le_card hsub).trans hC4_le2
            rw [card_insert_of_notMem (by simp [hznx, hzns]), card_insert_of_notMem hdj_xy, hSm1eq] at h3; omega
        by_cases hp3 : Cpd.card = 3
        · exact hno_3_1 Cpd Cqd (Or.inl ⟨rfl, rfl⟩) hp3 (by omega)
        · by_cases hq3 : Cqd.card = 3
          · exact hno_3_1 Cqd Cpd (Or.inr ⟨rfl, rfl⟩) hq3 (by omega)
          · -- Cpd.card = 2 AND Cqd.card = 2! WLOG Cp.card = 3 (so ∃ xp ∈ Cp \ Cpd hitting blo) or Cq.card = 3!
            have hCpd_le3 : Cpd.card ≤ 3 := (card_le_card (show Cpd ⊆ Cp from filter_subset _ _)).trans hple3
            have hCqd_le3 : Cqd.card ≤ 3 := (card_le_card (show Cqd ⊆ Cq from filter_subset _ _)).trans hqle3
            have hCpd2 : Cpd.card = 2 := by omega
            have hCqd2 : Cqd.card = 2 := by omega
            -- Helper for symmetric (Cp.card = 3, Cq.card = 2) vs (Cq.card = 3, Cp.card = 2):
            have h2x2_kill : ∀ (xp : Block13), xp ∈ Cp \ Cpd → False := fun xp hxp => by
              have hxpCp := (mem_sdiff.mp hxp).1; have hxpnD := (mem_sdiff.mp hxp).2
              have hxp_hit : (blo ∩ xp).Nonempty := by
                by_contra hno; exact hxpnD (mem_filter.mpr ⟨hxpCp, disjoint_left.mpr fun w h1 h2 => hno ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩⟩)
              have hxp4 : xp ∈ C4 := hhit_is4 blo hblo xp (mem_union_left _ hxpCp) hxp_hit
              have hxp_disj_bhi : Disjoint bhi xp := hne_both xp (mem_union_left _ hxpCp) hxp_hit
              -- At most ONE 4-block remains in Cpd ∪ Cqd (since xp ∈ C4 and C4.card <= 2)!
              have hrem4_le1 : ((Cpd ∪ Cqd) ∩ C4).card ≤ 1 := by
                have hnot : xp ∉ (Cpd ∪ Cqd) ∩ C4 := fun h => by
                  rcases mem_union.mp (mem_inter.mp h).1 with h1 | h2
                  · exact hxpnD h1
                  · exact disjoint_left.mp hdpq hxpCp (mem_filter.mp h2).1
                have hsub : insert xp ((Cpd ∪ Cqd) ∩ C4) ⊆ C4 := insert_subset hxp4 inter_subset_right
                have h2 := (card_le_card hsub).trans hC4_le2; rw [card_insert_of_notMem hnot] at h2; omega
              -- Therefore NO pair (x ∈ Cpd, y ∈ Cqd) can both be 4-blocks => every pair meets in UK!
              have hall_UK : ∀ x ∈ Cpd, ∀ y ∈ Cqd, (x ∩ y ∩ UK).Nonempty := fun x hx y hy => by
                obtain ⟨w, hw⟩ := hall_d x hx y hy
                have hxCp := (mem_filter.mp hx).1; have hyCq := (mem_filter.mp hy).1
                have hxC := (mem_filter.mp hxCp).1; have hyC := (mem_filter.mp hyCq).1
                have hxn0 : x ∉ C0 := fun h => disjoint_left.mp hd0p h hxCp
                have hyn0 : y ∉ C0 := fun h => disjoint_left.mp hd0q h hyCq
                by_cases hx4 : x ∈ C4
                · have hy_n4 : y ∉ C4 := fun hy4 => by
                    have hne : x ≠ y := fun h => disjoint_left.mp hdpq hxCp (h ▸ hyCq)
                    have hsub : ({x, y} : Finset Block13) ⊆ (Cpd ∪ Cqd) ∩ C4 :=
                      insert_subset (mem_inter.mpr ⟨mem_union_left _ hx, hx4⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_union_right _ hy, hy4⟩))
                    have h2 := (card_le_card hsub).trans hrem4_le1; rw [card_pair hne] at h2; omega
                  have hy3 : y.card = 3 := by
                    have hge := (mem_filter.mp (hCL hyC)).2; have hle := hb4 y (mem_filter.mp (hCL hyC)).1
                    have : y.card ≠ 4 := fun h => hy_n4 (mem_filter.mpr ⟨hyC, h⟩); omega
                  exact ⟨w, mem_inter.mpr ⟨hw, h3_sub_UK y hyC hyn0 hy3 (mem_inter.mp hw).2⟩⟩
                · have hx3 : x.card = 3 := by
                    have hge := (mem_filter.mp (hCL hxC)).2; have hle := hb4 x (mem_filter.mp (hCL hxC)).1
                    have : x.card ≠ 4 := fun h => hx4 (mem_filter.mpr ⟨hxC, h⟩); omega
                  exact ⟨w, mem_inter.mpr ⟨hw, h3_sub_UK x hxC hxn0 hx3 (mem_inter.mp hw).1⟩⟩
              -- By h2x2_grid, xp is disjoint from y ∩ UK for ALL y ∈ Cqd!
              have hxp_disj_UK := (h2x2_grid Cpd Cqd (filter_subset _ Cp) (filter_subset _ Cq) hCpd2 hCqd2 hall_UK xp hxp).1
              -- Since Cqd.card = 2 and |(Cpd ∪ Cqd) ∩ C4| <= 1, ∃ y3 ∈ Cqd with y3.card = 3!
              have hex_y3 : ∃ y ∈ Cqd, y.card = 3 := by
                by_contra hall4; push Not at hall4
                have hsub : Cqd ⊆ (Cpd ∪ Cqd) ∩ C4 := fun y hy => by
                  have hyC := (mem_filter.mp (mem_filter.mp hy).1).1
                  have hge := (mem_filter.mp (hCL hyC)).2; have hle := hb4 y (mem_filter.mp (hCL hyC)).1
                  have hne3 := hall4 y hy
                  exact mem_inter.mpr ⟨mem_union_right _ hy, mem_filter.mpr ⟨hyC, by omega⟩⟩
                have h2 := (card_le_card hsub).trans hrem4_le1; omega
              obtain ⟨y3, hy3d, hy3_3⟩ := hex_y3
              have hy3Cq := (mem_filter.mp hy3d).1; have hy3C := (mem_filter.mp hy3Cq).1
              have hy3n0 : y3 ∉ C0 := fun h => disjoint_left.mp hd0q h hy3Cq
              have hdisj_bhi_y3 : Disjoint bhi y3 := h3_disj_C0 bhi hbhi y3 hy3C hy3n0 hy3_3
              have hdisj_xp_y3 : Disjoint xp y3 := disjoint_left.mpr fun w hwx hwy =>
                disjoint_left.mp (hxp_disj_UK y3 hy3d) (mem_inter.mpr ⟨hwx, h3_sub_UK y3 hy3C hy3n0 hy3_3 hwy⟩)
                  (mem_inter.mpr ⟨hwy, h3_sub_UK y3 hy3C hy3n0 hy3_3 hwy⟩)
              exact hCfree bhi hbhiC xp (mem_filter.mp hxpCp).1 y3 hy3C
                (fun h => disjoint_left.mp hd0p (h ▸ hbhi) hxpCp) (fun h => hy3n0 (h ▸ hbhi))
                (fun h => disjoint_left.mp hdpq hxpCp (h ▸ hy3Cq))
                hxp_disj_bhi hdisj_bhi_y3 hdisj_xp_y3
            by_cases hCp3 : Cp.card = 3
            · have hpos : 0 < (Cp \ Cpd).card := by have := card_sdiff_add_card_eq_card (filter_subset (fun b : Block13 => Disjoint blo b) Cp); dsimp only [Cpd] at *; omega
              obtain ⟨xp, hxp⟩ := card_pos.mp hpos; exact h2x2_kill xp hxp
            · have hCq3 : Cq.card = 3 := by omega
              have hpos : 0 < (Cq \ Cqd).card := by have := card_sdiff_add_card_eq_card (filter_subset (fun b : Block13 => Disjoint blo b) Cq); dsimp only [Cqd] at *; omega
              obtain ⟨yq, hyq⟩ := card_pos.mp hpos
              -- Symmetric: swap roles of p and q! Since |Cqd| = 2, |Cpd| = 2, yq ∈ Cq \ Cqd hits blo,
              -- so at most 1 four-block remains in Cpd ∪ Cqd, pick x3 ∈ Cpd (3-block) -> {bhi, yq, x3} is Ind_3!
              have hyqCq := (mem_sdiff.mp hyq).1; have hyqnD := (mem_sdiff.mp hyq).2
              have hyq_hit : (blo ∩ yq).Nonempty := by
                by_contra hno; exact hyqnD (mem_filter.mpr ⟨hyqCq, disjoint_left.mpr fun w h1 h2 => hno ⟨w, mem_inter.mpr ⟨h1, h2⟩⟩⟩)
              have hyq4 : yq ∈ C4 := hhit_is4 blo hblo yq (mem_union_right _ hyqCq) hyq_hit
              have hyq_disj_bhi : Disjoint bhi yq := hne_both yq (mem_union_right _ hyqCq) hyq_hit
              have hrem4_le1 : ((Cpd ∪ Cqd) ∩ C4).card ≤ 1 := by
                have hnot : yq ∉ (Cpd ∪ Cqd) ∩ C4 := fun h => by
                  rcases mem_union.mp (mem_inter.mp h).1 with h1 | h2
                  · exact disjoint_left.mp hdpq (mem_filter.mp h1).1 hyqCq
                  · exact hyqnD h2
                have hsub : insert yq ((Cpd ∪ Cqd) ∩ C4) ⊆ C4 := insert_subset hyq4 inter_subset_right
                have h2 := (card_le_card hsub).trans hC4_le2; rw [card_insert_of_notMem hnot] at h2; omega
              have hall_UK : ∀ x ∈ Cpd, ∀ y ∈ Cqd, (x ∩ y ∩ UK).Nonempty := fun x hx y hy => by
                obtain ⟨w, hw⟩ := hall_d x hx y hy
                have hxCp := (mem_filter.mp hx).1; have hyCq := (mem_filter.mp hy).1
                have hxC := (mem_filter.mp hxCp).1; have hyC := (mem_filter.mp hyCq).1
                have hxn0 : x ∉ C0 := fun h => disjoint_left.mp hd0p h hxCp
                have hyn0 : y ∉ C0 := fun h => disjoint_left.mp hd0q h hyCq
                by_cases hx4 : x ∈ C4
                · have hy_n4 : y ∉ C4 := fun hy4 => by
                    have hne : x ≠ y := fun h => disjoint_left.mp hdpq hxCp (h ▸ hyCq)
                    have hsub : ({x, y} : Finset Block13) ⊆ (Cpd ∪ Cqd) ∩ C4 :=
                      insert_subset (mem_inter.mpr ⟨mem_union_left _ hx, hx4⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_union_right _ hy, hy4⟩))
                    have h2 := (card_le_card hsub).trans hrem4_le1; rw [card_pair hne] at h2; omega
                  have hy3 : y.card = 3 := by
                    have hge := (mem_filter.mp (hCL hyC)).2; have hle := hb4 y (mem_filter.mp (hCL hyC)).1
                    have : y.card ≠ 4 := fun h => hy_n4 (mem_filter.mpr ⟨hyC, h⟩); omega
                  exact ⟨w, mem_inter.mpr ⟨hw, h3_sub_UK y hyC hyn0 hy3 (mem_inter.mp hw).2⟩⟩
                · have hx3 : x.card = 3 := by
                    have hge := (mem_filter.mp (hCL hxC)).2; have hle := hb4 x (mem_filter.mp (hCL hxC)).1
                    have : x.card ≠ 4 := fun h => hx4 (mem_filter.mpr ⟨hxC, h⟩); omega
                  exact ⟨w, mem_inter.mpr ⟨hw, h3_sub_UK x hxC hxn0 hx3 (mem_inter.mp hw).1⟩⟩
              -- Show yq is disjoint from x ∩ UK for all x ∈ Cpd (same 2-block-in-Cqd argument):
              have hyq_disj_UK : ∀ x ∈ Cpd, Disjoint (yq ∩ UK) (x ∩ UK) := by
                intro x hx
                have hyqC := (mem_filter.mp hyqCq).1; have hyqn0 : yq ∉ C0 := fun h => disjoint_left.mp hd0q h hyqCq
                obtain ⟨uyq, huyqK, vyq, hvyqK, huyqy, hvyqy, hyqUK⟩ := huv_of yq hyqC hyqn0
                have hno_u' : uyq ∉ x := by
                  intro hux
                  have hxCp := (mem_filter.mp hx).1; have hxC := (mem_filter.mp hxCp).1
                  have hxn0 : x ∉ C0 := fun h => disjoint_left.mp hd0p h hxCp
                  obtain ⟨ux, huxK, vx, hvxK, huxx, hvxx, hxUK⟩ := huv_of x hxC hxn0
                  have hux_eq : ux = uyq := by
                    by_contra hne
                    have h2c : 2 ≤ (x ∩ k0).card := by
                      have := card_le_card (insert_subset (mem_inter.mpr ⟨huxx, mem_of_mem_erase huxK⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hux, mem_of_mem_erase huyqK⟩)))
                      rw [card_pair hne] at this; exact this
                    have := hlin x (mem_filter.mp (hCL hxC)).1 k0 hk0L (hK_ne_C k0 hk0K x hxC).symm; omega
                  have hBsub : Cqd ⊆ C.filter fun y => q ∈ y ∧ vx ∈ y := fun y hy => by
                    have hyCq' := (mem_filter.mp hy).1; have hyC' := (mem_filter.mp hyCq').1
                    obtain ⟨w, hw⟩ := hall_UK x hx y hy
                    have hwx := (mem_inter.mp (mem_inter.mp hw).1).1; have hwy := (mem_inter.mp (mem_inter.mp hw).1).2
                    have hwU := (mem_inter.mp hw).2
                    rcases hxUK w (mem_inter.mpr ⟨hwx, hwU⟩) with rfl | rfl | rfl | rfl
                    · exfalso; have hne : y ≠ yq := fun h => hyqnD (h ▸ hy)
                      exact hne (card_le_one.mp (hCpair_le1 q uyq (fun h => hq_n0 (h ▸ mem_of_mem_erase huyqK)))
                        y (mem_filter.mpr ⟨hyC', (mem_filter.mp hyCq').2, hux_eq ▸ hwy⟩) yq (mem_filter.mpr ⟨hyqC, (mem_filter.mp hyqCq).2, huyqy⟩))
                    · exact mem_filter.mpr ⟨hyC', (mem_filter.mp hyCq').2, hwy⟩
                    · exact absurd (mem_filter.mpr ⟨hyC', hwy⟩) (fun h => disjoint_left.mp hdpq h hyCq')
                    · exact absurd (mem_filter.mpr ⟨hxC, hwx⟩) (fun h => disjoint_left.mp hdpq hxCp h)
                  have hle := (card_le_card hBsub).trans (hCpair_le1 q vx (fun h => hq_n1 (h ▸ mem_of_mem_erase hvxK))); omega
                have hno_v' : vyq ∉ x := by
                  intro hvx
                  have hxCp := (mem_filter.mp hx).1; have hxC := (mem_filter.mp hxCp).1
                  have hxn0 : x ∉ C0 := fun h => disjoint_left.mp hd0p h hxCp
                  obtain ⟨ux, huxK, vx, hvxK, huxx, hvxx, hxUK⟩ := huv_of x hxC hxn0
                  have hvx_eq : vx = vyq := by
                    by_contra hne
                    have h2c : 2 ≤ (x ∩ k1).card := by
                      have := card_le_card (insert_subset (mem_inter.mpr ⟨hvxx, mem_of_mem_erase hvxK⟩)
                        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvx, mem_of_mem_erase hvyqK⟩)))
                      rw [card_pair hne] at this; exact this
                    have := hlin x (mem_filter.mp (hCL hxC)).1 k1 hk1L (hK_ne_C k1 hk1K x hxC).symm; omega
                  have hBsub : Cqd ⊆ C.filter fun y => q ∈ y ∧ ux ∈ y := fun y hy => by
                    have hyCq' := (mem_filter.mp hy).1; have hyC' := (mem_filter.mp hyCq').1
                    obtain ⟨w, hw⟩ := hall_UK x hx y hy
                    have hwx := (mem_inter.mp (mem_inter.mp hw).1).1; have hwy := (mem_inter.mp (mem_inter.mp hw).1).2
                    have hwU := (mem_inter.mp hw).2
                    rcases hxUK w (mem_inter.mpr ⟨hwx, hwU⟩) with rfl | rfl | rfl | rfl
                    · exact mem_filter.mpr ⟨hyC', (mem_filter.mp hyCq').2, hwy⟩
                    · exfalso; have hne : y ≠ yq := fun h => hyqnD (h ▸ hy)
                      exact hne (card_le_one.mp (hCpair_le1 q vyq (fun h => hq_n1 (h ▸ mem_of_mem_erase hvyqK)))
                        y (mem_filter.mpr ⟨hyC', (mem_filter.mp hyCq').2, hvx_eq ▸ hwy⟩) yq (mem_filter.mpr ⟨hyqC, (mem_filter.mp hyqCq).2, hvyqy⟩))
                    · exact absurd (mem_filter.mpr ⟨hyC', hwy⟩) (fun h => disjoint_left.mp hdpq h hyCq')
                    · exact absurd (mem_filter.mpr ⟨hxC, hwx⟩) (fun h => disjoint_left.mp hdpq hxCp h)
                  have hle := (card_le_card hBsub).trans (hCpair_le1 q ux (fun h => hq_n0 (h ▸ mem_of_mem_erase huxK))); omega
                rw [disjoint_left]; intro w hw1 hw2
                have hwy := (mem_inter.mp hw1).1; have hwU := (mem_inter.mp hw1).2; have hwx := (mem_inter.mp hw2).1
                rcases hyqUK w (mem_inter.mpr ⟨hwy, hwU⟩) with rfl | rfl | rfl | rfl
                · exact hno_u' hwx
                · exact hno_v' hwx
                · exact disjoint_left.mp hdpq (mem_filter.mpr ⟨hyqC, hwy⟩) hyqCq
                · exact disjoint_left.mp hdpq (mem_filter.mp hx).1 (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1, hwx⟩)
              have hex_x3 : ∃ x ∈ Cpd, x.card = 3 := by
                by_contra hall4; push Not at hall4
                have hsub : Cpd ⊆ (Cpd ∪ Cqd) ∩ C4 := fun x hx => by
                  have hxC := (mem_filter.mp (mem_filter.mp hx).1).1
                  have hge := (mem_filter.mp (hCL hxC)).2; have hle := hb4 x (mem_filter.mp (hCL hxC)).1
                  have hne3 := hall4 x hx
                  exact mem_inter.mpr ⟨mem_union_left _ hx, mem_filter.mpr ⟨hxC, by omega⟩⟩
                have h2 := (card_le_card hsub).trans hrem4_le1; omega
              obtain ⟨x3, hx3d, hx3_3⟩ := hex_x3
              have hx3Cp := (mem_filter.mp hx3d).1; have hx3C := (mem_filter.mp hx3Cp).1
              have hx3n0 : x3 ∉ C0 := fun h => disjoint_left.mp hd0p h hx3Cp
              have hdisj_bhi_x3 : Disjoint bhi x3 := h3_disj_C0 bhi hbhi x3 hx3C hx3n0 hx3_3
              have hdisj_yq_x3 : Disjoint yq x3 := disjoint_left.mpr fun w hwy hwx =>
                disjoint_left.mp (hyq_disj_UK x3 hx3d) (mem_inter.mpr ⟨hwy, h3_sub_UK x3 hx3C hx3n0 hx3_3 hwx⟩)
                  (mem_inter.mpr ⟨hwx, h3_sub_UK x3 hx3C hx3n0 hx3_3 hwx⟩)
              exact hCfree bhi hbhiC yq (mem_filter.mp hyqCq).1 x3 hx3C
                (fun h => disjoint_left.mp hd0q (h ▸ hbhi) hyqCq) (fun h => hx3n0 (h ▸ hbhi))
                (fun h => disjoint_left.mp hdpq hx3Cp (h ▸ hyqCq))
                hyq_disj_bhi hdisj_bhi_x3 hdisj_yq_x3
      by_cases hH1 : H1.card ≤ 1
      · exact hkill_b0 b1 b2 hb1 hb2 hb12 hH1
      · exact hkill_b0 b2 b1 hb2 hb1 hb12.symm (by dsimp only [H1, H2] at hH_sum hH1; omega)

  · -- CASE 2: TRIANGLE! k0 ∩ k1 = {a}, k1 ∩ k2 = {b}, k2 ∩ k0 = {c}, a, b, c distinct, k2 = {b, c, z2}!
    obtain ⟨b, hb⟩ := hKint k1 hk1K k2 hk2K hk12
    obtain ⟨c, hc⟩ := hKint k2 hk2K k0 hk0K hk02.symm
    have hb1 : b ∈ k1 := (mem_inter.mp hb).1; have hb2 : b ∈ k2 := (mem_inter.mp hb).2
    have hc2 : c ∈ k2 := (mem_inter.mp hc).1; have hc0 : c ∈ k0 := (mem_inter.mp hc).2
    have hab : a ≠ b := fun h => ha2 (h ▸ hb2)
    have hac : a ≠ c := fun h => ha2 (h ▸ hc2)
    have hbc : b ≠ c := fun h => by
      have h2c : 2 ≤ (k0 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨ha0, ha1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hc0, hb1⟩)))
        rw [card_pair hab] at this; exact this
      have := hlin k0 hk0L k1 hk1L hk01; omega
    have hrem2 : ((k2.erase b).erase c).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hbc.symm, hc2⟩), card_erase_of_mem hb2, hk2_3]
    obtain ⟨z2, hz2eq⟩ := card_eq_one.mp hrem2
    have hz2m : z2 ∈ (k2.erase b).erase c := hz2eq ▸ mem_singleton_self z2
    have hz2_2 : z2 ∈ k2 := mem_of_mem_erase (mem_of_mem_erase hz2m)
    have hz2c : z2 ≠ c := ne_of_mem_erase hz2m
    have hz2b : z2 ≠ b := ne_of_mem_erase (mem_of_mem_erase hz2m)
    have hz2a : z2 ≠ a := fun h => ha2 (h ▸ hz2_2)
    have hk2eq : k2 = {b, c, z2} := (eq_of_subset_of_card_le
      (insert_subset hb2 (insert_subset hc2 (singleton_subset_iff.mpr hz2_2)))
      (by rw [card_insert_of_notMem (by simp [hbc, hz2b.symm]), card_pair hz2c.symm, hk2_3])).symm
    -- b ∉ k0, c ∉ k1, z2 ∉ k0, z2 ∉ k1
    have hb_n0 : b ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hb2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0, hc2⟩)))
        rw [card_pair hbc] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hc_n1 : c ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hb1, hb2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h, hc2⟩)))
        rw [card_pair hbc] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    have hz2_n0 : z2 ∉ k0 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hz2_2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc0, hc2⟩)))
        rw [card_pair hz2c] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hz2_n1 : z2 ∉ k1 := fun h => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨h, hz2_2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hb1, hb2⟩)))
        rw [card_pair hz2b] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    -- Partition C by intersection with k2 = {b, c, z2}: Cb (b ∈ B), Cc (c ∈ B), Cz (z2 ∈ B)!
    let Cb := C.filter fun B => b ∈ B
    let Cc := C.filter fun B => c ∈ B
    let Cz := C.filter fun B => z2 ∈ B
    have hdbc : Disjoint Cb Cc := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hb2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hc2⟩)))
        rw [card_pair hbc] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hK_ne_C k2 hk2K B hBC).symm; omega
    have hdbz : Disjoint Cb Cz := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hb2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hz2_2⟩)))
        rw [card_pair hz2b.symm] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hK_ne_C k2 hk2K B hBC).symm; omega
    have hdcz : Disjoint Cc Cz := disjoint_left.mpr fun B h1 h2 => by
      have hBC := (mem_filter.mp h1).1
      have h2c : 2 ≤ (B ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1).2, hc2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hz2_2⟩)))
        rw [card_pair hz2c.symm] at this; exact this
      have := hlin B (mem_filter.mp (hCL hBC)).1 k2 hk2L (hK_ne_C k2 hk2K B hBC).symm; omega
    have hCeq : Cb ∪ (Cc ∪ Cz) = C := by
      ext B; simp only [Cb, Cc, Cz, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hBC; obtain ⟨x, hx⟩ := hKhit k2 hk2K B hBC
        have hxk := (mem_inter.mp hx).1; have hxB := (mem_inter.mp hx).2
        rw [hk2eq] at hxk
        rcases mem_insert.mp hxk with rfl | h1
        · exact Or.inl ⟨hBC, hxB⟩
        · rcases mem_insert.mp h1 with rfl | h2
          · exact Or.inr (Or.inl ⟨hBC, hxB⟩)
          · exact Or.inr (Or.inr ⟨hBC, (mem_singleton.mp h2) ▸ hxB⟩)
    have hsum7 : Cb.card + Cc.card + Cz.card = 7 := by
      have hc := congrArg Finset.card hCeq
      rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hdbc, hdbz⟩), card_union_of_disjoint hdcz, hC7] at hc
      omega
    -- Bound Cb.card <= k0.card - 2 (hits k0 \ {a, c}!) and Cc.card <= k1.card - 2 (hits k1 \ {a, b}!)
    have hCb_le : Cb.card ≤ k0.card - 2 := by
      have hsub : Cb ⊆ ((k0.erase a).erase c).biUnion fun x => C.filter fun B => b ∈ B ∧ x ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hbB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k0 hk0K B hBC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (B ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbB, hb1⟩)))
            rw [card_pair hab] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k1 hk1L (hK_ne_C k1 hk1K B hBC).symm; omega
        have hxc : x ≠ c := fun h => disjoint_left.mp hdbc hB (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxc, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩,
          mem_filter.mpr ⟨hBC, hbB, (mem_inter.mp hx).2⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ x ∈ (k0.erase a).erase c, (C.filter fun B => b ∈ B ∧ x ∈ B).card ≤ 1 := fun x hx =>
        hCpair_le1 b x (fun h => hb_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))
      exact (sum_le_sum hterm).trans (by
        rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hac.symm, hc0⟩), card_erase_of_mem ha0, smul_eq_mul, mul_one]; omega)
    have hCc_le : Cc.card ≤ k1.card - 2 := by
      have hsub : Cc ⊆ ((k1.erase a).erase b).biUnion fun x => C.filter fun B => c ∈ B ∧ x ∈ B := fun B hB => by
        have hBC := (mem_filter.mp hB).1; have hcB := (mem_filter.mp hB).2
        obtain ⟨x, hx⟩ := hKhit k1 hk1K B hBC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (B ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcB, hc0⟩)))
            rw [card_pair hac] at this; exact this
          have := hlin B (mem_filter.mp (hCL hBC)).1 k0 hk0L (hK_ne_C k0 hk0K B hBC).symm; omega
        have hxb : x ≠ b := fun h => disjoint_left.mp hdbc (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hx).2⟩) hB
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩,
          mem_filter.mpr ⟨hBC, hcB, (mem_inter.mp hx).2⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ x ∈ (k1.erase a).erase b, (C.filter fun B => c ∈ B ∧ x ∈ B).card ≤ 1 := fun x hx =>
        hCpair_le1 c x (fun h => hc_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hx)))
      exact (sum_le_sum hterm).trans (by
        rw [sum_const, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb1⟩), card_erase_of_mem ha1, smul_eq_mul, mul_one]; omega)
    have hCz_le : Cz.card ≤ 3 := hCv_le3 z2
    have hk0_le := hb4 k0 hk0L; have hk1_le := hb4 k1 hk1L
    -- FORCES tri-443: k0.card = 4, k1.card = 4, Cb.card = 2, Cc.card = 2, Cz.card = 3, AND ALL blocks of C are 3-blocks!
    have hk0_4 : k0.card = 4 := by omega
    have hk1_4 : k1.card = 4 := by omega
    have hCb2 : Cb.card = 2 := by omega
    have hCc2 : Cc.card = 2 := by omega
    have hCz3 : Cz.card = 3 := by omega
    -- General tri-443 (k0.card=4, k1.card=4, k2.card=3, Cb=2, Cc=2, Cz=3) under n_4 <= 4:
    -- C can have up to 2 four-blocks; every extra vertex lies in W = univ \ (k0 ∪ k1 ∪ k2) (|W| = 5).
    -- Encode the 7 blocks' W-parts as 5-bit masks and close via tri443_unsat!
    have h0rem : ((k0.erase a).erase c).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hac.symm, hc0⟩), card_erase_of_mem ha0, hk0_4]
    have h1rem : ((k1.erase a).erase b).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb1⟩), card_erase_of_mem ha1, hk1_4]
    let Cza := Cz.filter fun B => a ∈ B
    let Czout := Cz.filter fun B => a ∉ B
    have hCza_le1 : Cza.card ≤ 1 := by
      have hsub : Cza ⊆ C.filter fun B => z2 ∈ B ∧ a ∈ B := fun B hB =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1, (mem_filter.mp (mem_filter.mp hB).1).2, (mem_filter.mp hB).2⟩
      exact (card_le_card hsub).trans (hCpair_le1 z2 a hz2a)
    have hCz_sum : Cza.card + Czout.card = 3 := by
      have hd : Disjoint Cza Czout := disjoint_left.mpr fun B h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hu : Cza ∪ Czout = Cz := by ext B; simp only [Cza, Czout, mem_union, mem_filter]; by_cases h : a ∈ B <;> simp [h]
      have hc := congrArg Finset.card hu; rw [card_union_of_disjoint hd, hCz3] at hc; exact hc
    have hCzout_hit : ∀ B ∈ Czout, ∃ u ∈ (k0.erase a).erase c, ∃ v ∈ (k1.erase a).erase b, u ∈ B ∧ v ∈ B := by
      intro B hB
      have hBz := (mem_filter.mp hB).1; have haB := (mem_filter.mp hB).2
      have hBC := (mem_filter.mp hBz).1
      obtain ⟨u, hu⟩ := hKhit k0 hk0K B hBC
      obtain ⟨v, hv⟩ := hKhit k1 hk1K B hBC
      have hua : u ≠ a := fun h => haB (h ▸ (mem_inter.mp hu).2)
      have huc : u ≠ c := fun h => disjoint_left.mp hdcz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hu).2⟩) hBz
      have hva : v ≠ a := fun h => haB (h ▸ (mem_inter.mp hv).2)
      have hvb : v ≠ b := fun h => disjoint_left.mp hdbz (mem_filter.mpr ⟨hBC, h ▸ (mem_inter.mp hv).2⟩) hBz
      exact ⟨u, mem_erase.mpr ⟨huc, mem_erase.mpr ⟨hua, (mem_inter.mp hu).1⟩⟩,
        v, mem_erase.mpr ⟨hvb, mem_erase.mpr ⟨hva, (mem_inter.mp hv).1⟩⟩,
        (mem_inter.mp hu).2, (mem_inter.mp hv).2⟩
    have hCzout_le2 : Czout.card ≤ 2 := by
      have hsub : Czout ⊆ ((k0.erase a).erase c).biUnion fun u => C.filter fun B => z2 ∈ B ∧ u ∈ B := fun B hB => by
        obtain ⟨u, hum, _, _, huB, _⟩ := hCzout_hit B hB
        exact mem_biUnion.mpr ⟨u, hum, mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hB).1).1,
          (mem_filter.mp (mem_filter.mp hB).1).2, huB⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ u ∈ (k0.erase a).erase c, (C.filter fun B => z2 ∈ B ∧ u ∈ B).card ≤ 1 := fun u hu =>
        hCpair_le1 z2 u (fun h => hz2_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hu)))
      exact (sum_le_sum hterm).trans (by rw [sum_const, h0rem, smul_eq_mul, mul_one])
    have hCzout2 : Czout.card = 2 := by omega
    have hCza1 : Cza.card = 1 := by omega
    obtain ⟨B1, B2, hB12, hCzout_eq⟩ := card_eq_two.mp hCzout2
    obtain ⟨Ba, hCza_eq⟩ := card_eq_one.mp hCza1
    have hB1m : B1 ∈ Czout := hCzout_eq ▸ mem_insert_self B1 {B2}
    have hB2m : B2 ∈ Czout := hCzout_eq ▸ mem_insert_of_mem (mem_singleton_self B2)
    have hBam : Ba ∈ Cza := hCza_eq ▸ mem_singleton_self Ba
    obtain ⟨ub1, hub1m, vb1, hvb1m, hub1_B1, hvb1_B1⟩ := hCzout_hit B1 hB1m
    obtain ⟨ub2, hub2m, vb2, hvb2m, hub2_B2, hvb2_B2⟩ := hCzout_hit B2 hB2m
    have hB1C := (mem_filter.mp (mem_filter.mp hB1m).1).1
    have hB2C := (mem_filter.mp (mem_filter.mp hB2m).1).1
    have hBaC := (mem_filter.mp (mem_filter.mp hBam).1).1
    have hzB1 : z2 ∈ B1 := (mem_filter.mp (mem_filter.mp hB1m).1).2
    have hzB2 : z2 ∈ B2 := (mem_filter.mp (mem_filter.mp hB2m).1).2
    have hzBa : z2 ∈ Ba := (mem_filter.mp (mem_filter.mp hBam).1).2
    have haBa : a ∈ Ba := (mem_filter.mp hBam).2
    have hub12 : ub1 ≠ ub2 := fun h => by
      have hzu : z2 ≠ ub1 := fun h' => hz2_n0 (h' ▸ mem_of_mem_erase (mem_of_mem_erase hub1m))
      have h2c : 2 ≤ (B1 ∩ B2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hzB1, hzB2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hub1_B1, h ▸ hub2_B2⟩)))
        rw [card_pair hzu] at this; exact this
      have := hlin B1 (mem_filter.mp (hCL hB1C)).1 B2 (mem_filter.mp (hCL hB2C)).1 hB12; omega
    have hvb12 : vb1 ≠ vb2 := fun h => by
      have hzv : z2 ≠ vb1 := fun h' => hz2_n1 (h' ▸ mem_of_mem_erase (mem_of_mem_erase hvb1m))
      have h2c : 2 ≤ (B1 ∩ B2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hzB1, hzB2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvb1_B1, h ▸ hvb2_B2⟩)))
        rw [card_pair hzv] at this; exact this
      have := hlin B1 (mem_filter.mp (hCL hB1C)).1 B2 (mem_filter.mp (hCL hB2C)).1 hB12; omega
    have hex_Cb : ∀ u ∈ (k0.erase a).erase c, ∃ D ∈ Cb, u ∈ D := by
      intro u hu; by_contra hno; push Not at hno
      have hsub : Cb ⊆ (((k0.erase a).erase c).erase u).biUnion fun x => C.filter fun D => b ∈ D ∧ x ∈ D := fun D hD => by
        have hDC := (mem_filter.mp hD).1; have hbD := (mem_filter.mp hD).2
        obtain ⟨x, hx⟩ := hKhit k0 hk0K D hDC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (D ∩ k1).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha1⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hbD, hb1⟩)))
            rw [card_pair hab] at this; exact this
          have := hlin D (mem_filter.mp (hCL hDC)).1 k1 hk1L (hK_ne_C k1 hk1K D hDC).symm; omega
        have hxc : x ≠ c := fun h => disjoint_left.mp hdbc hD (mem_filter.mpr ⟨hDC, h ▸ (mem_inter.mp hx).2⟩)
        have hxu : x ≠ u := fun h => hno D hD (h ▸ (mem_inter.mp hx).2)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxu, mem_erase.mpr ⟨hxc, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩⟩,
          mem_filter.mpr ⟨hDC, hbD, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun x hx => hCpair_le1 b x (fun h => hb_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
          (by rw [sum_const, card_erase_of_mem hu, h0rem, smul_eq_mul, mul_one])))
      omega
    have hex_Cc : ∀ v ∈ (k1.erase a).erase b, ∃ D ∈ Cc, v ∈ D := by
      intro v hv; by_contra hno; push Not at hno
      have hsub : Cc ⊆ (((k1.erase a).erase b).erase v).biUnion fun x => C.filter fun D => c ∈ D ∧ x ∈ D := fun D hD => by
        have hDC := (mem_filter.mp hD).1; have hcD := (mem_filter.mp hD).2
        obtain ⟨x, hx⟩ := hKhit k1 hk1K D hDC
        have hxa : x ≠ a := fun h => by
          have h2c : 2 ≤ (D ∩ k0).card := by
            have := card_le_card (insert_subset (mem_inter.mpr ⟨h ▸ (mem_inter.mp hx).2, ha0⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hcD, hc0⟩)))
            rw [card_pair hac] at this; exact this
          have := hlin D (mem_filter.mp (hCL hDC)).1 k0 hk0L (hK_ne_C k0 hk0K D hDC).symm; omega
        have hxb : x ≠ b := fun h => disjoint_left.mp hdbc (mem_filter.mpr ⟨hDC, h ▸ (mem_inter.mp hx).2⟩) hD
        have hxv : x ≠ v := fun h => hno D hD (h ▸ (mem_inter.mp hx).2)
        exact mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, (mem_inter.mp hx).1⟩⟩⟩,
          mem_filter.mpr ⟨hDC, hcD, (mem_inter.mp hx).2⟩⟩
      have hle := (card_le_card hsub).trans (card_biUnion_le.trans
        ((sum_le_sum fun x hx => hCpair_le1 c x (fun h => hc_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))))).trans
          (by rw [sum_const, card_erase_of_mem hv, h1rem, smul_eq_mul, mul_one])))
      omega
    obtain ⟨Db1, hDb1, hub1_Db1⟩ := hex_Cb ub1 hub1m
    obtain ⟨Db2, hDb2, hub2_Db2⟩ := hex_Cb ub2 hub2m
    obtain ⟨Dc1, hDc1, hvb1_Dc1⟩ := hex_Cc vb1 hvb1m
    obtain ⟨Dc2, hDc2, hvb2_Dc2⟩ := hex_Cc vb2 hvb2m
    have hDb1C := (mem_filter.mp hDb1).1; have hDb2C := (mem_filter.mp hDb2).1
    have hDc1C := (mem_filter.mp hDc1).1; have hDc2C := (mem_filter.mp hDc2).1
    have hbDb1 : b ∈ Db1 := (mem_filter.mp hDb1).2; have hbDb2 : b ∈ Db2 := (mem_filter.mp hDb2).2
    have hcDc1 : c ∈ Dc1 := (mem_filter.mp hDc1).2; have hcDc2 : c ∈ Dc2 := (mem_filter.mp hDc2).2
    -- Pairwise distinctness of the 7 blocks Ba, Db1, Db2, Dc1, Dc2, B1, B2
    have hDb12 : Db1 ≠ Db2 := fun h => by
      have h2c : 2 ≤ (Db1 ∩ k0).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hub1_Db1, mem_of_mem_erase (mem_of_mem_erase hub1m)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hub2_Db2, mem_of_mem_erase (mem_of_mem_erase hub2m)⟩)))
        rw [card_pair hub12] at this; exact this
      have := hlin Db1 (mem_filter.mp (hCL hDb1C)).1 k0 hk0L (hK_ne_C k0 hk0K Db1 hDb1C).symm; omega
    have hDc12 : Dc1 ≠ Dc2 := fun h => by
      have h2c : 2 ≤ (Dc1 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hvb1_Dc1, mem_of_mem_erase (mem_of_mem_erase hvb1m)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨h ▸ hvb2_Dc2, mem_of_mem_erase (mem_of_mem_erase hvb2m)⟩)))
        rw [card_pair hvb12] at this; exact this
      have := hlin Dc1 (mem_filter.mp (hCL hDc1C)).1 k1 hk1L (hK_ne_C k1 hk1K Dc1 hDc1C).symm; omega
    have hBa_B1 : Ba ≠ B1 := fun h => (mem_filter.mp hB1m).2 (h ▸ haBa)
    have hBa_B2 : Ba ≠ B2 := fun h => (mem_filter.mp hB2m).2 (h ▸ haBa)
    have hBa_Db1 : Ba ≠ Db1 := fun h => disjoint_left.mp hdbz (h ▸ hDb1) (mem_filter.mp hBam).1
    have hBa_Db2 : Ba ≠ Db2 := fun h => disjoint_left.mp hdbz (h ▸ hDb2) (mem_filter.mp hBam).1
    have hBa_Dc1 : Ba ≠ Dc1 := fun h => disjoint_left.mp hdcz (h ▸ hDc1) (mem_filter.mp hBam).1
    have hBa_Dc2 : Ba ≠ Dc2 := fun h => disjoint_left.mp hdcz (h ▸ hDc2) (mem_filter.mp hBam).1
    have hB1_Db1 : B1 ≠ Db1 := fun h => disjoint_left.mp hdbz (h ▸ hDb1) (mem_filter.mp hB1m).1
    have hB1_Db2 : B1 ≠ Db2 := fun h => disjoint_left.mp hdbz (h ▸ hDb2) (mem_filter.mp hB1m).1
    have hB1_Dc1 : B1 ≠ Dc1 := fun h => disjoint_left.mp hdcz (h ▸ hDc1) (mem_filter.mp hB1m).1
    have hB1_Dc2 : B1 ≠ Dc2 := fun h => disjoint_left.mp hdcz (h ▸ hDc2) (mem_filter.mp hB1m).1
    have hB2_Db1 : B2 ≠ Db1 := fun h => disjoint_left.mp hdbz (h ▸ hDb1) (mem_filter.mp hB2m).1
    have hB2_Db2 : B2 ≠ Db2 := fun h => disjoint_left.mp hdbz (h ▸ hDb2) (mem_filter.mp hB2m).1
    have hB2_Dc1 : B2 ≠ Dc1 := fun h => disjoint_left.mp hdcz (h ▸ hDc1) (mem_filter.mp hB2m).1
    have hB2_Dc2 : B2 ≠ Dc2 := fun h => disjoint_left.mp hdcz (h ▸ hDc2) (mem_filter.mp hB2m).1
    have hDb1_Dc1 : Db1 ≠ Dc1 := fun h => disjoint_left.mp hdbc hDb1 (h ▸ hDc1)
    have hDb1_Dc2 : Db1 ≠ Dc2 := fun h => disjoint_left.mp hdbc hDb1 (h ▸ hDc2)
    have hDb2_Dc1 : Db2 ≠ Dc1 := fun h => disjoint_left.mp hdbc hDb2 (h ▸ hDc1)
    have hDb2_Dc2 : Db2 ≠ Dc2 := fun h => disjoint_left.mp hdbc hDb2 (h ▸ hDc2)
    -- UK = k0 ∪ (k1 ∪ k2) has card 8, so W = univ \ UK has card 5!
    let UK : Block13 := k0 ∪ (k1 ∪ k2)
    have hk2_eq : k2 = {b, c, z2} := (eq_of_subset_of_card_le
      (insert_subset hb2 (insert_subset hc2 (singleton_subset_iff.mpr hz2_2)))
      (by rw [card_insert_of_notMem (by simp [hbc, hz2b.symm]), card_pair hz2c.symm, hk2_3])).symm
    have hUK_card : UK.card = 8 := by
      have h01 : (k0 ∪ k1).card = 7 := by
        have h1 := card_union_add_card_inter k0 k1
        have h2 : (k0 ∩ k1).card = 1 := le_antisymm (hlin k0 hk0L k1 hk1L hk01) (card_pos.mpr ⟨a, mem_inter.mpr ⟨ha0, ha1⟩⟩)
        omega
      have h012 : ((k0 ∪ k1) ∩ k2).card = 2 := by
        have heq : (k0 ∪ k1) ∩ k2 = {b, c} := by
          ext x; simp only [mem_inter, mem_union, hk2_eq, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h0 | h1, rfl | rfl | rfl⟩
            · exact absurd h0 hb_n0
            · exact Or.inr rfl
            · exact absurd h0 hz2_n0
            · exact Or.inl rfl
            · exact absurd h1 hc_n1
            · exact absurd h1 hz2_n1
          · rintro (rfl | rfl); exact ⟨Or.inr hb1, Or.inl rfl⟩; exact ⟨Or.inl hc0, Or.inr (Or.inl rfl)⟩
        rw [heq, card_pair hbc]
      have h1 := card_union_add_card_inter (k0 ∪ k1) k2
      have hassoc : (k0 ∪ k1) ∪ k2 = UK := by ext x; simp [UK, or_assoc]
      rw [hassoc, h01, h012, hk2_3] at h1; omega
    let W : Block13 := Finset.univ \ UK
    have hW_card : W.card = 5 := by
      rw [card_sdiff_of_subset (subset_univ UK), card_univ, Fintype.card_fin, hUK_card]
    -- Exact X ∩ UK for each of the 7 blocks!
    have hXk : ∀ X ∈ C, ∀ k ∈ K, ∀ p, p ∈ X → p ∈ k → X ∩ k = {p} := fun X hXC k hkK p hpX hpk =>
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpX, hpk⟩))
        (by rw [card_singleton]; exact hlin X (mem_filter.mp (hCL hXC)).1 k (mem_filter.mp (hKL hkK)).1 (hK_ne_C k hkK X hXC).symm)).symm
    have hX_UK : ∀ X ∈ C, ∀ p0 p1 p2, p0 ∈ X → p0 ∈ k0 → p1 ∈ X → p1 ∈ k1 → p2 ∈ X → p2 ∈ k2 →
        X ∩ UK = {p0, p1, p2} := fun X hXC p0 p1 p2 h0X h0k h1X h1k h2X h2k => by
      dsimp only [UK]; rw [inter_union_distrib_left, inter_union_distrib_left,
        hXk X hXC k0 hk0K p0 h0X h0k, hXk X hXC k1 hk1K p1 h1X h1k, hXk X hXC k2 hk2K p2 h2X h2k]
      ext q; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
    have hBa_UK : Ba ∩ UK = {a, z2} := by
      rw [hX_UK Ba hBaC a a z2 haBa ha0 haBa ha1 hzBa hz2_2]; ext q; simp
    have hDb1_UK : Db1 ∩ UK = {b, ub1} := by
      rw [hX_UK Db1 hDb1C ub1 b b hub1_Db1 (mem_of_mem_erase (mem_of_mem_erase hub1m)) hbDb1 hb1 hbDb1 hb2]; ext q; simp [or_comm]
    have hDb2_UK : Db2 ∩ UK = {b, ub2} := by
      rw [hX_UK Db2 hDb2C ub2 b b hub2_Db2 (mem_of_mem_erase (mem_of_mem_erase hub2m)) hbDb2 hb1 hbDb2 hb2]; ext q; simp [or_comm]
    have hDc1_UK : Dc1 ∩ UK = {c, vb1} := by
      rw [hX_UK Dc1 hDc1C c vb1 c hcDc1 hc0 hvb1_Dc1 (mem_of_mem_erase (mem_of_mem_erase hvb1m)) hcDc1 hc2]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl) <;> simp⟩
    have hDc2_UK : Dc2 ∩ UK = {c, vb2} := by
      rw [hX_UK Dc2 hDc2C c vb2 c hcDc2 hc0 hvb2_Dc2 (mem_of_mem_erase (mem_of_mem_erase hvb2m)) hcDc2 hc2]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl) <;> simp⟩
    have hB1_UK : B1 ∩ UK = {ub1, vb1, z2} := hX_UK B1 hB1C ub1 vb1 z2 hub1_B1 (mem_of_mem_erase (mem_of_mem_erase hub1m))
      hvb1_B1 (mem_of_mem_erase (mem_of_mem_erase hvb1m)) hzB1 hz2_2
    have hB2_UK : B2 ∩ UK = {ub2, vb2, z2} := hX_UK B2 hB2C ub2 vb2 z2 hub2_B2 (mem_of_mem_erase (mem_of_mem_erase hub2m))
      hvb2_B2 (mem_of_mem_erase (mem_of_mem_erase hvb2m)) hzB2 hz2_2
    -- Distinctness of core vertices!
    have huv_ne : ∀ u ∈ (k0.erase a).erase c, ∀ v ∈ (k1.erase a).erase b, u ≠ v := fun u hu v hv h => by
      have h2c : 2 ≤ (k0 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase (mem_of_mem_erase hu), h ▸ mem_of_mem_erase (mem_of_mem_erase hv)⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha1⟩)))
        rw [card_pair (ne_of_mem_erase (mem_of_mem_erase hu))] at this; exact this
      have := hlin k0 hk0L k1 hk1L hk01; omega
    have hW_card_of : ∀ X : Block13, (X ∩ W).card + (X ∩ UK).card = X.card := fun X => by
      have hdj : Disjoint (X ∩ W) (X ∩ UK) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
      have hu : (X ∩ W) ∪ (X ∩ UK) = X := by
        ext x; simp only [mem_union, mem_inter, W, mem_sdiff, mem_univ, true_and]
        by_cases h : x ∈ UK <;> simp [h]
      have hc := congrArg Finset.card hu; rwa [card_union_of_disjoint hdj] at hc
    have hBa_W : (Ba ∩ W).card + 2 = Ba.card := by
      have h1 := hW_card_of Ba; rw [hBa_UK, card_pair hz2a.symm] at h1; exact h1
    have hDb1_W : (Db1 ∩ W).card + 2 = Db1.card := by
      have h1 := hW_card_of Db1; rw [hDb1_UK, card_pair (show b ≠ ub1 from fun h => hb_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hub1m)))] at h1; exact h1
    have hDb2_W : (Db2 ∩ W).card + 2 = Db2.card := by
      have h1 := hW_card_of Db2; rw [hDb2_UK, card_pair (show b ≠ ub2 from fun h => hb_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hub2m)))] at h1; exact h1
    have hDc1_W : (Dc1 ∩ W).card + 2 = Dc1.card := by
      have h1 := hW_card_of Dc1; rw [hDc1_UK, card_pair (show c ≠ vb1 from fun h => hc_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hvb1m)))] at h1; exact h1
    have hDc2_W : (Dc2 ∩ W).card + 2 = Dc2.card := by
      have h1 := hW_card_of Dc2; rw [hDc2_UK, card_pair (show c ≠ vb2 from fun h => hc_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hvb2m)))] at h1; exact h1
    have hB1_W : (B1 ∩ W).card + 3 = B1.card := by
      have h1 := hW_card_of B1
      have hne1 : ub1 ≠ vb1 := huv_ne ub1 hub1m vb1 hvb1m
      have hne2 : ub1 ≠ z2 := fun h => hz2_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hub1m))
      have hne3 : vb1 ≠ z2 := fun h => hz2_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hvb1m))
      rw [hB1_UK, card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h1; exact h1
    have hB2_W : (B2 ∩ W).card + 3 = B2.card := by
      have h1 := hW_card_of B2
      have hne1 : ub2 ≠ vb2 := huv_ne ub2 hub2m vb2 hvb2m
      have hne2 : ub2 ≠ z2 := fun h => hz2_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hub2m))
      have hne3 : vb2 ≠ z2 := fun h => hz2_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hvb2m))
      rw [hB2_UK, card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at h1; exact h1
    -- Sum of W-sizes <= 7 (since at most 2 of the 7 distinct blocks in C have card 4!)
    have hC4_le2 : (C.filter fun X => X.card = 4).card ≤ 2 := by
      let C4 := C.filter fun X => X.card = 4
      have hdj : Disjoint ({k0, k1} : Finset Block13) C4 := disjoint_left.mpr fun X h1 h2 => by
        rcases mem_insert.mp h1 with h1' | h1'
        · rw [h1'] at h2; exact hK_ne_C k0 hk0K k0 (mem_filter.mp h2).1 rfl
        · rw [mem_singleton.mp h1'] at h2; exact hK_ne_C k1 hk1K k1 (mem_filter.mp h2).1 rfl
      have hsub : ({k0, k1} : Finset Block13) ∪ C4 ⊆ L.filter fun X => X.card = 4 :=
        union_subset (insert_subset (mem_filter.mpr ⟨hk0L, hk0_4⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hk1L, hk1_4⟩)))
          (fun X hX => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hX).1)).1, (mem_filter.mp hX).2⟩)
      have hle := (card_le_card hsub).trans hn4
      rw [card_union_of_disjoint hdj, card_pair hk01] at hle; dsimp only [C4] at hle; omega
    have hsum7 : (Ba ∩ W).card + (Db1 ∩ W).card + (Db2 ∩ W).card + (Dc1 ∩ W).card +
        (Dc2 ∩ W).card + (B1 ∩ W).card + (B2 ∩ W).card ≤ 7 := by
      have h7list : [Ba, Db1, Db2, Dc1, Dc2, B1, B2].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨hBa_Db1, hBa_Db2, hBa_Dc1, hBa_Dc2, hBa_B1, hBa_B2⟩,
          ⟨hDb12, hDb1_Dc1, hDb1_Dc2, hB1_Db1.symm, hB2_Db1.symm⟩,
          ⟨hDb2_Dc1, hDb2_Dc2, hB1_Db2.symm, hB2_Db2.symm⟩,
          ⟨hDc12, hB1_Dc1.symm, hB2_Dc1.symm⟩,
          ⟨hB1_Dc2.symm, hB2_Dc2.symm⟩, ⟨hB12, not_false⟩⟩
      have hsub7 : ([Ba, Db1, Db2, Dc1, Dc2, B1, B2].filter fun X => X.card == 4).toFinset ⊆ C.filter fun X => X.card = 4 := by
        intro X hX
        have h1 := List.mem_filter.mp (List.mem_toFinset.mp hX)
        refine mem_filter.mpr ⟨?_, beq_iff_eq.mp h1.2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hle2 : ([Ba, Db1, Db2, Dc1, Dc2, B1, B2].filter fun X => X.card == 4).length ≤ 2 := by
        rw [← List.toFinset_card_of_nodup (h7list.filter _)]
        exact (card_le_card hsub7).trans hC4_le2
      have hbd : ∀ X ∈ C, 3 ≤ X.card ∧ X.card ≤ 4 := fun X hX => ⟨(mem_filter.mp (hCL hX)).2, hb4 X (mem_filter.mp (hCL hX)).1⟩
      have := hbd Ba hBaC; have := hbd Db1 hDb1C; have := hbd Db2 hDb2C
      have := hbd Dc1 hDc1C; have := hbd Dc2 hDc2C; have := hbd B1 hB1C; have := hbd B2 hB2C
      simp only [List.filter_cons, List.filter_nil, List.length_nil] at hle2
      by_cases c1 : Ba.card = 4 <;> by_cases c2 : Db1.card = 4 <;> by_cases c3 : Db2.card = 4 <;>
        by_cases c4 : Dc1.card = 4 <;> by_cases c5 : Dc2.card = 4 <;> by_cases c6 : B1.card = 4 <;> by_cases c7 : B2.card = 4 <;>
        simp [c1, c2, c3, c4, c5, c6, c7] at hle2 <;> omega
    -- Order W = (Ba ∩ W).toList ++ (W \ Ba).toList so Ba maps to mask 1 or 3!
    let wL : List (Fin 13) := (Ba ∩ W).toList ++ (W \ Ba).toList
    have hwL_nd : wL.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
      fun x h1 y h2 heq => by subst heq; exact (mem_sdiff.mp (Finset.mem_toList.mp h2)).2 (mem_inter.mp (Finset.mem_toList.mp h1)).1⟩
    have hwL_len : wL.length = 5 := by
      have hdj : Disjoint (Ba ∩ W) (W \ Ba) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
      have hu : (Ba ∩ W) ∪ (W \ Ba) = W := by ext x; simp only [mem_union, mem_inter, mem_sdiff]; by_cases h : x ∈ Ba <;> simp [h]
      rw [List.length_append, Finset.length_toList, Finset.length_toList, ← card_union_of_disjoint hdj, hu, hW_card]
    have hwL_mem : ∀ x, x ∈ wL ↔ x ∈ W := fun x => by
      simp only [wL, List.mem_append, Finset.mem_toList, mem_inter, mem_sdiff]
      by_cases h : x ∈ Ba <;> simp [h]
    let maskW (S : Block13) : ℕ :=
      (List.finRange 5).foldl (fun acc i => if wL[i.1]'(by omega) ∈ S then acc ||| (1 <<< i.1) else acc) 0
    have hmaskW_bit : ∀ S (j : ℕ), (maskW S).testBit j = decide (∃ hj : j < 5, wL[j]'(by omega) ∈ S) := by
      intro S j
      have haux : ∀ (l : List (Fin 5)) (acc : ℕ),
          (l.foldl (fun a i => if wL[i.1]'(by omega) ∈ S then a ||| (1 <<< i.1) else a) acc).testBit j =
            (acc.testBit j || decide (∃ i ∈ l, wL[i.1]'(by omega) ∈ S ∧ i.1 = j)) := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, ih]
          by_cases hx : wL[x.1]'(by omega) ∈ S
          · rw [if_pos hx, Nat.testBit_or, testBit_one_shl]
            by_cases hxj : x.1 = j
            · subst hxj; simp [hx]
            · simp [hxj]
          · rw [if_neg hx]; simp [hx]
      dsimp only [maskW]; rw [haux, Nat.zero_testBit, Bool.false_or]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨i, _, hi, rfl⟩; exact ⟨i.2, hi⟩
      · rintro ⟨hj, hi⟩; exact ⟨⟨j, hj⟩, List.mem_finRange _, hi, rfl⟩
    have hmaskW_and : ∀ S T : Block13, maskW S &&& maskW T = maskW (S ∩ T) := fun S T => by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, hmaskW_bit, hmaskW_bit, hmaskW_bit]
      by_cases hj : j < 5
      · simp [hj, mem_inter]
      · simp [hj]
    have hmaskW_pc5 : ∀ S : Block13, pc5 (maskW S) = (S ∩ W).card := by
      intro S
      have hbij : (Finset.univ.filter fun i : Fin 5 => wL[i.1]'(by omega) ∈ S).card = (S ∩ W).card := by
        refine card_bij (fun i _ => wL[i.1]'(by omega))
          (fun i hi => mem_inter.mpr ⟨(mem_filter.mp hi).2, (hwL_mem _).mp (List.getElem_mem _)⟩)
          (fun i1 _ i2 _ heq => Fin.ext ((List.Nodup.getElem_inj_iff hwL_nd).mp heq))
          (fun x hx => by
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((hwL_mem x).mpr (mem_inter.mp hx).2)
            exact ⟨⟨idx, by omega⟩, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hx).1⟩, rfl⟩)
      rw [← hbij]
      have hcard_sum : (Finset.univ.filter fun i : Fin 5 => wL[i.1]'(by omega) ∈ S).card =
          ∑ i : Fin 5, if wL[i.1]'(by omega) ∈ S then 1 else 0 := by
        rw [Finset.sum_boole]; simp
      rw [hcard_sum, Fin.sum_univ_five]
      unfold pc5
      have hb : ∀ (k : ℕ) (hk : k < 5), (maskW S).testBit k = decide (wL[k]'(by omega) ∈ S) := fun k hk => by
        rw [hmaskW_bit]; simp [hk]
      rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega)]
      by_cases h0 : wL[0]'(by omega) ∈ S <;> by_cases h1 : wL[1]'(by omega) ∈ S <;>
        by_cases h2 : wL[2]'(by omega) ∈ S <;> by_cases h3 : wL[3]'(by omega) ∈ S <;>
        by_cases h4 : wL[4]'(by omega) ∈ S <;> simp [h0, h1, h2, h3, h4]
    have hmaskW_lt32 : ∀ S : Block13, maskW S < 32 := fun S => by
      have haux : ∀ (l : List (Fin 5)) (acc : ℕ), acc < 2 ^ 5 →
          l.foldl (fun a i => if wL[i.1]'(by omega) ∈ S then a ||| (1 <<< i.1) else a) acc < 2 ^ 5 := by
        intro l; induction l with
        | nil => intro acc ha; exact ha
        | cons x xs ih =>
          intro acc ha; simp only [List.foldl_cons]; apply ih
          split_ifs
          · exact Nat.or_lt_two_pow ha (by fin_cases x <;> decide)
          · exact ha
      exact haux (List.finRange 5) 0 (by decide)
    have hmaskW_m12 : ∀ S : Block13, 1 ≤ (S ∩ W).card → (S ∩ W).card ≤ 2 → maskW S ∈ m12Lit := fun S h1 h2 =>
      mem_m12Lit (maskW S) (hmaskW_lt32 S) (by rw [hmaskW_pc5]; omega) (by rw [hmaskW_pc5]; omega)
    have hmaskW_m01 : ∀ S : Block13, (S ∩ W).card ≤ 1 → maskW S ∈ m01Lit := fun S h1 =>
      mem_m01Lit (maskW S) (hmaskW_lt32 S) (by rw [hmaskW_pc5]; omega)
    have hBa_m : maskW Ba = 1 ∨ maskW Ba = 3 := by
      have hBa_c : (Ba ∩ W).card = 1 ∨ (Ba ∩ W).card = 2 := by
        have := (mem_filter.mp (hCL hBaC)).2; have := hb4 Ba (mem_filter.mp (hCL hBaC)).1; omega
      have hpref : ∀ (j : ℕ) (hj : j < 5), wL[j]'(by omega) ∈ Ba ↔ j < (Ba ∩ W).card := fun j hj => by
        dsimp only [wL]
        by_cases hlt : j < (Ba ∩ W).toList.length
        · rw [List.getElem_append_left hlt]
          have hm : (Ba ∩ W).toList[j] ∈ Ba ∩ W := Finset.mem_toList.mp (List.getElem_mem _)
          rw [Finset.length_toList] at hlt; simp [(mem_inter.mp hm).1, hlt]
        · have hge : (Ba ∩ W).toList.length ≤ j := by omega
          have hsub : j - (Ba ∩ W).toList.length < (W \ Ba).toList.length := by
            have := hwL_len; dsimp only [wL] at this; rw [List.length_append] at this; omega
          rw [List.getElem_append_right hge]
          have hm : (W \ Ba).toList[j - (Ba ∩ W).toList.length]'hsub ∈ W \ Ba :=
            Finset.mem_toList.mp (List.getElem_mem _)
          rw [Finset.length_toList] at hlt
          exact ⟨fun h => absurd h (mem_sdiff.mp hm).2, fun h => absurd h hlt⟩
      rcases hBa_c with hc1 | hc2
      · left; apply Nat.eq_of_testBit_eq; intro j; rw [hmaskW_bit]
        by_cases hj : j < 5
        · simp only [hj, exists_true_left, hpref j hj, hc1]
          have : (⟨j, hj⟩ : Fin 5).1 = j := rfl; rw [← this]; generalize (⟨j, hj⟩ : Fin 5) = q; fin_cases q <;> decide
        · simp only [hj, exists_false, decide_false]; exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : _ < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
      · right; apply Nat.eq_of_testBit_eq; intro j; rw [hmaskW_bit]
        by_cases hj : j < 5
        · simp only [hj, exists_true_left, hpref j hj, hc2]
          have : (⟨j, hj⟩ : Fin 5).1 = j := rfl; rw [← this]; generalize (⟨j, hj⟩ : Fin 5) = q; fin_cases q <;> decide
        · simp only [hj, exists_false, decide_false]; exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : _ < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    -- Helpers for W-intersection vs full intersection!
    have hdisjW_of_core : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → ∀ p, p ∈ X → p ∈ Y → p ∈ UK → maskW X &&& maskW Y = 0 :=
      fun X hXC Y hYC hne p hpX hpY hpU => by
        rw [hmaskW_and]
        have h0 : ((X ∩ Y) ∩ W).card = 0 := by
          by_contra hpos
          obtain ⟨q, hq⟩ := card_pos.mp (Nat.pos_of_ne_zero hpos)
          have hqp : q ≠ p := fun h => (mem_sdiff.mp (mem_inter.mp hq).2).2 (h ▸ hpU)
          have h2c : 2 ≤ (X ∩ Y).card := by
            have := card_le_card (insert_subset (mem_inter.mp hq).1 (singleton_subset_iff.mpr (mem_inter.mpr ⟨hpX, hpY⟩)))
            rw [card_pair hqp] at this; exact this
          have := hlin X (mem_filter.mp (hCL hXC)).1 Y (mem_filter.mp (hCL hYC)).1 hne; omega
        exact pc5_eq_zero_iff (maskW (X ∩ Y)) (hmaskW_lt32 _) |>.mp (by rw [hmaskW_pc5, h0])
    have hlinW : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → pc5 (maskW X &&& maskW Y) ≤ 1 := fun X hXC Y hYC hne => by
      rw [hmaskW_and, hmaskW_pc5]
      exact (card_le_card inter_subset_left).trans (hlin X (mem_filter.mp (hCL hXC)).1 Y (mem_filter.mp (hCL hYC)).1 hne)
    have hdisj_of_core_disj : ∀ X Y : Block13, Disjoint (X ∩ UK) (Y ∩ UK) → maskW X &&& maskW Y = 0 → Disjoint X Y :=
      fun X Y hcd h0 => disjoint_left.mpr fun x hxX hxY => by
        by_cases hxU : x ∈ UK
        · exact disjoint_left.mp hcd (mem_inter.mpr ⟨hxX, hxU⟩) (mem_inter.mpr ⟨hxY, hxU⟩)
        · have hxW : x ∈ (X ∩ Y) ∩ W := mem_inter.mpr ⟨mem_inter.mpr ⟨hxX, hxY⟩, mem_sdiff.mpr ⟨mem_univ _, hxU⟩⟩
          have hpos : 0 < ((X ∩ Y) ∩ W).card := card_pos.mpr ⟨x, hxW⟩
          rw [← hmaskW_pc5, ← hmaskW_and, h0] at hpos; simp [pc5] at hpos
    have hhit_of_nz : ∀ X Y : Block13, maskW X &&& maskW Y ≠ 0 → (X ∩ Y).Nonempty := fun X Y hnz => by
      have hpos : 0 < pc5 (maskW (X ∩ Y)) := by
        by_contra h0; push Not at h0
        exact hnz (by rw [hmaskW_and]; exact (pc5_eq_zero_iff _ (hmaskW_lt32 _)).mp (by omega))
      rw [hmaskW_pc5] at hpos; obtain ⟨x, hx⟩ := card_pos.mp hpos; exact ⟨x, (mem_inter.mp hx).1⟩
    -- Pairwise core-disjointness for the non-core-adjacent pairs!
    have hcd_Ba_Db1 : Disjoint (Ba ∩ UK) (Db1 ∩ UK) := by
      rw [hBa_UK, hDb1_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hab h
      · exact (ne_of_mem_erase (mem_of_mem_erase hub1m)) h.symm
      · exact hz2b h
      · exact hz2_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hub1m))
    have hcd_Ba_Db2 : Disjoint (Ba ∩ UK) (Db2 ∩ UK) := by
      rw [hBa_UK, hDb2_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hab h
      · exact (ne_of_mem_erase (mem_of_mem_erase hub2m)) h.symm
      · exact hz2b h
      · exact hz2_n0 (h ▸ mem_of_mem_erase (mem_of_mem_erase hub2m))
    have hcd_Ba_Dc1 : Disjoint (Ba ∩ UK) (Dc1 ∩ UK) := by
      rw [hBa_UK, hDc1_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hac h
      · exact (ne_of_mem_erase (mem_of_mem_erase hvb1m)) h.symm
      · exact hz2c h
      · exact hz2_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hvb1m))
    have hcd_Ba_Dc2 : Disjoint (Ba ∩ UK) (Dc2 ∩ UK) := by
      rw [hBa_UK, hDc2_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h
      · exact hac h
      · exact (ne_of_mem_erase (mem_of_mem_erase hvb2m)) h.symm
      · exact hz2c h
      · exact hz2_n1 (h ▸ mem_of_mem_erase (mem_of_mem_erase hvb2m))
    have hcd_Db1_Dc1 : Disjoint (Db1 ∩ UK) (Dc1 ∩ UK) := by
      rw [hDb1_UK, hDc1_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hbc (h1.symm.trans h2)
      · exact (ne_of_mem_erase hvb1m) (h2.symm.trans h1)
      · exact (ne_of_mem_erase hub1m) (h1.symm.trans h2)
      · exact huv_ne ub1 hub1m vb1 hvb1m (h1.symm.trans h2)
    have hcd_Db1_Dc2 : Disjoint (Db1 ∩ UK) (Dc2 ∩ UK) := by
      rw [hDb1_UK, hDc2_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hbc (h1.symm.trans h2)
      · exact (ne_of_mem_erase hvb2m) (h2.symm.trans h1)
      · exact (ne_of_mem_erase hub1m) (h1.symm.trans h2)
      · exact huv_ne ub1 hub1m vb2 hvb2m (h1.symm.trans h2)
    have hcd_Db2_Dc1 : Disjoint (Db2 ∩ UK) (Dc1 ∩ UK) := by
      rw [hDb2_UK, hDc1_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hbc (h1.symm.trans h2)
      · exact (ne_of_mem_erase hvb1m) (h2.symm.trans h1)
      · exact (ne_of_mem_erase hub2m) (h1.symm.trans h2)
      · exact huv_ne ub2 hub2m vb1 hvb1m (h1.symm.trans h2)
    have hcd_Db2_Dc2 : Disjoint (Db2 ∩ UK) (Dc2 ∩ UK) := by
      rw [hDb2_UK, hDc2_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hbc (h1.symm.trans h2)
      · exact (ne_of_mem_erase hvb2m) (h2.symm.trans h1)
      · exact (ne_of_mem_erase hub2m) (h1.symm.trans h2)
      · exact huv_ne ub2 hub2m vb2 hvb2m (h1.symm.trans h2)
    have hcd_B1_Db2 : Disjoint (B1 ∩ UK) (Db2 ∩ UK) := by
      rw [hB1_UK, hDb2_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2
      · exact hb_n0 ((h2.symm.trans h1) ▸ mem_of_mem_erase (mem_of_mem_erase hub1m))
      · exact hub12 (h1.symm.trans h2)
      · exact (ne_of_mem_erase hvb1m) (h1.symm.trans h2)
      · exact (huv_ne ub2 hub2m vb1 hvb1m).symm (h1.symm.trans h2)
      · exact hz2b (h1.symm.trans h2)
      · exact hz2_n0 ((h1.symm.trans h2) ▸ mem_of_mem_erase (mem_of_mem_erase hub2m))
    have hcd_B1_Dc2 : Disjoint (B1 ∩ UK) (Dc2 ∩ UK) := by
      rw [hB1_UK, hDc2_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2
      · exact (ne_of_mem_erase hub1m) (h1.symm.trans h2)
      · exact huv_ne ub1 hub1m vb2 hvb2m (h1.symm.trans h2)
      · exact hc_n1 ((h2.symm.trans h1) ▸ mem_of_mem_erase (mem_of_mem_erase hvb1m))
      · exact hvb12 (h1.symm.trans h2)
      · exact hz2c (h1.symm.trans h2)
      · exact hz2_n1 ((h1.symm.trans h2) ▸ mem_of_mem_erase (mem_of_mem_erase hvb2m))
    have hcd_B2_Db1 : Disjoint (B2 ∩ UK) (Db1 ∩ UK) := by
      rw [hB2_UK, hDb1_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2
      · exact hb_n0 ((h2.symm.trans h1) ▸ mem_of_mem_erase (mem_of_mem_erase hub2m))
      · exact hub12.symm (h1.symm.trans h2)
      · exact (ne_of_mem_erase hvb2m) (h1.symm.trans h2)
      · exact (huv_ne ub1 hub1m vb2 hvb2m).symm (h1.symm.trans h2)
      · exact hz2b (h1.symm.trans h2)
      · exact hz2_n0 ((h1.symm.trans h2) ▸ mem_of_mem_erase (mem_of_mem_erase hub1m))
    have hcd_B2_Dc1 : Disjoint (B2 ∩ UK) (Dc1 ∩ UK) := by
      rw [hB2_UK, hDc1_UK, disjoint_left]; intro x h1 h2; simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2
      · exact (ne_of_mem_erase hub2m) (h1.symm.trans h2)
      · exact huv_ne ub2 hub2m vb1 hvb1m (h1.symm.trans h2)
      · exact hc_n1 ((h2.symm.trans h1) ▸ mem_of_mem_erase (mem_of_mem_erase hvb2m))
      · exact hvb12.symm (h1.symm.trans h2)
      · exact hz2c (h1.symm.trans h2)
      · exact hz2_n1 ((h1.symm.trans h2) ▸ mem_of_mem_erase (mem_of_mem_erase hvb1m))
    have hK4_1 : ¬ (maskW Ba &&& maskW Db1 ≠ 0 ∧ maskW Ba &&& maskW Dc1 ≠ 0 ∧ maskW Db1 &&& maskW Dc1 ≠ 0) :=
      fun ⟨h1, h2, h3⟩ => by
        refine hCno4 ⟨{Ba, B1, Db1, Dc1}, insert_subset hBaC (insert_subset hB1C (insert_subset hDb1C (singleton_subset_iff.mpr hDc1C))),
          by rw [card_insert_of_notMem (by simp [hBa_B1, hBa_Db1, hBa_Dc1]), card_insert_of_notMem (by simp [hB1_Db1, hB1_Dc1]), card_pair hDb1_Dc1], ?_⟩
        intro X hX Y hY hne
        simp only [mem_insert, mem_singleton] at hX hY
        rcases hX with hX | hX | hX | hX <;> rcases hY with hY | hY | hY | hY <;> rw [hX, hY] at hne ⊢
        · exact absurd rfl hne
        · exact ⟨z2, mem_inter.mpr ⟨hzBa, hzB1⟩⟩
        · exact hhit_of_nz Ba Db1 h1
        · exact hhit_of_nz Ba Dc1 h2
        · exact ⟨z2, mem_inter.mpr ⟨hzB1, hzBa⟩⟩
        · exact absurd rfl hne
        · exact ⟨ub1, mem_inter.mpr ⟨hub1_B1, hub1_Db1⟩⟩
        · exact ⟨vb1, mem_inter.mpr ⟨hvb1_B1, hvb1_Dc1⟩⟩
        · rw [inter_comm]; exact hhit_of_nz Ba Db1 h1
        · exact ⟨ub1, mem_inter.mpr ⟨hub1_Db1, hub1_B1⟩⟩
        · exact absurd rfl hne
        · exact hhit_of_nz Db1 Dc1 h3
        · rw [inter_comm]; exact hhit_of_nz Ba Dc1 h2
        · exact ⟨vb1, mem_inter.mpr ⟨hvb1_Dc1, hvb1_B1⟩⟩
        · rw [inter_comm]; exact hhit_of_nz Db1 Dc1 h3
        · exact absurd rfl hne
    have hK4_2 : ¬ (maskW Ba &&& maskW Db2 ≠ 0 ∧ maskW Ba &&& maskW Dc2 ≠ 0 ∧ maskW Db2 &&& maskW Dc2 ≠ 0) :=
      fun ⟨h1, h2, h3⟩ => by
        refine hCno4 ⟨{Ba, B2, Db2, Dc2}, insert_subset hBaC (insert_subset hB2C (insert_subset hDb2C (singleton_subset_iff.mpr hDc2C))),
          by rw [card_insert_of_notMem (by simp [hBa_B2, hBa_Db2, hBa_Dc2]), card_insert_of_notMem (by simp [hB2_Db2, hB2_Dc2]), card_pair hDb2_Dc2], ?_⟩
        intro X hX Y hY hne
        simp only [mem_insert, mem_singleton] at hX hY
        rcases hX with hX | hX | hX | hX <;> rcases hY with hY | hY | hY | hY <;> rw [hX, hY] at hne ⊢
        · exact absurd rfl hne
        · exact ⟨z2, mem_inter.mpr ⟨hzBa, hzB2⟩⟩
        · exact hhit_of_nz Ba Db2 h1
        · exact hhit_of_nz Ba Dc2 h2
        · exact ⟨z2, mem_inter.mpr ⟨hzB2, hzBa⟩⟩
        · exact absurd rfl hne
        · exact ⟨ub2, mem_inter.mpr ⟨hub2_B2, hub2_Db2⟩⟩
        · exact ⟨vb2, mem_inter.mpr ⟨hvb2_B2, hvb2_Dc2⟩⟩
        · rw [inter_comm]; exact hhit_of_nz Ba Db2 h1
        · exact ⟨ub2, mem_inter.mpr ⟨hub2_Db2, hub2_B2⟩⟩
        · exact absurd rfl hne
        · exact hhit_of_nz Db2 Dc2 h3
        · rw [inter_comm]; exact hhit_of_nz Ba Dc2 h2
        · exact ⟨vb2, mem_inter.mpr ⟨hvb2_Dc2, hvb2_B2⟩⟩
        · rw [inter_comm]; exact hhit_of_nz Db2 Dc2 h3
        · exact absurd rfl hne
    have hbdW : ∀ X ∈ C, 3 ≤ X.card ∧ X.card ≤ 4 := fun X hX => ⟨(mem_filter.mp (hCL hX)).2, hb4 X (mem_filter.mp (hCL hX)).1⟩
    have hB1_disj3 : maskW B1 &&& (maskW Ba ||| maskW Db1 ||| maskW Dc1) = 0 := by
      have h1 := hdisjW_of_core B1 hB1C Ba hBaC hBa_B1.symm z2 hzB1 hzBa (mem_union_right _ (mem_union_right _ hz2_2))
      have h2 := hdisjW_of_core B1 hB1C Db1 hDb1C hB1_Db1 ub1 hub1_B1 hub1_Db1 (mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase hub1m)))
      have h3 := hdisjW_of_core B1 hB1C Dc1 hDc1C hB1_Dc1 vb1 hvb1_B1 hvb1_Dc1 (mem_union_right _ (mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase hvb1m))))
      apply Nat.eq_of_testBit_eq; intro j
      have t1 := congrArg (fun n => n.testBit j) h1; have t2 := congrArg (fun n => n.testBit j) h2; have t3 := congrArg (fun n => n.testBit j) h3
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at t1 t2 t3 ⊢
      cases h : (maskW B1).testBit j <;> (rw [h] at t1 t2 t3; simp_all)
    have hB2_disj4 : maskW B2 &&& (maskW Ba ||| maskW B1 ||| maskW Db2 ||| maskW Dc2) = 0 := by
      have h1 := hdisjW_of_core B2 hB2C Ba hBaC hBa_B2.symm z2 hzB2 hzBa (mem_union_right _ (mem_union_right _ hz2_2))
      have h2 := hdisjW_of_core B2 hB2C B1 hB1C hB12.symm z2 hzB2 hzB1 (mem_union_right _ (mem_union_right _ hz2_2))
      have h3 := hdisjW_of_core B2 hB2C Db2 hDb2C hB2_Db2 ub2 hub2_B2 hub2_Db2 (mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase hub2m)))
      have h4 := hdisjW_of_core B2 hB2C Dc2 hDc2C hB2_Dc2 vb2 hvb2_B2 hvb2_Dc2 (mem_union_right _ (mem_union_left _ (mem_of_mem_erase (mem_of_mem_erase hvb2m))))
      apply Nat.eq_of_testBit_eq; intro j
      have t1 := congrArg (fun n => n.testBit j) h1; have t2 := congrArg (fun n => n.testBit j) h2
      have t3 := congrArg (fun n => n.testBit j) h3; have t4 := congrArg (fun n => n.testBit j) h4
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at t1 t2 t3 t4 ⊢
      cases h : (maskW B2).testBit j <;> (rw [h] at t1 t2 t3 t4; simp_all)
    exact tri443_unsat (maskW Ba) (maskW Db1) (maskW Db2) (maskW Dc1) (maskW Dc2) (maskW B1) (maskW B2)
      hBa_m
      (hmaskW_m12 Db1 (by have := hbdW Db1 hDb1C; omega) (by have := hbdW Db1 hDb1C; omega))
      (hmaskW_m12 Db2 (by have := hbdW Db2 hDb2C; omega) (by have := hbdW Db2 hDb2C; omega))
      (hmaskW_m12 Dc1 (by have := hbdW Dc1 hDc1C; omega) (by have := hbdW Dc1 hDc1C; omega))
      (hmaskW_m12 Dc2 (by have := hbdW Dc2 hDc2C; omega) (by have := hbdW Dc2 hDc2C; omega))
      (hmaskW_m01 B1 (by have := hbdW B1 hB1C; omega))
      (hmaskW_m01 B2 (by have := hbdW B2 hB2C; omega))
      (by rw [hmaskW_pc5, hmaskW_pc5, hmaskW_pc5, hmaskW_pc5, hmaskW_pc5, hmaskW_pc5, hmaskW_pc5]; exact hsum7)
      (hdisjW_of_core Db1 hDb1C Db2 hDb2C hDb12 b hbDb1 hbDb2 (mem_union_right _ (mem_union_left _ hb1)))
      (hdisjW_of_core Dc1 hDc1C Dc2 hDc2C hDc12 c hcDc1 hcDc2 (mem_union_left _ hc0))
      hB1_disj3 hB2_disj4
      (hlinW Ba hBaC Db1 hDb1C hBa_Db1) (hlinW Ba hBaC Db2 hDb2C hBa_Db2)
      (hlinW Ba hBaC Dc1 hDc1C hBa_Dc1) (hlinW Ba hBaC Dc2 hDc2C hBa_Dc2)
      (hlinW Db1 hDb1C Dc1 hDc1C hDb1_Dc1) (hlinW Db1 hDb1C Dc2 hDc2C hDb1_Dc2)
      (hlinW Db2 hDb2C Dc1 hDc1C hDb2_Dc1) (hlinW Db2 hDb2C Dc2 hDc2C hDb2_Dc2)
      (fun ⟨h1, h2, h3⟩ => hCfree Ba hBaC Db1 hDb1C Dc1 hDc1C hBa_Db1 hBa_Dc1 hDb1_Dc1
        (hdisj_of_core_disj Ba Db1 hcd_Ba_Db1 h1) (hdisj_of_core_disj Ba Dc1 hcd_Ba_Dc1 h2) (hdisj_of_core_disj Db1 Dc1 hcd_Db1_Dc1 h3))
      (fun ⟨h1, h2, h3⟩ => hCfree Ba hBaC Db2 hDb2C Dc1 hDc1C hBa_Db2 hBa_Dc1 hDb2_Dc1
        (hdisj_of_core_disj Ba Db2 hcd_Ba_Db2 h1) (hdisj_of_core_disj Ba Dc1 hcd_Ba_Dc1 h2) (hdisj_of_core_disj Db2 Dc1 hcd_Db2_Dc1 h3))
      (fun ⟨h1, h2, h3⟩ => hCfree Ba hBaC Db1 hDb1C Dc2 hDc2C hBa_Db1 hBa_Dc2 hDb1_Dc2
        (hdisj_of_core_disj Ba Db1 hcd_Ba_Db1 h1) (hdisj_of_core_disj Ba Dc2 hcd_Ba_Dc2 h2) (hdisj_of_core_disj Db1 Dc2 hcd_Db1_Dc2 h3))
      (fun ⟨h1, h2, h3⟩ => hCfree Ba hBaC Db2 hDb2C Dc2 hDc2C hBa_Db2 hBa_Dc2 hDb2_Dc2
        (hdisj_of_core_disj Ba Db2 hcd_Ba_Db2 h1) (hdisj_of_core_disj Ba Dc2 hcd_Ba_Dc2 h2) (hdisj_of_core_disj Db2 Dc2 hcd_Db2_Dc2 h3))
      (fun ⟨h1, h2, h3⟩ => hCfree B1 hB1C Db2 hDb2C Dc2 hDc2C hB1_Db2 hB1_Dc2 hDb2_Dc2
        (hdisj_of_core_disj B1 Db2 hcd_B1_Db2 h1) (hdisj_of_core_disj B1 Dc2 hcd_B1_Dc2 h2) (hdisj_of_core_disj Db2 Dc2 hcd_Db2_Dc2 h3))
      (fun ⟨h1, h2, h3⟩ => hCfree B2 hB2C Db1 hDb1C Dc1 hDc1C hB2_Db1 hB2_Dc1 hDb1_Dc1
        (hdisj_of_core_disj B2 Db1 hcd_B2_Db1 h1) (hdisj_of_core_disj B2 Dc1 hcd_B2_Dc1 h2) (hdisj_of_core_disj Db1 Dc1 hcd_Db1_Dc1 h3))
      hK4_1 hK4_2


-- Helper: apply check6Ext_sound to a normalized L' with K = kMasks (3 blocks) and C' (7 blocks, b0 ∈ C', rest 6 in pool)!
private lemma run_check6Ext_on_C (L' C' : Finset Block13)
    (hlin' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1)
    (hC'L : C' ⊆ L'.filter fun b => 3 ≤ b.card)
    (hC'7 : C'.card = 7) (hC'free : Ind3Free C') (hC'no4 : ¬ HasClique C' 4)
    (b0 : Block13) (hb0C : b0 ∈ C')
    (pool : List ℕ) (sols : List (List ℕ))
    (hchk : check6Ext sols 6 [maskOf b0] pool = true)
    (hpool_mem : ∀ B ∈ C'.erase b0, maskOf B ∈ pool) :
    ∃ s ∈ sols, ∀ B ∈ C', maskOf B ∈ s := by
  let Slist := ((C'.erase b0).image maskOf).toList
  have hS_nd : Slist.Nodup := Finset.nodup_toList _
  have hS_len : Slist.length = 6 := by
    rw [Finset.length_toList, card_image_of_injOn (fun a _ b _ h => maskOf_inj h), card_erase_of_mem hb0C, hC'7]
  have hS_sub : ∀ m ∈ Slist, m ∈ pool := fun m hm => by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (Finset.mem_toList.mp hm); exact hpool_mem B hB
  have hS_not : ∀ m ∈ Slist, m ∉ [maskOf b0] := fun m hm h => by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (Finset.mem_toList.mp hm)
    have hBeq : B = b0 := maskOf_inj (List.mem_singleton.mp h)
    exact ne_of_mem_erase hB hBeq
  have hS_lin : ∀ m1 ∈ Slist, ∀ m2 ∈ Slist, m1 ≠ m2 → bLin m1 m2 = true := fun m1 h1 m2 h2 hne => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (Finset.mem_toList.mp h1)
    obtain ⟨B, hB, rfl⟩ := mem_image.mp (Finset.mem_toList.mp h2)
    exact maskOf_bLin (hlin' A (mem_filter.mp (hC'L (mem_of_mem_erase hA))).1
      B (mem_filter.mp (hC'L (mem_of_mem_erase hB))).1 (fun h => hne (congrArg maskOf h)))
  have hmem_C : ∀ m, m ∈ [maskOf b0] ++ Slist ↔ ∃ B ∈ C', maskOf B = m := fun m => by
    simp only [List.mem_append, List.mem_singleton, Slist, Finset.mem_toList, mem_image, mem_erase]
    constructor
    · rintro (rfl | ⟨B, ⟨_, hBC⟩, rfl⟩)
      · exact ⟨b0, hb0C, rfl⟩
      · exact ⟨B, hBC, rfl⟩
    · rintro ⟨B, hBC, rfl⟩
      by_cases h : B = b0
      · exact Or.inl (congrArg maskOf h)
      · exact Or.inr ⟨B, ⟨h, hBC⟩, rfl⟩
  have hfree_m : ∀ a ∈ [maskOf b0] ++ Slist, ∀ b ∈ [maskOf b0] ++ Slist, ∀ c ∈ [maskOf b0] ++ Slist,
      a ≠ b → a ≠ c → b ≠ c → bDisj a b = true → bDisj a c = true → bDisj b c = true → False := by
    intro a ha b hb c hc hab hac hbc hdab hdac hdbc
    obtain ⟨A, hA, rfl⟩ := (hmem_C a).mp ha
    obtain ⟨B, hB, rfl⟩ := (hmem_C b).mp hb
    obtain ⟨D, hD, rfl⟩ := (hmem_C c).mp hc
    exact hC'free A hA B hB D hD (fun h => hab (congrArg maskOf h)) (fun h => hac (congrArg maskOf h))
      (fun h => hbc (congrArg maskOf h)) (bDisj_of_maskOf hdab) (bDisj_of_maskOf hdac) (bDisj_of_maskOf hdbc)
  have hno4_m : ∀ a ∈ [maskOf b0] ++ Slist, ∀ b ∈ [maskOf b0] ++ Slist, ∀ c ∈ [maskOf b0] ++ Slist, ∀ d ∈ [maskOf b0] ++ Slist,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      bDisj a b = false → bDisj a c = false → bDisj a d = false →
      bDisj b c = false → bDisj b d = false → bDisj c d = false → False := by
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd f1 f2 f3 f4 f5 f6
    obtain ⟨A, hA, rfl⟩ := (hmem_C a).mp ha
    obtain ⟨B, hB, rfl⟩ := (hmem_C b).mp hb
    obtain ⟨D, hD, rfl⟩ := (hmem_C c).mp hc
    obtain ⟨F, hF, rfl⟩ := (hmem_C d).mp hd
    have hAB : A ≠ B := fun h => hab (congrArg maskOf h)
    have hAD : A ≠ D := fun h => hac (congrArg maskOf h)
    have hAF : A ≠ F := fun h => had (congrArg maskOf h)
    have hBD : B ≠ D := fun h => hbc (congrArg maskOf h)
    have hBF : B ≠ F := fun h => hbd (congrArg maskOf h)
    have hDF : D ≠ F := fun h => hcd (congrArg maskOf h)
    have hint_of : ∀ X Y : Block13, bDisj (maskOf X) (maskOf Y) = false → (X ∩ Y).Nonempty := fun X Y hf => by
      by_contra hno
      have hd' : Disjoint X Y := disjoint_left.mpr fun z h1 h2 => hno ⟨z, mem_inter.mpr ⟨h1, h2⟩⟩
      rw [maskOf_bDisj hd'] at hf; exact Bool.noConfusion hf
    refine hC'no4 ⟨{A, B, D, F}, insert_subset hA (insert_subset hB (insert_subset hD (singleton_subset_iff.mpr hF))),
      by rw [card_insert_of_notMem (by simp [hAB, hAD, hAF]), card_insert_of_notMem (by simp [hBD, hBF]), card_pair hDF], ?_⟩
    intro X hX Y hY hne
    simp only [mem_insert, mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact hint_of _ _ f1
    · exact hint_of _ _ f2
    · exact hint_of _ _ f3
    · rw [inter_comm]; exact hint_of _ _ f1
    · exact absurd rfl hne
    · exact hint_of _ _ f4
    · exact hint_of _ _ f5
    · rw [inter_comm]; exact hint_of _ _ f2
    · rw [inter_comm]; exact hint_of _ _ f4
    · exact absurd rfl hne
    · exact hint_of _ _ f6
    · rw [inter_comm]; exact hint_of _ _ f3
    · rw [inter_comm]; exact hint_of _ _ f5
    · rw [inter_comm]; exact hint_of _ _ f6
    · exact absurd rfl hne
  obtain ⟨s, hs, hall⟩ := check6Ext_sound sols 6 pool [maskOf b0] hchk Slist hS_len hS_nd hS_sub hS_not hS_lin hfree_m hno4_m
  exact ⟨s, hs, fun B hBC => hall (maskOf B) ((hmem_C (maskOf B)).mpr ⟨B, hBC, rfl⟩)⟩

set_option maxHeartbeats 1600000 in
private lemma K444_7col_of_n4_le_4 (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card ≤ 4)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hC7 : C.card = 7) (hCfree : Ind3Free C) (hCno4 : ¬ HasClique C 4)
    (K : Finset Block13) (hKL : K ⊆ L.filter fun b => 3 ≤ b.card)
    (hK3 : K.card = 3) (hKCdisj : Disjoint K C)
    (hKint : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty)
    (hKhit : ∀ k ∈ K, ∀ b ∈ C, (k ∩ b).Nonempty)
    (hKall4 : ∀ k ∈ K, k.card = 4) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  obtain ⟨k0, k1, k2, hk01, hk02, hk12, hKeq⟩ := card_eq_three.mp hK3
  have hk0K : k0 ∈ K := hKeq ▸ by simp
  have hk1K : k1 ∈ K := hKeq ▸ by simp
  have hk2K : k2 ∈ K := hKeq ▸ by simp
  have hk0L := (mem_filter.mp (hKL hk0K)).1
  have hk1L := (mem_filter.mp (hKL hk1K)).1
  have hk2L := (mem_filter.mp (hKL hk2K)).1
  have hk0_4 := hKall4 k0 hk0K; have hk1_4 := hKall4 k1 hk1K; have hk2_4 := hKall4 k2 hk2K
  have hK_ne_C : ∀ k ∈ K, ∀ b ∈ C, k ≠ b := fun k hk b hb h => disjoint_left.mp hKCdisj hk (h ▸ hb)
  -- Since K already uses 3 of 4 four-blocks, C has AT MOST ONE 4-block!
  let C4 := C.filter fun b => b.card = 4
  have hC4_le1 : C4.card ≤ 1 := by
    have hdj : Disjoint K C4 := hKCdisj.mono_right (filter_subset _ C)
    have hsub : K ∪ C4 ⊆ L.filter fun b => b.card = 4 :=
      union_subset (fun k hk => mem_filter.mpr ⟨(mem_filter.mp (hKL hk)).1, hKall4 k hk⟩)
        (fun b hb => mem_filter.mpr ⟨(mem_filter.mp (hCL (mem_filter.mp hb).1)).1, (mem_filter.mp hb).2⟩)
    have hle := (card_le_card hsub).trans hn4
    rw [card_union_of_disjoint hdj, hK3] at hle; omega
  obtain ⟨a, ha⟩ := hKint k0 hk0K k1 hk1K hk01
  have ha0 : a ∈ k0 := (mem_inter.mp ha).1; have ha1 : a ∈ k1 := (mem_inter.mp ha).2
  by_cases ha2 : a ∈ k2
  · -- SUBCASE 2a: STAR K = {4,4,4} at vertex a!
    exfalso
    let UK := k0 ∪ (k1 ∪ k2)
    have hd01 : Disjoint (k0.erase a) (k1.erase a) := disjoint_left.mpr fun x h1 h2 => by
      have h2c : 2 ≤ (k0 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase h1, mem_of_mem_erase h2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha1⟩)))
        rw [card_pair (ne_of_mem_erase h1)] at this; exact this
      have := hlin k0 hk0L k1 hk1L hk01; omega
    have hd02 : Disjoint (k0.erase a) (k2.erase a) := disjoint_left.mpr fun x h1 h2 => by
      have h2c : 2 ≤ (k0 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase h1, mem_of_mem_erase h2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha0, ha2⟩)))
        rw [card_pair (ne_of_mem_erase h1)] at this; exact this
      have := hlin k0 hk0L k2 hk2L hk02; omega
    have hd12 : Disjoint (k1.erase a) (k2.erase a) := disjoint_left.mpr fun x h1 h2 => by
      have h2c : 2 ≤ (k1 ∩ k2).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase h1, mem_of_mem_erase h2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha1, ha2⟩)))
        rw [card_pair (ne_of_mem_erase h1)] at this; exact this
      have := hlin k1 hk1L k2 hk2L hk12; omega
    have hUK_eq : UK = insert a ((k0.erase a) ∪ ((k1.erase a) ∪ (k2.erase a))) := by
      ext x; simp only [UK, mem_union, mem_insert, mem_erase]; by_cases hx : x = a <;> simp [hx, ha0]
    have hUK10 : UK.card = 10 := by
      rw [hUK_eq, card_insert_of_notMem (by simp),
          card_union_of_disjoint (disjoint_union_right.mpr ⟨hd01, hd02⟩),
          card_union_of_disjoint hd12, card_erase_of_mem ha0, card_erase_of_mem ha1, card_erase_of_mem ha2,
          hk0_4, hk1_4, hk2_4]
    let C0 := C.filter fun b => a ∈ b
    have hC0_disj_UK : ∀ b0 ∈ C0, ∀ x ∈ b0, x ∈ UK → x = a := fun b0 hb0 x hxb hxU => by
      by_contra hxa
      have hb0C := (mem_filter.mp hb0).1; have hab0 := (mem_filter.mp hb0).2
      have hmem : ∃ k ∈ L, x ∈ k ∧ a ∈ k ∧ b0 ≠ k := by
        rcases mem_union.mp hxU with h0 | h12
        · exact ⟨k0, hk0L, h0, ha0, (hK_ne_C k0 hk0K b0 hb0C).symm⟩
        · rcases mem_union.mp h12 with h1 | h2
          · exact ⟨k1, hk1L, h1, ha1, (hK_ne_C k1 hk1K b0 hb0C).symm⟩
          · exact ⟨k2, hk2L, h2, ha2, (hK_ne_C k2 hk2K b0 hb0C).symm⟩
      obtain ⟨k, hkL, hxk, hak, hne⟩ := hmem
      have h2c : 2 ≤ (b0 ∩ k).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hxb, hxk⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hab0, hak⟩)))
        rw [card_pair hxa] at this; exact this
      have := hlin b0 (mem_filter.mp (hCL hb0C)).1 k hkL hne; omega
    -- First show C0 = ∅!
    -- If b0 ∈ C0: |C0| <= 1 (since univ \ UK has card 3, two blocks of C0 share >= 1 vertex in univ \ UK!),
    -- so |C \ C0| = 6, and at least 5 blocks of C \ C0 are 3-blocks (⊆ UK, disjoint from b0!) => K_5 in C!
    have hC0_le1 : C0.card ≤ 1 := card_le_one.mpr fun b1 h1 b2 h2 => by
      by_contra hne
      have hb1C := (mem_filter.mp h1).1; have hb2C := (mem_filter.mp h2).1
      have hsub1 : b1.erase a ⊆ Finset.univ \ UK := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _, fun hxU => ne_of_mem_erase hx (hC0_disj_UK b1 h1 x (mem_of_mem_erase hx) hxU)⟩
      have hsub2 : b2.erase a ⊆ Finset.univ \ UK := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _, fun hxU => ne_of_mem_erase hx (hC0_disj_UK b2 h2 x (mem_of_mem_erase hx) hxU)⟩
      have hdj : Disjoint (b1.erase a) (b2.erase a) := disjoint_left.mpr fun x hx1 hx2 => by
        have h2c : 2 ≤ (b1 ∩ b2).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨mem_of_mem_erase hx1, mem_of_mem_erase hx2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩)))
          rw [card_pair (ne_of_mem_erase hx1)] at this; exact this
        have := hlin b1 (mem_filter.mp (hCL hb1C)).1 b2 (mem_filter.mp (hCL hb2C)).1 hne; omega
      have hle := card_le_card (union_subset hsub1 hsub2)
      rw [card_union_of_disjoint hdj, card_erase_of_mem (mem_filter.mp h1).2, card_erase_of_mem (mem_filter.mp h2).2,
          card_sdiff_of_subset (subset_univ UK), card_univ, Fintype.card_fin, hUK10] at hle
      have h13 := (mem_filter.mp (hCL hb1C)).2; have h23 := (mem_filter.mp (hCL hb2C)).2; omega
    have h3_in_UK : ∀ b ∈ C, a ∉ b → (b ∩ UK).card = 3 ∧ (b.card = 3 → b ⊆ UK) := fun b hbC hab => by
      obtain ⟨x0, hx0⟩ := hKhit k0 hk0K b hbC
      obtain ⟨x1, hx1⟩ := hKhit k1 hk1K b hbC
      obtain ⟨x2, hx2⟩ := hKhit k2 hk2K b hbC
      have hx0e : x0 ∈ k0.erase a := mem_erase.mpr ⟨fun h => hab (h ▸ (mem_inter.mp hx0).2), (mem_inter.mp hx0).1⟩
      have hx1e : x1 ∈ k1.erase a := mem_erase.mpr ⟨fun h => hab (h ▸ (mem_inter.mp hx1).2), (mem_inter.mp hx1).1⟩
      have hx2e : x2 ∈ k2.erase a := mem_erase.mpr ⟨fun h => hab (h ▸ (mem_inter.mp hx2).2), (mem_inter.mp hx2).1⟩
      have h01 : x0 ≠ x1 := fun h => disjoint_left.mp hd01 hx0e (h ▸ hx1e)
      have h02 : x0 ≠ x2 := fun h => disjoint_left.mp hd02 hx0e (h ▸ hx2e)
      have h12 : x1 ≠ x2 := fun h => disjoint_left.mp hd12 hx1e (h ▸ hx2e)
      have hsub3 : ({x0, x1, x2} : Block13) ⊆ b ∩ UK :=
        insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx0).2, mem_union_left _ (mem_inter.mp hx0).1⟩)
          (insert_subset (mem_inter.mpr ⟨(mem_inter.mp hx1).2, mem_union_right _ (mem_union_left _ (mem_inter.mp hx1).1)⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp hx2).2, mem_union_right _ (mem_union_right _ (mem_inter.mp hx2).1)⟩)))
      have hge3 : 3 ≤ (b ∩ UK).card := by
        have := card_le_card hsub3; rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12] at this; exact this
      have hle3 : (b ∩ UK).card ≤ 3 := by
        have hsub_u : b ∩ UK ⊆ (b ∩ k0) ∪ ((b ∩ k1) ∪ (b ∩ k2)) := fun x hx => by
          rcases mem_union.mp (mem_inter.mp hx).2 with h0 | h12'
          · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, h0⟩)
          · rcases mem_union.mp h12' with h1 | h2
            · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, h1⟩))
            · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, h2⟩))
        have h1 := (card_le_card hsub_u).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
        have hl0 := hlin b (mem_filter.mp (hCL hbC)).1 k0 hk0L (hK_ne_C k0 hk0K b hbC).symm
        have hl1 := hlin b (mem_filter.mp (hCL hbC)).1 k1 hk1L (hK_ne_C k1 hk1K b hbC).symm
        have hl2 := hlin b (mem_filter.mp (hCL hbC)).1 k2 hk2L (hK_ne_C k2 hk2K b hbC).symm
        omega
      refine ⟨by omega, fun hb3 => ?_⟩
      have heq := eq_of_subset_of_card_le inter_subset_left (by omega : b.card ≤ (b ∩ UK).card)
      rw [← heq]; exact inter_subset_right
    have hC0_empty : C0 = ∅ := by
      by_contra hne
      obtain ⟨b0, hb0⟩ := nonempty_iff_ne_empty.mpr hne
      have hb0C := (mem_filter.mp hb0).1
      let Cg3 := (C \ C0).filter fun b => b.card = 3
      have hCg3_ge5 : 5 ≤ Cg3.card := by
        have h1 := card_sdiff_add_card_eq_card (filter_subset (fun b : Block13 => a ∈ b) C)
        have h2 := card_sdiff_add_card_eq_card (filter_subset (fun b : Block13 => b.card = 3) (C \ C0))
        have hsub : (C \ C0) \ Cg3 ⊆ C4 := fun b hb => by
          have hbC := (mem_sdiff.mp (mem_sdiff.mp hb).1).1
          have hn3 := (mem_sdiff.mp hb).2
          have hge := (mem_filter.mp (hCL hbC)).2; have hle := hb4 b (mem_filter.mp (hCL hbC)).1
          have hne3 : b.card ≠ 3 := fun h => hn3 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
          exact mem_filter.mpr ⟨hbC, by omega⟩
        have hle := (card_le_card hsub).trans hC4_le1
        have := hC7; dsimp only [C0, Cg3] at h1 h2 hle hC0_le1 ⊢; omega
      obtain ⟨Q, hQsub, hQ4⟩ := exists_subset_card_eq (by omega : 4 ≤ Cg3.card)
      refine hCno4 ⟨Q, fun b hb => (mem_sdiff.mp (mem_filter.mp (hQsub hb)).1).1, hQ4, fun x hx y hy hxy => ?_⟩
      have hxC := (mem_sdiff.mp (mem_filter.mp (hQsub hx)).1).1
      have hyC := (mem_sdiff.mp (mem_filter.mp (hQsub hy)).1).1
      have hxa : a ∉ x := fun h => (mem_sdiff.mp (mem_filter.mp (hQsub hx)).1).2 (mem_filter.mpr ⟨hxC, h⟩)
      have hya : a ∉ y := fun h => (mem_sdiff.mp (mem_filter.mp (hQsub hy)).1).2 (mem_filter.mpr ⟨hyC, h⟩)
      have hxU := (h3_in_UK x hxC hxa).2 (mem_filter.mp (hQsub hx)).2
      have hyU := (h3_in_UK y hyC hya).2 (mem_filter.mp (hQsub hy)).2
      have hdx : Disjoint b0 x := disjoint_left.mpr fun z h1 h2 => hxa (hC0_disj_UK b0 hb0 z h1 (hxU h2) ▸ h2)
      have hdy : Disjoint b0 y := disjoint_left.mpr fun z h1 h2 => hya (hC0_disj_UK b0 hb0 z h1 (hyU h2) ▸ h2)
      by_contra hno
      exact hCfree b0 hb0C x hxC y hyC (fun h => hxa (h ▸ (mem_filter.mp hb0).2)) (fun h => hya (h ▸ (mem_filter.mp hb0).2))
        hxy hdx hdy (disjoint_left.mpr fun z h1 h2 => hno ⟨z, mem_inter.mpr ⟨h1, h2⟩⟩)
    -- Now ALL 7 blocks of C avoid a, AND at most 1 block of C is a 4-block, so for ALL b ∈ C, b ∩ UK is a 3-block hitting k0,k1,k2,
    -- AND for ANY two distinct b1, b2 ∈ C, (b1 ∩ UK) ∩ (b2 ∩ UK) = b1 ∩ b2 (since at most 1 block has a point outside UK!)!
    -- Pick a 3-block b0 ∈ C, normalize a -> 0, k0\a -> {1,2,3} (with b0∩k0 -> 1), k1\a -> {4,5,6} (b0∩k1 -> 4), k2\a -> {7,8,9} (b0∩k2 -> 7),
    -- and project each B ∈ C to (B ∩ UK).image σ.symm ∈ c3Star -> star444_ok gives False!
    have hex_b0 : ∃ b0 ∈ C, b0.card = 3 := by
      by_contra hall; push Not at hall
      have hsub : C ⊆ C4 := fun b hb => by
        have hge := (mem_filter.mp (hCL hb)).2; have hle := hb4 b (mem_filter.mp (hCL hb)).1
        have hne := hall b hb; exact mem_filter.mpr ⟨hb, by omega⟩
      have := (card_le_card hsub).trans hC4_le1; omega
    obtain ⟨b0, hb0C, hb0_3⟩ := hex_b0
    have ha_not_C : ∀ b ∈ C, a ∉ b := fun b hb h => by
      have : b ∈ (∅ : Finset Block13) := hC0_empty ▸ mem_filter.mpr ⟨hb, h⟩; simp at this
    obtain ⟨u0, hu0⟩ := hKhit k0 hk0K b0 hb0C
    obtain ⟨u1, hu1⟩ := hKhit k1 hk1K b0 hb0C
    obtain ⟨u2, hu2⟩ := hKhit k2 hk2K b0 hb0C
    have hu0e : u0 ∈ k0.erase a := mem_erase.mpr ⟨fun h => ha_not_C b0 hb0C (h ▸ (mem_inter.mp hu0).2), (mem_inter.mp hu0).1⟩
    have hu1e : u1 ∈ k1.erase a := mem_erase.mpr ⟨fun h => ha_not_C b0 hb0C (h ▸ (mem_inter.mp hu1).2), (mem_inter.mp hu1).1⟩
    have hu2e : u2 ∈ k2.erase a := mem_erase.mpr ⟨fun h => ha_not_C b0 hb0C (h ▸ (mem_inter.mp hu2).2), (mem_inter.mp hu2).1⟩
    obtain ⟨p2, p3, hp23, hk0e⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu0e, card_erase_of_mem ha0, hk0_4] : ((k0.erase a).erase u0).card = 2)
    obtain ⟨q2, q3, hq23, hk1e⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu1e, card_erase_of_mem ha1, hk1_4] : ((k1.erase a).erase u1).card = 2)
    obtain ⟨r2, r3, hr23, hk2e⟩ := card_eq_two.mp (by rw [card_erase_of_mem hu2e, card_erase_of_mem ha2, hk2_4] : ((k2.erase a).erase u2).card = 2)
    let v10 : Fin 10 → Fin 13 := fun j =>
      match j.1 with
      | 0 => a | 1 => u0 | 2 => p2 | 3 => p3 | 4 => u1 | 5 => q2 | 6 => q3 | 7 => u2 | 8 => r2 | _ => r3
    have hv10_in : ∀ (x : Fin 13), (x ∈ ({u0, p2, p3} : Block13) → x ∈ k0.erase a) ∧
        (x ∈ ({u1, q2, q3} : Block13) → x ∈ k1.erase a) ∧ (x ∈ ({u2, r2, r3} : Block13) → x ∈ k2.erase a) := fun x => by
      have hp2m : p2 ∈ (k0.erase a).erase u0 := hk0e ▸ mem_insert_self _ _
      have hp3m : p3 ∈ (k0.erase a).erase u0 := hk0e ▸ mem_insert_of_mem (mem_singleton_self _)
      have hq2m : q2 ∈ (k1.erase a).erase u1 := hk1e ▸ mem_insert_self _ _
      have hq3m : q3 ∈ (k1.erase a).erase u1 := hk1e ▸ mem_insert_of_mem (mem_singleton_self _)
      have hr2m : r2 ∈ (k2.erase a).erase u2 := hk2e ▸ mem_insert_self _ _
      have hr3m : r3 ∈ (k2.erase a).erase u2 := hk2e ▸ mem_insert_of_mem (mem_singleton_self _)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases mem_insert.mp h with rfl | h'; exact hu0e; rcases mem_insert.mp h' with rfl | h''; exact mem_of_mem_erase hp2m; exact mem_singleton.mp h'' ▸ mem_of_mem_erase hp3m
      · rcases mem_insert.mp h with rfl | h'; exact hu1e; rcases mem_insert.mp h' with rfl | h''; exact mem_of_mem_erase hq2m; exact mem_singleton.mp h'' ▸ mem_of_mem_erase hq3m
      · rcases mem_insert.mp h with rfl | h'; exact hu2e; rcases mem_insert.mp h' with rfl | h''; exact mem_of_mem_erase hr2m; exact mem_singleton.mp h'' ▸ mem_of_mem_erase hr3m
    have hv10_inj : Function.Injective v10 := by
      let L10 : List (Fin 13) := [a, u0, p2, p3, u1, q2, q3, u2, r2, r3]
      have hL10_len : L10.length = 10 := rfl
      have hL10_eq : ∀ i : Fin 10, v10 i = L10[i.1]'(by omega) := fun i => by fin_cases i <;> rfl
      have hne01 : ∀ x ∈ ({u0, p2, p3} : Block13), ∀ y ∈ ({u1, q2, q3} : Block13), x ≠ y := fun x hx y hy h =>
        disjoint_left.mp hd01 ((hv10_in x).1 hx) (h ▸ (hv10_in y).2.1 hy)
      have hne02 : ∀ x ∈ ({u0, p2, p3} : Block13), ∀ y ∈ ({u2, r2, r3} : Block13), x ≠ y := fun x hx y hy h =>
        disjoint_left.mp hd02 ((hv10_in x).1 hx) (h ▸ (hv10_in y).2.2 hy)
      have hne12 : ∀ x ∈ ({u1, q2, q3} : Block13), ∀ y ∈ ({u2, r2, r3} : Block13), x ≠ y := fun x hx y hy h =>
        disjoint_left.mp hd12 ((hv10_in x).2.1 hx) (h ▸ (hv10_in y).2.2 hy)
      have hnea0 : ∀ x ∈ ({u0, p2, p3} : Block13), a ≠ x := fun x hx h => (mem_erase.mp ((hv10_in x).1 hx)).1 h.symm
      have hnea1 : ∀ x ∈ ({u1, q2, q3} : Block13), a ≠ x := fun x hx h => (mem_erase.mp ((hv10_in x).2.1 hx)).1 h.symm
      have hnea2 : ∀ x ∈ ({u2, r2, r3} : Block13), a ≠ x := fun x hx h => (mem_erase.mp ((hv10_in x).2.2 hx)).1 h.symm
      have hp2m : p2 ∈ (k0.erase a).erase u0 := hk0e ▸ mem_insert_self _ _
      have hp3m : p3 ∈ (k0.erase a).erase u0 := hk0e ▸ mem_insert_of_mem (mem_singleton_self _)
      have hq2m : q2 ∈ (k1.erase a).erase u1 := hk1e ▸ mem_insert_self _ _
      have hq3m : q3 ∈ (k1.erase a).erase u1 := hk1e ▸ mem_insert_of_mem (mem_singleton_self _)
      have hr2m : r2 ∈ (k2.erase a).erase u2 := hk2e ▸ mem_insert_self _ _
      have hr3m : r3 ∈ (k2.erase a).erase u2 := hk2e ▸ mem_insert_of_mem (mem_singleton_self _)
      have hnd10 : L10.Nodup := by
        simp only [L10, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        refine ⟨⟨hnea0 u0 (by simp), hnea0 p2 (by simp), hnea0 p3 (by simp), hnea1 u1 (by simp), hnea1 q2 (by simp), hnea1 q3 (by simp), hnea2 u2 (by simp), hnea2 r2 (by simp), hnea2 r3 (by simp)⟩,
          ⟨(ne_of_mem_erase hp2m).symm, (ne_of_mem_erase hp3m).symm, hne01 u0 (by simp) u1 (by simp), hne01 u0 (by simp) q2 (by simp), hne01 u0 (by simp) q3 (by simp), hne02 u0 (by simp) u2 (by simp), hne02 u0 (by simp) r2 (by simp), hne02 u0 (by simp) r3 (by simp)⟩,
          ⟨hp23, hne01 p2 (by simp) u1 (by simp), hne01 p2 (by simp) q2 (by simp), hne01 p2 (by simp) q3 (by simp), hne02 p2 (by simp) u2 (by simp), hne02 p2 (by simp) r2 (by simp), hne02 p2 (by simp) r3 (by simp)⟩,
          ⟨hne01 p3 (by simp) u1 (by simp), hne01 p3 (by simp) q2 (by simp), hne01 p3 (by simp) q3 (by simp), hne02 p3 (by simp) u2 (by simp), hne02 p3 (by simp) r2 (by simp), hne02 p3 (by simp) r3 (by simp)⟩,
          ⟨(ne_of_mem_erase hq2m).symm, (ne_of_mem_erase hq3m).symm, hne12 u1 (by simp) u2 (by simp), hne12 u1 (by simp) r2 (by simp), hne12 u1 (by simp) r3 (by simp)⟩,
          ⟨hq23, hne12 q2 (by simp) u2 (by simp), hne12 q2 (by simp) r2 (by simp), hne12 q2 (by simp) r3 (by simp)⟩,
          ⟨hne12 q3 (by simp) u2 (by simp), hne12 q3 (by simp) r2 (by simp), hne12 q3 (by simp) r3 (by simp)⟩,
          ⟨(ne_of_mem_erase hr2m).symm, (ne_of_mem_erase hr3m).symm⟩, ⟨hr23, not_false⟩⟩
      intro i j hij
      rw [hL10_eq i, hL10_eq j] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd10).mp hij)
    obtain ⟨σ, hσ⟩ := exists_perm_of_inj (by omega : 10 ≤ 13) v10 hv10_inj
    have hσ_eq : ∀ i : Fin 10, σ.symm (v10 i) = ⟨i.1, by omega⟩ := fun i => by
      apply σ.injective; rw [σ.apply_symm_apply]; exact (hσ i).symm
    have hk0_eq : k0 = {a, u0, p2, p3} := by
      have hp2m : p2 ∈ (k0.erase a).erase u0 := hk0e ▸ mem_insert_self _ _
      have hp3m : p3 ∈ (k0.erase a).erase u0 := hk0e ▸ mem_insert_of_mem (mem_singleton_self _)
      ext x; by_cases hx : x = a; · simp [hx, ha0]
      by_cases hxu : x = u0; · simp [hx, hxu, mem_of_mem_erase hu0e]
      have : x ∈ k0 ↔ x ∈ (k0.erase a).erase u0 := by simp [hx, hxu]
      rw [this, hk0e]; simp [hx, hxu]
    have hk1_eq : k1 = {a, u1, q2, q3} := by
      ext x; by_cases hx : x = a; · simp [hx, ha1]
      by_cases hxu : x = u1; · simp [hx, hxu, mem_of_mem_erase hu1e]
      have : x ∈ k1 ↔ x ∈ (k1.erase a).erase u1 := by simp [hx, hxu]
      rw [this, hk1e]; simp [hx, hxu]
    have hk2_eq : k2 = {a, u2, r2, r3} := by
      ext x; by_cases hx : x = a; · simp [hx, ha2]
      by_cases hxu : x = u2; · simp [hx, hxu, mem_of_mem_erase hu2e]
      have : x ∈ k2 ↔ x ∈ (k2.erase a).erase u2 := by simp [hx, hxu]
      rw [this, hk2e]; simp [hx, hxu]
    have hb0_eq : b0 = {u0, u1, u2} := by
      have h01 : u0 ≠ u1 := fun h => disjoint_left.mp hd01 hu0e (h ▸ hu1e)
      have h02 : u0 ≠ u2 := fun h => disjoint_left.mp hd02 hu0e (h ▸ hu2e)
      have h12 : u1 ≠ u2 := fun h => disjoint_left.mp hd12 hu1e (h ▸ hu2e)
      refine (eq_of_subset_of_card_le (insert_subset (mem_inter.mp hu0).2 (insert_subset (mem_inter.mp hu1).2 (singleton_subset_iff.mpr (mem_inter.mp hu2).2))) ?_).symm
      rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12, hb0_3]
    -- Project every B ∈ C to proj B = (B ∩ UK).image σ.symm (always a 3-block in c3Star!)
    let proj (B : Block13) : Block13 := (B ∩ UK).image σ.symm
    have hproj_card3 : ∀ B ∈ C, (proj B).card = 3 := fun B hB => by
      dsimp only [proj]; rw [card_image_of_injective _ σ.symm.injective]; exact (h3_in_UK B hB (ha_not_C B hB)).1
    have hproj_inter_eq : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (proj A ∩ proj B).card = (A ∩ B).card := fun A hA B hB hne => by
      dsimp only [proj]; rw [← image_inter _ _ σ.symm.injective, card_image_of_injective _ σ.symm.injective]
      -- At least one of A, B is a 3-block (⊆ UK) since C4.card <= 1!
      have hsub_eq : (A ∩ UK) ∩ (B ∩ UK) = A ∩ B := by
        ext x; simp only [mem_inter]; constructor
        · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          by_cases hA4 : A ∈ C4
          · have hBn4 : B ∉ C4 := fun hB4 => by
              have := (card_le_card (insert_subset hA4 (singleton_subset_iff.mpr hB4))).trans hC4_le1
              rw [card_pair hne] at this; omega
            have hB3 : B.card = 3 := by
              have hge := (mem_filter.mp (hCL hB)).2; have hle := hb4 B (mem_filter.mp (hCL hB)).1
              have : B.card ≠ 4 := fun h => hBn4 (mem_filter.mpr ⟨hB, h⟩); omega
            exact ⟨⟨h1, (h3_in_UK B hB (ha_not_C B hB)).2 hB3 h2⟩, ⟨h2, (h3_in_UK B hB (ha_not_C B hB)).2 hB3 h2⟩⟩
          · have hA3 : A.card = 3 := by
              have hge := (mem_filter.mp (hCL hA)).2; have hle := hb4 A (mem_filter.mp (hCL hA)).1
              have : A.card ≠ 4 := fun h => hA4 (mem_filter.mpr ⟨hA, h⟩); omega
            exact ⟨⟨h1, (h3_in_UK A hA (ha_not_C A hA)).2 hA3 h1⟩, ⟨h2, (h3_in_UK A hA (ha_not_C A hA)).2 hA3 h1⟩⟩
      rw [hsub_eq]
    have hproj_inj : Set.InjOn proj ↑C := fun A hA B hB heq => by
      by_contra hne
      have h3 : (proj A ∩ proj B).card = 3 := by rw [heq, inter_self]; exact hproj_card3 B (mem_coe.mp hB)
      rw [hproj_inter_eq A (mem_coe.mp hA) B (mem_coe.mp hB) hne] at h3
      have h1 := hlin A (mem_filter.mp (hCL (mem_coe.mp hA))).1 B (mem_filter.mp (hCL (mem_coe.mp hB))).1 hne; omega
    let C' := C.image proj
    have hC'7 : C'.card = 7 := by rw [card_image_of_injOn hproj_inj, hC7]
    have hlin' : ∀ a ∈ C', ∀ b ∈ C', a ≠ b → (a ∩ b).card ≤ 1 := by
      intro a ha b hb hne
      obtain ⟨A, hA, rfl⟩ := mem_image.mp ha; obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
      have hneAB : A ≠ B := fun h => hne (congrArg proj h)
      rw [hproj_inter_eq A hA B hB hneAB]
      exact hlin A (mem_filter.mp (hCL hA)).1 B (mem_filter.mp (hCL hB)).1 hneAB
    have hC'free : Ind3Free C' := fun x hx y hy z hz hxy hxz hyz d1 d2 d3 => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hx; obtain ⟨B, hB, rfl⟩ := mem_image.mp hy; obtain ⟨D, hD, rfl⟩ := mem_image.mp hz
      have hAB : A ≠ B := fun h => hxy (congrArg proj h)
      have hAD : A ≠ D := fun h => hxz (congrArg proj h)
      have hBD : B ≠ D := fun h => hyz (congrArg proj h)
      have hd_of : ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → Disjoint (proj X) (proj Y) → Disjoint X Y := fun X hX Y hY hne hd =>
        disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by rw [← hproj_inter_eq X hX Y hY hne, disjoint_iff_inter_eq_empty.mp hd, card_empty]))
      exact hCfree A hA B hB D hD hAB hAD hBD (hd_of A hA B hB hAB d1) (hd_of A hA D hD hAD d2) (hd_of B hB D hD hBD d3)
    have hC'no4 : ¬ HasClique C' 4 := fun ⟨Q', hQ'C, hQ'4, hQ'int⟩ => by
      let Q := C.filter fun B => proj B ∈ Q'
      have hQimg : Q.image proj = Q' := by
        ext x; simp only [Q, mem_image, mem_filter]
        exact ⟨by rintro ⟨B, ⟨_, h⟩, rfl⟩; exact h, fun hx => by obtain ⟨B, hB, rfl⟩ := mem_image.mp (hQ'C hx); exact ⟨B, ⟨hB, hx⟩, rfl⟩⟩
      have hQ4 : Q.card = 4 := by
        have := card_image_of_injOn (hproj_inj.mono (coe_subset.mpr (filter_subset (fun B => proj B ∈ Q') C)))
        rw [hQimg, hQ'4] at this; exact this.symm
      refine hCno4 ⟨Q, filter_subset _ C, hQ4, fun A hA B hB hne => ?_⟩
      have hne' : proj A ≠ proj B := fun h => hne (hproj_inj (mem_coe.mpr (mem_filter.mp hA).1) (mem_coe.mpr (mem_filter.mp hB).1) h)
      have hpos : 0 < (proj A ∩ proj B).card := card_pos.mpr (hQ'int (proj A) (mem_filter.mp hA).2 (proj B) (mem_filter.mp hB).2 hne')
      rw [hproj_inter_eq A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne] at hpos
      exact card_pos.mp hpos
    have hb0_mask : maskOf (proj b0) = bStar0 := by
      have hsub : b0 ∩ UK = b0 := inter_eq_left.mpr ((h3_in_UK b0 hb0C (ha_not_C b0 hb0C)).2 hb0_3)
      dsimp only [proj]; rw [hsub, hb0_eq]
      have h1 : σ.symm u0 = 1 := hσ_eq 1
      have h4 : σ.symm u1 = 4 := hσ_eq 4
      have h7 : σ.symm u2 = 7 := hσ_eq 7
      simp only [image_insert, image_singleton, h1, h4, h7]; rw [maskOf_mk3]; rfl
    have hk_masks : maskOf (k0.image σ.symm) = mk4 0 1 2 3 ∧ maskOf (k1.image σ.symm) = mk4 0 4 5 6 ∧ maskOf (k2.image σ.symm) = mk4 0 7 8 9 := by
      have h0 : σ.symm a = 0 := hσ_eq 0
      have h1 : σ.symm u0 = 1 := hσ_eq 1; have h2 : σ.symm p2 = 2 := hσ_eq 2; have h3 : σ.symm p3 = 3 := hσ_eq 3
      have h4 : σ.symm u1 = 4 := hσ_eq 4; have h5 : σ.symm q2 = 5 := hσ_eq 5; have h6 : σ.symm q3 = 6 := hσ_eq 6
      have h7 : σ.symm u2 = 7 := hσ_eq 7; have h8 : σ.symm r2 = 8 := hσ_eq 8; have h9 : σ.symm r3 = 9 := hσ_eq 9
      refine ⟨?_, ?_, ?_⟩
      · rw [hk0_eq]; simp only [image_insert, image_singleton, h0, h1, h2, h3]; rw [maskOf_mk4]; rfl
      · rw [hk1_eq]; simp only [image_insert, image_singleton, h0, h4, h5, h6]; rw [maskOf_mk4]; rfl
      · rw [hk2_eq]; simp only [image_insert, image_singleton, h0, h7, h8, h9]; rw [maskOf_mk4]; rfl
    have hpool_star : ∀ X ∈ C'.erase (proj b0), maskOf X ∈ c3Star.filter fun m => m != bStar0 && bLin m bStar0 := by
      intro X hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_of_mem_erase hX)
      have hne : proj B ≠ proj b0 := ne_of_mem_erase hX
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allBlocks3_of_card3 (proj B) (hproj_card3 B hB), List.all_eq_true.mpr ?_⟩, ?_⟩
      · intro km hkm
        simp only [kStarMasks, List.mem_cons, List.not_mem_nil, or_false] at hkm
        have hhit_k : ∀ k ∈ K, k ⊆ UK → bHit1 (maskOf (proj B)) (maskOf (k.image σ.symm)) = true := fun k hk hkU => by
          apply maskOf_bHit1
          dsimp only [proj]; rw [← image_inter _ _ σ.symm.injective, card_image_of_injective _ σ.symm.injective]
          have heq : (B ∩ UK) ∩ k = B ∩ k := by ext x; simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hkU h.2⟩, h.2⟩⟩
          rw [heq]
          have h1 : 1 ≤ (B ∩ k).card := card_pos.mpr (by rw [inter_comm]; exact hKhit k hk B hB)
          have h2 : (B ∩ k).card ≤ 1 := hlin B (mem_filter.mp (hCL hB)).1 k (mem_filter.mp (hKL hk)).1 (hK_ne_C k hk B hB).symm
          omega
        rcases hkm with rfl | rfl | rfl
        · rw [← hk_masks.1]; exact hhit_k k0 hk0K subset_union_left
        · rw [← hk_masks.2.1]; exact hhit_k k1 hk1K (subset_union_left.trans subset_union_right)
        · rw [← hk_masks.2.2]; exact hhit_k k2 hk2K (subset_union_right.trans subset_union_right)
      · rw [Bool.and_eq_true, bne_iff_ne, ← hb0_mask]
        exact ⟨fun h => hne (maskOf_inj h), maskOf_bLin (hlin' (proj B) (mem_image.mpr ⟨B, hB, rfl⟩) (proj b0) (mem_image.mpr ⟨b0, hb0C, rfl⟩) hne)⟩
    have hC'L : C' ⊆ C'.filter fun b => 3 ≤ b.card := fun x hx => by
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hx; exact mem_filter.mpr ⟨hx, by rw [hproj_card3 B hB]⟩
    obtain ⟨s, hs, _⟩ := run_check6Ext_on_C C' C' hlin' hC'L hC'7 hC'free hC'no4 (proj b0) (mem_image.mpr ⟨b0, hb0C, rfl⟩)
      (c3Star.filter fun m => m != bStar0 && bLin m bStar0) [] (by rw [hb0_mask]; exact star444_ok) hpool_star
    simp at hs
  · -- SUBCASE 2b: TRIANGLE K = {4,4,4}!
    -- k0 ∩ k1 = {c0}, k1 ∩ k2 = {c2}, k2 ∩ k0 = {c1}, corners c0, c1, c2 distinct!
    -- Wait: let c0 = a ∈ k0 ∩ k1, c1 ∈ k0 ∩ k2, c2 ∈ k1 ∩ k2!
    obtain ⟨c1, hc1⟩ := hKint k0 hk0K k2 hk2K hk02
    obtain ⟨c2, hc2⟩ := hKint k1 hk1K k2 hk2K hk12
    have hc0_0 : a ∈ k0 := ha0; have hc0_1 : a ∈ k1 := ha1
    have hc1_0 : c1 ∈ k0 := (mem_inter.mp hc1).1; have hc1_2 : c1 ∈ k2 := (mem_inter.mp hc1).2
    have hc2_1 : c2 ∈ k1 := (mem_inter.mp hc2).1; have hc2_2 : c2 ∈ k2 := (mem_inter.mp hc2).2
    have h01_ne : a ≠ c1 := fun h => ha2 (h ▸ hc1_2)
    have h02_ne : a ≠ c2 := fun h => ha2 (h ▸ hc2_2)
    have h12_ne : c1 ≠ c2 := fun h => by
      have h2c : 2 ≤ (k0 ∩ k1).card := by
        have := card_le_card (insert_subset (mem_inter.mpr ⟨hc0_0, hc0_1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hc1_0, h ▸ hc2_1⟩)))
        rw [card_pair h01_ne] at this; exact this
      have := hlin k0 hk0L k1 hk1L hk01; omega
    -- Helper: given ANY labeling of the 3 blocks of K as (A0, A1, A2) with corners (w0, w1, w2)
    --   w0 ∈ A0 ∩ A1, w1 ∈ A0 ∩ A2, w2 ∈ A1 ∩ A2,
    --   side pairs (s3, s4) = A0 \ {w0, w1}, (s5, s6) = A1 \ {w0, w2}, (s7, s8) = A2 \ {w1, w2},
    --   and optional outside vertices (o9, o10) ∉ A0 ∪ A1 ∪ A2,
    --   construct σ : Fin 13 ≃ Fin 13 mapping 0..8 -> (w0, w1, w2, s3, s4, s5, s6, s7, s8) (and 9, 10 -> o9, o10)!
    let UK := k0 ∪ (k1 ∪ k2)
    have hside_disj : ∀ (A B : Block13), A ∈ K → B ∈ K → A ≠ B → ∀ x ∈ A, x ∈ B → x ∈ ({a, c1, c2} : Block13) := by
      intro A B hA hB hne x hxA hxB
      have hA_c : k0 = A ∨ k1 = A ∨ k2 = A := by rw [hKeq] at hA; simpa [eq_comm] using hA
      have hB_c : k0 = B ∨ k1 = B ∨ k2 = B := by rw [hKeq] at hB; simpa [eq_comm] using hB
      have huniq : ∀ (P Q : Block13) (w : Fin 13), P ∈ L → Q ∈ L → P ≠ Q → w ∈ P → w ∈ Q → x ∈ P → x ∈ Q → x = w := fun P Q w hPL hQL hPQ hwP hwQ hxP hxQ => by
        by_contra hxw
        have h2c : 2 ≤ (P ∩ Q).card := by
          have := card_le_card (insert_subset (mem_inter.mpr ⟨hxP, hxQ⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hwP, hwQ⟩)))
          rw [card_pair hxw] at this; exact this
        have := hlin P hPL Q hQL hPQ; omega
      rcases hA_c with rfl | rfl | rfl <;> rcases hB_c with rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [huniq k0 k1 a hk0L hk1L hk01 hc0_0 hc0_1 hxA hxB]; simp
      · rw [huniq k0 k2 c1 hk0L hk2L hk02 hc1_0 hc1_2 hxA hxB]; simp
      · rw [huniq k0 k1 a hk0L hk1L hk01 hc0_0 hc0_1 hxB hxA]; simp
      · exact absurd rfl hne
      · rw [huniq k1 k2 c2 hk1L hk2L hk12 hc2_1 hc2_2 hxA hxB]; simp
      · rw [huniq k0 k2 c1 hk0L hk2L hk02 hc1_0 hc1_2 hxB hxA]; simp
      · rw [huniq k1 k2 c2 hk1L hk2L hk12 hc2_1 hc2_2 hxB hxA]; simp
      · exact absurd rfl hne
    -- Build σ from any ordered triple (A0, A1, A2) = perm of K, corners (w0, w1, w2), ordered sides (s3,s4), (s5,s6), (s7,s8), and optional outside verts!
    have hrun_tri_case : ∀ (σ : Fin 13 ≃ Fin 13) (b0 : Block13) (hb0C : b0 ∈ C)
        (b0Mask : ℕ) (sols : List (List ℕ × List (Fin 7))),
        (∀ km ∈ kTriMasks, ∃ k ∈ K, maskOf (k.image σ.symm) = km) →
        maskOf (b0.image σ.symm) = b0Mask →
        (∀ B ∈ C.erase b0, B.card = 3) →
        check6Ext (sols.map Prod.fst) 6 [b0Mask] (c3Tri.filter fun m => m != b0Mask && bLin m b0Mask) = true →
        (∀ e ∈ sols, e ∈ allTriSols) →
        (sols ≠ [] → b0.card = 4) →
        ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
          ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
      intro σ b0 hb0C b0Mask sols hKm hb0m hall3_rest hchk hsols_in hb04_of_ne
      let pull (b : Block13) : Block13 := b.image σ.symm
      let L' := L.image pull; let C' := C.image pull
      have hpull_inj : Function.Injective pull := fun x y h => by
        dsimp only [pull] at h
        ext z; constructor <;> intro hz
        · have : σ.symm z ∈ y.image σ.symm := h ▸ mem_image.mpr ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwz⟩ := mem_image.mp this; rwa [σ.symm.injective hwz] at hw
        · have : σ.symm z ∈ x.image σ.symm := h.symm ▸ mem_image.mpr ⟨z, hz, rfl⟩
          obtain ⟨w, hw, hwz⟩ := mem_image.mp this; rwa [σ.symm.injective hwz] at hw
      have hpull_card : ∀ b : Block13, (pull b).card = b.card := fun b => card_image_of_injective b σ.symm.injective
      have hpull_inter : ∀ x y : Block13, pull (x ∩ y) = pull x ∩ pull y := fun x y => image_inter x y σ.symm.injective
      have hlin' : ∀ x ∈ L', ∀ y ∈ L', x ≠ y → (x ∩ y).card ≤ 1 := fun x hx y hy hne => by
        obtain ⟨x0, hx0, rfl⟩ := mem_image.mp hx; obtain ⟨y0, hy0, rfl⟩ := mem_image.mp hy
        rw [← hpull_inter, hpull_card]; exact hlin x0 hx0 y0 hy0 (fun h => hne (congrArg pull h))
      have hC'L : C' ⊆ L'.filter fun b => 3 ≤ b.card := fun x hx => by
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_image.mpr ⟨B, (mem_filter.mp (hCL hB)).1, rfl⟩, by rw [hpull_card]; exact (mem_filter.mp (hCL hB)).2⟩
      have hC'7 : C'.card = 7 := by rw [card_image_of_injective _ hpull_inj, hC7]
      have hC'free : Ind3Free C' := fun x hx y hy z hz hxy hxz hyz d1 d2 d3 => by
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hx; obtain ⟨B, hB, rfl⟩ := mem_image.mp hy; obtain ⟨D, hD, rfl⟩ := mem_image.mp hz
        have hd : ∀ P Q : Block13, Disjoint (pull P) (pull Q) → Disjoint P Q := fun P Q h =>
          disjoint_left.mpr fun w hw1 hw2 => disjoint_left.mp h (mem_image.mpr ⟨w, hw1, rfl⟩) (mem_image.mpr ⟨w, hw2, rfl⟩)
        exact hCfree A hA B hB D hD (fun h => hxy (congrArg pull h)) (fun h => hxz (congrArg pull h))
          (fun h => hyz (congrArg pull h)) (hd _ _ d1) (hd _ _ d2) (hd _ _ d3)
      have hC'no4 : ¬ HasClique C' 4 := fun ⟨Q', hQ'C, hQ'4, hQ'int⟩ => by
        let Q := C.filter fun B => pull B ∈ Q'
        have hQimg : Q.image pull = Q' := by
          ext x; simp only [Q, mem_image, mem_filter]
          exact ⟨by rintro ⟨B, ⟨_, h⟩, rfl⟩; exact h, fun hx => by obtain ⟨B, hB, rfl⟩ := mem_image.mp (hQ'C hx); exact ⟨B, ⟨hB, hx⟩, rfl⟩⟩
        have hQ4 : Q.card = 4 := by have := card_image_of_injective Q hpull_inj; rw [hQimg, hQ'4] at this; exact this.symm
        refine hCno4 ⟨Q, filter_subset _ C, hQ4, fun A hA B hB hne => ?_⟩
        obtain ⟨w, hw⟩ := hQ'int (pull A) (mem_filter.mp hA).2 (pull B) (mem_filter.mp hB).2 (fun h => hne (hpull_inj h))
        rw [← hpull_inter] at hw; obtain ⟨z, hz, _⟩ := mem_image.mp hw; exact ⟨z, hz⟩
      have hpool_mem : ∀ X ∈ C'.erase (pull b0), maskOf X ∈ c3Tri.filter fun m => m != b0Mask && bLin m b0Mask := by
        intro X hX
        obtain ⟨B, hB, rfl⟩ := mem_image.mp (mem_of_mem_erase hX)
        have hne : B ≠ b0 := fun h => ne_of_mem_erase hX (congrArg pull h)
        have hB3 : (pull B).card = 3 := by rw [hpull_card]; exact hall3_rest B (mem_erase.mpr ⟨hne, hB⟩)
        refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mem_allBlocks3_of_card3 (pull B) hB3, List.all_eq_true.mpr ?_⟩, ?_⟩
        · intro km hkm; obtain ⟨k, hk, hkm_eq⟩ := hKm km hkm; rw [← hkm_eq]
          apply maskOf_bHit1; rw [← hpull_inter, hpull_card]
          have h1 : 1 ≤ (B ∩ k).card := card_pos.mpr (by rw [inter_comm]; exact hKhit k hk B hB)
          have h2 : (B ∩ k).card ≤ 1 := hlin B (mem_filter.mp (hCL hB)).1 k (mem_filter.mp (hKL hk)).1 (hK_ne_C k hk B hB).symm
          omega
        · rw [Bool.and_eq_true, bne_iff_ne, ← hb0m]
          exact ⟨fun h => hne (hpull_inj (maskOf_inj h)),
            maskOf_bLin (by rw [← hpull_inter, hpull_card]; exact hlin B (mem_filter.mp (hCL hB)).1 b0 (mem_filter.mp (hCL hb0C)).1 hne)⟩
      obtain ⟨s, hs_map, hall_C'⟩ := run_check6Ext_on_C L' C' hlin' hC'L hC'7 hC'free hC'no4 (pull b0)
        (mem_image.mpr ⟨b0, hb0C, rfl⟩) (c3Tri.filter fun m => m != b0Mask && bLin m b0Mask) (sols.map Prod.fst)
        (by rw [hb0m]; exact hchk) hpool_mem
      obtain ⟨entry, hentry_sols, rfl⟩ := List.mem_map.mp hs_map
      have hsols_ne : sols ≠ [] := fun h => by rw [h] at hentry_sols; simp at hentry_sols
      have hb04 : b0.card = 4 := hb04_of_ne hsols_ne
      -- Since C'.image maskOf ⊆ entry.1.toFinset and both have card 7, they are equal!
      have hentry_in := hsols_in entry hentry_sols
      have he1_card7 : entry.1.toFinset.card = 7 := by
        have hall : allTriSols.all (fun e => e.1.toFinset.card == 7) = true := by decide
        exact beq_iff_eq.mp (List.all_eq_true.mp hall entry hentry_in)
      have hC'img_eq : C'.image maskOf = entry.1.toFinset := by
        refine eq_of_subset_of_card_le (fun m hm => ?_) (by rw [card_image_of_injOn (fun a _ b _ h => maskOf_inj h), hC'7, he1_card7])
        obtain ⟨X, hX, rfl⟩ := mem_image.mp hm; exact List.mem_toFinset.mpr (hall_C' X hX)
      apply transport_7col (L.filter fun b => 3 ≤ b.card) (L'.filter fun b => 3 ≤ b.card) σ
        (fun b hb => mem_filter.mpr ⟨mem_image.mpr ⟨b, (mem_filter.mp hb).1, rfl⟩,
          by rw [hpull_card]; exact (mem_filter.mp hb).2⟩)
      have hL'3_le13 : (L'.filter fun b => 3 ≤ b.card).card ≤ 13 := by
        have heq : L'.filter (fun b => 3 ≤ b.card) = (L.filter fun b => 3 ≤ b.card).image pull := by
          ext b; simp only [L', mem_filter, mem_image]
          exact ⟨by rintro ⟨⟨x, hx, rfl⟩, h3⟩; exact ⟨x, ⟨hx, by rwa [hpull_card] at h3⟩, rfl⟩,
                 by rintro ⟨x, ⟨hx, h3⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [hpull_card]⟩⟩
        rw [heq, card_image_of_injective _ hpull_inj]; exact hL3_le13
      have hb4' : ∀ b ∈ L', b.card ≤ 4 := fun b hb => by obtain ⟨x, hx, rfl⟩ := mem_image.mp hb; rw [hpull_card]; exact hb4 x hx
      have hn4' : (L'.filter fun b => b.card = 4).card ≤ 4 := by
        have heq : L'.filter (fun b => b.card = 4) = (L.filter fun b => b.card = 4).image pull := by
          ext b; simp only [L', mem_filter, mem_image]
          exact ⟨by rintro ⟨⟨x, hx, rfl⟩, h4⟩; exact ⟨x, ⟨hx, by rwa [hpull_card] at h4⟩, rfl⟩,
                 by rintro ⟨x, ⟨hx, h4⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [hpull_card]⟩⟩
        rw [heq, card_image_of_injective _ hpull_inj]; exact hn4
      refine tri_sol_7col L' hlin' hL'3_le13 hb4' hn4' entry hentry_in ?_ ?_ ?_
      · intro km hkm; obtain ⟨k, hk, hkm_eq⟩ := hKm km hkm
        exact ⟨pull k, mem_filter.mpr ⟨mem_image.mpr ⟨k, (mem_filter.mp (hKL hk)).1, rfl⟩,
          by rw [hpull_card]; exact (mem_filter.mp (hKL hk)).2⟩, hkm_eq⟩
      · intro cm hcm
        obtain ⟨X, hX, hXm⟩ := mem_image.mp (hC'img_eq.symm ▸ List.mem_toFinset.mpr hcm)
        exact ⟨X, hC'L hX, hXm⟩
      · -- The 4 four-blocks {pull k0, pull k1, pull k2, pull b0} are in L' and match kTriMasks || entry.1!
        have hsub4 : (insert (pull b0) (K.image pull)) ⊆
            L'.filter fun b => b.card = 4 ∧ (kTriMasks.contains (maskOf b) || entry.1.contains (maskOf b)) := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hxK
          · refine mem_filter.mpr ⟨mem_image.mpr ⟨b0, (mem_filter.mp (hCL hb0C)).1, rfl⟩, by rw [hpull_card]; exact hb04, ?_⟩
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            exact Or.inr (hall_C' (pull b0) (mem_image.mpr ⟨b0, hb0C, rfl⟩))
          · obtain ⟨k, hk, rfl⟩ := mem_image.mp hxK
            refine mem_filter.mpr ⟨mem_image.mpr ⟨k, (mem_filter.mp (hKL hk)).1, rfl⟩, by rw [hpull_card]; exact hKall4 k hk, ?_⟩
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
            left
            -- Every k ∈ K has maskOf (pull k) ∈ kTriMasks since K.image (maskOf ∘ pull) = kTriMasks.toFinset!
            have hKimg_sub : kTriMasks.toFinset ⊆ (K.image pull).image maskOf := fun km hkm => by
              obtain ⟨k', hk', hkm'⟩ := hKm km (List.mem_toFinset.mp hkm)
              exact mem_image.mpr ⟨pull k', mem_image.mpr ⟨k', hk', rfl⟩, hkm'⟩
            have hKimg_eq : kTriMasks.toFinset = (K.image pull).image maskOf := eq_of_subset_of_card_le hKimg_sub (by
              rw [card_image_of_injOn (fun x _ y _ h => maskOf_inj h), card_image_of_injective _ hpull_inj, hK3]; decide)
            exact List.mem_toFinset.mp (hKimg_eq.symm ▸ mem_image.mpr ⟨pull k, mem_image.mpr ⟨k, hk, rfl⟩, rfl⟩)
        have hnot_b0 : pull b0 ∉ K.image pull := fun h => by
          obtain ⟨k, hk, heq⟩ := mem_image.mp h; exact hK_ne_C k hk b0 hb0C (hpull_inj heq)
        have hge4 : 4 ≤ (L'.filter fun b => b.card = 4 ∧ (kTriMasks.contains (maskOf b) || entry.1.contains (maskOf b))).card := by
          have := card_le_card hsub4; rw [card_insert_of_notMem hnot_b0, card_image_of_injective _ hpull_inj, hK3] at this; exact this
        have hle4 : (L'.filter fun b => b.card = 4 ∧ (kTriMasks.contains (maskOf b) || entry.1.contains (maskOf b))).card ≤ 4 :=
          (card_le_card fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.1⟩).trans hn4'
        omega
    -- Helper: normalize any ordered triangle (A0, A1, A2) (perm of K) with corners w0 ∈ A0∩A1, w1 ∈ A0∩A2, w2 ∈ A1∩A2,
    -- side pairs (s3,s4) of A0, (s5,s6) of A1, (s7,s8) of A2, plus 0, 1, or 2 distinct outside vertices!
    have hmk_tri_perm : ∀ (A0 A1 A2 : Block13) (w0 w1 w2 s3 s4 s5 s6 s7 s8 : Fin 13),
        ({A0, A1, A2} : Finset Block13) = K →
        A0 = {w0, w1, s3, s4} → A1 = {w0, w2, s5, s6} → A2 = {w1, w2, s7, s8} →
        ({w0, w1, w2, s3, s4, s5, s6, s7, s8} : Block13).card = 9 →
        ∀ (outs : List (Fin 13)), outs.Nodup → ∀ (hlen : outs.length ≤ 2),
          (∀ o ∈ outs, o ∉ ({w0, w1, w2, s3, s4, s5, s6, s7, s8} : Block13)) →
          ∃ σ : Fin 13 ≃ Fin 13,
            (σ.symm w0 = 0 ∧ σ.symm w1 = 1 ∧ σ.symm w2 = 2 ∧
             σ.symm s3 = 3 ∧ σ.symm s4 = 4 ∧ σ.symm s5 = 5 ∧ σ.symm s6 = 6 ∧ σ.symm s7 = 7 ∧ σ.symm s8 = 8) ∧
            (∀ (j : Fin outs.length), σ.symm outs[j.1] = ⟨9 + j.1, by have := j.2; omega⟩) ∧
            (∀ km ∈ kTriMasks, ∃ k ∈ K, maskOf (k.image σ.symm) = km) := by
      intro A0 A1 A2 w0 w1 w2 s3 s4 s5 s6 s7 s8 hK3eq hA0 hA1 hA2 h9card outs hnd hlen hout
      let v9list : List (Fin 13) := [w0, w1, w2, s3, s4, s5, s6, s7, s8]
      have hv9_nd : v9list.Nodup := by
        apply list_nodup_of_toFinset_card
        have heq : v9list.toFinset = {w0, w1, w2, s3, s4, s5, s6, s7, s8} := by ext x; simp [v9list]
        rw [heq, h9card]; rfl
      let vlist := v9list ++ outs
      have hv_nd : vlist.Nodup := List.nodup_append.mpr ⟨hv9_nd, hnd, fun x hx1 y hy2 heq => by
        subst heq; exact hout x hy2 (by simp [v9list] at hx1; simpa using hx1)⟩
      have hv_len : vlist.length = 9 + outs.length := by simp [vlist, v9list]; omega
      let vf : Fin vlist.length → Fin 13 := fun i => vlist[i.1]
      have hvf_inj : Function.Injective vf := fun i j h => Fin.ext ((List.Nodup.getElem_inj_iff hv_nd).mp h)
      obtain ⟨σ, hσ⟩ := exists_perm_of_inj (by omega : vlist.length ≤ 13) vf hvf_inj
      have hσ_get : ∀ (idx : ℕ) (hidx : idx < vlist.length), σ.symm vlist[idx] = ⟨idx, by omega⟩ := fun idx hidx => by
        apply σ.injective; rw [σ.apply_symm_apply]; exact (hσ ⟨idx, hidx⟩).symm
      have hσ0 : σ.symm w0 = 0 := hσ_get 0 (by omega)
      have hσ1 : σ.symm w1 = 1 := hσ_get 1 (by omega)
      have hσ2 : σ.symm w2 = 2 := hσ_get 2 (by omega)
      have hσ3 : σ.symm s3 = 3 := hσ_get 3 (by omega)
      have hσ4 : σ.symm s4 = 4 := hσ_get 4 (by omega)
      have hσ5 : σ.symm s5 = 5 := hσ_get 5 (by omega)
      have hσ6 : σ.symm s6 = 6 := hσ_get 6 (by omega)
      have hσ7 : σ.symm s7 = 7 := hσ_get 7 (by omega)
      have hσ8 : σ.symm s8 = 8 := hσ_get 8 (by omega)
      refine ⟨σ, ⟨hσ0, hσ1, hσ2, hσ3, hσ4, hσ5, hσ6, hσ7, hσ8⟩, ?_, ?_⟩
      · intro j
        have hg := hσ_get (9 + j.1) (by omega)
        have heq_el : vlist[9 + j.1]'(by omega) = outs[j.1] := by
          dsimp only [vlist]; rw [List.getElem_append_right (by simp [v9list])]; simp [v9list]
        rwa [heq_el] at hg
      · intro km hkm
        simp only [kTriMasks, List.mem_cons, List.not_mem_nil, or_false] at hkm
        rcases hkm with rfl | rfl | rfl
        · refine ⟨A0, hK3eq ▸ by simp, ?_⟩
          rw [hA0]; simp only [image_insert, image_singleton, hσ0, hσ1, hσ3, hσ4]; rw [maskOf_mk4]; rfl
        · refine ⟨A1, hK3eq ▸ by simp, ?_⟩
          rw [hA1]; simp only [image_insert, image_singleton, hσ0, hσ2, hσ5, hσ6]; rw [maskOf_mk4]; rfl
        · refine ⟨A2, hK3eq ▸ by simp, ?_⟩
          rw [hA2]; simp only [image_insert, image_singleton, hσ1, hσ2, hσ7, hσ8]; rw [maskOf_mk4]; rfl
    -- Extract the 6 side vertices of k0, k1, k2 and show all 9 vertices of UK are distinct!
    obtain ⟨p3, p4, hp34, hk0_s⟩ := card_eq_two.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨h01_ne.symm, hc1_0⟩), card_erase_of_mem hc0_0, hk0_4] : ((k0.erase a).erase c1).card = 2)
    obtain ⟨q5, q6, hq56, hk1_s⟩ := card_eq_two.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨h02_ne.symm, hc2_1⟩), card_erase_of_mem hc0_1, hk1_4] : ((k1.erase a).erase c2).card = 2)
    obtain ⟨r7, r8, hr78, hk2_s⟩ := card_eq_two.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨h12_ne.symm, hc2_2⟩), card_erase_of_mem hc1_2, hk2_4] : ((k2.erase c1).erase c2).card = 2)
    have hk0_eq : k0 = {a, c1, p3, p4} := by
      ext x; by_cases h1 : x = a; · simp [h1, hc0_0]
      by_cases h2 : x = c1; · simp [h1, h2, hc1_0]
      have : x ∈ k0 ↔ x ∈ (k0.erase a).erase c1 := by simp [h1, h2]
      rw [this, hk0_s]; simp [h1, h2]
    have hk1_eq : k1 = {a, c2, q5, q6} := by
      ext x; by_cases h1 : x = a; · simp [h1, hc0_1]
      by_cases h2 : x = c2; · simp [h1, h2, hc2_1]
      have : x ∈ k1 ↔ x ∈ (k1.erase a).erase c2 := by simp [h1, h2]
      rw [this, hk1_s]; simp [h1, h2]
    have hk2_eq : k2 = {c1, c2, r7, r8} := by
      ext x; by_cases h1 : x = c1; · simp [h1, hc1_2]
      by_cases h2 : x = c2; · simp [h1, h2, hc2_2]
      have : x ∈ k2 ↔ x ∈ (k2.erase c1).erase c2 := by simp [h1, h2]
      rw [this, hk2_s]; simp [h1, h2]
    have hUK_eq9 : UK = {a, c1, c2, p3, p4, q5, q6, r7, r8} := by
      ext x; simp only [UK, hk0_eq, hk1_eq, hk2_eq, mem_union, mem_insert, mem_singleton]
      exact ⟨by rintro ((rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
    have hUK_card9 : UK.card = 9 := by
      have h01_u : (k0 ∪ k1).card = 7 := by
        have h1 := card_union_add_card_inter k0 k1
        have h2 : (k0 ∩ k1).card = 1 := le_antisymm (hlin k0 hk0L k1 hk1L hk01) (card_pos.mpr ⟨a, mem_inter.mpr ⟨hc0_0, hc0_1⟩⟩)
        omega
      have h2_int : ((k0 ∪ k1) ∩ k2).card = 2 := by
        have heq : (k0 ∪ k1) ∩ k2 = {c1, c2} := by
          ext x; simp only [mem_inter, mem_union, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h0 | h1, h2⟩
            · have hm := hside_disj k0 k2 hk0K hk2K hk02 x h0 h2
              rcases mem_insert.mp hm with rfl | hm'; · exact absurd h2 ha2
              simpa using hm'
            · have hm := hside_disj k1 k2 hk1K hk2K hk12 x h1 h2
              rcases mem_insert.mp hm with rfl | hm'; · exact absurd h2 ha2
              simpa using hm'
          · rintro (rfl | rfl); exact ⟨Or.inl hc1_0, hc1_2⟩; exact ⟨Or.inr hc2_1, hc2_2⟩
        rw [heq, card_pair h12_ne]
      have h1 := card_union_add_card_inter (k0 ∪ k1) k2
      have hassoc : (k0 ∪ k1) ∪ k2 = UK := by ext x; simp [UK, or_assoc]
      rw [hassoc, h01_u, h2_int, hk2_4] at h1; omega
    -- Helper: ANY block B ∈ C hits each of k0, k1, k2 in 1 pt, so EITHER
    --   (1) B contains a corner (w0 ∈ A0∩A1), a side vertex s7 ∈ A2\{w1,w2}, and (B.card - 2) outside verts (∉ UK), OR
    --   (2) B avoids all 3 corners, hits 1 side vertex of EACH of k0, k1, k2, and (B.card - 3) outside verts (∉ UK)!
    have hclassify_B : ∀ B ∈ C,
        (∃ (A0 A1 A2 : Block13) (w0 w1 w2 s3 s4 s5 s6 s7 s8 : Fin 13),
          ({A0, A1, A2} : Finset Block13) = K ∧
          A0 = {w0, w1, s3, s4} ∧ A1 = {w0, w2, s5, s6} ∧ A2 = {w1, w2, s7, s8} ∧
          ({w0, w1, w2, s3, s4, s5, s6, s7, s8} : Block13) = UK ∧
          w0 ∈ B ∧ s7 ∈ B ∧ B ∩ UK = {w0, s7}) ∨
        (∃ (s3 s4 s5 s6 s7 s8 : Fin 13),
          k0 = {a, c1, s3, s4} ∧ k1 = {a, c2, s5, s6} ∧ k2 = {c1, c2, s7, s8} ∧
          ({a, c1, c2, s3, s4, s5, s6, s7, s8} : Block13) = UK ∧
          s3 ∈ B ∧ s5 ∈ B ∧ s7 ∈ B ∧ B ∩ UK = {s3, s5, s7}) := by
      intro B hBC
      have hBL := (mem_filter.mp (hCL hBC)).1
      have hB_hit1 : ∀ k ∈ K, (B ∩ k).card = 1 := fun k hk => le_antisymm
        (hlin B hBL k (mem_filter.mp (hKL hk)).1 (hK_ne_C k hk B hBC).symm)
        (card_pos.mpr (by rw [inter_comm]; exact hKhit k hk B hBC))
      have hcorner_case : ∀ (A0 A1 A2 : Block13) (w0 w1 w2 s3 s4 s5 s6 t7 t8 : Fin 13),
          ({A0, A1, A2} : Finset Block13) = K →
          A0 = {w0, w1, s3, s4} → A1 = {w0, w2, s5, s6} → A2 = {w1, w2, t7, t8} →
          ({w0, w1, w2, s3, s4, s5, s6, t7, t8} : Block13) = UK →
          w0 ∈ B →
          ∃ (s7 s8 : Fin 13), A2 = {w1, w2, s7, s8} ∧
            ({w0, w1, w2, s3, s4, s5, s6, s7, s8} : Block13) = UK ∧
            w0 ∈ B ∧ s7 ∈ B ∧ B ∩ UK = {w0, s7} := by
        intro A0 A1 A2 w0 w1 w2 s3 s4 s5 s6 t7 t8 hKe hA0 hA1 hA2 hU9 hw0B
        have hA0K : A0 ∈ K := hKe ▸ by simp
        have hA1K : A1 ∈ K := hKe ▸ by simp
        have hA2K : A2 ∈ K := hKe ▸ by simp
        have hBA0 : B ∩ A0 = {w0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw0B, hA0 ▸ by simp⟩))
          (by rw [card_singleton, hB_hit1 A0 hA0K])).symm
        have hBA1 : B ∩ A1 = {w0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw0B, hA1 ▸ by simp⟩))
          (by rw [card_singleton, hB_hit1 A1 hA1K])).symm
        obtain ⟨z, hz⟩ := hKhit A2 hA2K B hBC
        have hz2 := (mem_inter.mp hz).1; have hzB := (mem_inter.mp hz).2
        have hBA2 : B ∩ A2 = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzB, hz2⟩))
          (by rw [card_singleton, hB_hit1 A2 hA2K])).symm
        have hUK_A : UK = A0 ∪ (A1 ∪ A2) := by
          rw [← hU9, hA0, hA1, hA2]; ext x; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp,
                 by rintro ((rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)) <;> simp⟩
        have hBUK : B ∩ UK = {w0, z} := by
          rw [hUK_A, inter_union_distrib_left, inter_union_distrib_left, hBA0, hBA1, hBA2]; ext x; simp
        have hv9_nd : ([w0, w1, w2, s3, s4, s5, s6, t7, t8] : List (Fin 13)).Nodup := by
          apply list_nodup_of_toFinset_card
          have heq : ([w0, w1, w2, s3, s4, s5, s6, t7, t8] : List (Fin 13)).toFinset = {w0, w1, w2, s3, s4, s5, s6, t7, t8} := by ext q; simp
          rw [heq, hU9, hUK_card9]; rfl
        have hw01 : w0 ≠ w1 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.1.1
        have hw02 : w0 ≠ w2 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.1.2.1
        have hzn1 : z ≠ w1 := fun h => by
          have hm : w1 ∈ B ∩ A0 := mem_inter.mpr ⟨h ▸ hzB, hA0 ▸ by simp⟩
          rw [hBA0, mem_singleton] at hm; exact hw01 hm.symm
        have hzn2 : z ≠ w2 := fun h => by
          have hm : w2 ∈ B ∩ A1 := mem_inter.mpr ⟨h ▸ hzB, hA1 ▸ by simp⟩
          rw [hBA1, mem_singleton] at hm; exact hw02 hm.symm
        rw [hA2] at hz2; simp only [mem_insert, mem_singleton] at hz2
        rcases hz2 with h | h | h | h
        · exact absurd h hzn1
        · exact absurd h hzn2
        · rw [h] at hzB hBUK; exact ⟨t7, t8, hA2, hU9, hw0B, hzB, hBUK⟩
        · rw [h] at hzB hBUK; refine ⟨t8, t7, ?_, ?_, hw0B, hzB, hBUK⟩
          · rw [hA2]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
          · rw [← hU9]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
      by_cases haB : a ∈ B
      · left
        obtain ⟨s7, s8, hA2, hU9, hw0, hs7, hBUK⟩ := hcorner_case k0 k1 k2 a c1 c2 p3 p4 q5 q6 r7 r8 hKeq.symm hk0_eq hk1_eq hk2_eq hUK_eq9.symm haB
        exact ⟨k0, k1, k2, a, c1, c2, p3, p4, q5, q6, s7, s8, hKeq.symm, hk0_eq, hk1_eq, hA2, hU9, hw0, hs7, hBUK⟩
      · by_cases hc1B : c1 ∈ B
        · left
          have hKe' : ({k0, k2, k1} : Finset Block13) = K := by rw [hKeq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
          have hk0' : k0 = {c1, a, p3, p4} := by rw [hk0_eq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
          have hU9' : ({c1, a, c2, p3, p4, r7, r8, q5, q6} : Block13) = UK := by rw [hUK_eq9]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
          obtain ⟨s7, s8, hA2, hU9, hw0, hs7, hBUK⟩ := hcorner_case k0 k2 k1 c1 a c2 p3 p4 r7 r8 q5 q6 hKe' hk0' hk2_eq hk1_eq hU9' hc1B
          exact ⟨k0, k2, k1, c1, a, c2, p3, p4, r7, r8, s7, s8, hKe', hk0', hk2_eq, hA2, hU9, hw0, hs7, hBUK⟩
        · by_cases hc2B : c2 ∈ B
          · left
            have hKe' : ({k1, k2, k0} : Finset Block13) = K := by rw [hKeq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
            have hk1' : k1 = {c2, a, q5, q6} := by rw [hk1_eq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
            have hk2' : k2 = {c2, c1, r7, r8} := by rw [hk2_eq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
            have hU9' : ({c2, a, c1, q5, q6, r7, r8, p3, p4} : Block13) = UK := by rw [hUK_eq9]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
            obtain ⟨s7, s8, hA2, hU9, hw0, hs7, hBUK⟩ := hcorner_case k1 k2 k0 c2 a c1 q5 q6 r7 r8 p3 p4 hKe' hk1' hk2' hk0_eq hU9' hc2B
            exact ⟨k1, k2, k0, c2, a, c1, q5, q6, r7, r8, s7, s8, hKe', hk1', hk2', hA2, hU9, hw0, hs7, hBUK⟩
          · -- B avoids all 3 corners {a, c1, c2}!
            right
            obtain ⟨z0, hz0⟩ := hKhit k0 hk0K B hBC
            obtain ⟨z1, hz1⟩ := hKhit k1 hk1K B hBC
            obtain ⟨z2, hz2⟩ := hKhit k2 hk2K B hBC
            have hz0k := (mem_inter.mp hz0).1; have hz0B := (mem_inter.mp hz0).2
            have hz1k := (mem_inter.mp hz1).1; have hz1B := (mem_inter.mp hz1).2
            have hz2k := (mem_inter.mp hz2).1; have hz2B := (mem_inter.mp hz2).2
            have hBk0 : B ∩ k0 = {z0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz0B, hz0k⟩)) (by rw [card_singleton, hB_hit1 k0 hk0K])).symm
            have hBk1 : B ∩ k1 = {z1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz1B, hz1k⟩)) (by rw [card_singleton, hB_hit1 k1 hk1K])).symm
            have hBk2 : B ∩ k2 = {z2} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz2B, hz2k⟩)) (by rw [card_singleton, hB_hit1 k2 hk2K])).symm
            have hBUK : B ∩ UK = {z0, z1, z2} := by
              dsimp only [UK]; rw [inter_union_distrib_left, inter_union_distrib_left, hBk0, hBk1, hBk2]; ext q; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
            have hopt0 : (z0 = p3 ∧ k0 = {a, c1, p3, p4}) ∨ (z0 = p4 ∧ k0 = {a, c1, p4, p3}) := by
              rw [hk0_eq] at hz0k; simp only [mem_insert, mem_singleton] at hz0k
              rcases hz0k with rfl | rfl | rfl | rfl
              · exact absurd hz0B haB
              · exact absurd hz0B hc1B
              · exact Or.inl ⟨rfl, hk0_eq⟩
              · exact Or.inr ⟨rfl, by rw [hk0_eq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩⟩
            have hopt1 : (z1 = q5 ∧ k1 = {a, c2, q5, q6}) ∨ (z1 = q6 ∧ k1 = {a, c2, q6, q5}) := by
              rw [hk1_eq] at hz1k; simp only [mem_insert, mem_singleton] at hz1k
              rcases hz1k with rfl | rfl | rfl | rfl
              · exact absurd hz1B haB
              · exact absurd hz1B hc2B
              · exact Or.inl ⟨rfl, hk1_eq⟩
              · exact Or.inr ⟨rfl, by rw [hk1_eq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩⟩
            have hopt2 : (z2 = r7 ∧ k2 = {c1, c2, r7, r8}) ∨ (z2 = r8 ∧ k2 = {c1, c2, r8, r7}) := by
              rw [hk2_eq] at hz2k; simp only [mem_insert, mem_singleton] at hz2k
              rcases hz2k with rfl | rfl | rfl | rfl
              · exact absurd hz2B hc1B
              · exact absurd hz2B hc2B
              · exact Or.inl ⟨rfl, hk2_eq⟩
              · exact Or.inr ⟨rfl, by rw [hk2_eq]; ext q; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩⟩
            have hUK_perm : ∀ x3 x4 x5 x6 x7 x8,
                (x3 = p3 ∧ x4 = p4 ∨ x3 = p4 ∧ x4 = p3) →
                (x5 = q5 ∧ x6 = q6 ∨ x5 = q6 ∧ x6 = q5) →
                (x7 = r7 ∧ x8 = r8 ∨ x7 = r8 ∧ x8 = r7) →
                ({a, c1, c2, x3, x4, x5, x6, x7, x8} : Block13) = UK := fun x3 x4 x5 x6 x7 x8 e0 e1 e2 => by
              rw [hUK_eq9]; ext q; simp only [mem_insert, mem_singleton]
              rcases e0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              all_goals exact ⟨by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp⟩
            rcases hopt0 with ⟨hz0e, h0⟩ | ⟨hz0e, h0⟩ <;> rcases hopt1 with ⟨hz1e, h1⟩ | ⟨hz1e, h1⟩ <;> rcases hopt2 with ⟨hz2e, h2⟩ | ⟨hz2e, h2⟩ <;> rw [hz0e] at hz0B hBUK <;> rw [hz1e] at hz1B hBUK <;> rw [hz2e] at hz2B hBUK
            · exact ⟨p3, p4, q5, q6, r7, r8, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
            · exact ⟨p3, p4, q5, q6, r8, r7, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
            · exact ⟨p3, p4, q6, q5, r7, r8, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
            · exact ⟨p3, p4, q6, q5, r8, r7, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
            · exact ⟨p4, p3, q5, q6, r7, r8, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
            · exact ⟨p4, p3, q5, q6, r8, r7, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
            · exact ⟨p4, p3, q6, q5, r7, r8, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
            · exact ⟨p4, p3, q6, q5, r8, r7, h0, h1, h2, hUK_perm _ _ _ _ _ _ (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩), hz0B, hz1B, hz2B, hBUK⟩
    -- NOW dispatch on C4.card = 0 (all 7 blocks of C are 3-blocks!) vs C4.card = 1 (unique 4-block b4 ∈ C)!
    by_cases hC4_0 : C4.card = 0
    · have hall3 : ∀ B ∈ C, B.card = 3 := fun B hBC => by
        have hge := (mem_filter.mp (hCL hBC)).2; have hle := hb4 B (mem_filter.mp (hCL hBC)).1
        have hne4 : B.card ≠ 4 := fun h4 => by have : 0 < C4.card := card_pos.mpr ⟨B, mem_filter.mpr ⟨hBC, h4⟩⟩; omega
        omega
      obtain ⟨b0, hb0C⟩ := card_pos.mp (by omega : 0 < C.card)
      have hb0_3 : b0.card = 3 := hall3 b0 hb0C
      rcases hclassify_B b0 hb0C with ⟨A0, A1, A2, w0, w1, w2, s3, s4, s5, s6, s7, s8, hKe, hA0, hA1, hA2, hU9, hw0, hs7, hBUK⟩ |
          ⟨s3, s4, s5, s6, s7, s8, hA0, hA1, hA2, hU9, hs3, hs5, hs7, hBUK⟩
      · have hv9_nd : ([w0, w1, w2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).Nodup := by
          apply list_nodup_of_toFinset_card
          have heq : ([w0, w1, w2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).toFinset = {w0, w1, w2, s3, s4, s5, s6, s7, s8} := by ext q; simp
          rw [heq, hU9, hUK_card9]; rfl
        have hw0_ne_s7 : w0 ≠ s7 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.1.2.2.2.2.2.2.1
        have hout_c : (b0 \ UK).card = 1 := by
          have h1 := card_sdiff_add_card_inter b0 UK; rw [hBUK, card_pair hw0_ne_s7, hb0_3] at h1; omega
        obtain ⟨o9, ho9eq⟩ := card_eq_one.mp hout_c
        have ho9m : o9 ∈ b0 \ UK := ho9eq ▸ mem_singleton_self o9
        have hb0_eq : b0 = {w0, s7, o9} := by
          have h1 := sdiff_union_inter b0 UK; rw [ho9eq, hBUK] at h1; rw [← h1]; ext q; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl) <;> simp⟩
        obtain ⟨σ, hσ9, hσo, hKm⟩ := hmk_tri_perm A0 A1 A2 w0 w1 w2 s3 s4 s5 s6 s7 s8 hKe hA0 hA1 hA2 (hU9 ▸ hUK_card9)
          [o9] (by simp) (by simp) (fun o ho => by rw [List.mem_singleton.mp ho, hU9]; exact (mem_sdiff.mp ho9m).2)
        have hσo9 : σ.symm o9 = 9 := hσo ⟨0, by simp⟩
        exact hrun_tri_case σ b0 hb0C bTri3b [] hKm
          (by rw [hb0_eq]; simp only [image_insert, image_singleton, hσ9.1, hσ9.2.2.2.2.2.2.2.1, hσo9]; rw [maskOf_mk3]; rfl)
          (fun B hB => hall3 B (mem_of_mem_erase hB)) tri444_3b_ok (by simp) (fun h => absurd rfl h)
      · have hv9_nd : ([a, c1, c2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).Nodup := by
          apply list_nodup_of_toFinset_card
          have heq : ([a, c1, c2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).toFinset = {a, c1, c2, s3, s4, s5, s6, s7, s8} := by ext q; simp
          rw [heq, hU9, hUK_card9]; rfl
        have hne35 : s3 ≠ s5 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.2.2.2.1.2.1
        have hne37 : s3 ≠ s7 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.2.2.2.1.2.2.2.1
        have hne57 : s5 ≠ s7 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.2.2.2.2.2.1.2.1
        have hb0_eq : b0 = {s3, s5, s7} :=
          (eq_of_subset_of_card_le (insert_subset hs3 (insert_subset hs5 (singleton_subset_iff.mpr hs7)))
            (by rw [card_insert_of_notMem (by simp [hne35, hne37]), card_pair hne57, hb0_3])).symm
        obtain ⟨σ, hσ9, _, hKm⟩ := hmk_tri_perm k0 k1 k2 a c1 c2 s3 s4 s5 s6 s7 s8 hKeq.symm hA0 hA1 hA2 (hU9 ▸ hUK_card9)
          [] (by simp) (by simp) (by simp)
        exact hrun_tri_case σ b0 hb0C bTri3a [] hKm
          (by rw [hb0_eq]; simp only [image_insert, image_singleton, hσ9.2.2.2.1, hσ9.2.2.2.2.2.1, hσ9.2.2.2.2.2.2.2.1]; rw [maskOf_mk3]; rfl)
          (fun B hB => hall3 B (mem_of_mem_erase hB)) tri444_3a_ok (by simp) (fun h => absurd rfl h)
    · have hC4_1 : C4.card = 1 := by omega
      obtain ⟨b4, hb4eq⟩ := card_eq_one.mp hC4_1
      have hb4m : b4 ∈ C4 := hb4eq ▸ mem_singleton_self b4
      have hb4C : b4 ∈ C := (mem_filter.mp hb4m).1
      have hb4_4 : b4.card = 4 := (mem_filter.mp hb4m).2
      have hall3_rest : ∀ B ∈ C.erase b4, B.card = 3 := fun B hB => by
        have hBC := mem_of_mem_erase hB; have hne := ne_of_mem_erase hB
        have hge := (mem_filter.mp (hCL hBC)).2; have hle := hb4 B (mem_filter.mp (hCL hBC)).1
        have hne4 : B.card ≠ 4 := fun h4 => hne (mem_singleton.mp (hb4eq ▸ mem_filter.mpr ⟨hBC, h4⟩))
        omega
      rcases hclassify_B b4 hb4C with ⟨A0, A1, A2, w0, w1, w2, s3, s4, s5, s6, s7, s8, hKe, hA0, hA1, hA2, hU9, hw0, hs7, hBUK⟩ |
          ⟨s3, s4, s5, s6, s7, s8, hA0, hA1, hA2, hU9, hs3, hs5, hs7, hBUK⟩
      · have hv9_nd : ([w0, w1, w2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).Nodup := by
          apply list_nodup_of_toFinset_card
          have heq : ([w0, w1, w2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).toFinset = {w0, w1, w2, s3, s4, s5, s6, s7, s8} := by ext q; simp
          rw [heq, hU9, hUK_card9]; rfl
        have hw0_ne_s7 : w0 ≠ s7 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.1.2.2.2.2.2.2.1
        have hout_c : (b4 \ UK).card = 2 := by
          have h1 := card_sdiff_add_card_inter b4 UK; rw [hBUK, card_pair hw0_ne_s7, hb4_4] at h1; omega
        obtain ⟨o9, o10, ho910, ho_eq⟩ := card_eq_two.mp hout_c
        have ho9m : o9 ∈ b4 \ UK := ho_eq ▸ mem_insert_self _ _
        have ho10m : o10 ∈ b4 \ UK := ho_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hb4_eq : b4 = {w0, s7, o9, o10} := by
          have h1 := sdiff_union_inter b4 UK; rw [ho_eq, hBUK] at h1; rw [← h1]; ext q; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨by rintro ((rfl|rfl)|(rfl|rfl)) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        obtain ⟨σ, hσ9, hσo, hKm⟩ := hmk_tri_perm A0 A1 A2 w0 w1 w2 s3 s4 s5 s6 s7 s8 hKe hA0 hA1 hA2 (hU9 ▸ hUK_card9)
          [o9, o10] (by simp [ho910]) (by simp) (fun o ho => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
            rcases ho with rfl | rfl
            · rw [hU9]; exact (mem_sdiff.mp ho9m).2
            · rw [hU9]; exact (mem_sdiff.mp ho10m).2)
        have hσo9 : σ.symm o9 = 9 := hσo ⟨0, by simp⟩
        have hσo10 : σ.symm o10 = 10 := hσo ⟨1, by simp⟩
        exact hrun_tri_case σ b4 hb4C bTri4A solsTriA_data hKm
          (by rw [hb4_eq]; simp only [image_insert, image_singleton, hσ9.1, hσ9.2.2.2.2.2.2.2.1, hσo9, hσo10]; rw [maskOf_mk4]; rfl)
          hall3_rest tri444_4A_ok (fun e he => List.mem_append_left _ he) (fun _ => hb4_4)
      · have hv9_nd : ([a, c1, c2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).Nodup := by
          apply list_nodup_of_toFinset_card
          have heq : ([a, c1, c2, s3, s4, s5, s6, s7, s8] : List (Fin 13)).toFinset = {a, c1, c2, s3, s4, s5, s6, s7, s8} := by ext q; simp
          rw [heq, hU9, hUK_card9]; rfl
        have hne35 : s3 ≠ s5 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.2.2.2.1.2.1
        have hne37 : s3 ≠ s7 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.2.2.2.1.2.2.2.1
        have hne57 : s5 ≠ s7 := by simp only [List.nodup_cons, List.mem_cons, not_or] at hv9_nd; exact hv9_nd.2.2.2.2.2.1.2.1
        have hcard3 : ({s3, s5, s7} : Block13).card = 3 := by
          rw [card_insert_of_notMem (by simp [hne35, hne37]), card_pair hne57]
        have hout_c : (b4 \ UK).card = 1 := by
          have h1 := card_sdiff_add_card_inter b4 UK; rw [hBUK, hcard3, hb4_4] at h1; omega
        obtain ⟨o9, ho9eq⟩ := card_eq_one.mp hout_c
        have ho9m : o9 ∈ b4 \ UK := ho9eq ▸ mem_singleton_self o9
        have hb4_eq : b4 = {s3, s5, s7, o9} := by
          have h1 := sdiff_union_inter b4 UK; rw [ho9eq, hBUK] at h1; rw [← h1]; ext q; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
        obtain ⟨σ, hσ9, hσo, hKm⟩ := hmk_tri_perm k0 k1 k2 a c1 c2 s3 s4 s5 s6 s7 s8 hKeq.symm hA0 hA1 hA2 (hU9 ▸ hUK_card9)
          [o9] (by simp) (by simp) (fun o ho => by rw [List.mem_singleton.mp ho, hU9]; exact (mem_sdiff.mp ho9m).2)
        have hσo9 : σ.symm o9 = 9 := hσo ⟨0, by simp⟩
        exact hrun_tri_case σ b4 hb4C bTri4B solsTriB_data hKm
          (by rw [hb4_eq]; simp only [image_insert, image_singleton, hσ9.2.2.2.1, hσ9.2.2.2.2.2.1, hσ9.2.2.2.2.2.2.2.1, hσo9]; rw [maskOf_mk4]; rfl)
          hall3_rest tri444_4B_ok (fun e he => List.mem_append_right _ he) (fun _ => hb4_4)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro L L3 _hsize hlin _hcov hle13 hb4 hn4 h7c
  obtain ⟨C, K, hCL, hC7, hCfree, hCno4, hKL, hK3, hKCdisj, hKint, hKhit⟩ := h7c
  by_cases hhas3 : ∃ k2 ∈ K, k2.card = 3
  · obtain ⟨k2, hk2K, hk2_3⟩ := hhas3
    exact False.elim (no_7comp_K3_of_has3 L hlin hb4 hn4 C hCL hC7 hCfree hCno4 K hKL hK3 hKCdisj hKint hKhit k2 hk2K hk2_3)
  · push Not at hhas3
    have hKall4 : ∀ k ∈ K, k.card = 4 := fun k hk => by
      have h3 := (mem_filter.mp (hKL hk)).2; have h4 := hb4 k (mem_filter.mp (hKL hk)).1
      have hne := hhas3 k hk; omega
    exact K444_7col_of_n4_le_4 L hlin hle13 hb4 hn4 C hCL hC7 hCfree hCno4 K hKL hK3 hKCdisj hKint hKhit hKall4
