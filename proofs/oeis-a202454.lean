/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 65a0f4c1c855b90dbfc1a7384f4ef0a378f509b0).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a202454.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a202454

open OMA.S_oeis_a202454
open Filter Topology

namespace OMA

lemma b_le {a b : Bool} : a ≤ b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide
@[local simp] lemma b_true (b : Bool) : (true ≤ b) ↔ b = true := by cases b <;> decide
@[local simp] lemma b_false (b : Bool) : (b ≤ false) ↔ b = false := by cases b <;> decide

lemma fin_mon_adj {n : ℕ} {α : Type} [Preorder α] (f : Fin n → α) :
    Monotone f ↔ ∀ (i : ℕ) (h : i+1 < n), f ⟨i, by omega⟩ ≤ f ⟨i+1,h⟩ := by
  constructor
  · intro H i hi
    apply H
    change i ≤ i+1
    omega
  · intro H a b hab
    let P (j : ℕ) := ∀ hj : j < n, (a : ℕ) ≤ j → f a ≤ f ⟨j,hj⟩
    have hp (j : ℕ) : P j := by
      induction j with
      | zero =>
        intro hj ha
        have he : a = ⟨0,hj⟩ := Fin.ext (by change a.val = 0; omega)
        rw [← he]
      | succ j ih =>
        intro hj ha
        by_cases h : (a : ℕ) ≤ j
        · exact (ih (by omega) h).trans (H j hj)
        · have he : a = ⟨j+1,hj⟩ := Fin.ext (by change a.val = j+1; omega)
          rw [← he]
    exact hp b b.isLt hab

lemma adj_truth (a b c d : Bool) :
    windowValue a b c ≤ windowValue b c d ↔
      a ≤ b ∧ (a = true → c = true ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

abbrev Broom (m : ℕ) := Fin (m+1) ⊕ Fin 3
def broomFin (m : ℕ) : Broom m ≃ Fin (m+2+2) := finSumFinEquiv
def BroomWord {m : ℕ} (f : Broom m → Bool) : Prop :=
  Monotone (fun i => f (Sum.inl i)) ∧ ∀ i j, f (Sum.inl i) ≤ f (Sum.inr j)
def BroomGrid {m : ℕ} (A : Broom m → Broom m → Bool) : Prop :=
  (∀ i, BroomWord (A i)) ∧ (∀ j, BroomWord (fun i => A i j))
abbrev Bent (m : ℕ) := {A // @BroomGrid m A}

def win {m : ℕ} (s : Fin (m+2+2) → Bool) (i : Fin (m+2)) : ℕ :=
  windowValue (s ⟨i.val,by omega⟩) (s ⟨i.val+1,by omega⟩) (s ⟨i.val+2,by omega⟩)

lemma ordered_win {m : ℕ} (A : Fin (m+2+2) → Fin (m+2+2) → Bool) :
    Ordered A ↔ (∀ i, Monotone (win (A i))) ∧ (∀ j, Monotone (win (fun i => A i j))) := by
  simp only [fin_mon_adj]
  constructor
  · intro h
    exact ⟨fun r i hi => (h ⟨i,by omega⟩ ⟨i+1,by omega⟩ ⟨i+2,by omega⟩ ⟨i+3,by omega⟩ rfl rfl rfl r).1,
      fun r i hi => (h ⟨i,by omega⟩ ⟨i+1,by omega⟩ ⟨i+2,by omega⟩ ⟨i+3,by omega⟩ rfl rfl rfl r).2⟩
  · rintro ⟨hr,hc⟩ i j k l hj hk hl r
    have hi : i.val+1 < m+2 := by omega
    have h1 : i.val+1 < m+2+2 := by omega
    have h2 : i.val+2 < m+2+2 := by omega
    have h3 : i.val+3 < m+2+2 := by omega
    have hj' : j = ⟨i.val+1,h1⟩ := Fin.ext hj
    have hk' : k = ⟨i.val+2,h2⟩ := Fin.ext (by change k.val = i.val+2; omega)
    have hl' : l = ⟨i.val+3,h3⟩ := Fin.ext (by change l.val = i.val+3; omega)
    rw [hj', hk', hl']
    exact ⟨hr r i.val hi, hc r i.val hi⟩

lemma window_broom {m : ℕ} (s : Fin (m+2+2) → Bool) :
    Monotone (win s) ↔ BroomWord (s ∘ broomFin m) := by
  rw [fin_mon_adj]
  have H (i : ℕ) (hi : i+1 < m+2) :
      win s ⟨i, by omega⟩ ≤ win s ⟨i+1,hi⟩ ↔
        (s ⟨i,by omega⟩ ≤ s ⟨i+1,by omega⟩) ∧
        (s ⟨i,by omega⟩ = true → s ⟨i+2,by omega⟩ = true ∧ s ⟨i+3,by omega⟩ = true) :=
    adj_truth _ _ _ _
  constructor
  · intro h
    have hm : Monotone (fun i : Fin (m+2) => s (i.castAdd 2)) :=
      (fin_mon_adj _).2 fun i hi => ((H i hi).1 (h i hi)).1
    refine ⟨fun a b hab => hm (a := ⟨a.val,by omega⟩) (b := ⟨b.val,by omega⟩) hab, ?_⟩
    intro i j
    have hi : s ⟨i.val,by omega⟩ ≤ s ⟨m,by omega⟩ :=
      hm (a := ⟨i.val,by omega⟩) (b := ⟨m,by omega⟩) (Nat.le_of_lt_succ i.isLt)
    refine hi.trans (b_le.mpr fun e => ?_)
    have hh := (H m (by omega)).1 (h m (by omega))
    change s ⟨m+1+j.val,by omega⟩ = true
    rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 by omega) with hj | hj | hj
    · have ht := b_le.mp hh.1 e
      convert ht using 2
      apply Fin.ext
      simp [hj]
    · convert (hh.2 e).1 using 2
      apply Fin.ext
      simp [hj]
    · convert (hh.2 e).2 using 2
      apply Fin.ext
      simp [hj]
  · rintro ⟨h,h'⟩ i hi
    have aux (j : Fin (m+2+2)) (hj : i ≤ j.val) : s ⟨i,by omega⟩ ≤ s j := by
      by_cases ht : j.val < m+1
      · exact h (a := ⟨i,by omega⟩) (b := ⟨j.val,ht⟩) hj
      · let k : Fin 3 := ⟨j.val-(m+1),by omega⟩
        have hk : broomFin m (Sum.inr k) = j := Fin.ext (by change m+1+(j.val-(m+1)) = j.val; omega)
        have hh := h' ⟨i,by omega⟩ k
        change s ⟨i,by omega⟩ ≤ s (broomFin m (Sum.inr k)) at hh
        rwa [hk] at hh
    exact (H i hi).2 ⟨aux _ (by simp), fun e => ⟨b_le.mp (aux _ (by simp)) e, b_le.mp (aux _ (by simp)) e⟩⟩

lemma a_card_broom (m : ℕ) : count (m+2) = Nat.card (Bent m) := by
  classical
  let P := @Ordered (m+2+2)
  have HE : {A // P A} ≃ Bent m :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (broomFin m).symm (Equiv.arrowCongr (broomFin m).symm (Equiv.refl Bool))) (by
      intro A
      change Ordered A ↔ (∀ i : Broom m, BroomWord (A (broomFin m i) ∘ broomFin m)) ∧
        (∀ j : Broom m, BroomWord ((fun i => A i (broomFin m j)) ∘ broomFin m))
      simp only [ordered_win, window_broom, Equiv.forall_congr_left (broomFin m), Equiv.apply_symm_apply])
  rw [← Nat.card_congr HE, Nat.card_eq_fintype_card]
  change (Finset.univ.filter P).card = _
  exact (Fintype.card_subtype _).symm

abbrev BGrid (m r : ℕ) := Fin m → Fin r → Bool
abbrev MonoGrid (m r : ℕ) := { A : BGrid m r // (∀ i, Monotone (A i)) ∧ ∀ j, Monotone (fun i => A i j) }
abbrev MonoWord (m : ℕ) := { f : Fin m → Bool // Monotone f }

def cutWord {m : ℕ} (k : Fin (m+1)) : MonoWord m := ⟨fun i => decide (k.val ≤ i.val), by
  intro i j ij
  exact b_le.mpr (fun h => decide_eq_true (Nat.le_trans (of_decide_eq_true h) ij))⟩

lemma cutWord_bij (m : ℕ) : Function.Bijective (@cutWord m) := by
  constructor
  · intro k l eq
    apply Fin.ext
    by_contra! ne
    rcases lt_or_gt_of_ne ne with h | h
    · have e := congrArg (fun w : MonoWord m => w.val ⟨k.val,by omega⟩) eq
      simp [cutWord, Nat.not_le_of_lt h] at e
    · have e := congrArg (fun w : MonoWord m => w.val ⟨l.val,by omega⟩) eq
      simp [cutWord, Nat.not_le_of_lt h] at e
  · intro w
    let P (k : ℕ) := k = m ∨ ∃ h : k < m, w.val ⟨k,h⟩ = true
    have H : ∃ k, P k := ⟨m, Or.inl rfl⟩
    classical
    have hmin := Nat.find_spec H
    have hk : Nat.find H ≤ m := Nat.find_min' H (Or.inl rfl)
    refine ⟨⟨Nat.find H,by omega⟩, Subtype.ext (funext fun i => ?_)⟩
    change decide (Nat.find H ≤ i.val) = w.val i
    cases hi : w.val i
    · apply decide_eq_false
      intro h
      rcases hmin with e | ⟨hlt,ht⟩
      · omega
      · have H' := b_le.mp (w.property (a := ⟨Nat.find H,hlt⟩) (b := i) h) ht
        simp [hi] at H'
    · exact decide_eq_true (Nat.find_min' H (Or.inr ⟨i.isLt,hi⟩))

lemma natCard_monoWord (m : ℕ) : Nat.card (MonoWord m) = m+1 := by
  rw [← Nat.card_congr (Equiv.ofBijective cutWord (cutWord_bij m)), Nat.card_fin]

def monoGridTranspose (m r : ℕ) : MonoGrid m r ≃ MonoGrid r m where
  toFun A := ⟨fun j i => A.val i j, A.property.2, A.property.1⟩
  invFun A := ⟨fun i j => A.val j i, A.property.2, A.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def monoGridTop (m r : ℕ) : {A : MonoGrid (m+1) r // ∀ j : Fin r, A.1 0 j = false} ≃ MonoGrid m r where
  toFun A := ⟨fun i j => A.1.1 i.succ j, fun i => A.1.2.1 i.succ,
    fun j _ _ h => A.1.2.2 j (Fin.succ_le_succ_iff.mpr h)⟩
  invFun A := ⟨⟨Fin.cons (fun _ => false) A.val, by
    constructor
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using (monotone_const : Monotone (fun _ : Fin r => false))
      · simpa using A.property.1 i
    · intro j i k
      refine Fin.cases ?_ (fun i => ?_) i
      · intro _; simp
      · refine Fin.cases ?_ (fun k => ?_) k
        · intro h; simp at h
        · intro h; simpa using A.property.2 j (Fin.succ_le_succ_iff.mp h)⟩, by simp⟩
  left_inv A := by
    apply Subtype.ext; apply Subtype.ext
    funext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using (A.property j).symm
    · simp
  right_inv A := by
    apply Subtype.ext
    funext i j
    simp

def monoGridBottom (m r : ℕ) : {A : MonoGrid (m+1) r // ∀ j : Fin r, A.1 (Fin.last m) j = true} ≃ MonoGrid m r where
  toFun A := ⟨fun i j => A.1.1 i.castSucc j, fun i => A.1.2.1 i.castSucc,
    fun j _ _ h => A.1.2.2 j (Fin.castSucc_le_castSucc_iff.mpr h)⟩
  invFun A := ⟨⟨Fin.snoc A.val (fun _ => true), by
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using (monotone_const : Monotone (fun _ : Fin r => true))
      · simpa using A.property.1 i
    · intro j i k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · intro _; simp
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · intro h
          have he := le_antisymm h (Fin.le_last k.castSucc)
          rw [he]
        · intro h; simpa using A.property.2 j (Fin.castSucc_le_castSucc_iff.mp h)⟩, by simp⟩
  left_inv A := by
    apply Subtype.ext; apply Subtype.ext
    funext i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (A.property j).symm
    · simp
  right_inv A := by
    apply Subtype.ext
    funext i j
    simp

lemma natCard_monoGrid (m r : ℕ) : Nat.card (MonoGrid m r) = (m+r).choose m := by
  induction m generalizing r with
  | zero =>
    simp only [Nat.choose_zero_right]
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨fun _ _ => false, fun i => i.elim0, fun _ _ _ _ => le_rfl⟩,
      fun A => Subtype.ext (funext fun i => i.elim0)⟩
  | succ m ih =>
    induction r with
    | zero =>
      simp only [Nat.add_zero, Nat.choose_self]
      rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨fun _ _ => false, fun _ _ _ _ => le_rfl, fun j => j.elim0⟩,
        fun A => Subtype.ext (funext fun _ => funext fun j => j.elim0)⟩
    | succ r ir =>
      classical
      let P (A : MonoGrid (m+1) (r+1)) := A.val 0 (Fin.last r) = false
      let e₁ : {A // P A} ≃ MonoGrid m (r+1) :=
        (Equiv.subtypeEquivRight (by
          intro A
          exact ⟨fun h j => by
            change A.val 0 (Fin.last r) = false at h
            have ht := A.property.1 0 (Fin.le_last j)
            simpa [h] using ht,
            fun h => h _⟩)).trans (monoGridTop m (r+1))
      let e₂ : {A // ¬ P A} ≃ MonoGrid (m+1) r :=
        (Equiv.subtypeEquiv (monoGridTranspose (m+1) (r+1)) (by
          intro A
          change (¬ A.val 0 (Fin.last r) = false) ↔ (∀ i, A.val i (Fin.last r) = true)
          constructor
          · intro h i
            apply b_le.mp (A.property.2 (Fin.last r) (Fin.zero_le i))
            cases A.val 0 (Fin.last r) <;> simp_all
          · intro h
            simp [h 0])).trans ((monoGridBottom r (m+1)).trans (monoGridTranspose r (m+1)))
      rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum, Nat.card_congr e₁, Nat.card_congr e₂, ih, ir]
      rw [show m+1+(r+1) = (m+(r+1))+1 by omega, Nat.choose_succ_succ]
      rw [show m+1+r = m+(r+1) by omega]

def coreCut {m : ℕ} (A : Bent m) (p q : Fin (m+1)) : Prop :=
    (∀ i : Fin (m+1), A.val (.inl i) (.inl (Fin.last m)) = decide (p ≤ i)) ∧
    (∀ j : Fin (m+1), A.val (.inl (Fin.last m)) (.inl j) = decide (q ≤ j))

abbrev Pieces {m : ℕ} (p q : Fin (m+1)) :=
    MonoGrid (m-p.val) (m-q.val) × (Fin 3 → MonoWord p.val) × (Fin 3 → MonoWord q.val)

def midF {m : ℕ} (p : Fin (m+1)) (i : Fin (m-p.val)) : Fin (m+1) := ⟨p.val+i.val, by omega⟩
def lowF {m : ℕ} (p : Fin (m+1)) (i : Fin p.val) : Fin (m+1) := ⟨i.val, by omega⟩

def padWord {m : ℕ} (p : Fin (m+1)) (s : Fin (m-p.val) → Bool) (i : Fin (m+1)) : Bool :=
  if hp : i < p then false else if hm : i.val < m then s ⟨i.val-p.val, by
    change ¬ i.val < p.val at hp; omega⟩ else true

lemma padWord_mono {m : ℕ} (p : Fin (m+1)) {s : Fin (m-p.val) → Bool} (hs : Monotone s) :
    Monotone (padWord p s) := by
  intro i j hij
  by_cases hi : i < p
  · simp [padWord, hi]
  have hj : ¬ j < p := fun h => hi (hij.trans_lt h)
  by_cases hjm : j.val < m
  · have him : i.val < m := lt_of_le_of_lt (show i.val ≤ j.val from hij) hjm
    simp only [padWord, dif_neg hi, dif_neg hj, dif_pos him, dif_pos hjm]
    exact hs (show i.val-p.val ≤ j.val-p.val from Nat.sub_le_sub_right hij _)
  · simp [padWord, hj, hjm]

def freeWord {m : ℕ} (p : Fin (m+1)) (s : Fin p.val → Bool) (i : Fin (m+1)) : Bool :=
  if h : i < p then s ⟨i.val,h⟩ else true

lemma freeWord_mono {m : ℕ} (p : Fin (m+1)) {s : Fin p.val → Bool} (hs : Monotone s) :
    Monotone (freeWord p s) := by
  intro i j hij
  by_cases hj : j < p
  · have hi : i < p := hij.trans_lt hj
    simpa only [freeWord, dif_pos hi, dif_pos hj] using hs (a := ⟨i.val,hi⟩) (b := ⟨j.val,hj⟩) hij
  · simp [freeWord,hj]

def pasteCore {m : ℕ} {p q : Fin (m+1)} (D : MonoGrid (m-p.val) (m-q.val))
    (i j : Fin (m+1)) : Bool :=
  if hi : i < p then false else if hj : j < q then false else
    if hm : i.val < m ∧ j.val < m then D.val ⟨i.val-p.val, by change ¬ i.val < p.val at hi; omega⟩
      ⟨j.val-q.val, by change ¬ j.val < q.val at hj; omega⟩ else true

lemma pasteCore_row {m : ℕ} {p q : Fin (m+1)} (D : MonoGrid (m-p.val) (m-q.val)) (i : Fin (m+1)) :
    Monotone (pasteCore D i) := by
  by_cases hi : i < p
  · have he : pasteCore D i = fun _ => false := funext fun j => by simp [pasteCore,hi]
    rw [he]
    exact monotone_const
  · by_cases hm : i.val < m
    · let k : Fin (m-p.val) := ⟨i.val-p.val, by change ¬ i.val < p.val at hi; omega⟩
      have he : pasteCore D i = padWord q (D.val k) := funext fun j => by simp [pasteCore, padWord, hi, hm, k]
      rw [he]
      exact padWord_mono q (D.property.1 k)
    · have he : pasteCore D i = freeWord q (fun _ => false) := funext fun j => by
        by_cases h : j < q <;> simp [pasteCore, freeWord, hi, hm, h]
      rw [he]
      exact freeWord_mono q monotone_const

lemma pasteCore_swap {m : ℕ} {p q : Fin (m+1)} (D : MonoGrid (m-p.val) (m-q.val)) (i j : Fin (m+1)) :
    pasteCore D i j = pasteCore (p := q) (q := p) ⟨fun j i => D.val i j,D.property.2,D.property.1⟩ j i := by
  by_cases hi : i < p <;> by_cases hj : j < q <;> by_cases hi' : i.val < m <;> by_cases hj' : j.val < m <;>
    simp [pasteCore, hi, hj, hi', hj']

def pasteGrid {m : ℕ} {p q : Fin (m+1)} (X : Pieces p q) : Broom m → Broom m → Bool
  | .inl i, .inl j => pasteCore X.1 i j
  | .inl i, .inr t => freeWord p (X.2.1 t).val i
  | .inr t, .inl j => freeWord q (X.2.2 t).val j
  | .inr _, .inr _ => true

lemma pasteGrid_valid {m : ℕ} {p q : Fin (m+1)} (X : Pieces p q) : BroomGrid (pasteGrid X) := by
  constructor
  · intro i
    cases i with
    | inl i =>
      refine ⟨pasteCore_row X.1 i, fun j t => ?_⟩
      by_cases hi : i < p <;> simp [pasteGrid, pasteCore, freeWord, hi]
    | inr t => exact ⟨freeWord_mono q (X.2.2 t).property, fun _ _ => by simp [pasteGrid]⟩
  · intro j
    cases j with
    | inl j =>
      refine ⟨?_, fun i t => ?_⟩
      · change Monotone (fun i => pasteCore X.1 i j)
        simp_rw [pasteCore_swap X.1]
        exact pasteCore_row _ _
      · by_cases hj : j < q <;> simp [pasteGrid, pasteCore, freeWord, hj]
    | inr t => exact ⟨freeWord_mono p (X.2.1 t).property, fun _ _ => by simp [pasteGrid]⟩

lemma pasteGrid_cut {m : ℕ} {p q : Fin (m+1)} (X : Pieces p q) :
    coreCut ⟨pasteGrid X, pasteGrid_valid X⟩ p q := by
  constructor
  · intro i
    by_cases hi : i < p
    · simp [pasteGrid, pasteCore, hi, not_le_of_gt hi]
    · simp [pasteGrid, pasteCore, hi, not_lt_of_ge (Fin.le_last q), le_of_not_gt hi]
  · intro j
    by_cases hj : j < q
    · simp [pasteGrid, pasteCore, hj, not_le_of_gt hj, not_lt_of_ge (Fin.le_last p)]
    · simp [pasteGrid, pasteCore, hj, not_lt_of_ge (Fin.le_last p), le_of_not_gt hj]

def trimGrid {m : ℕ} {p q : Fin (m+1)} (A : Bent m) : Pieces p q :=
  (⟨fun i j => A.val (.inl (midF p i)) (.inl (midF q j)),
    fun _ _ _ h => (A.property.1 _).1 (show q.val+_ ≤ q.val+_ from Nat.add_le_add_left h _),
    fun _ _ _ h => (A.property.2 _).1 (show p.val+_ ≤ p.val+_ from Nat.add_le_add_left h _)⟩,
    fun t => ⟨fun i => A.val (.inl (lowF p i)) (.inr t), fun _ _ h => (A.property.2 _).1 h⟩,
    fun t => ⟨fun j => A.val (.inr t) (.inl (lowF q j)), fun _ _ h => (A.property.1 _).1 h⟩)

lemma paste_trim {m : ℕ} {p q : Fin (m+1)} (A : Bent m) (h : coreCut A p q) :
    pasteGrid (trimGrid (p := p) (q := q) A) = A.val := by
  have va (i : Fin (m+1)) := h.1 i
  have vb (j : Fin (m+1)) := h.2 j
  have vr (i : Fin (m+1)) (t : Fin 3) (hi : p ≤ i) : A.val (.inl i) (.inr t) = true := by
    have hh := (A.property.1 (.inl i)).2 (Fin.last m) t
    simpa [va i, hi] using hh
  have vc (j : Fin (m+1)) (t : Fin 3) (hj : q ≤ j) : A.val (.inr t) (.inl j) = true := by
    have hh := (A.property.2 (.inl j)).2 (Fin.last m) t
    simpa [vb j, hj] using hh
  funext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hh₁ := (A.property.1 (.inl i)).1 (Fin.le_last j)
      have hh₂ := (A.property.2 (.inl j)).1 (Fin.le_last i)
      by_cases hi : i < p
      · have ht : A.val (.inl i) (.inl j) = false := by simpa [va i, not_le_of_gt hi] using hh₁
        simp [pasteGrid, pasteCore, hi, ht]
      · by_cases hj : j < q
        · have ht : A.val (.inl i) (.inl j) = false := by simpa [vb j, not_le_of_gt hj] using hh₂
          simp [pasteGrid, pasteCore, hi, hj, ht]
        · by_cases hm : i.val < m ∧ j.val < m
          · have ei : p.val+(i.val-p.val) = i.val := by change ¬ i.val < p.val at hi; omega
            have ej : q.val+(j.val-q.val) = j.val := by change ¬ j.val < q.val at hj; omega
            simp [pasteGrid, pasteCore, trimGrid, hi, hj, hm, midF, Fin.eta, ei, ej]
          · have he : i = Fin.last m ∨ j = Fin.last m := by
              contrapose! hm
              exact ⟨lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun e => hm.1 (Fin.ext e)),
                lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun e => hm.2 (Fin.ext e))⟩
            have ht : A.val (.inl i) (.inl j) = true := by
              rcases he with h | h
              · rw [h, vb, decide_eq_true (le_of_not_gt hj)]
              · rw [h, va, decide_eq_true (le_of_not_gt hi)]
            simp [pasteGrid, pasteCore, hi, hj, hm, ht]
    | inr t =>
      by_cases hi : i < p
      · simp [pasteGrid, freeWord, hi, trimGrid, lowF, Fin.eta]
      · simp [pasteGrid, freeWord, hi, vr i t (le_of_not_gt hi)]
  | inr t =>
    cases j with
    | inl j =>
      by_cases hj : j < q
      · simp [pasteGrid, freeWord, hj, trimGrid, lowF, Fin.eta]
      · simp [pasteGrid, freeWord, hj, vc j t (le_of_not_gt hj)]
    | inr u =>
      simp only [pasteGrid]
      exact (b_le.mp ((A.property.2 (.inr u)).2 (Fin.last m) t) (vr _ _ (Fin.le_last p))).symm

lemma trim_paste {m : ℕ} {p q : Fin (m+1)} (X : Pieces p q) :
    trimGrid (p := p) (q := q) ⟨pasteGrid X, pasteGrid_valid X⟩ = X := by
  apply Prod.ext
  · apply Subtype.ext
    funext i j
    have esi : p.val+i.val < m := by omega
    have esj : q.val+j.val < m := by omega
    simp [trimGrid, pasteGrid, pasteCore, midF, Fin.lt_def, esi, esj, Fin.eta]
  · apply Prod.ext <;> funext t <;> apply Subtype.ext <;> funext i <;>
      simp [trimGrid, pasteGrid, freeWord, lowF, Fin.lt_def, Fin.eta]

def equivPieces {m : ℕ} (p q : Fin (m+1)) : {A : Bent m // coreCut A p q} ≃ Pieces p q where
  toFun A := trimGrid A.val
  invFun X := ⟨⟨pasteGrid X,pasteGrid_valid X⟩, pasteGrid_cut X⟩
  left_inv A := Subtype.ext (Subtype.ext (paste_trim A.val A.property))
  right_inv X := trim_paste X

def Good {m : ℕ} (A : Bent m) := A.val (.inl (Fin.last m)) (.inl (Fin.last m)) = true

lemma coreCut_good {m : ℕ} {A : Bent m} {p q : Fin (m+1)} (h : coreCut A p q) : Good A := by
  exact (h.1 (Fin.last m)).trans (decide_eq_true (Fin.le_last p))

lemma word_has_cut {m : ℕ} (f : MonoWord (m+1)) (h : f.val (Fin.last m) = true) :
    ∃! p : Fin (m+1), ∀ i : Fin (m+1), f.val i = decide (p ≤ i) := by
  obtain ⟨k,hk⟩ := (cutWord_bij (m+1)).2 f
  have ht : k.val ≤ m := by
    have hh := congrArg (fun f : MonoWord (m+1) => f.val (Fin.last m)) hk
    exact of_decide_eq_true (hh.trans h)
  refine ⟨⟨k.val,by omega⟩, ?_, ?_⟩
  · intro i
    exact (congrArg (fun f : MonoWord (m+1) => f.val i) hk).symm
  · intro p hp
    have he : cutWord (m := m+1) ⟨p.val,by omega⟩ = cutWord k := by
      rw [hk]
      exact Subtype.ext (funext fun i => (hp i).symm)
    have eh := congrArg (@Fin.val (m+1+1)) ((cutWord_bij (m+1)).1 he)
    exact Fin.ext eh

lemma good_equiv (m : ℕ) : Nonempty ({A : Bent m // Good A} ≃ (Σ p q : Fin (m+1), Pieces p q)) := by
  classical
  let f : (Σ p q : Fin (m+1), {A : Bent m // coreCut A p q}) → {A : Bent m // Good A} :=
    fun x => ⟨x.2.2.val, coreCut_good x.2.2.property⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p,q,A,hA⟩ ⟨p',q',A',hA'⟩ h
      have e : A = A' := congrArg Subtype.val h
      subst A'
      obtain ⟨k,_,hk⟩ := word_has_cut ⟨_, (A.property.2 (.inl (Fin.last m))).1⟩ (coreCut_good hA)
      obtain ⟨l,_,hl⟩ := word_has_cut ⟨_, (A.property.1 (.inl (Fin.last m))).1⟩ (coreCut_good hA)
      have ep : p = p' := (hk p hA.1).trans (hk p' hA'.1).symm
      have eq : q = q' := (hl q hA.2).trans (hl q' hA'.2).symm
      subst p'; subst q'
      rfl
    · rintro ⟨A,hA⟩
      obtain ⟨p,hp,_⟩ := word_has_cut ⟨_, (A.property.2 (.inl (Fin.last m))).1⟩ hA
      obtain ⟨q,hq,_⟩ := word_has_cut ⟨_, (A.property.1 (.inl (Fin.last m))).1⟩ hA
      exact ⟨⟨p,q,A,hp,hq⟩,rfl⟩
  exact ⟨(Equiv.ofBijective f hf).symm.trans (Equiv.sigmaCongrRight fun p => Equiv.sigmaCongrRight (equivPieces p))⟩

lemma card_good (m : ℕ) : Nat.card {A : Bent m // Good A} =
    ∑ p : Fin (m+1), ∑ q : Fin (m+1), ((m-p.val)+(m-q.val)).choose (m-p.val) * ((p.val+1)^3*(q.val+1)^3) := by
  classical
  obtain ⟨e⟩ := good_equiv m
  let : ∀ (p q : Fin (m+1)), Finite (Pieces p q) := fun p q => inferInstance
  let : ∀ p : Fin (m+1), Finite (Σ q : Fin (m+1), Pieces p q) := fun p => inferInstance
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Pieces, Nat.card_prod, Nat.card_fun, Nat.card_fin, natCard_monoWord, natCard_monoGrid]

set_option maxHeartbeats 1000000 in
lemma card_bad (m : ℕ) : Nat.card {A : Bent m // ¬ Good A} ≤ 512*(m+2)^6 := by
  classical
  let f (A : {A : Bent m // ¬ Good A}) : (Fin 3 → MonoWord (m+1)) × (Fin 3 → MonoWord (m+1)) × BGrid 3 3 :=
    (fun t => ⟨fun i => A.val.val (.inl i) (.inr t), (A.val.property.2 _).1⟩,
     fun t => ⟨fun j => A.val.val (.inr t) (.inl j), (A.val.property.1 _).1⟩,
     fun t u => A.val.val (.inr t) (.inr u))
  have hg (A : {A : Bent m // ¬ Good A}) (i j : Fin (m+1)) : A.val.val (.inl i) (.inl j) = false := by
    have ha : A.val.val (.inl (Fin.last m)) (.inl (Fin.last m)) = false := by
      have h := A.property
      unfold Good at h
      cases e : A.val.val (.inl (Fin.last m)) (.inl (Fin.last m))
      · rfl
      · exact (h e).elim
    have h₁ := (A.val.property.1 (.inl i)).1 (Fin.le_last j)
    have h₂ := (A.val.property.2 (.inl (Fin.last m))).1 (Fin.le_last i)
    simpa [ha] using h₁.trans h₂
  have hf : Function.Injective f := by
    intro A B e
    apply Subtype.ext; apply Subtype.ext
    funext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rw [hg A i j, hg B i j]
      | inr t => exact congrArg (fun x => (x.1 t).val i) e
    | inr t =>
      cases j with
      | inl j => exact congrArg (fun x => (x.2.1 t).val j) e
      | inr u => exact congrArg (fun x => x.2.2 t u) e
  have h := Nat.card_le_card_of_injective f hf
  simp only [BGrid, Nat.card_prod, Nat.card_fun, natCard_monoWord, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h
  calc
    _ ≤ ((m+2)^3)*(((m+2)^3)*512) := h
    _ = 512*(m+2)^6 := by ring

lemma stirling_central (n : ℕ) (hn : n ≠ 0) :
    (n.centralBinom : ℝ) * Real.sqrt n / 4^n =
      Stirling.stirlingSeq (2*n) / Stirling.stirlingSeq n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hfac : ((n.centralBinom : ℕ) : ℝ) * (n.factorial : ℝ)^2 = ((2*n).factorial : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose, pow_two, ← mul_assoc]
    exact_mod_cast (show (2*n).choose n * n.factorial * n.factorial = (2*n).factorial by
      convert Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega) using 2 ; congr 1 ; omega)
  have hs : Real.sqrt (2*(2*(n:ℝ))) = 2 * Real.sqrt n := by
    rw [show 2*(2*(n:ℝ)) = 4*(n:ℝ) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  have hs2 : Real.sqrt (2*(n:ℝ)) ^ 2 = 2*n := Real.sq_sqrt (by positivity)
  have hpow (x : ℝ) : (2*x) ^ (2*n) = 4^n * (x ^ n) ^ 2 := by
    rw [mul_pow, pow_mul, show (2:ℝ)^2 = 4 by norm_num, Nat.mul_comm 2 n, pow_mul]
  let x := ((n:ℝ)/Real.exp 1)^n
  have hx : 0 < x := by dsimp [x]; positivity
  have hA : Stirling.stirlingSeq n = (n.factorial:ℝ)/(Real.sqrt (2*n)*x) := rfl
  have hB : Stirling.stirlingSeq (2*n) = ((2*n).factorial:ℝ)/(2*Real.sqrt n * (4^n*x^2)) := by
    unfold Stirling.stirlingSeq
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    rw [hs, show (2*(n:ℝ))/Real.exp 1 = 2*((n:ℝ)/Real.exp 1) by ring, hpow]
  rw [hA,hB,←hfac,div_pow,mul_pow,hs2]
  have hsn : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hfac' : (n.factorial : ℝ) ≠ 0 := by positivity
  have hsp : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  field_simp
  linear_combination (n.centralBinom:ℝ) * hsn

lemma tendsto_central : Tendsto (fun n : ℕ => (n.centralBinom : ℝ) * Real.sqrt n / 4^n) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hbase := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hmul : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b,fun _ h => by omega⟩
  have hpos := Real.sqrt_pos.2 Real.pi_pos
  have h := (hbase.comp hmul).div (hbase.pow 2) (by positivity)
  rw [show Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2 = 1 / Real.sqrt Real.pi by field_simp] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (stirling_central n (by omega)).symm

lemma tendsto_sqrt_shift : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+2) / Real.sqrt n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 + 2*(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simp only [Real.sqrt_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Function.comp_apply, ← Real.sqrt_div (by positivity)]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  congr 1
  field_simp

lemma negligible (b : ℕ → ℕ) (hb : ∀ m, b m ≤ 512*(m+2)^6) :
    Tendsto (fun m : ℕ => (b m : ℝ) * Real.sqrt (m+2 : ℕ) / 4^(m+2)) atTop (𝓝 0) := by
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 7 (r := (1/4:ℝ)) (by norm_num [Real.norm_eq_abs])).tendsto_atTop_zero.const_mul 512)
  have hshift : Tendsto (fun m : ℕ => m+2) atTop atTop := tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun n h => by omega⟩
  simp only [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp hshift) (fun _ => by positivity) (fun m => ?_)
  have H : (b m : ℝ) ≤ 512 * ((m:ℝ)+2)^6 := by exact_mod_cast hb m
  have hs : Real.sqrt ((m:ℝ)+2) ≤ (m:ℝ)+2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> nlinarith [sq_nonneg (m:ℝ), Nat.cast_nonneg (α := ℝ) m]
  dsimp [Function.comp_def]
  push_cast
  rw [div_eq_mul_inv, ← inv_pow, show (4:ℝ)⁻¹ = 1/4 by norm_num, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    (b m:ℝ) * Real.sqrt ((m:ℝ)+2) ≤ (512*((m:ℝ)+2)^6)*((m:ℝ)+2) := by gcongr
    _ = 512*(((m:ℝ)+2)^7) := by ring

noncomputable def ratio (m p q : ℕ) : ℝ := ((m-p+(m-q)).choose (m-p) : ℝ) / m.centralBinom

lemma central_growth (n : ℕ) : 2 * n.centralBinom ≤ (n+1).centralBinom := by
  have h := Nat.succ_mul_centralBinom_succ n
  have hh : (n+1) * (2*n.centralBinom) ≤ (n+1) * (n+1).centralBinom := by
    rw [h]
    nlinarith only [Nat.zero_le (n*n.centralBinom)]
  exact Nat.le_of_mul_le_mul_left hh (by omega)

lemma central_growth_iter (k d : ℕ) : 2^d * k.centralBinom ≤ (k+d).centralBinom := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, show 2^d * 2 * k.centralBinom = 2 * (2^d * k.centralBinom) by ring]
    exact (Nat.mul_le_mul_left 2 ih).trans (central_growth (k+d))

lemma ratio_bound (m p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    ratio m p q ≤ 2 * (3/4 : ℝ)^(p+q) := by
  let k := m-(p+q)/2
  have hkm : k+(p+q)/2 = m := by dsimp [k]; omega
  have ht : (m-p)+(m-q) ≤ 2*k := by dsimp [k]; omega
  have hv := (Nat.choose_le_choose (m-p) ht).trans (Nat.choose_le_centralBinom (m-p) k)
  have hg := central_growth_iter k ((p+q)/2)
  rw [hkm] at hg
  have hv' : ((((m-p)+(m-q)).choose (m-p) : ℕ) : ℝ) * (2:ℝ)^((p+q)/2) ≤ m.centralBinom := by
    exact_mod_cast (calc
      ((m-p)+(m-q)).choose (m-p) * 2^((p+q)/2) ≤ k.centralBinom * 2^((p+q)/2) := Nat.mul_le_mul_right _ hv
      _ ≤ m.centralBinom := by rw [mul_comm]; exact hg)
  have hpos : (0:ℝ) < m.centralBinom := by exact_mod_cast Nat.centralBinom_pos m
  apply (div_le_iff₀ hpos).2
  have rad (d : ℕ) : 1 ≤ (2:ℝ)^(d/2) * (2*(3/4:ℝ)^d) := by
    let j := d/2
    change 1 ≤ (2:ℝ)^j * (2*(3/4:ℝ)^d)
    have hh : (2:ℝ)^j * ((3/4:ℝ)^2)^j = (9/8:ℝ)^j := by rw [← mul_pow]; norm_num
    have h₀ : 1 ≤ (9/8:ℝ)^j := one_le_pow₀ (by norm_num)
    obtain e | e : d = 2*j ∨ d = 2*j+1 := by dsimp [j]; omega
    · rw [e, pow_mul, mul_left_comm, hh]
      linarith
    · rw [e, pow_succ,pow_mul]
      calc
        1 ≤ (9/8:ℝ)^j := h₀
        _ ≤ (3/2) * (9/8:ℝ)^j := by linarith
        _ = _ := by rw [← hh]; ring
  have hm := mul_le_mul_of_nonneg_left (rad (p+q)) (show 0 ≤ ((((m-p)+(m-q)).choose (m-p) : ℕ) : ℝ) by positivity)
  rw [mul_one, ← mul_assoc] at hm
  exact hm.trans (by rw [mul_comm _ (m.centralBinom:ℝ)]; exact mul_le_mul_of_nonneg_right hv' (by positivity))

lemma half_ratio (p q : ℕ) : Tendsto (fun m : ℕ => ((m:ℝ)-p)/(2*(m:ℝ)-p-q)) atTop (𝓝 (1/2)) := by
  have hi := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h₁ : Tendsto (fun m : ℕ => 1-(p:ℝ)*(m:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hi.const_mul (p:ℝ))
  have h₂ : Tendsto (fun m : ℕ => 2-((p:ℝ)+(q:ℝ))*(m:ℝ)⁻¹) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.sub (hi.const_mul ((p:ℝ)+q))
  apply (h₁.div h₂ (by norm_num)).congr'
  filter_upwards [eventually_ge_atTop (p+q+1)] with m hm
  change (1-(p:ℝ)*(m:ℝ)⁻¹)/(2-((p:ℝ)+(q:ℝ))*(m:ℝ)⁻¹) = _
  have hm₀ : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm₁ : (p:ℝ)+q+1 ≤ m := by exact_mod_cast hm
  have ht : (2:ℝ)*m-p-q ≠ 0 := by linarith
  have ht' : (2:ℝ)-(↑p+↑q)*(m:ℝ)⁻¹ ≠ 0 := by
    intro hz
    have he := congrArg (fun x : ℝ => x*m) hz
    field_simp at he
    linarith
  field_simp
  ring

lemma ratio_symm (m p q : ℕ) : ratio m p q = ratio m q p := by
  unfold ratio
  rw [Nat.choose_symm_add (a := m-p) (b := m-q), Nat.add_comm (m-p) (m-q)]

lemma ratio_step (p q : ℕ) :
    (fun m : ℕ => ratio m (p+1) q) =ᶠ[atTop]
      (fun m : ℕ => ratio m p q * (((m:ℝ)-p)/(2*(m:ℝ)-p-q))) := by
  filter_upwards [eventually_ge_atTop (p+q+1)] with m hm
  have h := Nat.add_one_mul_choose_eq (m-(p+1)+(m-q)) (m-(p+1))
  rw [show m-(p+1)+(m-q)+1 = m-p+(m-q) by omega, show m-(p+1)+1 = m-p by omega] at h
  have hr : (↑(m-p+(m-q)):ℝ) * ↑((m-(p+1)+(m-q)).choose (m-(p+1))) =
      ↑((m-p+(m-q)).choose (m-p)) * ↑(m-p) := by exact_mod_cast h
  rw [Nat.cast_add, Nat.cast_sub (by omega : p ≤ m), Nat.cast_sub (by omega : q ≤ m)] at hr
  have hm₁ : (p:ℝ)+q+1 ≤ m := by exact_mod_cast hm
  have ht : (2:ℝ)*m-p-q ≠ 0 := by linarith
  have hc : (m.centralBinom : ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero m
  unfold ratio
  rw [← mul_div_assoc]
  apply (eq_div_iff ht).2
  field_simp [hc]
  linarith only [hr]

lemma ratio_tendsto (p q : ℕ) : Tendsto (fun m => ratio m p q) atTop (𝓝 ((1/2:ℝ)^(p+q))) := by
  have step (p q : ℕ) (hp : Tendsto (fun m => ratio m p q) atTop (𝓝 ((1/2:ℝ)^(p+q)))) :
      Tendsto (fun m => ratio m (p+1) q) atTop (𝓝 ((1/2:ℝ)^((p+1)+q))) := by
    rw [show p+1+q = (p+q)+1 by omega, pow_succ]
    exact (hp.mul (half_ratio p q)).congr' (ratio_step p q).symm
  induction p with
  | zero =>
    induction q with
    | zero =>
      have h (m : ℕ) : ratio m 0 0 = 1 := by
        unfold ratio
        rw [Nat.sub_zero, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose, div_self]
        exact_mod_cast Nat.centralBinom_ne_zero m
      simp [h]
    | succ q ih =>
      simp_rw [ratio_symm _ 0]
      rw [Nat.zero_add, ← Nat.add_zero (q+1)]
      exact step q 0 (by simpa only [ratio_symm _ q 0, Nat.add_zero, Nat.zero_add] using ih)
  | succ p ih => exact step p q ih

noncomputable def powWeight (r : ℝ) (k : ℕ) := ((k:ℝ)+1)^3 * r^k

lemma summable_powWeight {r : ℝ} (hr : ‖r‖ < 1) : Summable (powWeight r) := by
  have h (j : ℕ) := summable_pow_mul_geometric_of_norm_lt_one j hr
  have he : powWeight r = fun n : ℕ => ((n:ℝ)^3*r^n+3*((n:ℝ)^2*r^n)) + 3*((n:ℝ)^1*r^n) + (n:ℝ)^0*r^n := by
    funext n
    unfold powWeight
    ring
  rw [he]
  exact (((h 3).add ((h 2).mul_left 3)).add ((h 1).mul_left 3)).add (h 0)

lemma powWeight_half_tsum : (∑' k, powWeight (1/2) k) = 52 := by
  let r := (1/2:ℝ)
  let P (k : ℕ) : ℝ := (2*(k:ℝ)^3+12*(k:ℝ)^2+36*(k:ℝ)+52)*r^k
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have h (j : ℕ) := (summable_pow_mul_geometric_of_norm_lt_one j hr).tendsto_atTop_zero
  have hP : Tendsto P atTop (𝓝 0) := by
    have hL := ((((h 3).const_mul 2).add ((h 2).const_mul 12)).add ((h 1).const_mul 36)).add ((h 0).const_mul 52)
    simp only [mul_zero, add_zero] at hL
    convert hL using 1
    funext n
    unfold P
    ring
  have hfin (n : ℕ) : ∑ k ∈ Finset.range n, powWeight r k = 52 - P n := by
    induction n with
    | zero => norm_num [P]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [P, powWeight, Nat.cast_succ, pow_succ, r]; ring
  have hs := (summable_powWeight hr).hasSum.tendsto_sum_nat
  have ht : Tendsto (fun n : ℕ => 52 - P n) atTop (𝓝 52) := by
    simpa using (tendsto_const_nhds (x := (52:ℝ))).sub hP
  exact tendsto_nhds_unique hs (ht.congr fun n => (hfin n).symm)

noncomputable def coeff (m : ℕ) (s : ℕ × ℕ) : ℝ :=
  if s.1 ≤ m ∧ s.2 ≤ m then ((s.1:ℝ)+1)^3*((s.2:ℝ)+1)^3 * ratio m s.1 s.2 else 0

lemma coeff_tsum (m : ℕ) : (∑' s, coeff m s) =
    (↑((∑ p : Fin (m+1), ∑ q : Fin (m+1), ((m-p.val)+(m-q.val)).choose (m-p.val) * ((p.val+1)^3*(q.val+1)^3)) : ℕ) : ℝ) / m.centralBinom := by
  classical
  rw [tsum_eq_sum (s := (Finset.range (m+1)) ×ˢ (Finset.range (m+1))), Finset.sum_product]
  · push_cast
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div]
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro q _
    have hp : p.val ≤ m := Nat.le_of_lt_succ p.isLt
    have hq : q.val ≤ m := Nat.le_of_lt_succ q.isLt
    simp only [coeff, if_pos (show p.val ≤ m ∧ q.val ≤ m from ⟨hp,hq⟩), ratio]
    ring
  · intro b hb
    simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hb
    exact if_neg hb

lemma tendsto_coeff : Tendsto (fun m => ∑' s, coeff m s) atTop (𝓝 2704) := by
  have hn (r : ℝ) (h : 0 ≤ r) (h' : ‖r‖ < 1) : Summable (fun k => ‖powWeight r k‖) := by
    have he (k : ℕ) : ‖powWeight r k‖ = powWeight r k := by rw [Real.norm_of_nonneg]; unfold powWeight; positivity
    simpa only [he] using summable_powWeight h'
  have h3 := hn (3/4) (by norm_num) (by norm_num [Real.norm_eq_abs])
  have h2 := hn (1/2) (by norm_num) (by norm_num [Real.norm_eq_abs])
  let L (s : ℕ × ℕ) := powWeight (1/2) s.1 * powWeight (1/2) s.2
  have hL : (∑' s, L s) = 2704 := by
    rw [show (∑' s, L s) = (∑' k, powWeight (1/2) k) * (∑' k, powWeight (1/2) k) from (tsum_mul_tsum_of_summable_norm h2 h2).symm, powWeight_half_tsum]
    norm_num
  rw [← hL]
  apply tendsto_tsum_of_dominated_convergence (bound := fun s : ℕ × ℕ => 2*(powWeight (3/4) s.1 * powWeight (3/4) s.2))
  · exact (summable_mul_of_summable_norm h3 h3).mul_left 2
  · rintro ⟨p,q⟩
    have H := (ratio_tendsto p q).const_mul (((p:ℝ)+1)^3*((q:ℝ)+1)^3)
    rw [show (((p:ℝ)+1)^3*((q:ℝ)+1)^3) * (1/2)^(p+q) = L (p,q) by simp only [L,powWeight,pow_add]; ring] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (max p q)] with m hm
    simp [coeff, (le_max_left p q).trans hm, (le_max_right p q).trans hm]
  · exact Eventually.of_forall fun m ⟨p,q⟩ => by
      by_cases h : p ≤ m ∧ q ≤ m
      · simp only [coeff, if_pos h]
        rw [Real.norm_of_nonneg (by unfold ratio; positivity)]
        calc
          _ ≤ (((p:ℝ)+1)^3*((q:ℝ)+1)^3) * (2*(3/4:ℝ)^(p+q)) := mul_le_mul_of_nonneg_left (ratio_bound m p q h.1 h.2) (by positivity)
          _ = _ := by simp only [powWeight,pow_add]; ring
      · simp only [coeff, if_neg h, norm_zero]
        unfold powWeight
        positivity

lemma bent_limit : Tendsto (fun m : ℕ => (count (m+2) : ℝ) * Real.sqrt (m+2 : ℕ) / 4^(m+2)) atTop
    (𝓝 (169 / Real.sqrt Real.pi)) := by
  classical
  let G (m : ℕ) := Nat.card {A : Bent m // Good A}
  let B (m : ℕ) := Nat.card {A : Bent m // ¬ Good A}
  have hab (m : ℕ) : count (m+2) = G m+B m := by
    rw [a_card_broom, ← Nat.card_congr (Equiv.sumCompl (@Good m)), Nat.card_sum]
  have hb := negligible B card_bad
  have hg : Tendsto (fun m : ℕ => (G m : ℝ) / m.centralBinom) atTop (𝓝 2704) :=
    tendsto_coeff.congr fun m => by simp only [G, card_good, coeff_tsum]
  have H := ((((hg.mul tendsto_central).mul tendsto_sqrt_shift).div_const 16).add hb)
  rw [show 2704 * (1 / Real.sqrt Real.pi) * 1 / 16 + 0 = 169 / Real.sqrt Real.pi by ring] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hz := (Real.sqrt_pos.2 hm').ne'
  have hp : (m.centralBinom:ℝ) ≠ 0 := by exact_mod_cast Nat.centralBinom_ne_zero m
  rw [hab]
  push_cast
  rw [pow_add]
  norm_num only [Nat.cast_ofNat, show (4:ℝ)^2 = 16 by norm_num]
  field_simp

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a202454.main := by
  let c : ℝ := 169 / Real.sqrt Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  have hs : Tendsto (fun k : ℕ => k-2) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b+2, fun k h => by omega⟩
  have H := (OMA.bent_limit.comp hs).div_const c
  change Tendsto _ atTop (𝓝 (c/c)) at H
  rw [div_self hc.ne'] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 2] with k hk
  change (↑(count (k-2+2)) * Real.sqrt (k-2+2 : ℕ) / 4^(k-2+2)) / c = _
  rw [Nat.sub_add_cancel hk, div_div, mul_comm (4^k : ℝ) c, div_div_eq_mul_div]
