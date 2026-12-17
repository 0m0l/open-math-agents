import OMAStatements.S_mo_91414
import Mathlib

open OMA.S_mo_91414

namespace OMA.P_mo_91414

open Finset

lemma swap_lt_iff {n : ℕ} (a b : Fin n) (hab : b.val = a.val + 1) (p q : Fin n)
    (h1 : ¬(p = a ∧ q = b)) (h2 : ¬(p = b ∧ q = a)) :
    Equiv.swap a b p < Equiv.swap a b q ↔ p < q := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega

lemma len_one {n : ℕ} : coxeterLen (1 : Equiv.Perm (Fin n)) = 0 := by
  unfold coxeterLen
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨p, q⟩ _ ⟨h1, h2⟩
  exact lt_asymm h1 h2

lemma len_simple {n : ℕ} (s : Fin (n - 1)) : coxeterLen (simpleRefl s) = 1 := by
  unfold coxeterLen simpleRefl
  rw [Finset.card_eq_one]
  refine ⟨(⟨s.val, by omega⟩, ⟨s.val + 1, by omega⟩), ?_⟩
  ext ⟨p, q⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega

lemma len_mul_swap {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1) :
    coxeterLen (w * Equiv.swap a b) + (if w b < w a then 1 else 0) =
      coxeterLen w + (if w a < w b then 1 else 0) := by
  classical
  have hne : a ≠ b := by intro h; rw [h] at hab; omega
  have hlt : a < b := by rw [Fin.lt_def]; omega
  set A0 := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1 ∧ ¬ (p.1 = a ∧ p.2 = b))
    with hA0
  have hab0 : (a, b) ∉ A0 := by simp [hA0]
  have hba0 : (b, a) ∉ A0 := by simp [hA0]; intro h; exact absurd h (not_lt.mpr hlt.le)
  have h1 : coxeterLen w = A0.card + (if w b < w a then 1 else 0) := by
    split_ifs with h
    · have : univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) = insert (a, b) A0 := by
        ext ⟨p, q⟩
        simp only [mem_filter, mem_univ, true_and, mem_insert, Prod.mk.injEq, hA0]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hp : p = a ∧ q = b
          · left; exact hp
          · right; exact ⟨h1, h2, hp⟩
        · rintro (⟨rfl, rfl⟩ | ⟨h1, h2, _⟩)
          · exact ⟨hlt, h⟩
          · exact ⟨h1, h2⟩
      rw [coxeterLen, this, card_insert_of_notMem hab0]
    · have : univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1) = A0 := by
        ext ⟨p, q⟩
        simp only [mem_filter, mem_univ, true_and, hA0]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, h2, ?_⟩
          rintro ⟨rfl, rfl⟩; exact h h2
        · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      rw [coxeterLen, this]; simp
  have h2 : coxeterLen (w * Equiv.swap a b) =
      (univ.filter (fun p : Fin n × Fin n =>
        Equiv.swap a b p.1 < Equiv.swap a b p.2 ∧ w p.2 < w p.1)).card := by
    unfold coxeterLen
    apply Finset.card_equiv ((Equiv.swap a b).prodCongr (Equiv.swap a b))
    rintro ⟨p, q⟩
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [Equiv.swap_apply_self]
  have h3 : univ.filter (fun p : Fin n × Fin n =>
        Equiv.swap a b p.1 < Equiv.swap a b p.2 ∧ w p.2 < w p.1) =
      if w a < w b then insert (b, a) A0 else A0 := by
    ext ⟨p, q⟩
    by_cases hpq : p = a ∧ q = b
    · rw [hpq.1, hpq.2]
      have : ¬ b < a := not_lt.mpr hlt.le
      split_ifs <;> simp [hA0, Equiv.swap_apply_left, Equiv.swap_apply_right, this, hne]
    · by_cases hqp : p = b ∧ q = a
      · rw [hqp.1, hqp.2]
        have : ¬ b < a := not_lt.mpr hlt.le
        split_ifs with h <;> simp [hA0, Equiv.swap_apply_left, Equiv.swap_apply_right, this, hlt, h]
      · have key := swap_lt_iff a b hab p q hpq hqp
        split_ifs <;> simp only [hA0, key, mem_filter, mem_univ, true_and, mem_insert,
          Prod.mk.injEq] <;> tauto
  rw [h1, h2, h3]
  split_ifs with ha hb hb
  · exact absurd (lt_trans ha hb) (lt_irrefl _)
  · rw [card_insert_of_notMem hba0]
  · simp
  · exfalso
    have : w a ≠ w b := fun h => hne (w.injective h)
    rcases lt_or_gt_of_ne this with h | h
    · exact ha h
    · exact hb h

lemma len_mul_simple_iff {n : ℕ} (x : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    coxeterLen x < coxeterLen (x * simpleRefl s) ↔
      x ⟨s.val, by omega⟩ < x ⟨s.val + 1, by omega⟩ := by
  have h := len_mul_swap x ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ rfl
  have hne : x ⟨s.val, by omega⟩ ≠ x ⟨s.val + 1, by omega⟩ := by
    intro h'; have := x.injective h'; simp [Fin.ext_iff] at this
  unfold simpleRefl
  constructor
  · intro hl
    by_contra hc
    have hc' : x ⟨s.val + 1, by omega⟩ < x ⟨s.val, by omega⟩ :=
      lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne)
    rw [if_pos hc', if_neg hc] at h
    omega
  · intro hl
    have : ¬ x ⟨s.val + 1, by omega⟩ < x ⟨s.val, by omega⟩ := not_lt.mpr hl.le
    rw [if_pos hl, if_neg this] at h
    omega

lemma len_inv {n : ℕ} (w : Equiv.Perm (Fin n)) : coxeterLen w⁻¹ = coxeterLen w := by
  unfold coxeterLen
  apply Finset.card_nbij' (fun p => (w⁻¹ p.2, w⁻¹ p.1)) (fun p => (w p.2, w p.1))
  · rintro ⟨p, q⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    refine ⟨mem_univ _, hp.2.2, ?_⟩
    simpa using hp.2.1
  · rintro ⟨p, q⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
    refine ⟨mem_univ _, hp.2.2, ?_⟩
    simpa using hp.2.1
  · rintro ⟨p, q⟩ _; simp
  · rintro ⟨p, q⟩ _; simp

lemma len_swap_mul {n : ℕ} (y : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1) :
    coxeterLen (Equiv.swap a b * y) + (if y⁻¹ b < y⁻¹ a then 1 else 0) =
      coxeterLen y + (if y⁻¹ a < y⁻¹ b then 1 else 0) := by
  have : coxeterLen (Equiv.swap a b * y) = coxeterLen (y⁻¹ * Equiv.swap a b) := by
    rw [← len_inv (Equiv.swap a b * y), mul_inv_rev, Equiv.swap_inv]
  rw [this, ← len_inv y]
  exact len_mul_swap y⁻¹ a b hab

/-- exact left length change -/
lemma len_simple_mul {n : ℕ} (y : Equiv.Perm (Fin n)) (s : Fin (n - 1)) :
    coxeterLen (simpleRefl s * y) + (if y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ then 1 else 0) =
      coxeterLen y + (if y⁻¹ ⟨s.val, by omega⟩ < y⁻¹ ⟨s.val + 1, by omega⟩ then 1 else 0) :=
  len_swap_mul y _ _ rfl

lemma left_desc_of_lt {n : ℕ} (y : Equiv.Perm (Fin n)) (s : Fin (n - 1))
    (h : coxeterLen (simpleRefl s * y) < coxeterLen y) :
    y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ ∧
      coxeterLen (simpleRefl s * y) + 1 = coxeterLen y := by
  have e := len_simple_mul y s
  have hne : y⁻¹ ⟨s.val, by omega⟩ ≠ y⁻¹ ⟨s.val + 1, by omega⟩ := by
    intro h'; have := y⁻¹.injective h'; simp [Fin.ext_iff] at this
  by_cases h1 : y⁻¹ ⟨s.val, by omega⟩ < y⁻¹ ⟨s.val + 1, by omega⟩
  · have : ¬ y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ := not_lt.mpr h1.le
    rw [if_pos h1, if_neg this] at e; omega
  · have h2 : y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ :=
      lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hne)
    rw [if_pos h2, if_neg h1] at e
    exact ⟨h2, by omega⟩

lemma minRep_iff {n : ℕ} (J : Finset (Fin (n - 1))) (x : Equiv.Perm (Fin n)) :
    IsMinCosetRep J x ↔ ∀ s ∈ J, x ⟨s.val, by omega⟩ < x ⟨s.val + 1, by omega⟩ := by
  unfold IsMinCosetRep
  exact forall₂_congr (fun s _ => len_mul_simple_iff x s)

lemma deodhar {n : ℕ} (J : Finset (Fin (n - 1))) (y : Equiv.Perm (Fin n)) (s : Fin (n - 1))
    (hy : IsMinCosetRep J y) (h : coxeterLen (simpleRefl s * y) < coxeterLen y) :
    IsMinCosetRep J (simpleRefl s * y) := by
  obtain ⟨hd, -⟩ := left_desc_of_lt y s h
  rw [minRep_iff] at hy ⊢
  intro t ht
  have hyt := hy t ht
  simp only [Equiv.Perm.mul_apply, simpleRefl]
  rw [swap_lt_iff _ _ rfl]
  · exact hyt
  · rintro ⟨h1, h2⟩
    have e1 : y⁻¹ ⟨s.val, by omega⟩ = ⟨t.val, by omega⟩ := by rw [← h1]; simp
    have e2 : y⁻¹ ⟨s.val + 1, by omega⟩ = ⟨t.val + 1, by omega⟩ := by rw [← h2]; simp
    rw [e1, e2, Fin.lt_def] at hd
    simp at hd
  · rintro ⟨h1, h2⟩
    rw [h1, h2, Fin.lt_def] at hyt
    simp at hyt

lemma eq_one_of_mono {n : ℕ} (w : Equiv.Perm (Fin n))
    (h : ∀ s : Fin (n - 1), w ⟨s.val, by omega⟩ < w ⟨s.val + 1, by omega⟩) : w = 1 := by
  obtain _ | m := n
  · exact Subsingleton.elim _ _
  have hmono : StrictMono (w : Fin (m + 1) → Fin (m + 1)) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have e1 : (Fin.castSucc i) = (⟨i.val, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
    have e2 : i.succ = (⟨i.val + 1, by omega⟩ : Fin (m + 1)) := Fin.ext rfl
    rw [e1, e2]
    exact h ⟨i.val, by omega⟩
  have : (w : Fin (m + 1) → Fin (m + 1)) = id :=
    (hmono.range_inj strictMono_id).mp (by rw [Equiv.range_eq_univ, Set.range_id])
  exact Equiv.ext (fun a => congrFun this a)

lemma exists_desc {n : ℕ} (y : Equiv.Perm (Fin n)) (hy : y ≠ 1) :
    ∃ s : Fin (n - 1), y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ := by
  by_contra hcon
  push Not at hcon
  apply hy
  have : y⁻¹ = 1 := by
    apply eq_one_of_mono
    intro s
    refine lt_of_le_of_ne (hcon s) ?_
    intro h'; have := y⁻¹.injective h'; simp [Fin.ext_iff] at this
  rw [inv_eq_one] at this; exact this

lemma desc_step {n : ℕ} (J : Finset (Fin (n - 1))) (y : Equiv.Perm (Fin n))
    (hy : IsMinCosetRep J y) (hy1 : y ≠ 1) :
    ∃ s : Fin (n - 1), y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩ ∧
      IsMinCosetRep J (simpleRefl s * y) ∧ coxeterLen (simpleRefl s * y) + 1 = coxeterLen y := by
  obtain ⟨s, hs⟩ := exists_desc y hy1
  have e := len_simple_mul y s
  have : ¬ y⁻¹ ⟨s.val, by omega⟩ < y⁻¹ ⟨s.val + 1, by omega⟩ := not_lt.mpr hs.le
  rw [if_pos hs, if_neg this] at e
  exact ⟨s, hs, deodhar J y s hy (by omega), by omega⟩

lemma minRep_one {n : ℕ} (J : Finset (Fin (n - 1))) : IsMinCosetRep J (1 : Equiv.Perm (Fin n)) := by
  intro s _
  rw [one_mul, len_one, len_simple]; omega

lemma len_eq_zero {n : ℕ} (w : Equiv.Perm (Fin n)) (h : coxeterLen w = 0) : w = 1 := by
  by_contra hw
  obtain ⟨s, hs⟩ := exists_desc w hw
  have e := len_simple_mul w s
  have : ¬ w⁻¹ ⟨s.val, by omega⟩ < w⁻¹ ⟨s.val + 1, by omega⟩ := not_lt.mpr hs.le
  rw [if_pos hs, if_neg this] at e
  omega

/-! Bruhat order -/

lemma cnt_split {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    (univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j)).card =
      (univ.filter (fun a : Fin n => a < i ∧ w a ≤ j)).card + (if w i ≤ j then 1 else 0) := by
  split_ifs with h
  · have : univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) =
        insert i (univ.filter (fun a : Fin n => a < i ∧ w a ≤ j)) := by
      ext a; simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h1 with h1 | h1
        · right; exact ⟨h1, h2⟩
        · left; exact h1
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨le_refl _, h⟩
        · exact ⟨h1.le, h2⟩
    rw [this, card_insert_of_notMem]; simp
  · have : univ.filter (fun a : Fin n => a ≤ i ∧ w a ≤ j) =
        univ.filter (fun a : Fin n => a < i ∧ w a ≤ j) := by
      ext a; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_eq_of_le h1 with h1 | h1
        · exact ⟨h1, h2⟩
        · subst h1; exact absurd h2 h
      · rintro ⟨h1, h2⟩; exact ⟨h1.le, h2⟩
    rw [this]; simp

lemma cnt_lt_eq {n : ℕ} (x y : Equiv.Perm (Fin n))
    (heq : ∀ i j : Fin n, (univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card =
      (univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card) (i j : Fin n) :
    (univ.filter (fun a : Fin n => a < i ∧ x a ≤ j)).card =
      (univ.filter (fun a : Fin n => a < i ∧ y a ≤ j)).card := by
  by_cases hi : i.val = 0
  · have e : ∀ w : Equiv.Perm (Fin n), univ.filter (fun a : Fin n => a < i ∧ w a ≤ j) = ∅ := by
      intro w; rw [Finset.filter_eq_empty_iff]; rintro a _ ⟨h1, _⟩
      rw [Fin.lt_def] at h1; omega
    rw [e x, e y]
  · have e : ∀ w : Equiv.Perm (Fin n), univ.filter (fun a : Fin n => a < i ∧ w a ≤ j) =
        univ.filter (fun a : Fin n => a ≤ (⟨i.val - 1, by omega⟩ : Fin n) ∧ w a ≤ j) := by
      intro w; ext a; simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.le_def]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    rw [e x, e y, heq]

lemma bruhat_antisymm {n : ℕ} (x y : Equiv.Perm (Fin n)) (h1 : BruhatLe x y) (h2 : BruhatLe y x) :
    x = y := by
  have heq : ∀ i j : Fin n, (univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card =
      (univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card :=
    fun i j => le_antisymm (h2 i j) (h1 i j)
  have hind : ∀ i j : Fin n, (x i ≤ j ↔ y i ≤ j) := by
    intro i j
    have e := heq i j
    rw [cnt_split x i j, cnt_split y i j, cnt_lt_eq x y heq i j] at e
    constructor
    · intro h; by_contra h'; rw [if_pos h, if_neg h'] at e; omega
    · intro h; by_contra h'; rw [if_pos h, if_neg h'] at e; omega
  ext i
  have a1 := (hind i (x i)).mp le_rfl
  have a2 := (hind i (y i)).mpr le_rfl
  rw [le_antisymm a2 a1]

lemma bruhat_cover {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n) (hab : b.val = a.val + 1)
    (h : w⁻¹ a < w⁻¹ b) : BruhatLe w (Equiv.swap a b * w) := by
  intro i j
  have hne : a ≠ b := by intro h; rw [h] at hab; omega
  by_cases hj : j = a
  · subst hj
    apply Finset.card_le_card_of_injOn (fun c => if c = w⁻¹ b then w⁻¹ j else c)
    · intro c hc
      rw [Finset.mem_coe, Finset.mem_filter] at hc
      rw [Finset.mem_coe, Finset.mem_filter]
      replace hc := hc.2
      rw [Equiv.Perm.mul_apply] at hc
      refine ⟨mem_univ _, ?_⟩
      beta_reduce
      split_ifs with hcb
      · refine ⟨le_trans h.le (hcb ▸ hc.1), by simp⟩
      · refine ⟨hc.1, ?_⟩
        have hc2 := hc.2
        have hwb : w c ≠ b := by intro e; apply hcb; rw [← e]; simp
        rw [Equiv.swap_apply_def] at hc2
        split_ifs at hc2 with e1 e2
        · rw [Fin.le_def] at hc2; omega
        all_goals first | exact hc2 | exact absurd ‹w c = b› hwb
    · intro c1 hc1 c2 hc2 e
      rw [Finset.mem_coe, Finset.mem_filter] at hc1 hc2
      replace hc1 := hc1.2
      replace hc2 := hc2.2
      have hpa : ∀ c, Equiv.swap j b (w c) ≤ j → w c ≠ j := by
        intro c hc e'; rw [e', Equiv.swap_apply_left, Fin.le_def] at hc; omega
      simp only at e
      split_ifs at e with e1 e2 e2
      · rw [e1, e2]
      · exfalso; apply hpa c2 hc2.2; rw [← e]; simp
      · exfalso; apply hpa c1 hc1.2; rw [e]; simp
      · exact e
  · apply Finset.card_le_card
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    replace hc := hc.2
    refine ⟨mem_univ _, hc.1, ?_⟩
    have hc2 := hc.2
    rw [Equiv.Perm.mul_apply] at hc2
    rw [Equiv.swap_apply_def] at hc2
    have hj' : j.val ≠ a.val := fun e => hj (Fin.ext e)
    split_ifs at hc2 with e1 e2
    · rw [e1]; rw [Fin.le_def] at hc2 ⊢; omega
    · rw [e2]; rw [Fin.le_def] at hc2 ⊢; omega
    · exact hc2

lemma bruhat_one_le_simple {n : ℕ} (y : Equiv.Perm (Fin n)) (s : Fin (n - 1))
    (h : y⁻¹ ⟨s.val + 1, by omega⟩ < y⁻¹ ⟨s.val, by omega⟩) :
    BruhatLe (simpleRefl s * y) y := by
  have := bruhat_cover (simpleRefl s * y) ⟨s.val, by omega⟩ ⟨s.val + 1, by omega⟩ rfl ?_
  · unfold simpleRefl at this ⊢
    rwa [← mul_assoc, Equiv.swap_mul_self, one_mul] at this
  · unfold simpleRefl
    rw [mul_inv_rev, Equiv.swap_inv]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact h

end OMA.P_mo_91414

namespace OMA.P_mo_91414

open Finset Polynomial

lemma ss_mul {n : ℕ} (s : Fin (n - 1)) (y : Equiv.Perm (Fin n)) :
    simpleRefl s * (simpleRefl s * y) = y := by
  unfold simpleRefl; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

lemma len_simple_ne {n : ℕ} (s : Fin (n - 1)) (y : Equiv.Perm (Fin n)) :
    coxeterLen (simpleRefl s * y) ≠ coxeterLen y := by
  have e := len_simple_mul y s
  have hne : y⁻¹ ⟨s.val, by omega⟩ ≠ y⁻¹ ⟨s.val + 1, by omega⟩ := by
    intro h'; have := y⁻¹.injective h'; simp [Fin.ext_iff] at this
  split_ifs at e with h1 h2 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · omega
  · omega
  · exact absurd (lt_of_le_of_ne (not_lt.mp h2) (Ne.symm hne)) h1

lemma hecke_quad {n : ℕ} (J : Finset (Fin (n - 1))) (u : Bool) (s : Fin (n - 1))
    (v : Equiv.Perm (Fin n) → Polynomial ℤ) (y : Equiv.Perm (Fin n)) (hy : IsMinCosetRep J y) :
    heckeTilde J u s (heckeT J u s v) y = Polynomial.X * v y := by
  have hne := len_simple_ne s y
  simp only [heckeTilde, heckeT, ss_mul]
  by_cases hsy : IsMinCosetRep J (simpleRefl s * y)
  · by_cases hl : coxeterLen (simpleRefl s * y) < coxeterLen y
    · have hl' : ¬ coxeterLen y < coxeterLen (simpleRefl s * y) := by omega
      simp only [hy, hsy, hl, hl', ss_mul, ↓reduceIte]; ring
    · have hl' : coxeterLen y < coxeterLen (simpleRefl s * y) := by omega
      simp only [hy, hsy, hl, hl', ss_mul, ↓reduceIte]; ring
  · cases u <;> simp only [hy, hsy, ↓reduceIte, Bool.false_eq_true] <;> ring

lemma barBasis_unique {n : ℕ} (J : Finset (Fin (n - 1))) (u : Bool)
    (B₁ B₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (h1 : IsParabolicBarBasis J u B₁) (h2 : IsParabolicBarBasis J u B₂) :
    ∀ y, IsMinCosetRep J y → ∀ x, B₁ y x = B₂ y x := by
  suffices H : ∀ k, ∀ y, coxeterLen y = k → IsMinCosetRep J y → ∀ x, B₁ y x = B₂ y x from
    fun y => H _ y rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hk hy x
    by_cases hy1 : y = 1
    · subst hy1; rw [h1.1, h2.1]
    · obtain ⟨s, -, hsy, hl⟩ := desc_step J y hy hy1
      rw [h1.2.2 y hy s hsy (by omega) x, h2.2.2 y hy s hsy (by omega) x]
      have : B₁ (simpleRefl s * y) = B₂ (simpleRefl s * y) :=
        funext (ih _ (by omega) _ rfl hsy)
      rw [this]

lemma polyRev_zero (d : ℕ) : polyRev d 0 = 0 := by simp [polyRev]

lemma polyRev_one (d : ℕ) : polyRev d 1 = Polynomial.X ^ d := by
  unfold polyRev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [Polynomial.coeff_one, hk]
  · intro h; simp at h

lemma polyRev_sub (d : ℕ) (p q : Polynomial ℤ) : polyRev d (p - q) = polyRev d p - polyRev d q := by
  unfold polyRev
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.coeff_sub, Polynomial.C_sub, sub_mul]

lemma polyRev_coeff_low (d : ℕ) (p : Polynomial ℤ) (hp : ∀ i, d ≤ 2 * i → p.coeff i = 0)
    (k : ℕ) (hk : 2 * k < d) : (polyRev d p).coeff k = 0 := by
  unfold polyRev
  rw [Polynomial.finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.mem_range] at hi
    apply hp; omega
  · rfl

lemma mul_coeff_low (p q : Polynomial ℤ) (k : ℕ) (hp : ∀ j ≤ k, p.coeff j = 0) :
    (p * q).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [hp x.1 (by omega), zero_mul]

lemma KL_unique {n : ℕ} (J : Finset (Fin (n - 1)))
    (B P₁ P₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hBlow : ∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → coxeterLen z < coxeterLen x → B z x = 0)
    (h1 : IsParabolicKL J B P₁) (h2 : IsParabolicKL J B P₂) :
    ∀ x y, IsMinCosetRep J x → IsMinCosetRep J y → P₁ x y = P₂ x y := by
  classical
  intro x y hx hy
  obtain ⟨a1, b1, c1, d1⟩ := h1 y hy
  obtain ⟨a2, b2, c2, d2⟩ := h2 y hy
  have base : ∀ z, IsMinCosetRep J z → ¬ coxeterLen z < coxeterLen y → P₁ z y = P₂ z y := by
    intro z hz hlt
    by_cases hzy : z = y
    · rw [hzy, a1, a2]
    · rw [b1 z (Or.inr ⟨hzy, by omega⟩), b2 z (Or.inr ⟨hzy, by omega⟩)]
  suffices H : ∀ m, ∀ x, IsMinCosetRep J x → coxeterLen y - coxeterLen x = m →
      coxeterLen x < coxeterLen y → P₁ x y = P₂ x y by
    by_cases hlt : coxeterLen x < coxeterLen y
    · exact H _ x hx rfl hlt
    · exact base x hx hlt
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hm hlt
    have hall : ∀ z, IsMinCosetRep J z → coxeterLen x < coxeterLen z → P₁ z y = P₂ z y := by
      intro z hz hxz
      by_cases hzy : coxeterLen z < coxeterLen y
      · exact ih _ (by omega) z hz rfl hzy
      · exact base z hz hzy
    rw [← sub_eq_zero]
    ext k
    rw [Polynomial.coeff_sub, Polynomial.coeff_zero]
    by_cases hk : coxeterLen y - coxeterLen x ≤ 2 * k
    · rw [c1 x hx hlt k hk, c2 x hx hlt k hk, sub_zero]
    · rw [← d1 x hx, ← d2 x hx, ← Polynomial.coeff_sub, ← Finset.sum_sub_distrib,
        Polynomial.finset_sum_coeff]
      apply Finset.sum_eq_zero
      intro z hz
      have hz' : IsMinCosetRep J z := (Finset.mem_filter.mp hz).2
      rw [← sub_mul, ← polyRev_sub]
      rcases lt_trichotomy (coxeterLen z) (coxeterLen x) with hzx | hzx | hzx
      · rw [hBlow z x hz' hx hzx, mul_zero, Polynomial.coeff_zero]
      · apply mul_coeff_low
        intro j hj
        apply polyRev_coeff_low
        · intro i hi
          rw [Polynomial.coeff_sub, c1 z hz' (by omega) i (by omega),
            c2 z hz' (by omega) i (by omega), sub_zero]
        · omega
      · rw [hall z hz' hzx, sub_self, polyRev_zero, zero_mul, Polynomial.coeff_zero]

lemma KL_support {n : ℕ} (J : Finset (Fin (n - 1)))
    (B P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Polynomial ℤ)
    (hBd : ∀ x, IsMinCosetRep J x → B x x = 1)
    (hBs : ∀ z x, IsMinCosetRep J z → IsMinCosetRep J x → B z x ≠ 0 → BruhatLe x z)
    (hP : IsParabolicKL J B P) :
    ∀ x y, IsMinCosetRep J x → IsMinCosetRep J y → P x y ≠ 0 → BruhatLe x y := by
  classical
  intro x y hx hy
  obtain ⟨a1, b1, c1, d1⟩ := hP y hy
  let up : Equiv.Perm (Fin n) → Finset (Equiv.Perm (Fin n)) := fun w => univ.filter (fun v => BruhatLe w v)
  suffices H : ∀ k, ∀ x, IsMinCosetRep J x → (up x).card = k → P x y ≠ 0 → BruhatLe x y from
    H _ x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hk hP0
    by_cases hxy : x = y
    · rw [hxy]; exact fun i j => le_rfl
    have hlt : coxeterLen x < coxeterLen y := by
      by_contra h
      exact hP0 (b1 x (Or.inr ⟨hxy, by omega⟩))
    have hex : ∃ z ∈ univ.filter (IsMinCosetRep J), z ≠ x ∧
        polyRev (coxeterLen y - coxeterLen z) (P z y) * B z x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have e := d1 x hx
      rw [Finset.sum_eq_single x (fun z hz hzx => hcon z hz hzx)
        (fun h => absurd (Finset.mem_filter.mpr ⟨mem_univ _, hx⟩) h), hBd x hx, mul_one] at e
      apply hP0
      ext k
      rw [Polynomial.coeff_zero]
      by_cases hk : coxeterLen y - coxeterLen x ≤ 2 * k
      · exact c1 x hx hlt k hk
      · rw [← e]
        apply polyRev_coeff_low
        · intro i hi; exact c1 x hx hlt i hi
        · omega
    obtain ⟨z, hz, hzx, hne⟩ := hex
    have hz' : IsMinCosetRep J z := (Finset.mem_filter.mp hz).2
    have hBz : B z x ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hPz : P z y ≠ 0 := fun h => hne (by rw [h, polyRev_zero, zero_mul])
    have hxz : BruhatLe x z := hBs z x hz' hx hBz
    have hsub : up z ⊂ up x := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, ?_, ?_⟩
        · simp only [up, Finset.mem_filter, mem_univ, true_and]; exact fun i j => le_rfl
        · simp only [up, Finset.mem_filter, mem_univ, true_and]
          intro hzx'
          exact hzx (bruhat_antisymm z x hzx' hxz)
      · intro v hv
        simp only [up, Finset.mem_filter, mem_univ, true_and] at hv ⊢
        exact fun i j => le_trans (hv i j) (hxz i j)
    have hzy := ih _ (hk ▸ Finset.card_lt_card hsub) z hz' rfl hPz
    exact fun i j => le_trans (hzy i j) (hxz i j)

/-! ## The projective-space family -/

lemma proj_mem {n : ℕ} (s : Fin (n - 1)) : s ∈ projParabolic n ↔ s.val + 1 < n - 1 := by
  simp [projParabolic]

lemma proj_step {n : ℕ} {x : Equiv.Perm (Fin n)} (hx : IsMinCosetRep (projParabolic n) x)
    (p : Fin n) (hp : p.val + 1 < n - 1) : x p < x ⟨p.val + 1, by omega⟩ := by
  rw [minRep_iff] at hx
  exact hx ⟨p.val, by omega⟩ ((proj_mem _).mpr hp)

lemma proj_inc {n : ℕ} {x : Equiv.Perm (Fin n)} (hx : IsMinCosetRep (projParabolic n) x) :
    ∀ k : ℕ, ∀ p q : Fin n, q.val = p.val + k + 1 → q.val < n - 1 → x p < x q := by
  intro k
  induction k with
  | zero =>
    intro p q hq hq'
    have := proj_step hx p (by omega)
    have e : (⟨p.val + 1, by omega⟩ : Fin n) = q := Fin.ext (by simp; omega)
    rwa [e] at this
  | succ k ih =>
    intro p q hq hq'
    have h1 := ih p ⟨p.val + k + 1, by omega⟩ rfl (by simp; omega)
    have h2 := proj_step hx ⟨p.val + k + 1, by omega⟩ (by simp; omega)
    have e : (⟨p.val + k + 1 + 1, by omega⟩ : Fin n) = q := Fin.ext (by simp; omega)
    simp only at h2
    rw [e] at h2
    exact lt_trans h1 h2

lemma proj_lt {n : ℕ} {x : Equiv.Perm (Fin n)} (hx : IsMinCosetRep (projParabolic n) x)
    (p q : Fin n) (hpq : p < q) (hq : q.val < n - 1) : x p < x q :=
  proj_inc hx (q.val - p.val - 1) p q (by rw [Fin.lt_def] at hpq; omega) hq

lemma proj_len {n : ℕ} (hn : 2 ≤ n) {x : Equiv.Perm (Fin n)}
    (hx : IsMinCosetRep (projParabolic n) x) :
    coxeterLen x = n - 1 - (x ⟨n - 1, by omega⟩).val := by
  set L : Fin n := ⟨n - 1, by omega⟩ with hL
  have hq : ∀ p q : Fin n, p < q → x q < x p → q = L := by
    intro p q hpq hqp
    by_contra hne
    have : q.val < n - 1 := by
      have := q.isLt
      have : q.val ≠ n - 1 := fun e => hne (Fin.ext e)
      omega
    exact absurd (proj_lt hx p q hpq this) (not_lt.mpr hqp.le)
  have hc : (univ.filter (fun v : Fin n => x L < v)).card = n - 1 - (x L).val := by
    have : univ.filter (fun v : Fin n => x L < v) = Finset.Ioi (x L) := by ext; simp
    rw [this, Fin.card_Ioi]
  rw [← hc]
  unfold coxeterLen
  apply Finset.card_nbij' (fun p => x p.1) (fun v => (x⁻¹ v, L))
  · rintro ⟨p, q⟩ h
    rw [Finset.mem_coe, Finset.mem_filter] at h ⊢
    refine ⟨mem_univ _, ?_⟩
    have := hq p q h.2.1 h.2.2
    rw [this] at h
    exact h.2.2
  · intro v h
    rw [Finset.mem_coe, Finset.mem_filter] at h ⊢
    refine ⟨mem_univ _, ?_, ?_⟩
    · have hv : x⁻¹ v ≠ L := by
        intro e; have h2 := h.2; rw [← e] at h2; simp at h2
      rw [Fin.lt_def]
      have := (x⁻¹ v).isLt
      have : (x⁻¹ v).val ≠ n - 1 := fun e => hv (Fin.ext e)
      simp only [hL]
      omega
    · simpa using h.2
  · rintro ⟨p, q⟩ h
    rw [Finset.mem_coe, Finset.mem_filter] at h
    have := hq p q h.2.1 h.2.2
    simp [this]
  · intro v _; simp

def restrictP {n : ℕ} (w : Equiv.Perm (Fin n)) : Fin (n - 1) → Fin n :=
  fun p => w (Fin.castLE (Nat.sub_le n 1) p)

lemma restrictP_mono {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : IsMinCosetRep (projParabolic n) w) :
    StrictMono (restrictP w) := by
  intro p q hpq
  apply proj_lt hw
  · exact hpq
  · exact q.isLt

lemma restrictP_range {n : ℕ} (hn : 2 ≤ n) (w : Equiv.Perm (Fin n)) :
    Set.range (restrictP w) = {v | v ≠ w ⟨n - 1, by omega⟩} := by
  ext v
  simp only [Set.mem_range, Set.mem_setOf_eq, restrictP]
  constructor
  · rintro ⟨p, rfl⟩ e
    have := w.injective e
    rw [Fin.ext_iff] at this
    simp at this
    omega
  · intro hv
    have h1 : w⁻¹ v ≠ ⟨n - 1, by omega⟩ := by intro e; apply hv; rw [← e]; simp
    have h2 := (w⁻¹ v).isLt
    have h3 : (w⁻¹ v).val ≠ n - 1 := fun e => h1 (Fin.ext e)
    refine ⟨⟨(w⁻¹ v).val, by omega⟩, ?_⟩
    have : Fin.castLE (Nat.sub_le n 1) (⟨(w⁻¹ v).val, by omega⟩ : Fin (n - 1)) = w⁻¹ v := Fin.ext rfl
    rw [this]; simp

lemma proj_inj {n : ℕ} (hn : 2 ≤ n) {x z : Equiv.Perm (Fin n)}
    (hx : IsMinCosetRep (projParabolic n) x) (hz : IsMinCosetRep (projParabolic n) z)
    (h : x ⟨n - 1, by omega⟩ = z ⟨n - 1, by omega⟩) : x = z := by
  have := ((restrictP_mono hx).range_inj (restrictP_mono hz)).mp
    (by rw [restrictP_range hn, restrictP_range hn, h])
  ext c
  by_cases hc : c.val < n - 1
  · have e := congrFun this ⟨c.val, hc⟩
    have e2 : Fin.castLE (Nat.sub_le n 1) (⟨c.val, hc⟩ : Fin (n - 1)) = c := Fin.ext rfl
    simp only [restrictP, e2] at e
    rw [e]
  · have : c = ⟨n - 1, by omega⟩ := Fin.ext (by have := c.isLt; simp; omega)
    rw [this, h]

lemma proj_lenInj {n : ℕ} (hn : 2 ≤ n) {x z : Equiv.Perm (Fin n)}
    (hx : IsMinCosetRep (projParabolic n) x) (hz : IsMinCosetRep (projParabolic n) z)
    (h : coxeterLen x = coxeterLen z) : x = z := by
  rw [proj_len hn hx, proj_len hn hz] at h
  apply proj_inj hn hx hz
  have := (x ⟨n - 1, by omega⟩).isLt
  have := (z ⟨n - 1, by omega⟩).isLt
  exact Fin.ext (by omega)

lemma proj_last {n : ℕ} (hn : 2 ≤ n) (s : Fin (n - 1)) {w : Equiv.Perm (Fin n)}
    (hw : IsMinCosetRep (projParabolic n) w)
    (hsw : IsMinCosetRep (projParabolic n) (simpleRefl s * w)) :
    w ⟨n - 1, by omega⟩ = ⟨s.val, by omega⟩ ∨ w ⟨n - 1, by omega⟩ = ⟨s.val + 1, by omega⟩ := by
  by_contra hcon
  push Not at hcon
  have e : (simpleRefl s * w) ⟨n - 1, by omega⟩ = w ⟨n - 1, by omega⟩ := by
    simp only [Equiv.Perm.mul_apply, simpleRefl]
    exact Equiv.swap_apply_of_ne_of_ne hcon.1 hcon.2
  have h2 := proj_inj hn hsw hw e
  have h3 : simpleRefl s = 1 := by
    have := congrArg (· * w⁻¹) h2
    simpa using this
  have h4 := congrArg (fun f => f ⟨s.val, by omega⟩) h3
  simp only [simpleRefl, Equiv.swap_apply_left, Equiv.Perm.one_apply, Fin.ext_iff] at h4
  omega

lemma proj_S {n : ℕ} (hn : 2 ≤ n) (s : Fin (n - 1)) {x y : Equiv.Perm (Fin n)}
    (hy : IsMinCosetRep (projParabolic n) y)
    (hsy : IsMinCosetRep (projParabolic n) (simpleRefl s * y))
    (hx : IsMinCosetRep (projParabolic n) x)
    (hsx : IsMinCosetRep (projParabolic n) (simpleRefl s * x)) :
    x = y ∨ x = simpleRefl s * y := by
  have hne : (⟨s.val, by omega⟩ : Fin n) ≠ ⟨s.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  rcases proj_last hn s hy hsy with h1 | h1 <;> rcases proj_last hn s hx hsx with h2 | h2
  · left; exact proj_inj hn hx hy (h2.trans h1.symm)
  · right; apply proj_inj hn hx hsy
    simp only [Equiv.Perm.mul_apply, simpleRefl, h1, h2, Equiv.swap_apply_left]
  · right; apply proj_inj hn hx hsy
    simp only [Equiv.Perm.mul_apply, simpleRefl, h1, h2, Equiv.swap_apply_right]
  · left; exact proj_inj hn hx hy (h2.trans h1.symm)

lemma proj_top {n : ℕ} (hn : 2 ≤ n) :
    ∃ z, IsMinCosetRep (projParabolic n) z ∧ coxeterLen z = n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hL : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
  have hW : IsMinCosetRep (projParabolic (m + 1)) (finRotate (m + 1)) := by
    rw [minRep_iff]
    intro s hs
    rw [proj_mem] at hs
    have h1 : (⟨s.val, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
      simp [Fin.ext_iff]; omega
    have h2 : (⟨s.val + 1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m := by
      simp [Fin.ext_iff]; omega
    rw [Fin.lt_def, coe_finRotate_of_ne_last h1, coe_finRotate_of_ne_last h2]
    simp
  refine ⟨finRotate (m + 1), hW, ?_⟩
  rw [proj_len (by omega) hW, hL, finRotate_last]
  simp

lemma proj_exists {n : ℕ} (hn : 2 ≤ n) :
    ∀ j, j ≤ n - 1 → ∃ z, IsMinCosetRep (projParabolic n) z ∧ coxeterLen z = n - 1 - j := by
  intro j
  induction j with
  | zero => intro _; simpa using proj_top hn
  | succ j ih =>
    intro hj
    obtain ⟨z, hz, hl⟩ := ih (by omega)
    have hz1 : z ≠ 1 := by intro e; rw [e, len_one] at hl; omega
    obtain ⟨s, -, hsz, hl'⟩ := desc_step _ z hz hz1
    exact ⟨_, hsz, by omega⟩

lemma proj_sum_len {n : ℕ} (hn : 2 ≤ n) [DecidablePred (IsMinCosetRep (projParabolic n))]
    (g : ℕ → Polynomial ℤ) :
    ∑ z ∈ univ.filter (IsMinCosetRep (projParabolic n)), g (coxeterLen z) =
      ∑ k ∈ range n, g k := by
  rw [← Finset.sum_image (g := coxeterLen) (f := g)]
  · congr 1
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [proj_len hn hz]; omega
    · intro hk
      obtain ⟨z, hz, hl⟩ := proj_exists hn (n - 1 - k) (by omega)
      exact ⟨z, hz, by omega⟩
  · intro x hx z hz h
    exact proj_lenInj hn (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hz).2 h

lemma proj_chain {n : ℕ} (hn : 2 ≤ n) :
    ∀ k, ∀ x y : Equiv.Perm (Fin n), IsMinCosetRep (projParabolic n) x →
      IsMinCosetRep (projParabolic n) y → coxeterLen y = coxeterLen x + k → BruhatLe x y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hy h
    rw [proj_lenInj hn hx hy (by omega)]
    exact fun i j => le_rfl
  | succ k ih =>
    intro x y hx hy h
    have hy1 : y ≠ 1 := by intro e; rw [e, len_one] at h; omega
    obtain ⟨s, hd, hsy, hl⟩ := desc_step _ y hy hy1
    have h1 := ih x _ hx hsy (by omega)
    have h2 := bruhat_one_le_simple y s hd
    exact fun i j => le_trans (h2 i j) (h1 i j)

lemma proj_bruhat_iff {n : ℕ} (hn : 2 ≤ n) {x y : Equiv.Perm (Fin n)}
    (hx : IsMinCosetRep (projParabolic n) x) (hy : IsMinCosetRep (projParabolic n) y) :
    BruhatLe x y ↔ coxeterLen x ≤ coxeterLen y := by
  constructor
  · intro h
    by_contra hc
    have h2 := proj_chain hn (coxeterLen x - coxeterLen y) y x hy hx (by omega)
    have := bruhat_antisymm x y h h2
    rw [this] at hc; omega
  · intro h
    exact proj_chain hn (coxeterLen y - coxeterLen x) x y hx hy (by omega)

noncomputable def kap (u : Bool) : Polynomial ℤ := (if u then Polynomial.X else -1) - (Polynomial.X - 1)

noncomputable def fB (u : Bool) (b a : ℕ) : Polynomial ℤ :=
  if a = b then 1 else if a < b then (1 - Polynomial.X) * kap u ^ (b - a - 1) else 0

lemma fB_self (u : Bool) (b : ℕ) : fB u b b = 1 := by simp [fB]

lemma fB_succ (u : Bool) (a : ℕ) : fB u (a + 1) a = 1 - Polynomial.X := by simp [fB]

lemma fB_gt (u : Bool) {a b : ℕ} (h : b < a) : fB u b a = 0 := by
  unfold fB; rw [if_neg (by omega), if_neg (by omega)]

lemma fB_step (u : Bool) {a b : ℕ} (h1 : a ≠ b) (h2 : a ≠ b + 1) :
    fB u (b + 1) a = kap u * fB u b a := by
  unfold fB
  rw [if_neg h2, if_neg h1]
  by_cases h : a < b
  · rw [if_pos (by omega), if_pos h, show b + 1 - a - 1 = (b - a - 1) + 1 by omega, pow_succ]
    ring
  · rw [if_neg (by omega), if_neg h, mul_zero]

lemma kap_true : kap true = 1 := by simp [kap]

lemma kap_false : kap false = -Polynomial.X := by simp [kap]; ring

open Classical in
noncomputable def projB (n : ℕ) (u : Bool) (y x : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  if IsMinCosetRep (projParabolic n) x then fB u (coxeterLen y) (coxeterLen x) else 0

lemma projB_bar {n : ℕ} (hn : 2 ≤ n) (u : Bool) :
    IsParabolicBarBasis (projParabolic n) u (projB n u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold projB
    rw [len_one]
    by_cases hx : IsMinCosetRep (projParabolic n) x
    · rw [if_pos hx]
      by_cases h1 : x = 1
      · subst h1; simp [fB, len_one]
      · rw [if_neg h1]
        have : coxeterLen x ≠ 0 := fun h => h1 (len_eq_zero x h)
        unfold fB; rw [if_neg this, if_neg (by omega)]
    · rw [if_neg hx]
      have : x ≠ 1 := fun h => hx (h ▸ minRep_one _)
      rw [if_neg this]
  · intro y x hx; simp [projB, hx]
  · intro y hy s hsy hlt x
    obtain ⟨_, hb⟩ := left_desc_of_lt y s hlt
    simp only [heckeTilde, heckeT]
    by_cases hx : IsMinCosetRep (projParabolic n) x
    · by_cases hsx : IsMinCosetRep (projParabolic n) (simpleRefl s * x)
      · rcases proj_S hn s hy hsy hx hsx with rfl | rfl
        · simp only [projB, hx, hsy, hlt, ↓reduceIte]
          rw [← hb, fB_self, fB_self]; ring
        · have hnl : ¬ coxeterLen y < coxeterLen (simpleRefl s * y) := by omega
          simp only [ss_mul, projB, hx, hy, hnl, ↓reduceIte]
          rw [← hb, fB_succ, fB_gt _ (by omega), fB_self]; ring
      · have h1 : coxeterLen x ≠ coxeterLen y := by
          intro e; rw [proj_lenInj hn hx hy e] at hsx; exact hsx hsy
        have h2 : coxeterLen x ≠ coxeterLen (simpleRefl s * y) := by
          intro e; rw [proj_lenInj hn hx hsy e, ss_mul] at hsx; exact hsx hy
        simp only [projB, hx, hsx, ↓reduceIte]
        rw [← hb, fB_step u h2 (by omega)]
        simp only [kap]; ring
    · simp [projB, hx]

open Classical in
noncomputable def projPf (n : ℕ) (x y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  if IsMinCosetRep (projParabolic n) x then
    (if coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1 then 1 else 0) else 0

open Classical in
noncomputable def projPt (n : ℕ) (x y : Equiv.Perm (Fin n)) : Polynomial ℤ :=
  if IsMinCosetRep (projParabolic n) x then (if coxeterLen x ≤ coxeterLen y then 1 else 0) else 0

lemma idF (n b a : ℕ) (hb : b < n) :
    ∑ k ∈ range n, polyRev (b - k) (if b = k ∨ b = k + 1 then 1 else 0) * fB false k a =
      if b = a ∨ b = a + 1 then 1 else 0 := by
  rw [← Finset.sum_subset (s₁ := range (b + 1)) (Finset.range_subset_range.mpr (by omega))]
  · obtain _ | c := b
    · simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, true_or, ↓reduceIte, polyRev_one,
        pow_zero, one_mul]
      unfold fB
      by_cases ha : a = 0
      · simp [ha]
      · rw [if_neg ha, if_neg (by omega), if_neg (by omega)]
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
      · simp only [Nat.sub_self, true_or, or_true, ↓reduceIte, polyRev_one, pow_zero, one_mul,
          show c + 1 - c = 1 by omega, pow_one, zero_add]
        rcases lt_trichotomy a c with h | h | h
        · rw [fB_step false (by omega) (by omega), kap_false, if_neg (by omega)]; ring
        · subst h; rw [fB_self, fB_succ, if_pos (Or.inr rfl)]; ring
        · rcases Nat.lt_or_ge (c + 1) a with h' | h'
          · rw [fB_gt _ h, fB_gt _ h', if_neg (by omega)]; ring
          · have : a = c + 1 := by omega
            subst this
            rw [fB_gt _ h, fB_self, if_pos (Or.inl rfl)]; ring
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [if_neg (by omega), polyRev_zero, zero_mul]
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), polyRev_zero, zero_mul]

lemma idT_aux (a : ℕ) : ∀ b : ℕ,
    ∑ k ∈ range (b + 1), Polynomial.X ^ (b - k) * fB true k a = if a ≤ b then 1 else 0 := by
  intro b
  induction b with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, pow_zero, one_mul]
    unfold fB
    by_cases ha : a = 0
    · simp [ha]
    · rw [if_neg ha, if_neg (by omega), if_neg (by omega)]
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have : ∑ k ∈ range (b + 1), Polynomial.X ^ (b + 1 - k) * fB true k a =
        Polynomial.X * ∑ k ∈ range (b + 1), Polynomial.X ^ (b - k) * fB true k a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show b + 1 - k = (b - k) + 1 by omega, pow_succ]; ring
    rw [this, ih]
    by_cases h : a ≤ b
    · rw [if_pos h, if_pos (by omega)]
      unfold fB
      rw [if_neg (by omega), if_pos (by omega), kap_true, one_pow]; ring
    · rw [if_neg h]
      by_cases h' : a = b + 1
      · subst h'; rw [fB_self, if_pos le_rfl]; ring
      · rw [fB_gt _ (by omega), if_neg (by omega)]; ring

lemma idT (n b a : ℕ) (hb : b < n) :
    ∑ k ∈ range n, polyRev (b - k) (if k ≤ b then 1 else 0) * fB true k a =
      if a ≤ b then 1 else 0 := by
  rw [← Finset.sum_subset (s₁ := range (b + 1)) (Finset.range_subset_range.mpr (by omega))]
  · rw [← idT_aux a b]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_pos (by omega), polyRev_one]
  · intro k _ hk
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega), polyRev_zero, zero_mul]

lemma proj_KL_false {n : ℕ} (hn : 2 ≤ n) :
    IsParabolicKL (projParabolic n) (projB n false) (projPf n) := by
  classical
  intro y hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [projPf, hy]
  · intro x hx
    unfold projPf
    rcases hx with hx | ⟨hxy, hle⟩
    · rw [if_neg hx]
    · split_ifs with h1 h2
      · exfalso
        rcases h2 with h2 | h2
        · exact hxy (proj_lenInj hn h1 hy h2.symm)
        · omega
      · rfl
      · rfl
  · intro x hx hlt d hd
    unfold projPf
    split_ifs <;> simp [Polynomial.coeff_one] <;> omega
  · intro x hx
    rw [show projPf n x y = (if coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1
      then 1 else 0) by simp [projPf, hx]]
    rw [← idF n (coxeterLen y) (coxeterLen x) (by rw [proj_len hn hy]; omega)]
    rw [← @proj_sum_len n hn (Classical.decPred _) (fun k => polyRev (coxeterLen y - k)
      (if coxeterLen y = k ∨ coxeterLen y = k + 1 then 1 else 0) * fB false k (coxeterLen x))]
    apply Finset.sum_congr rfl
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    simp [projPf, projB, hz', hx]

lemma proj_KL_true {n : ℕ} (hn : 2 ≤ n) :
    IsParabolicKL (projParabolic n) (projB n true) (projPt n) := by
  classical
  intro y hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [projPt, hy]
  · intro x hx
    unfold projPt
    rcases hx with hx | ⟨hxy, hle⟩
    · rw [if_neg hx]
    · split_ifs with h1 h2
      · exact absurd (proj_lenInj hn h1 hy (by omega)) hxy
      · rfl
      · rfl
  · intro x hx hlt d hd
    unfold projPt
    split_ifs <;> simp [Polynomial.coeff_one] <;> omega
  · intro x hx
    rw [show projPt n x y = (if coxeterLen x ≤ coxeterLen y then 1 else 0) by simp [projPt, hx]]
    rw [← idT n (coxeterLen y) (coxeterLen x) (by rw [proj_len hn hy]; omega)]
    rw [← @proj_sum_len n hn (Classical.decPred _) (fun k => polyRev (coxeterLen y - k)
      (if k ≤ coxeterLen y then 1 else 0) * fB true k (coxeterLen x))]
    apply Finset.sum_congr rfl
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    simp [projPt, projB, hz', hx]

lemma part3 : ∀ n : ℕ, 2 ≤ n →
      ∃ B P, IsParabolicBarBasis (projParabolic n) false B ∧
        IsParabolicKL (projParabolic n) B P ∧
        (∀ x y, IsMinCosetRep (projParabolic n) x → IsMinCosetRep (projParabolic n) y →
          P x y = (if coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1 then 1 else 0) ∧
          (P x y ≠ 0 ↔ coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1)) ∧
        (3 ≤ n → ∃ x y, IsMinCosetRep (projParabolic n) x ∧ IsMinCosetRep (projParabolic n) y ∧
          BruhatLe x y ∧ x ≠ y ∧ P x y = 0) := by
  intro n hn
  refine ⟨projB n false, projPf n, projB_bar hn false, proj_KL_false hn, ?_, ?_⟩
  · intro x y hx hy
    have e : projPf n x y = (if coxeterLen y = coxeterLen x ∨ coxeterLen y = coxeterLen x + 1
      then 1 else 0) := by simp [projPf, hx]
    refine ⟨e, ?_⟩
    rw [e]; split_ifs with h <;> simp [h]
  · intro h3
    obtain ⟨y, hy, hl⟩ := proj_top hn
    refine ⟨1, y, minRep_one _, hy, ?_, ?_, ?_⟩
    · exact (proj_bruhat_iff hn (minRep_one _) hy).mpr (by rw [len_one]; omega)
    · intro e; rw [← e, len_one] at hl; omega
    · simp [projPf, minRep_one, len_one]; omega

lemma part4 : ∀ n : ℕ, 2 ≤ n →
      ∃ B P, IsParabolicBarBasis (projParabolic n) true B ∧
        IsParabolicKL (projParabolic n) B P ∧
        (∀ x y, IsMinCosetRep (projParabolic n) x → IsMinCosetRep (projParabolic n) y →
          (BruhatLe x y → P x y = 1) ∧ (¬ BruhatLe x y → P x y = 0) ∧
          (P x y ≠ 0 ↔ BruhatLe x y)) := by
  intro n hn
  refine ⟨projB n true, projPt n, projB_bar hn true, proj_KL_true hn, ?_⟩
  intro x y hx hy
  have e : projPt n x y = (if coxeterLen x ≤ coxeterLen y then 1 else 0) := by simp [projPt, hx]
  rw [e, proj_bruhat_iff hn hx hy]
  refine ⟨fun h => by simp [h], fun h => by simp [h], ?_⟩
  split_ifs with h <;> simp [h]

/-! ## J = S -/

lemma univ_minRep_iff {n : ℕ} (x : Equiv.Perm (Fin n)) :
    IsMinCosetRep (Finset.univ : Finset (Fin (n - 1))) x ↔ x = 1 := by
  constructor
  · intro h
    rw [minRep_iff] at h
    exact eq_one_of_mono x (fun s => h s (mem_univ _))
  · rintro rfl; exact minRep_one _

lemma part7a : ∀ (n : ℕ) (uIsQ : Bool),
        ∃ B P, IsParabolicBarBasis (Finset.univ : Finset (Fin (n - 1))) uIsQ B ∧
          IsParabolicKL (Finset.univ : Finset (Fin (n - 1))) B P ∧
          (∀ x : Equiv.Perm (Fin n), IsMinCosetRep (Finset.univ : Finset (Fin (n - 1))) x ↔ x = 1) ∧
          P 1 1 = 1 := by
  classical
  intro n u
  refine ⟨fun _ x => if x = 1 then 1 else 0, fun x y => if x = 1 ∧ y = 1 then 1 else 0,
    ⟨?_, ?_, ?_⟩, ?_, univ_minRep_iff, by simp⟩
  · intro x; rfl
  · intro y x hx
    rw [univ_minRep_iff] at hx
    simp [hx]
  · intro y hy s _ hlt
    rw [univ_minRep_iff] at hy
    subst hy
    rw [mul_one, len_one] at hlt
    omega
  · intro y hy
    rw [univ_minRep_iff] at hy
    subst hy
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro x hx
      rcases hx with hx | ⟨hx, _⟩
      · rw [univ_minRep_iff] at hx; simp [hx]
      · simp [hx]
    · intro x hx hlt
      rw [univ_minRep_iff] at hx
      subst hx; omega
    · intro x hx
      rw [univ_minRep_iff] at hx
      subst hx
      rw [Finset.sum_eq_single 1]
      · simp [len_one, polyRev_one]
      · intro z hz hz1
        have := (Finset.mem_filter.mp hz).2
        rw [univ_minRep_iff] at this
        exact absurd this hz1
      · intro h
        exfalso; apply h
        exact Finset.mem_filter.mpr ⟨mem_univ _, minRep_one _⟩

end OMA.P_mo_91414

namespace OMA.P_mo_91414

open Finset Polynomial

/-! ## A computable model of `ℤ[X]` for the finite cases -/

noncomputable def toP : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * toP l

def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

def negL : List ℤ → List ℤ
  | [] => []
  | a :: l => (-a) :: negL l

def smulL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => (c * a) :: smulL c l

def shL (l : List ℤ) : List ℤ := 0 :: l

def subL (l m : List ℤ) : List ℤ := addL l (negL m)

def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => addL (smulL a m) (shL (mulL l m))

def sumL : List (List ℤ) → List ℤ
  | [] => []
  | l :: ls => addL l (sumL ls)

def revL (d : ℕ) (l : List ℤ) : List ℤ := (List.range (d + 1)).map (fun k => l.getD (d - k) 0)

def eqL (l m : List ℤ) : Bool :=
  (List.range (max l.length m.length)).all (fun k => decide (l.getD k 0 = m.getD k 0))

lemma toP_addL : ∀ l m : List ℤ, toP (addL l m) = toP l + toP m
  | [], m => by simp [addL, toP]
  | a :: l, [] => by simp [addL, toP]
  | a :: l, b :: m => by
    simp only [addL, toP, toP_addL l m, Polynomial.C_add]; ring

lemma toP_negL : ∀ l : List ℤ, toP (negL l) = - toP l
  | [] => by simp [negL, toP]
  | a :: l => by simp only [negL, toP, toP_negL l, Polynomial.C_neg]; ring

lemma toP_smulL (c : ℤ) : ∀ l : List ℤ, toP (smulL c l) = Polynomial.C c * toP l
  | [] => by simp [smulL, toP]
  | a :: l => by simp only [smulL, toP, toP_smulL c l, Polynomial.C_mul]; ring

lemma toP_shL (l : List ℤ) : toP (shL l) = Polynomial.X * toP l := by simp [shL, toP]

lemma toP_subL (l m : List ℤ) : toP (subL l m) = toP l - toP m := by
  rw [subL, toP_addL, toP_negL]; ring

lemma toP_mulL : ∀ l m : List ℤ, toP (mulL l m) = toP l * toP m
  | [], m => by simp [mulL, toP]
  | a :: l, m => by
    simp only [mulL, toP_addL, toP_smulL, toP_shL, toP_mulL l m, toP]; ring

lemma toP_sumL : ∀ ls : List (List ℤ), toP (sumL ls) = (ls.map toP).sum
  | [] => by simp [sumL, toP]
  | l :: ls => by simp [sumL, toP_addL, toP_sumL ls]

lemma coeff_toP : ∀ (l : List ℤ) (k : ℕ), (toP l).coeff k = l.getD k 0
  | [], k => by simp [toP]
  | a :: l, 0 => by simp [toP]
  | a :: l, k + 1 => by
    rw [toP, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_mul, coeff_toP l k]
    simp

lemma toP_eq_of_eqL {l m : List ℤ} (h : eqL l m = true) : toP l = toP m := by
  ext k
  rw [coeff_toP, coeff_toP]
  by_cases hk : k < max l.length m.length
  · have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
    simpa using this
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

lemma toP_eq_zero_iff (l : List ℤ) : toP l = 0 ↔ ∀ k < l.length, l.getD k 0 = 0 := by
  constructor
  · intro h k _; rw [← coeff_toP, h, Polynomial.coeff_zero]
  · intro h; ext k; rw [coeff_toP, Polynomial.coeff_zero]
    by_cases hk : k < l.length
    · exact h k hk
    · exact List.getD_eq_default _ _ (by omega)

lemma revL_getD (d : ℕ) (l : List ℤ) (k : ℕ) :
    (revL d l).getD k 0 = if k ≤ d then l.getD (d - k) 0 else 0 := by
  unfold revL
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

lemma polyRev_toP (d : ℕ) (l : List ℤ) : polyRev d (toP l) = toP (revL d l) := by
  ext k
  rw [coeff_toP, revL_getD]
  unfold polyRev
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, coeff_toP]
  split_ifs with h
  · rw [Finset.sum_eq_single (d - k)]
    · rw [if_pos (by omega)]
    · intro i hi hne; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
    · intro h'; rw [Finset.mem_range] at h'; omega
  · apply Finset.sum_eq_zero; intro i hi; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]

lemma sum_toP {α : Type*} [DecidableEq α] (WL : List α) (hnd : WL.Nodup) (g : α → List ℤ) :
    ∑ z ∈ WL.toFinset, toP (g z) = toP (sumL (WL.map g)) := by
  rw [List.sum_toFinset _ hnd, toP_sumL, List.map_map]; rfl

instance instDecMR {n : ℕ} (J : Finset (Fin (n - 1))) : DecidablePred (IsMinCosetRep J) :=
  fun x => inferInstanceAs (Decidable (∀ s ∈ J, coxeterLen x < coxeterLen (x * simpleRefl s)))

instance instDecBru {n : ℕ} : DecidableRel (@BruhatLe n) := fun x y =>
  inferInstanceAs (Decidable (∀ i j : Fin n,
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ y a ≤ j)).card ≤
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ x a ≤ j)).card))

def HTL {n : ℕ} (J : Finset (Fin (n - 1))) (u : Bool) (s : Fin (n - 1))
    (V : Equiv.Perm (Fin n) → List ℤ) (x : Equiv.Perm (Fin n)) : List ℤ :=
  subL (if IsMinCosetRep J x then
      (if IsMinCosetRep J (simpleRefl s * x) then
        (if coxeterLen (simpleRefl s * x) < coxeterLen x then
          addL (subL (shL (V x)) (V x)) (V (simpleRefl s * x))
         else shL (V (simpleRefl s * x)))
       else (if u then shL (V x) else negL (V x)))
     else [])
    (subL (shL (V x)) (V x))

lemma heckeTilde_toP {n : ℕ} (J : Finset (Fin (n - 1))) (u : Bool) (s : Fin (n - 1))
    (V : Equiv.Perm (Fin n) → List ℤ) (x : Equiv.Perm (Fin n)) :
    heckeTilde J u s (fun z => toP (V z)) x = toP (HTL J u s V x) := by
  unfold heckeTilde heckeT HTL
  by_cases h1 : IsMinCosetRep J x <;> by_cases h2 : IsMinCosetRep J (simpleRefl s * x) <;>
    by_cases h3 : coxeterLen (simpleRefl s * x) < coxeterLen x <;>
    cases u <;>
    simp only [h1, h2, h3, ↓reduceIte, toP_subL, toP_addL, toP_shL, toP_negL, toP,
      Bool.false_eq_true] <;> ring

theorem verify_bar {n : ℕ} (J : Finset (Fin (n - 1))) (u : Bool)
    (Bt : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → List ℤ)
    (h1 : ∀ x, eqL (Bt 1 x) (if x = 1 then [1] else []) = true)
    (h2 : ∀ y x, ¬ IsMinCosetRep J x → Bt y x = [])
    (h3 : ∀ y s x, IsMinCosetRep J y → IsMinCosetRep J (simpleRefl s * y) →
      coxeterLen (simpleRefl s * y) < coxeterLen y →
      eqL (Bt y x) (HTL J u s (Bt (simpleRefl s * y)) x) = true) :
    IsParabolicBarBasis J u (fun y x => toP (Bt y x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    beta_reduce
    rw [toP_eq_of_eqL (h1 x)]
    split_ifs <;> simp [toP]
  · intro y x hx
    beta_reduce
    simp [h2 y x hx, toP]
  · intro y hy s hsy hlt x
    beta_reduce
    rw [toP_eq_of_eqL (h3 y s x hy hsy hlt), heckeTilde_toP]

theorem verify_KL {n : ℕ} (J : Finset (Fin (n - 1)))
    (Bt Pt : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → List ℤ) (WL : List (Equiv.Perm (Fin n)))
    (hWL : ∀ x, IsMinCosetRep J x ↔ x ∈ WL) (hnd : WL.Nodup)
    (hA : ∀ y, IsMinCosetRep J y → eqL (Pt y y) [1] = true)
    (hB : ∀ y x, IsMinCosetRep J y → (¬ IsMinCosetRep J x ∨ (x ≠ y ∧ coxeterLen y ≤ coxeterLen x)) →
      eqL (Pt x y) [] = true)
    (hC : ∀ y x, IsMinCosetRep J y → IsMinCosetRep J x → coxeterLen x < coxeterLen y →
      ∀ d < (Pt x y).length, coxeterLen y - coxeterLen x ≤ 2 * d → (Pt x y).getD d 0 = 0)
    (hD : ∀ y x, IsMinCosetRep J y → IsMinCosetRep J x →
      eqL (sumL (WL.map fun z => mulL (revL (coxeterLen y - coxeterLen z) (Pt z y)) (Bt z x)))
        (Pt x y) = true) :
    IsParabolicKL J (fun y x => toP (Bt y x)) (fun x y => toP (Pt x y)) := by
  intro y hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · beta_reduce; rw [toP_eq_of_eqL (hA y hy)]; simp [toP]
  · intro x hx
    beta_reduce; rw [toP_eq_of_eqL (hB y x hy hx)]; rfl
  · intro x hx hlt d hd
    beta_reduce; rw [coeff_toP]
    by_cases hdl : d < (Pt x y).length
    · exact hC y x hy hx hlt d hdl hd
    · exact List.getD_eq_default _ _ (by omega)
  · intro x hx
    beta_reduce
    have hS : ∀ inst : DecidablePred (IsMinCosetRep J),
        @Finset.filter _ (IsMinCosetRep J) inst Finset.univ = WL.toFinset := by
      intro inst; ext z; simp [hWL]
    rw [hS]
    rw [Finset.sum_congr rfl (fun z _ => by rw [polyRev_toP, ← toP_mulL])]
    rw [sum_toP WL hnd, toP_eq_of_eqL (hD y x hy hx)]

end OMA.P_mo_91414

namespace OMA.P_mo_91414

def gw0 : Equiv.Perm (Fin 4) :=
  ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩

def gw1 : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩

def gw2 : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

def gw3 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

def gw4 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

def gw5 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

def grWL : List (Equiv.Perm (Fin 4)) := [gw0, gw1, gw2, gw3, gw4, gw5]

def zw0 : Equiv.Perm (Fin 3) :=
  ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩

def zw1 : Equiv.Perm (Fin 3) :=
  ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

def zw2 : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

def zw3 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def zw4 : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

def zw5 : Equiv.Perm (Fin 3) :=
  ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩

def szWL : List (Equiv.Perm (Fin 3)) := [zw0, zw1, zw2, zw3, zw4, zw5]

def ow0 : Equiv.Perm (Fin 3) :=
  ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩

def ow1 : Equiv.Perm (Fin 3) :=
  ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

def ow2 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

def soWL : List (Equiv.Perm (Fin 3)) := [ow0, ow1, ow2]

def grFB (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 2 ∧ j = 1 then [1, -1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 3 ∧ j = 1 then [0, -1, 1] else
  if i = 3 ∧ j = 2 then [1, -1] else
  if i = 3 ∧ j = 3 then [1] else
  if i = 6 ∧ j = 1 then [0, -1, 1] else
  if i = 6 ∧ j = 2 then [1, -1] else
  if i = 6 ∧ j = 6 then [1] else
  if i = 7 ∧ j = 1 then [0, 0, 1, -1] else
  if i = 7 ∧ j = 2 then [1, -2, 1] else
  if i = 7 ∧ j = 3 then [1, -1] else
  if i = 7 ∧ j = 6 then [1, -1] else
  if i = 7 ∧ j = 7 then [1] else
  if i = 11 ∧ j = 1 then [0, 1, -1, -1, 1] else
  if i = 11 ∧ j = 2 then [0, 0, 1, -1] else
  if i = 11 ∧ j = 3 then [0, -1, 1] else
  if i = 11 ∧ j = 6 then [0, -1, 1] else
  if i = 11 ∧ j = 7 then [1, -1] else
  if i = 11 ∧ j = 11 then [1] else
  []
def grFP (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 1 ∧ j = 2 then [1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 2 ∧ j = 3 then [1] else
  if i = 3 ∧ j = 3 then [1] else
  if i = 2 ∧ j = 6 then [1] else
  if i = 6 ∧ j = 6 then [1] else
  if i = 2 ∧ j = 7 then [1] else
  if i = 3 ∧ j = 7 then [1] else
  if i = 6 ∧ j = 7 then [1] else
  if i = 7 ∧ j = 7 then [1] else
  if i = 1 ∧ j = 11 then [0, 1] else
  if i = 2 ∧ j = 11 then [0, 1] else
  if i = 7 ∧ j = 11 then [1] else
  if i = 11 ∧ j = 11 then [1] else
  []

def grTB (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 2 ∧ j = 1 then [1, -1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 3 ∧ j = 1 then [1, -1] else
  if i = 3 ∧ j = 2 then [1, -1] else
  if i = 3 ∧ j = 3 then [1] else
  if i = 6 ∧ j = 1 then [1, -1] else
  if i = 6 ∧ j = 2 then [1, -1] else
  if i = 6 ∧ j = 6 then [1] else
  if i = 7 ∧ j = 1 then [1, -1] else
  if i = 7 ∧ j = 2 then [1, -2, 1] else
  if i = 7 ∧ j = 3 then [1, -1] else
  if i = 7 ∧ j = 6 then [1, -1] else
  if i = 7 ∧ j = 7 then [1] else
  if i = 11 ∧ j = 1 then [1, -1, -1, 1] else
  if i = 11 ∧ j = 2 then [1, -1] else
  if i = 11 ∧ j = 3 then [1, -1] else
  if i = 11 ∧ j = 6 then [1, -1] else
  if i = 11 ∧ j = 7 then [1, -1] else
  if i = 11 ∧ j = 11 then [1] else
  []
def grTP (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 1 ∧ j = 2 then [1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 1 ∧ j = 3 then [1] else
  if i = 2 ∧ j = 3 then [1] else
  if i = 3 ∧ j = 3 then [1] else
  if i = 1 ∧ j = 6 then [1] else
  if i = 2 ∧ j = 6 then [1] else
  if i = 6 ∧ j = 6 then [1] else
  if i = 1 ∧ j = 7 then [1, 1] else
  if i = 2 ∧ j = 7 then [1] else
  if i = 3 ∧ j = 7 then [1] else
  if i = 6 ∧ j = 7 then [1] else
  if i = 7 ∧ j = 7 then [1] else
  if i = 1 ∧ j = 11 then [1] else
  if i = 2 ∧ j = 11 then [1] else
  if i = 3 ∧ j = 11 then [1] else
  if i = 6 ∧ j = 11 then [1] else
  if i = 7 ∧ j = 11 then [1] else
  if i = 11 ∧ j = 11 then [1] else
  []

def szB (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 2 ∧ j = 1 then [1, -1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 3 ∧ j = 1 then [1, -1] else
  if i = 3 ∧ j = 3 then [1] else
  if i = 5 ∧ j = 1 then [1, -2, 1] else
  if i = 5 ∧ j = 2 then [1, -1] else
  if i = 5 ∧ j = 3 then [1, -1] else
  if i = 5 ∧ j = 5 then [1] else
  if i = 6 ∧ j = 1 then [1, -2, 1] else
  if i = 6 ∧ j = 2 then [1, -1] else
  if i = 6 ∧ j = 3 then [1, -1] else
  if i = 6 ∧ j = 6 then [1] else
  if i = 7 ∧ j = 1 then [1, -2, 2, -1] else
  if i = 7 ∧ j = 2 then [1, -2, 1] else
  if i = 7 ∧ j = 3 then [1, -2, 1] else
  if i = 7 ∧ j = 5 then [1, -1] else
  if i = 7 ∧ j = 6 then [1, -1] else
  if i = 7 ∧ j = 7 then [1] else
  []
def szP (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 1 ∧ j = 2 then [1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 1 ∧ j = 3 then [1] else
  if i = 3 ∧ j = 3 then [1] else
  if i = 1 ∧ j = 5 then [1] else
  if i = 2 ∧ j = 5 then [1] else
  if i = 3 ∧ j = 5 then [1] else
  if i = 5 ∧ j = 5 then [1] else
  if i = 1 ∧ j = 6 then [1] else
  if i = 2 ∧ j = 6 then [1] else
  if i = 3 ∧ j = 6 then [1] else
  if i = 6 ∧ j = 6 then [1] else
  if i = 1 ∧ j = 7 then [1] else
  if i = 2 ∧ j = 7 then [1] else
  if i = 3 ∧ j = 7 then [1] else
  if i = 5 ∧ j = 7 then [1] else
  if i = 6 ∧ j = 7 then [1] else
  if i = 7 ∧ j = 7 then [1] else
  []

def soB (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 2 ∧ j = 1 then [1, -1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 5 ∧ j = 1 then [0, -1, 1] else
  if i = 5 ∧ j = 2 then [1, -1] else
  if i = 5 ∧ j = 5 then [1] else
  []
def soP (i j : ℕ) : List ℤ :=
  if i = 1 ∧ j = 1 then [1] else
  if i = 1 ∧ j = 2 then [1] else
  if i = 2 ∧ j = 2 then [1] else
  if i = 2 ∧ j = 5 then [1] else
  if i = 5 ∧ j = 5 then [1] else
  []

def code4 (x : Equiv.Perm (Fin 4)) : ℕ := 4 * (x 0).val + (x 1).val
def code3 (x : Equiv.Perm (Fin 3)) : ℕ := 3 * (x 0).val + (x 1).val

def grBt (u : Bool) (y x : Equiv.Perm (Fin 4)) : List ℤ :=
  if IsMinCosetRep gr24Parabolic x then (if u then grTB else grFB) (code4 y) (code4 x) else []
def grPt (u : Bool) (x y : Equiv.Perm (Fin 4)) : List ℤ :=
  if IsMinCosetRep gr24Parabolic x then (if u then grTP else grFP) (code4 x) (code4 y) else []

def szBt (y x : Equiv.Perm (Fin 3)) : List ℤ :=
  if IsMinCosetRep (∅ : Finset (Fin (3 - 1))) x then szB (code3 y) (code3 x) else []
def szPt (x y : Equiv.Perm (Fin 3)) : List ℤ :=
  if IsMinCosetRep (∅ : Finset (Fin (3 - 1))) x then szP (code3 x) (code3 y) else []
def soBt (y x : Equiv.Perm (Fin 3)) : List ℤ :=
  if IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) x then soB (code3 y) (code3 x) else []
def soPt (x y : Equiv.Perm (Fin 3)) : List ℤ :=
  if IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) x then soP (code3 x) (code3 y) else []

set_option maxRecDepth 100000 in
theorem gr_bar (u : Bool) : IsParabolicBarBasis gr24Parabolic u (fun y x => toP (grBt u y x)) := by
  apply verify_bar
  · cases u <;> decide +kernel
  · intro y x hx; simp [grBt, hx]
  · cases u <;> decide +kernel

set_option maxRecDepth 100000 in
theorem gr_KL (u : Bool) :
    IsParabolicKL gr24Parabolic (fun y x => toP (grBt u y x)) (fun x y => toP (grPt u x y)) := by
  apply verify_KL gr24Parabolic _ _ grWL
  · decide +kernel
  · decide +kernel
  · cases u <;> decide +kernel
  · cases u <;> decide +kernel
  · cases u <;> decide +kernel
  · cases u <;> decide +kernel

set_option maxRecDepth 100000 in
theorem sz_bar : IsParabolicBarBasis (∅ : Finset (Fin (3 - 1))) false (fun y x => toP (szBt y x)) := by
  apply verify_bar
  · decide +kernel
  · intro y x hx; simp [szBt, hx]
  · decide +kernel

set_option maxRecDepth 100000 in
theorem sz_KL : IsParabolicKL (∅ : Finset (Fin (3 - 1))) (fun y x => toP (szBt y x))
    (fun x y => toP (szPt x y)) := by
  apply verify_KL _ _ _ szWL <;> decide +kernel

set_option maxRecDepth 100000 in
theorem so_bar : IsParabolicBarBasis ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) false
    (fun y x => toP (soBt y x)) := by
  apply verify_bar
  · decide +kernel
  · intro y x hx; unfold soBt; rw [if_neg hx]
  · decide +kernel

set_option maxRecDepth 100000 in
theorem so_KL : IsParabolicKL ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) (fun y x => toP (soBt y x))
    (fun x y => toP (soPt x y)) := by
  apply verify_KL _ _ _ soWL <;> decide +kernel


set_option maxRecDepth 100000 in
theorem part5 :
    ∃ B P : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
      IsParabolicBarBasis gr24Parabolic false B ∧
      IsParabolicKL gr24Parabolic B P ∧
      (∀ x y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic x → IsMinCosetRep gr24Parabolic y →
        (P x y ≠ 0 ↔
          BruhatLe x y ∧
          ¬ (coxeterLen x = 0 ∧ (coxeterLen y = 2 ∨ coxeterLen y = 3)) ∧
          ¬ (coxeterLen x = 2 ∧ coxeterLen y = 4))) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 3 ∧
        BruhatLe 1 y ∧ P 1 y = 0) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 4 ∧
        P 1 y = Polynomial.X ∧ P 1 y ≠ 0 ∧ (P 1 y).coeff 0 = 0) := by
  have e4 : grPt false 1 gw4 = [] := by decide +kernel
  have e5 : grPt false 1 gw5 = [0, 1] := by decide +kernel
  have hX : toP [0, 1] = Polynomial.X := by simp [toP]
  refine ⟨fun y x => toP (grBt false y x), fun x y => toP (grPt false x y), gr_bar false,
    gr_KL false, ?_, ⟨gw4, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩,
    ⟨gw5, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩⟩
  · intro x y hx hy
    beta_reduce
    rw [Ne, toP_eq_zero_iff]
    revert x y
    decide +kernel
  · beta_reduce; rw [e4]; rfl
  · beta_reduce; rw [e5, hX]
  · beta_reduce; rw [e5, hX]; exact Polynomial.X_ne_zero
  · beta_reduce; rw [e5, hX, Polynomial.coeff_X_zero]

set_option maxRecDepth 100000 in
theorem part6 :
    ∃ B P : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Polynomial ℤ,
      IsParabolicBarBasis gr24Parabolic true B ∧
      IsParabolicKL gr24Parabolic B P ∧
      (∀ x y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic x → IsMinCosetRep gr24Parabolic y →
        (P x y ≠ 0 ↔ BruhatLe x y) ∧ (BruhatLe x y → (P x y).coeff 0 = 1)) ∧
      (∃ y : Equiv.Perm (Fin 4), IsMinCosetRep gr24Parabolic y ∧ coxeterLen y = 3 ∧
        P 1 y = Polynomial.X + 1) := by
  have e4 : grPt true 1 gw4 = [1, 1] := by decide +kernel
  refine ⟨fun y x => toP (grBt true y x), fun x y => toP (grPt true x y), gr_bar true,
    gr_KL true, ?_, ⟨gw4, by decide +kernel, by decide +kernel, ?_⟩⟩
  · intro x y hx hy
    beta_reduce
    rw [Ne, toP_eq_zero_iff, coeff_toP]
    revert x y
    decide +kernel
  · beta_reduce; rw [e4]; simp [toP]; ring

set_option maxRecDepth 100000 in
theorem part7b :
    ∃ B₀ P₀ B₁ P₁ : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Polynomial ℤ,
        IsParabolicBarBasis (∅ : Finset (Fin (3 - 1))) false B₀ ∧
        IsParabolicKL (∅ : Finset (Fin (3 - 1))) B₀ P₀ ∧
        IsParabolicBarBasis ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) false B₁ ∧
        IsParabolicKL ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) B₁ P₁ ∧
        (∀ x y : Equiv.Perm (Fin 3),
          (BruhatLe x y → P₀ x y = 1) ∧ (¬ BruhatLe x y → P₀ x y = 0)) ∧
        (∀ x y : Equiv.Perm (Fin 3),
          IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) x →
          IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) y →
          P₁ x y = P₀ x y - P₀ (x * simpleRefl ⟨0, by omega⟩) y) := by
  have k1 : ∀ x y : Equiv.Perm (Fin 3), eqL (szPt x y) (if BruhatLe x y then [1] else []) = true := by
    decide +kernel
  have k2 : ∀ x y : Equiv.Perm (Fin 3),
      IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) x →
      IsMinCosetRep ({⟨0, by omega⟩} : Finset (Fin (3 - 1))) y →
      eqL (soPt x y) (subL (szPt x y) (szPt (x * simpleRefl ⟨0, by omega⟩) y)) = true := by
    decide +kernel
  refine ⟨fun y x => toP (szBt y x), fun x y => toP (szPt x y), fun y x => toP (soBt y x),
    fun x y => toP (soPt x y), sz_bar, sz_KL, so_bar, so_KL, ?_, ?_⟩
  · intro x y
    beta_reduce
    rw [toP_eq_of_eqL (k1 x y)]
    constructor
    · intro h; rw [if_pos h]; simp [toP]
    · intro h; rw [if_neg h]; rfl
  · intro x y hx hy
    beta_reduce
    rw [toP_eq_of_eqL (k2 x y hx hy), toP_subL]

end OMA.P_mo_91414

theorem OMA.solution : type_of% @OMA.S_mo_91414.main := by
  refine ⟨?_, ?_, OMA.P_mo_91414.part3, OMA.P_mo_91414.part4, OMA.P_mo_91414.part5,
    OMA.P_mo_91414.part6, OMA.P_mo_91414.part7a, OMA.P_mo_91414.part7b⟩
  · intro n J x y z
    exact ⟨fun i j => le_rfl, fun h1 h2 i j => le_trans (h2 i j) (h1 i j),
      OMA.P_mo_91414.bruhat_antisymm x y, OMA.P_mo_91414.len_one, OMA.P_mo_91414.len_simple,
      fun s => OMA.P_mo_91414.len_mul_simple_iff x s,
      fun s hy hl => OMA.P_mo_91414.deodhar J y s hy hl⟩
  · intro n J u
    exact ⟨fun s v _ y hy => OMA.P_mo_91414.hecke_quad J u s v y hy,
      OMA.P_mo_91414.barBasis_unique J u,
      fun B P₁ P₂ _ hlow h1 h2 => OMA.P_mo_91414.KL_unique J B P₁ P₂ hlow h1 h2,
      fun B P hd hs hP => OMA.P_mo_91414.KL_support J B P hd hs hP⟩
