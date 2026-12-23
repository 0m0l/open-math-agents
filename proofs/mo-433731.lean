import OMAStatements.S_mo_433731
import Mathlib
-- Credit: @pankajarm

namespace KLx
open Finset

variable {n : ℕ}

abbrev Pm (n : ℕ) := Equiv.Perm (Fin n)

def len (w : Pm n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card

def sw (k : ℕ) (hk : k + 1 < n) : Pm n := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩

lemma sw_apply (k : ℕ) (hk : k + 1 < n) (i : Fin n) :
    ((sw k hk i : Fin n) : ℕ) = if (i : ℕ) = k then k + 1 else if (i : ℕ) = k + 1 then k else i := by
  unfold sw
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff] <;> omega

lemma sw_mul_self (k : ℕ) (hk : k + 1 < n) : sw k hk * sw k hk = 1 := by
  unfold sw; exact Equiv.swap_mul_self _ _

lemma sw_sw (k : ℕ) (hk : k + 1 < n) (i : Fin n) : sw k hk (sw k hk i) = i := by
  unfold sw; exact Equiv.swap_apply_self _ _ _

lemma mul_sw_sw (x : Pm n) (k : ℕ) (hk : k + 1 < n) : x * sw k hk * sw k hk = x := by
  rw [mul_assoc, sw_mul_self, mul_one]

lemma sw_sw_mul (x : Pm n) (k : ℕ) (hk : k + 1 < n) : sw k hk * (sw k hk * x) = x := by
  rw [← mul_assoc, sw_mul_self, one_mul]

lemma mul_sw_k (x : Pm n) (k : ℕ) (hk : k + 1 < n) :
    (x * sw k hk) ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ := by
  simp [sw, Equiv.Perm.mul_apply]

lemma mul_sw_k1 (x : Pm n) (k : ℕ) (hk : k + 1 < n) :
    (x * sw k hk) ⟨k + 1, hk⟩ = x ⟨k, by omega⟩ := by
  simp [sw, Equiv.Perm.mul_apply]

lemma mul_sw_other (x : Pm n) (k : ℕ) (hk : k + 1 < n) (i : Fin n)
    (h1 : (i : ℕ) ≠ k) (h2 : (i : ℕ) ≠ k + 1) : (x * sw k hk) i = x i := by
  rw [Equiv.Perm.mul_apply]; congr 1; apply Fin.ext; rw [sw_apply]; simp [h1, h2]

lemma sw_lt_iff (k : ℕ) (hk : k + 1 < n) (i j : Fin n)
    (h1 : ¬ ((i : ℕ) = k ∧ (j : ℕ) = k + 1)) (h2 : ¬ ((i : ℕ) = k + 1 ∧ (j : ℕ) = k)) :
    sw k hk i < sw k hk j ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, sw_apply, sw_apply]
  split_ifs <;> omega

/-- length as a sum -/
lemma len_eq_sum (w : Pm n) : (len w : ℤ) =
    ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ w p.2 < w p.1 then (1 : ℤ) else 0 := by
  unfold len; rw [Finset.card_filter]; push_cast; rfl

lemma len_mul_sw (x : Pm n) (k : ℕ) (hk : k + 1 < n) :
    (len (x * sw k hk) : ℤ) = len x
      + (if x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ then 1 else 0)
      - (if x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ then 1 else 0) := by
  set s := sw k hk
  have e1 : (len (x * s) : ℤ) =
      ∑ p : Fin n × Fin n, if s p.1 < s p.2 ∧ x p.2 < x p.1 then (1 : ℤ) else 0 := by
    rw [len_eq_sum]
    rw [← (Equiv.prodCongr s s).sum_comp]
    apply Finset.sum_congr rfl
    intro p _
    simp [Equiv.Perm.mul_apply, s, sw_sw]
  rw [e1, len_eq_sum]
  set a : Fin n × Fin n := (⟨k + 1, hk⟩, ⟨k, by omega⟩)
  set b : Fin n × Fin n := (⟨k, by omega⟩, ⟨k + 1, hk⟩)
  have key : ∀ p : Fin n × Fin n,
      (if s p.1 < s p.2 ∧ x p.2 < x p.1 then (1 : ℤ) else 0) =
      (if p.1 < p.2 ∧ x p.2 < x p.1 then (1 : ℤ) else 0)
      + (if p = a then (if x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ then 1 else 0) else 0)
      - (if p = b then (if x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ then 1 else 0) else 0) := by
    intro p
    by_cases ha : p = a
    · subst ha
      have : s ⟨k + 1, hk⟩ < s ⟨k, by omega⟩ := by
        rw [Fin.lt_def, sw_apply, sw_apply]; simp
      have hab : (a = b) = False := by simp [a, b, Prod.ext_iff, Fin.ext_iff]
      simp only [a, this, true_and, hab, if_true, if_false]
      simp [Fin.lt_def, -Fin.val_fin_lt]
    by_cases hb : p = b
    · subst hb
      have : ¬ s ⟨k, by omega⟩ < s ⟨k + 1, hk⟩ := by
        rw [Fin.lt_def, sw_apply, sw_apply]; simp
      have hab : (b = a) = False := by simp [a, b, Prod.ext_iff, Fin.ext_iff]
      simp only [b, this, false_and, hab, if_true, if_false]
      simp [Fin.lt_def, -Fin.val_fin_lt]
    · have h1 : ¬ (((p.1 : Fin n) : ℕ) = k ∧ ((p.2 : Fin n) : ℕ) = k + 1) := by
        rintro ⟨h1, h2⟩; apply hb; simp [b, Prod.ext_iff, Fin.ext_iff, h1, h2]
      have h2 : ¬ (((p.1 : Fin n) : ℕ) = k + 1 ∧ ((p.2 : Fin n) : ℕ) = k) := by
        rintro ⟨h1, h2⟩; apply ha; simp [a, Prod.ext_iff, Fin.ext_iff, h1, h2]
      have hiff := sw_lt_iff k hk _ _ h1 h2
      simp only [ha, hb, if_false, add_zero, sub_zero]
      by_cases hp : p.1 < p.2
      · have h3 : s p.1 < s p.2 := hiff.2 hp
        simp [hp, h3]
      · have h3 : ¬ s p.1 < s p.2 := fun h => hp (hiff.1 h)
        simp [hp, h3]
  rw [Finset.sum_congr rfl (fun p _ => key p), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

lemma len_mul_sw_asc (x : Pm n) (k : ℕ) (hk : k + 1 < n)
    (h : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩) : len (x * sw k hk) = len x + 1 := by
  have := len_mul_sw x k hk
  rw [if_pos h, if_neg (lt_asymm h)] at this; omega

lemma len_mul_sw_desc (x : Pm n) (k : ℕ) (hk : k + 1 < n)
    (h : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩) : len (x * sw k hk) + 1 = len x := by
  have := len_mul_sw x k hk
  rw [if_neg (lt_asymm h), if_pos h] at this; omega

lemma len_inv (x : Pm n) : len x⁻¹ = len x := by
  have : (len x⁻¹ : ℤ) = len x := by
    rw [len_eq_sum, len_eq_sum]
    let e : Fin n × Fin n ≃ Fin n × Fin n :=
      (Equiv.prodComm _ _).trans (Equiv.prodCongr x x)
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro p _
    simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, Equiv.prodCongr_apply,
      Prod.map]
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    congr 1
    apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩
  exact_mod_cast this

lemma len_one : len (1 : Pm n) = 0 := by
  unfold len; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h; simp at h; exact absurd h.1 (lt_asymm h.2)

/-- a permutation with no adjacent descents is the identity -/
lemma eq_one_of_no_desc (x : Pm n)
    (h : ∀ (k : ℕ) (hk : k + 1 < n), x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩) : x = 1 := by
  have hd : ∀ (d i : ℕ) (hi : i + d + 1 < n), x ⟨i, by omega⟩ < x ⟨i + d + 1, hi⟩ := by
    intro d
    induction d with
    | zero => intro i hi; exact h i hi
    | succ d ih =>
      intro i hi
      exact lt_trans (ih i (by omega)) (h (i + d + 1) (by omega))
  have hm : StrictMono x := by
    intro a b hab
    have hab' : (a : ℕ) < b := hab
    obtain ⟨d, hd'⟩ : ∃ d, (b : ℕ) = a + d + 1 := ⟨b - a - 1, by omega⟩
    have := hd d a (by omega)
    exact lt_of_lt_of_eq this (congrArg x (Fin.ext hd'.symm))
  have hle : ∀ a : Fin n, (a : ℕ) ≤ ((x a : Fin n) : ℕ) := fun a => hm.le_apply
  have hs : ∑ a : Fin n, ((x a : Fin n) : ℕ) = ∑ a : Fin n, (a : ℕ) :=
    Equiv.sum_comp x (fun a : Fin n => (a : ℕ))
  have := (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 hs.symm
  ext a; simp [(this a (Finset.mem_univ a)).symm]

lemma exists_desc_of_ne_one (x : Pm n) (hx : x ≠ 1) :
    ∃ (k : ℕ) (hk : k + 1 < n), x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ := by
  by_contra hc
  push Not at hc
  apply hx; apply eq_one_of_no_desc
  intro k hk
  exact lt_of_le_of_ne (hc k hk) (fun he => by
    have := x.injective he; simp [Fin.ext_iff] at this)

lemma len_pos_of_desc (x : Pm n) (k : ℕ) (hk : k + 1 < n)
    (h : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩) : 0 < len x := by
  have := len_mul_sw_desc x k hk h; omega

lemma len_eq_zero_iff (x : Pm n) : len x = 0 ↔ x = 1 := by
  constructor
  · intro h; by_contra hx
    obtain ⟨k, hk, hd⟩ := exists_desc_of_ne_one x hx
    have := len_pos_of_desc x k hk hd; omega
  · rintro rfl; exact len_one


/-! ## rank matrices and Bruhat order -/

def rk (x : Pm n) (i : ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => (a : ℕ) < i ∧ j ≤ x a)).card

def Br (x y : Pm n) : Prop := ∀ (i : ℕ) (j : Fin n), rk x i j ≤ rk y i j

lemma rk_eq_sum (x : Pm n) (i : ℕ) (j : Fin n) :
    (rk x i j : ℤ) = ∑ a : Fin n, if (a : ℕ) < i ∧ j ≤ x a then (1 : ℤ) else 0 := by
  unfold rk; rw [Finset.card_filter]; push_cast; rfl

lemma rk_succ_gen (x : Pm n) (i : ℕ) (c : Fin n) (hc : (c : ℕ) = i) (j : Fin n) :
    (rk x (i + 1) j : ℤ) = rk x i j + (if j ≤ x c then 1 else 0) := by
  rw [rk_eq_sum, rk_eq_sum, show (if j ≤ x c then (1 : ℤ) else 0) =
    ∑ a : Fin n, if a = c then (if j ≤ x a then (1 : ℤ) else 0) else 0 by simp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro a _
  by_cases h : a = c
  · rw [if_pos h, h]
    by_cases hj : j ≤ x c <;> simp [hj, hc]
  · have : (a : ℕ) ≠ i := fun h' => h (Fin.ext (by omega))
    rw [if_neg h, add_zero]
    by_cases hj : j ≤ x a <;> simp [hj] <;> omega

lemma rk_mul_sw (x : Pm n) (k : ℕ) (hk : k + 1 < n) (i : ℕ) (j : Fin n) :
    rk (x * sw k hk) i j =
      if i = k + 1 then rk x k j + (if j ≤ x ⟨k + 1, hk⟩ then 1 else 0) else rk x i j := by
  have hz : ∀ i' : ℕ, (rk (x * sw k hk) i' j : ℤ) =
      ∑ a : Fin n, if (sw k hk a : ℕ) < i' ∧ j ≤ x a then (1 : ℤ) else 0 := by
    intro i'
    rw [rk_eq_sum, ← Equiv.sum_comp (sw k hk)]
    apply Finset.sum_congr rfl; intro a _
    simp [Equiv.Perm.mul_apply, sw_sw]
  have key : ∀ a : Fin n,
      (if (sw k hk a : ℕ) < i ∧ j ≤ x a then (1 : ℤ) else 0) =
      (if (a : ℕ) < i ∧ j ≤ x a then (1 : ℤ) else 0)
      + (if a = ⟨k + 1, hk⟩ then (if i = k + 1 ∧ j ≤ x ⟨k + 1, hk⟩ then 1 else 0) else 0)
      - (if a = ⟨k, by omega⟩ then (if i = k + 1 ∧ j ≤ x ⟨k, by omega⟩ then 1 else 0) else 0) := by
    intro a
    rw [sw_apply]
    by_cases h1 : (a : ℕ) = k
    · have ha : a = ⟨k, by omega⟩ := Fin.ext h1
      have e1 : ¬ a = ⟨k + 1, hk⟩ := by simp [Fin.ext_iff, h1]
      rw [if_pos h1, if_neg e1, if_pos ha, ha]
      by_cases hj : j ≤ x ⟨k, by omega⟩ <;> by_cases hi : i = k + 1 <;> simp [hj, hi] <;> omega
    by_cases h2 : (a : ℕ) = k + 1
    · have ha : a = ⟨k + 1, hk⟩ := Fin.ext h2
      have e1 : ¬ a = ⟨k, by omega⟩ := by simp [Fin.ext_iff, h2]
      rw [if_neg h1, if_pos h2, if_neg e1, if_pos ha, ha]
      by_cases hj : j ≤ x ⟨k + 1, hk⟩ <;> by_cases hi : i = k + 1 <;> simp [hj, hi] <;> omega
    · have e1 : ¬ a = ⟨k + 1, hk⟩ := fun h => h2 (by simp [h])
      have e2 : ¬ a = ⟨k, by omega⟩ := fun h => h1 (by simp [h])
      simp [h1, h2, e1, e2]
  have hmn : (rk (x * sw k hk) i j : ℤ) =
      rk x i j + (if i = k + 1 ∧ j ≤ x ⟨k + 1, hk⟩ then 1 else 0)
        - (if i = k + 1 ∧ j ≤ x ⟨k, by omega⟩ then 1 else 0) := by
    rw [hz, Finset.sum_congr rfl (fun a _ => key a), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← rk_eq_sum]
    simp
  have hstep : i = k + 1 → (rk x i j : ℤ) = rk x k j + (if j ≤ x ⟨k, by omega⟩ then 1 else 0) := by
    rintro rfl; exact rk_succ_gen x k ⟨k, by omega⟩ rfl j
  by_cases hi : i = k + 1
  · rw [if_pos hi]
    have := hstep hi
    subst hi
    simp only [true_and] at hmn
    split_ifs at hmn this ⊢ <;> omega
  · rw [if_neg hi]
    rw [if_neg (fun h => hi h.1), if_neg (fun h => hi h.1)] at hmn; omega

lemma rk_succ (x : Pm n) (i : ℕ) (hi : i < n) (j : Fin n) :
    rk x (i + 1) j = rk x i j + (if j ≤ x ⟨i, hi⟩ then 1 else 0) := by
  have := rk_succ_gen x i ⟨i, hi⟩ rfl j
  split_ifs at this ⊢ <;> omega

lemma rk_zero (x : Pm n) (j : Fin n) : rk x 0 j = 0 := by
  unfold rk; simp

lemma rk_ge (x : Pm n) (i : ℕ) (hi : n ≤ i) (j : Fin n) : rk x i j = rk x n j := by
  unfold rk; congr 1; ext a; simp; omega

lemma rk_n (x y : Pm n) (j : Fin n) : rk x n j = rk y n j := by
  have : ∀ z : Pm n, (rk z n j : ℤ) = ∑ a : Fin n, if j ≤ a then (1 : ℤ) else 0 := by
    intro z
    rw [rk_eq_sum, ← Equiv.sum_comp z (fun a => if j ≤ a then (1 : ℤ) else 0)]
    apply Finset.sum_congr rfl; intro a _; simp
  have h1 := this x; have h2 := this y; omega

lemma rk_le_i (x : Pm n) (i : ℕ) (j : Fin n) : rk x i j ≤ i := by
  induction i with
  | zero => simp [rk_zero]
  | succ i ih =>
    by_cases hi : i < n
    · rw [rk_succ x i hi]; split_ifs <;> omega
    · rw [rk_ge x (i + 1) (by omega), ← rk_ge x i (by omega)]; omega

lemma rk_mono (x : Pm n) (i i' : ℕ) (h : i ≤ i') (j : Fin n) : rk x i j ≤ rk x i' j := by
  unfold rk; apply Finset.card_le_card; intro a; simp; omega

lemma br_refl (x : Pm n) : Br x x := fun _ _ => le_refl _

lemma br_trans {x y z : Pm n} (h1 : Br x y) (h2 : Br y z) : Br x z :=
  fun i j => le_trans (h1 i j) (h2 i j)

lemma eq_of_rk {x y : Pm n} (h : ∀ i j, rk x i j = rk y i j) : x = y := by
  ext a
  have h1 : ∀ j : Fin n, (j ≤ x a ↔ j ≤ y a) := by
    intro j
    have e1 := rk_succ x a a.2 j
    have e2 := rk_succ y a a.2 j
    rw [h, h a j] at e1
    simp only [Fin.eta] at e1 e2
    constructor <;> intro hj
    · by_contra hc; rw [if_pos hj] at e1; rw [if_neg hc] at e2; omega
    · by_contra hc; rw [if_pos hj] at e2; rw [if_neg hc] at e1; omega
  have := le_antisymm ((h1 (y a)).2 le_rfl) ((h1 (x a)).1 le_rfl)
  rw [this]

lemma br_antisymm {x y : Pm n} (h1 : Br x y) (h2 : Br y x) : x = y :=
  eq_of_rk (fun i j => le_antisymm (h1 i j) (h2 i j))

/-- the statement's Bruhat order -/
def BrS (x y : Pm n) : Prop := ∀ i j : Fin n,
  (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).card ≤
  (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ y a)).card

lemma filt_eq_rk (x : Pm n) (i j : Fin n) :
    (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).card = rk x ((i : ℕ) + 1) j := by
  unfold rk; congr 1; apply Finset.filter_congr; intro a _
  rw [Fin.le_def]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma brS_iff (x y : Pm n) : BrS x y ↔ Br x y := by
  constructor
  · intro h i j
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi; simp [rk_zero]
    by_cases hin : i ≤ n
    · have := h ⟨i - 1, by omega⟩ j
      rw [filt_eq_rk, filt_eq_rk] at this
      have e : ((⟨i - 1, by omega⟩ : Fin n) : ℕ) + 1 = i := by simp; omega
      rwa [e] at this
    · rw [rk_ge x i (by omega), rk_ge y i (by omega), rk_n x y]
  · intro h i j; rw [filt_eq_rk, filt_eq_rk]; exact h _ _


lemma blk (x : Pm n) (k : ℕ) (hk : k + 1 < n) (j : Fin n) :
    rk (x * sw k hk) (k + 1) j = rk x k j + (if j ≤ x ⟨k + 1, hk⟩ then 1 else 0) ∧
    rk x (k + 1) j = rk x k j + (if j ≤ x ⟨k, by omega⟩ then 1 else 0) ∧
    rk x (k + 2) j = rk x (k + 1) j + (if j ≤ x ⟨k + 1, hk⟩ then 1 else 0) ∧
    rk (x * sw k hk) k j = rk x k j ∧
    rk (x * sw k hk) (k + 2) j = rk x (k + 2) j := by
  refine ⟨?_, rk_succ x k (by omega) j, rk_succ x (k + 1) hk j, ?_, ?_⟩
  · rw [rk_mul_sw, if_pos rfl]
  · rw [rk_mul_sw, if_neg (by omega)]
  · rw [rk_mul_sw, if_neg (by omega)]

lemma rk_mul_sw_ne (x : Pm n) (k : ℕ) (hk : k + 1 < n) (i : ℕ) (hi : i ≠ k + 1) (j : Fin n) :
    rk (x * sw k hk) i j = rk x i j := by
  rw [rk_mul_sw, if_neg hi]

lemma br_mul_sw_asc (x : Pm n) (k : ℕ) (hk : k + 1 < n)
    (h : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩) : Br x (x * sw k hk) := by
  intro i j
  by_cases hi : i = k + 1
  · subst hi
    obtain ⟨a1, a2, -, -, -⟩ := blk x k hk j
    rw [a1, a2]
    have h' : ((x ⟨k, by omega⟩ : Fin n) : ℕ) < x ⟨k + 1, hk⟩ := h
    split_ifs with c1 c2 <;> simp only [Fin.le_def, not_le] at * <;> omega
  · rw [rk_mul_sw_ne x k hk i hi]

lemma br_of_br_mul_sw_desc (x y : Pm n) (k : ℕ) (hk : k + 1 < n)
    (hy : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩) (h : Br x (y * sw k hk)) : Br x y := by
  refine br_trans h ?_
  have := br_mul_sw_asc (y * sw k hk) k hk (by rw [mul_sw_k, mul_sw_k1]; exact hy)
  rwa [mul_sw_sw] at this

lemma br_lift_dd (x y : Pm n) (k : ℕ) (hk : k + 1 < n)
    (hx : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩) (hy : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩)
    (h : Br (x * sw k hk) (y * sw k hk)) : Br x y := by
  intro i j
  by_cases hi : i = k + 1
  · subst hi
    obtain ⟨a1, a2, a3, a4, a5⟩ := blk x k hk j
    obtain ⟨b1, b2, b3, b4, b5⟩ := blk y k hk j
    have h1 := h k j; have h2 := h (k + 1) j; have h3 := h (k + 2) j
    rw [a1, b1] at h2; rw [a4, b4] at h1; rw [a5, b5] at h3
    have hx' : ((x ⟨k + 1, hk⟩ : Fin n) : ℕ) < x ⟨k, by omega⟩ := hx
    have hy' : ((y ⟨k + 1, hk⟩ : Fin n) : ℕ) < y ⟨k, by omega⟩ := hy
    split_ifs at a1 a2 a3 b1 b2 b3 h2 <;> simp only [Fin.le_def, not_le] at * <;> omega
  · have := h i j; rwa [rk_mul_sw_ne x k hk i hi, rk_mul_sw_ne y k hk i hi] at this

lemma br_lift_ad (x y : Pm n) (k : ℕ) (hk : k + 1 < n)
    (hx : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩) (hy : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩)
    (h : Br (x * sw k hk) (y * sw k hk)) : Br x y :=
  br_trans (br_mul_sw_asc x k hk hx) (br_of_br_mul_sw_desc _ _ k hk hy h)

/-- lifting property, x ascent -/
lemma br_down_a (x y : Pm n) (k : ℕ) (hk : k + 1 < n)
    (hx : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩) (hy : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩)
    (h : Br x y) : Br x (y * sw k hk) := by
  intro i j
  by_cases hi : i = k + 1
  · subst hi
    obtain ⟨a1, a2, a3, a4, a5⟩ := blk x k hk j
    obtain ⟨b1, b2, b3, b4, b5⟩ := blk y k hk j
    have h1 := h k j; have h2 := h (k + 1) j; have h3 := h (k + 2) j
    rw [b1]
    have hx' : ((x ⟨k, by omega⟩ : Fin n) : ℕ) < x ⟨k + 1, hk⟩ := hx
    have hy' : ((y ⟨k + 1, hk⟩ : Fin n) : ℕ) < y ⟨k, by omega⟩ := hy
    split_ifs at a1 a2 a3 b1 b2 b3 ⊢ <;> simp only [Fin.le_def, not_le] at * <;> omega
  · rw [rk_mul_sw_ne y k hk i hi]; exact h i j

/-- lifting property, x descent -/
lemma br_down_d (x y : Pm n) (k : ℕ) (hk : k + 1 < n)
    (hx : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩) (hy : y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩)
    (h : Br x y) : Br (x * sw k hk) (y * sw k hk) := by
  intro i j
  by_cases hi : i = k + 1
  · subst hi
    obtain ⟨a1, a2, a3, a4, a5⟩ := blk x k hk j
    obtain ⟨b1, b2, b3, b4, b5⟩ := blk y k hk j
    have h1 := h k j; have h2 := h (k + 1) j; have h3 := h (k + 2) j
    rw [a1, b1]
    have hx' : ((x ⟨k + 1, hk⟩ : Fin n) : ℕ) < x ⟨k, by omega⟩ := hx
    have hy' : ((y ⟨k + 1, hk⟩ : Fin n) : ℕ) < y ⟨k, by omega⟩ := hy
    split_ifs at a1 a2 a3 b1 b2 b3 ⊢ <;> simp only [Fin.le_def, not_le] at * <;> omega
  · rw [rk_mul_sw_ne x k hk i hi, rk_mul_sw_ne y k hk i hi]; exact h i j

lemma eq_one_of_br_one (x : Pm n) (h : Br x 1) : x = 1 := by
  have hle : ∀ a : Fin n, ((x a : Fin n) : ℕ) ≤ (a : ℕ) := by
    intro a
    by_contra hc
    push Not at hc
    have h1 := h ((a : ℕ) + 1) (x a)
    rw [rk_succ x a a.2, rk_succ 1 a a.2] at h1
    simp only [Fin.eta, le_refl, if_true] at h1
    have h0 : rk (1 : Pm n) a (x a) = 0 := by
      unfold rk; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b _ hb
      have := hb.2; simp only [Equiv.Perm.coe_one, id, Fin.le_def] at this; omega
    rw [h0] at h1
    have : ¬ (x a ≤ (1 : Pm n) a) := by
      simp only [Equiv.Perm.coe_one, id, Fin.le_def, not_le]; exact hc
    rw [if_neg this] at h1; omega
  have hs : ∑ a : Fin n, ((x a : Fin n) : ℕ) = ∑ a : Fin n, (a : ℕ) :=
    Equiv.sum_comp x (fun a : Fin n => (a : ℕ))
  have := (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 hs
  ext a; simp [this a (Finset.mem_univ a)]

lemma len_mono_aux : ∀ (m : ℕ) (x y : Pm n), len y = m → Br x y →
    len x ≤ len y ∧ (x ≠ y → len x < len y) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x y hm h
  by_cases hy1 : y = 1
  · subst hy1; have := eq_one_of_br_one x h; subst this; simp
  obtain ⟨k, hk, hd⟩ := exists_desc_of_ne_one y hy1
  have ly := len_mul_sw_desc y k hk hd
  by_cases hx : x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩
  · have lx := len_mul_sw_desc x k hk hx
    obtain ⟨t1, t2⟩ := ih (len (y * sw k hk)) (by omega) _ _ rfl (br_down_d x y k hk hx hd h)
    refine ⟨by omega, fun hne => ?_⟩
    have hne' : x * sw k hk ≠ y * sw k hk := fun he => hne (by
      have := congrArg (· * sw k hk) he; simpa [mul_sw_sw] using this)
    have := t2 hne'
    omega
  · have hx' : x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ := lt_of_le_of_ne (not_lt.1 hx)
      (fun he => by have := x.injective he; simp [Fin.ext_iff] at this)
    obtain ⟨t1, -⟩ := ih (len (y * sw k hk)) (by omega) _ _ rfl (br_down_a x y k hk hx' hd h)
    exact ⟨by omega, fun _ => by omega⟩

lemma len_le_of_br {x y : Pm n} (h : Br x y) : len x ≤ len y :=
  (len_mono_aux _ x y rfl h).1

lemma len_lt_of_br {x y : Pm n} (h : Br x y) (hne : x ≠ y) : len x < len y :=
  (len_mono_aux _ x y rfl h).2 hne

def w0 : Pm n :=
  { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
    invFun := fun i => ⟨n - 1 - i.val, by omega⟩
    left_inv := fun i => Fin.ext (by dsimp only; omega)
    right_inv := fun i => Fin.ext (by dsimp only; omega) }

lemma w0_val (i : Fin n) : ((w0 i : Fin n) : ℕ) = n - 1 - i := rfl

lemma rk_w0 (i : ℕ) (hi : i ≤ n) (j : Fin n) : rk (w0 : Pm n) i j = min i (n - j) := by
  induction i with
  | zero => simp [rk_zero]
  | succ i ih =>
    rw [rk_succ _ i (by omega), ih (by omega)]
    have := j.2
    split_ifs with h
    · rw [Fin.le_def, w0_val] at h; simp only at h; omega
    · rw [Fin.le_def, w0_val] at h; simp only at h; omega

lemma br_w0 (x : Pm n) : Br x w0 := by
  intro i j
  have hn : rk x n j = n - j := by rw [rk_n x w0, rk_w0 n le_rfl]; omega
  by_cases hi : i ≤ n
  · rw [rk_w0 i hi]
    have := rk_le_i x i j; have := rk_mono x i n hi j; omega
  · rw [rk_ge x i (by omega), rk_ge w0 i (by omega), rk_n x w0]


/-! ## descents -/

def rd (x : Pm n) (k : ℕ) (hk : k + 1 < n) : Prop := x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩

instance (x : Pm n) (k : ℕ) (hk : k + 1 < n) : Decidable (rd x k hk) := by
  unfold rd; infer_instance

lemma rd_or (x : Pm n) (k : ℕ) (hk : k + 1 < n) :
    ¬ rd x k hk ↔ x ⟨k, by omega⟩ < x ⟨k + 1, hk⟩ := by
  unfold rd; rw [not_lt]
  constructor
  · intro h; exact lt_of_le_of_ne h (fun he => by
      have := x.injective he; simp [Fin.ext_iff] at this)
  · exact le_of_lt

lemma rd_mul_sw (x : Pm n) (k : ℕ) (hk : k + 1 < n) : rd (x * sw k hk) k hk ↔ ¬ rd x k hk := by
  rw [rd_or]; unfold rd; rw [mul_sw_k, mul_sw_k1]

lemma inv_sw (k : ℕ) (hk : k + 1 < n) : (sw k hk)⁻¹ = sw k hk := by
  unfold sw; exact Equiv.swap_inv _ _

lemma rd_inv_sw_mul (x : Pm n) (k : ℕ) (hk : k + 1 < n) :
    rd (sw k hk * x)⁻¹ k hk ↔ ¬ rd x⁻¹ k hk := by
  rw [mul_inv_rev, inv_sw]; exact rd_mul_sw _ _ _

lemma len_sw_mul (x : Pm n) (k : ℕ) (hk : k + 1 < n) :
    len (sw k hk * x) = len ((x⁻¹) * sw k hk) := by
  rw [← len_inv, mul_inv_rev, inv_sw]

/-- if the left swap and the right swap do not coincide on x, right descents are preserved -/
lemma rd_sw_mul (x : Pm n) (k : ℕ) (hk : k + 1 < n) (m : ℕ) (hm : m + 1 < n)
    (hE : sw m hm * x ≠ x * sw k hk) : rd (sw m hm * x) k hk ↔ rd x k hk := by
  unfold rd
  simp only [Equiv.Perm.mul_apply]
  have hne : ¬ (((x ⟨k + 1, hk⟩ : Fin n) : ℕ) = m ∧ ((x ⟨k, by omega⟩ : Fin n) : ℕ) = m + 1) ∧
      ¬ (((x ⟨k + 1, hk⟩ : Fin n) : ℕ) = m + 1 ∧ ((x ⟨k, by omega⟩ : Fin n) : ℕ) = m) := by
    constructor
    all_goals
      rintro ⟨h1, h2⟩
      apply hE
      ext i
      simp only [Equiv.Perm.mul_apply]
      rw [sw_apply]
      by_cases hi : (i : ℕ) = k
      · have : i = ⟨k, by omega⟩ := Fin.ext hi
        rw [this]; simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h2]; simp
      by_cases hi' : (i : ℕ) = k + 1
      · have : i = ⟨k + 1, hk⟩ := Fin.ext hi'
        rw [this]; simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right, h1, h2]; simp
      · have hs : sw k hk i = i := Fin.ext (by rw [sw_apply]; simp [hi, hi'])
        rw [hs]
        have a1 : x i ≠ x ⟨k, by omega⟩ := fun h => hi (by have := x.injective h; simp [this])
        have a2 : x i ≠ x ⟨k + 1, hk⟩ := fun h => hi' (by have := x.injective h; simp [this])
        have b1 : ((x i : Fin n) : ℕ) ≠ m := by
          intro h; first | exact a1 (Fin.ext (by omega)) | exact a2 (Fin.ext (by omega))
        have b2 : ((x i : Fin n) : ℕ) ≠ m + 1 := by
          intro h; first | exact a1 (Fin.ext (by omega)) | exact a2 (Fin.ext (by omega))
        simp [b1, b2]
  exact sw_lt_iff m hm _ _ hne.1 hne.2

lemma rd_inv_mul_sw (x : Pm n) (k : ℕ) (hk : k + 1 < n) (m : ℕ) (hm : m + 1 < n)
    (hE : sw m hm * x ≠ x * sw k hk) : rd (x * sw k hk)⁻¹ m hm ↔ rd x⁻¹ m hm := by
  rw [mul_inv_rev, inv_sw]
  apply rd_sw_mul
  intro h; apply hE
  have := congrArg (fun z => z⁻¹) h
  simp only [mul_inv_rev, inv_sw, inv_inv] at this
  exact this.symm

lemma rd_inv_of_E (x : Pm n) (k : ℕ) (hk : k + 1 < n) (m : ℕ) (hm : m + 1 < n)
    (hE : sw m hm * x = x * sw k hk) : rd x⁻¹ m hm ↔ rd x k hk := by
  have e1 : sw m hm (x ⟨k, by omega⟩) = x ⟨k + 1, hk⟩ := by
    have := congrArg (fun z : Pm n => z ⟨k, by omega⟩) hE
    simpa [Equiv.Perm.mul_apply, sw] using this
  have hxne : x ⟨k, by omega⟩ ≠ x ⟨k + 1, hk⟩ := fun h => by
    have := x.injective h; simp [Fin.ext_iff] at this
  have v1 := sw_apply m hm (x ⟨k, by omega⟩)
  rw [e1] at v1
  have hv : (((x ⟨k, by omega⟩ : Fin n) : ℕ) = m ∧ ((x ⟨k + 1, hk⟩ : Fin n) : ℕ) = m + 1) ∨
      (((x ⟨k, by omega⟩ : Fin n) : ℕ) = m + 1 ∧ ((x ⟨k + 1, hk⟩ : Fin n) : ℕ) = m) := by
    split_ifs at v1 with h1 h2
    · left; exact ⟨h1, v1⟩
    · right; exact ⟨h2, v1⟩
    · exact absurd (Fin.ext v1.symm) hxne
  unfold rd
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have i1 : x⁻¹ ⟨m, by omega⟩ = ⟨k, by omega⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h1.symm
    have i2 : x⁻¹ ⟨m + 1, hm⟩ = ⟨k + 1, hk⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h2.symm
    rw [i1, i2, Fin.lt_def, Fin.lt_def, h1, h2]; simp
  · have i1 : x⁻¹ ⟨m, by omega⟩ = ⟨k + 1, hk⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h2.symm
    have i2 : x⁻¹ ⟨m + 1, hm⟩ = ⟨k, by omega⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact Fin.ext h1.symm
    rw [i1, i2, Fin.lt_def, Fin.lt_def, h1, h2]; simp


/-! ## Hecke operators on the regular module -/

abbrev MM (n : ℕ) := Pm n → Polynomial ℤ

noncomputable def rho (k : ℕ) (hk : k + 1 < n) : Module.End (Polynomial ℤ) (MM n) where
  toFun v x := if rd x k hk then v (x * sw k hk) + (Polynomial.X - 1) * v x
    else Polynomial.X * v (x * sw k hk)
  map_add' v w := by
    funext x; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

noncomputable def lam (k : ℕ) (hk : k + 1 < n) : Module.End (Polynomial ℤ) (MM n) where
  toFun v x := if rd x⁻¹ k hk then v (sw k hk * x) + (Polynomial.X - 1) * v x
    else Polynomial.X * v (sw k hk * x)
  map_add' v w := by
    funext x; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma rho_apply (k : ℕ) (hk : k + 1 < n) (v : MM n) (x : Pm n) :
    rho k hk v x = if rd x k hk then v (x * sw k hk) + (Polynomial.X - 1) * v x
      else Polynomial.X * v (x * sw k hk) := rfl

lemma lam_apply (k : ℕ) (hk : k + 1 < n) (v : MM n) (x : Pm n) :
    lam k hk v x = if rd x⁻¹ k hk then v (sw k hk * x) + (Polynomial.X - 1) * v x
      else Polynomial.X * v (sw k hk * x) := rfl

lemma rho_lam (k : ℕ) (hk : k + 1 < n) (m : ℕ) (hm : m + 1 < n) (v : MM n) :
    rho k hk (lam m hm v) = lam m hm (rho k hk v) := by
  funext x
  simp only [rho_apply, lam_apply]
  by_cases hE : sw m hm * x = x * sw k hk
  · have e1 : sw m hm * (x * sw k hk) = x := by rw [← hE, sw_sw_mul]
    have e2 : sw m hm * x * sw k hk = x := by rw [hE, mul_sw_sw]
    have r1 : rd (x * sw k hk)⁻¹ m hm ↔ ¬ rd x⁻¹ m hm := by
      rw [← hE]; exact rd_inv_sw_mul x m hm
    have r2 : rd (sw m hm * x) k hk ↔ ¬ rd x k hk := by
      rw [hE]; exact rd_mul_sw x k hk
    have r3 := rd_inv_of_E x k hk m hm hE
    rw [e1, e2, hE]
    by_cases h : rd x k hk
    · have h3 : rd x⁻¹ m hm := r3.2 h
      have h1 : ¬ rd (x * sw k hk)⁻¹ m hm := fun h' => r1.1 h' h3
      have h2 : ¬ rd (x * sw k hk) k hk := fun h' => (rd_mul_sw x k hk).1 h' h
      simp only [h, h1, h2, h3, if_true, if_false]; try ring
    · have h3 : ¬ rd x⁻¹ m hm := fun h' => h (r3.1 h')
      have h1 : rd (x * sw k hk)⁻¹ m hm := r1.2 h3
      have h2 : rd (x * sw k hk) k hk := (rd_mul_sw x k hk).2 h
      simp only [h, h1, h2, h3, if_true, if_false]; try ring
  · have r1 := rd_inv_mul_sw x k hk m hm hE
    have r2 := rd_sw_mul x k hk m hm hE
    rw [← mul_assoc]
    by_cases h : rd x k hk <;> by_cases h' : rd x⁻¹ m hm
    · simp only [h, h', r1.2 h', r2.2 h, if_true]; try ring
    · have a1 : ¬ rd (x * sw k hk)⁻¹ m hm := fun h'' => h' (r1.1 h'')
      simp only [h, h', a1, r2.2 h, if_true, if_false]; try ring
    · have a2 : ¬ rd (sw m hm * x) k hk := fun h'' => h (r2.1 h'')
      simp only [h, h', a2, r1.2 h', if_true, if_false]; try ring
    · have a1 : ¬ rd (x * sw k hk)⁻¹ m hm := fun h'' => h' (r1.1 h'')
      have a2 : ¬ rd (sw m hm * x) k hk := fun h'' => h (r2.1 h'')
      simp only [h, h', a1, a2, if_false]; try ring

lemma rho_sq (k : ℕ) (hk : k + 1 < n) (v : MM n) :
    rho k hk (rho k hk v) = ((Polynomial.X : Polynomial ℤ) - 1) • rho k hk v + (Polynomial.X : Polynomial ℤ) • v := by
  funext x
  simp only [rho_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sw_sw]
  by_cases h : rd x k hk
  · have h2 : ¬ rd (x * sw k hk) k hk := fun h' => (rd_mul_sw x k hk).1 h' h
    simp only [h, h2, if_true, if_false]; ring
  · have h2 : rd (x * sw k hk) k hk := (rd_mul_sw x k hk).2 h
    simp only [h, h2, if_true, if_false]; ring

lemma lam_sq (k : ℕ) (hk : k + 1 < n) (v : MM n) :
    lam k hk (lam k hk v) = ((Polynomial.X : Polynomial ℤ) - 1) • lam k hk v + (Polynomial.X : Polynomial ℤ) • v := by
  funext x
  simp only [lam_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sw_sw_mul]
  by_cases h : rd x⁻¹ k hk
  · have h2 : ¬ rd (sw k hk * x)⁻¹ k hk := fun h' => (rd_inv_sw_mul x k hk).1 h' h
    simp only [h, h2, if_true, if_false]; ring
  · have h2 : rd (sw k hk * x)⁻¹ k hk := (rd_inv_sw_mul x k hk).2 h
    simp only [h, h2, if_true, if_false]; ring

noncomputable def ee (w : Pm n) : MM n := Pi.single w 1

lemma rho_ee (u : Pm n) (k : ℕ) (hk : k + 1 < n) (h : ¬ rd u k hk) :
    rho k hk (ee u) = ee (u * sw k hk) := by
  funext x
  simp only [rho_apply, ee]
  by_cases hx : x = u * sw k hk
  · subst hx
    have h2 : rd (u * sw k hk) k hk := (rd_mul_sw u k hk).2 h
    have h3 : u * sw k hk ≠ u := fun he => h (by rw [he] at h2; exact h2)
    rw [if_pos h2]; simp [mul_sw_sw, h3]
  · by_cases hu : x = u
    · subst hu
      have : x * sw k hk ≠ x := fun he => by
        have := congrArg (fun z : Pm n => z ⟨k, by omega⟩) he
        rw [mul_sw_k] at this
        exact absurd (x.injective this) (by simp [Fin.ext_iff])
      simp [h, Pi.single_apply, this, hx]
    · have : x * sw k hk ≠ u := fun he => hx (by rw [← he, mul_sw_sw])
      simp [Pi.single_apply, this, hx, hu]

lemma lam_ee (u : Pm n) (k : ℕ) (hk : k + 1 < n) (h : ¬ rd u⁻¹ k hk) :
    lam k hk (ee u) = ee (sw k hk * u) := by
  funext x
  simp only [lam_apply, ee]
  by_cases hx : x = sw k hk * u
  · subst hx
    have h2 : rd (sw k hk * u)⁻¹ k hk := (rd_inv_sw_mul u k hk).2 h
    have h3 : sw k hk * u ≠ u := fun he => h (by rw [he] at h2; exact h2)
    rw [if_pos h2]; simp [sw_sw_mul, h3]
  · by_cases hu : x = u
    · subst hu
      have : sw k hk * x ≠ x := fun he => by
        have := congrArg (fun z : Pm n => z⁻¹) he
        simp only [mul_inv_rev, inv_sw] at this
        have := congrArg (fun z : Pm n => z ⟨k, by omega⟩) this
        rw [mul_sw_k] at this
        exact absurd (x⁻¹.injective this) (by simp [Fin.ext_iff])
      simp [h, Pi.single_apply, this, hx]
    · have : sw k hk * x ≠ u := fun he => hx (by rw [← he, sw_sw_mul])
      simp [Pi.single_apply, this, hx, hu]


abbrev EE (n : ℕ) := Module.End (Polynomial ℤ) (MM n)

def Comm (φ : EE n) : Prop := ∀ (k : ℕ) (hk : k + 1 < n) (v : MM n), rho k hk (φ v) = φ (rho k hk v)

lemma comm_one : Comm (1 : EE n) := fun _ _ _ => rfl

lemma comm_mul {φ ψ : EE n} (h1 : Comm φ) (h2 : Comm ψ) : Comm (φ * ψ) := by
  intro k hk v; simp only [Module.End.mul_apply]; rw [h1, h2]

lemma comm_lam (m : ℕ) (hm : m + 1 < n) : Comm (lam m hm) := fun k hk v => rho_lam k hk m hm v

lemma comm_add {φ ψ : EE n} (h1 : Comm φ) (h2 : Comm ψ) : Comm (φ + ψ) := by
  intro k hk v; simp only [LinearMap.add_apply, map_add]; rw [h1, h2]

lemma comm_smul {φ : EE n} (c : Polynomial ℤ) (h1 : Comm φ) : Comm (c • φ) := by
  intro k hk v; simp only [LinearMap.smul_apply, map_smul]; rw [h1]

lemma rd_one (k : ℕ) (hk : k + 1 < n) : ¬ rd (1 : Pm n) k hk := by
  unfold rd; simp [Fin.lt_def]

lemma ee_desc (w : Pm n) (k : ℕ) (hk : k + 1 < n) (h : rd w k hk) :
    ee w = rho k hk (ee (w * sw k hk)) := by
  rw [rho_ee _ k hk (fun h' => (rd_mul_sw w k hk).1 h' h), mul_sw_sw]

lemma comm_unique {φ ψ : EE n} (h1 : Comm φ) (h2 : Comm ψ) (h : φ (ee 1) = ψ (ee 1)) :
    φ = ψ := by
  have hw : ∀ (m : ℕ) (w : Pm n), len w = m → φ (ee w) = ψ (ee w) := by
    intro m
    induction m with
    | zero => intro w hw; rw [(len_eq_zero_iff w).1 hw]; exact h
    | succ m ih =>
      intro w hw
      have hw1 : w ≠ 1 := fun he => by rw [he, len_one] at hw; omega
      obtain ⟨k, hk, hd⟩ := exists_desc_of_ne_one w hw1
      have := len_mul_sw_desc w k hk hd
      rw [ee_desc w k hk hd, ← h1, ← h2, ih _ (by omega)]
  apply LinearMap.pi_ext
  intro w c
  have : (Pi.single w c : MM n) = c • ee w := by
    funext x; simp only [ee, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [this, map_smul, map_smul, hw _ w rfl]

open Classical in
noncomputable def Thf : ℕ → Pm n → EE n
  | 0, _ => 1
  | m + 1, y => if h : ∃ k, ∃ hk : k + 1 < n, rd y k hk then
      lam h.choose h.choose_spec.choose * Thf m (y * sw h.choose h.choose_spec.choose)
    else 1

noncomputable def Th (y : Pm n) : EE n := Thf (len y) y

lemma Th_one : Th (1 : Pm n) = 1 := by
  unfold Th; rw [len_one]; rfl

lemma Th_unfold (y : Pm n) (m : ℕ) (hm : len y = m + 1) :
    ∃ (k : ℕ) (hk : k + 1 < n), rd y k hk ∧ Th y = lam k hk * Th (y * sw k hk) := by
  have hy1 : y ≠ 1 := fun he => by rw [he, len_one] at hm; omega
  have h : ∃ k, ∃ hk : k + 1 < n, rd y k hk := exists_desc_of_ne_one y hy1
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  have hl := len_mul_sw_desc y _ _ h.choose_spec.choose_spec
  unfold Th; rw [hm]
  simp only [Thf]
  rw [dif_pos h]
  congr 2
  omega

lemma Th_props : ∀ (m : ℕ) (y : Pm n), len y = m →
    Comm (Th y) ∧ Th y (ee 1) = ee y⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro y hy
    rw [(len_eq_zero_iff y).1 hy, Th_one]; exact ⟨comm_one, by simp⟩
  | succ m ih =>
    intro y hy
    obtain ⟨k, hk, hd, he⟩ := Th_unfold y m hy
    have hl := len_mul_sw_desc y k hk hd
    obtain ⟨c1, c2⟩ := ih (y * sw k hk) (by omega)
    refine ⟨he ▸ comm_mul (comm_lam k hk) c1, ?_⟩
    rw [he, Module.End.mul_apply, c2]
    rw [lam_ee _ k hk (by rw [inv_inv]; exact fun h' => (rd_mul_sw y k hk).1 h' hd)]
    rw [mul_inv_rev, inv_sw, sw_sw_mul]

lemma Th_comm (y : Pm n) : Comm (Th y) := (Th_props _ y rfl).1

lemma Th_ee (y : Pm n) : Th y (ee 1) = ee y⁻¹ := (Th_props _ y rfl).2

lemma Th_desc (y : Pm n) (k : ℕ) (hk : k + 1 < n) (hd : rd y k hk) :
    Th y = lam k hk * Th (y * sw k hk) := by
  apply comm_unique (Th_comm y) (comm_mul (comm_lam k hk) (Th_comm _))
  rw [Module.End.mul_apply, Th_ee, Th_ee]
  rw [lam_ee _ k hk (by rw [inv_inv]; exact fun h' => (rd_mul_sw y k hk).1 h' hd)]
  rw [mul_inv_rev, inv_sw, sw_sw_mul]

noncomputable def lamq (k : ℕ) (hk : k + 1 < n) : EE n :=
  lam k hk + ((1 : Polynomial ℤ) - Polynomial.X) • (1 : EE n)

lemma comm_lamq (k : ℕ) (hk : k + 1 < n) : Comm (lamq k hk) :=
  comm_add (comm_lam k hk) (comm_smul _ comm_one)

lemma lamq_lam (k : ℕ) (hk : k + 1 < n) :
    lamq k hk * lam k hk = (Polynomial.X : Polynomial ℤ) • (1 : EE n) := by
  apply LinearMap.ext; intro v
  simp only [lamq, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply]
  rw [lam_sq]; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma lam_lamq (k : ℕ) (hk : k + 1 < n) :
    lam k hk * lamq k hk = (Polynomial.X : Polynomial ℤ) • (1 : EE n) := by
  apply LinearMap.ext; intro v
  simp only [lamq, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_add, map_smul]
  rw [lam_sq]; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

open Classical in
noncomputable def Psf : ℕ → Pm n → EE n
  | 0, _ => 1
  | m + 1, y => if h : ∃ k, ∃ hk : k + 1 < n, rd y k hk then
      Psf m (y * sw h.choose h.choose_spec.choose) * lamq h.choose h.choose_spec.choose
    else 1

noncomputable def Ps (y : Pm n) : EE n := Psf (len y) y

lemma Ps_one : Ps (1 : Pm n) = 1 := by
  unfold Ps; rw [len_one]; rfl

lemma Ps_unfold (y : Pm n) (m : ℕ) (hm : len y = m + 1) :
    ∃ (k : ℕ) (hk : k + 1 < n), rd y k hk ∧ Ps y = Ps (y * sw k hk) * lamq k hk := by
  have hy1 : y ≠ 1 := fun he => by rw [he, len_one] at hm; omega
  have h : ∃ k, ∃ hk : k + 1 < n, rd y k hk := exists_desc_of_ne_one y hy1
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  have hl := len_mul_sw_desc y _ _ h.choose_spec.choose_spec
  unfold Ps; rw [hm]
  simp only [Psf]
  rw [dif_pos h]
  congr 2
  omega

lemma Ps_props : ∀ (m : ℕ) (y : Pm n), len y = m →
    Comm (Ps y) ∧ Ps y * Th y = (Polynomial.X : Polynomial ℤ) ^ m • (1 : EE n) ∧
      Th y * Ps y = (Polynomial.X : Polynomial ℤ) ^ m • (1 : EE n) := by
  intro m
  induction m with
  | zero =>
    intro y hy
    rw [(len_eq_zero_iff y).1 hy, Th_one, Ps_one]; simp [comm_one]
  | succ m ih =>
    intro y hy
    obtain ⟨k, hk, hd, he⟩ := Ps_unfold y m hy
    have hl := len_mul_sw_desc y k hk hd
    obtain ⟨c1, c2, c3⟩ := ih (y * sw k hk) (by omega)
    refine ⟨he ▸ comm_mul c1 (comm_lamq k hk), ?_, ?_⟩
    · rw [he, Th_desc y k hk hd, mul_assoc, ← mul_assoc (lamq k hk), lamq_lam,
        smul_mul_assoc, one_mul, mul_smul_comm, c2, smul_smul, pow_succ, mul_comm]
    · rw [he, Th_desc y k hk hd, mul_assoc, ← mul_assoc (Th _), c3, smul_mul_assoc, one_mul,
        mul_smul_comm, lam_lamq, smul_smul, pow_succ]

lemma Ps_comm (y : Pm n) : Comm (Ps y) := (Ps_props _ y rfl).1

lemma Ps_desc (y : Pm n) (k : ℕ) (hk : k + 1 < n) (hd : rd y k hk) :
    Ps y = Ps (y * sw k hk) * lamq k hk := by
  have hl := len_mul_sw_desc y k hk hd
  obtain ⟨-, a2, a3⟩ := Ps_props _ y rfl
  obtain ⟨-, b2, -⟩ := Ps_props _ (y * sw k hk) rfl
  set Φ := Ps (y * sw k hk) * lamq k hk
  have h1 : Φ * Th y = (Polynomial.X : Polynomial ℤ) ^ len y • (1 : EE n) := by
    rw [Th_desc y k hk hd]
    simp only [Φ]
    rw [mul_assoc, ← mul_assoc (lamq k hk), lamq_lam, smul_mul_assoc, one_mul, mul_smul_comm,
      b2, smul_smul, ← hl, pow_succ, mul_comm]
  have h2 : (Polynomial.X : Polynomial ℤ) ^ len y • Φ =
      (Polynomial.X : Polynomial ℤ) ^ len y • Ps y := by
    calc (Polynomial.X : Polynomial ℤ) ^ len y • Φ = Φ * (Th y * Ps y) := by
          rw [a3, mul_smul_comm, mul_one]
      _ = (Φ * Th y) * Ps y := by simp only [Φ, mul_assoc]
      _ = _ := by rw [h1, smul_mul_assoc, one_mul]
  apply LinearMap.ext; intro v; funext x
  have := congrArg (fun φ : EE n => φ v x) h2
  simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) this).symm

noncomputable def uu (y : Pm n) : MM n := Ps y (ee 1)

noncomputable def rhoq (k : ℕ) (hk : k + 1 < n) (v : MM n) : MM n :=
  rho k hk v + ((1 : Polynomial ℤ) - Polynomial.X) • v

lemma uu_one : uu (1 : Pm n) = ee 1 := by
  unfold uu; rw [Ps_one]; rfl

lemma uu_desc (y : Pm n) (k : ℕ) (hk : k + 1 < n) (hd : rd y k hk) :
    uu y = rhoq k hk (uu (y * sw k hk)) := by
  unfold uu rhoq
  rw [Ps_desc y k hk hd, Module.End.mul_apply]
  have : lamq k hk (ee 1) = rho k hk (ee 1) + ((1 : Polynomial ℤ) - Polynomial.X) • ee 1 := by
    simp only [lamq, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [lam_ee _ k hk (by rw [inv_one]; exact rd_one k hk),
      rho_ee _ k hk (rd_one k hk), mul_one, one_mul]
  rw [this, map_add, map_smul, Ps_comm]

lemma rhoq_apply (k : ℕ) (hk : k + 1 < n) (v : MM n) (x : Pm n) :
    rhoq k hk v x = if rd x k hk then v (x * sw k hk)
      else Polynomial.X * v (x * sw k hk) + (1 - Polynomial.X) * v x := by
  simp only [rhoq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rho_apply]
  split_ifs <;> ring


/-! ## R-polynomials -/

open Polynomial in
noncomputable def Rp (x y : Pm n) : Polynomial ℤ := (-1) ^ (len x + len y) * uu y x

lemma rd_or' (x : Pm n) (k : ℕ) (hk : k + 1 < n) (h : ¬ rd x k hk) :
    len (x * sw k hk) = len x + 1 := len_mul_sw_asc x k hk ((rd_or x k hk).1 h)

lemma rd_len (x : Pm n) (k : ℕ) (hk : k + 1 < n) (h : rd x k hk) :
    len (x * sw k hk) + 1 = len x := len_mul_sw_desc x k hk h

lemma Rp_one (x : Pm n) : Rp x 1 = if x = 1 then 1 else 0 := by
  unfold Rp; rw [uu_one, len_one]
  by_cases h : x = 1
  · subst h; simp [ee, len_one]
  · simp [ee, h, Pi.single_apply]

lemma Rp_rec (x y : Pm n) (k : ℕ) (hk : k + 1 < n) (hy : rd y k hk) :
    Rp x y = if rd x k hk then Rp (x * sw k hk) (y * sw k hk)
      else Polynomial.X * Rp (x * sw k hk) (y * sw k hk)
        + (Polynomial.X - 1) * Rp x (y * sw k hk) := by
  unfold Rp
  rw [uu_desc y k hk hy, rhoq_apply]
  have ly := rd_len y k hk hy
  split_ifs with hx
  · have lx := rd_len x k hk hx
    rw [← ly, ← lx]; ring
  · have lx := rd_or' x k hk hx
    rw [← ly, lx]; ring

lemma R_ind (P : Pm n → Pm n → Prop) (base : ∀ x, P x 1)
    (step : ∀ (y : Pm n) (k : ℕ) (hk : k + 1 < n), rd y k hk → (∀ x, P x (y * sw k hk)) →
      ∀ x, P x y) : ∀ x y, P x y := by
  have : ∀ (m : ℕ) (y : Pm n), len y = m → ∀ x, P x y := by
    intro m
    induction m with
    | zero => intro y hy; rw [(len_eq_zero_iff y).1 hy]; exact base
    | succ m ih =>
      intro y hy
      have hy1 : y ≠ 1 := fun he => by rw [he, len_one] at hy; omega
      obtain ⟨k, hk, hd⟩ := exists_desc_of_ne_one y hy1
      exact step y k hk hd (ih _ (by have := rd_len y k hk hd; omega))
  intro x y; exact this _ y rfl x

lemma Rp_support : ∀ x y : Pm n, Rp x y ≠ 0 → Br x y := by
  apply R_ind
  · intro x h; rw [Rp_one] at h; split_ifs at h with hx
    · subst hx; exact br_refl _
    · exact absurd rfl h
  · intro y k hk hy ih x h
    rw [Rp_rec x y k hk hy] at h
    split_ifs at h with hx
    · exact br_lift_dd x y k hk hx hy (ih _ h)
    · have hx' := (rd_or x k hk).1 hx
      by_cases hA : Rp (x * sw k hk) (y * sw k hk) = 0
      · rw [hA] at h
        have hB : Rp x (y * sw k hk) ≠ 0 := fun hB => h (by rw [hB]; ring)
        exact br_of_br_mul_sw_desc x y k hk hy (ih x hB)
      · exact br_lift_ad x y k hk hx' hy (ih _ hA)

lemma Rp_zero_of_not_br (x y : Pm n) (h : ¬ Br x y) : Rp x y = 0 := by
  by_contra h'; exact h (Rp_support x y h')

lemma Rp_self : ∀ (m : ℕ) (x : Pm n), len x = m → Rp x x = 1 := by
  intro m
  induction m with
  | zero => intro x hx; rw [(len_eq_zero_iff x).1 hx, Rp_one]; simp
  | succ m ih =>
    intro x hx
    have hx1 : x ≠ 1 := fun he => by rw [he, len_one] at hx; omega
    obtain ⟨k, hk, hd⟩ := exists_desc_of_ne_one x hx1
    have hd' : rd x k hk := hd
    rw [Rp_rec x x k hk hd', if_pos hd']
    exact ih _ (by have := rd_len x k hk hd; omega)

lemma Rp_diag (x : Pm n) : Rp x x = 1 := Rp_self _ x rfl

lemma Rp_deg : ∀ x y : Pm n, ∀ d : ℕ, (len y : ℤ) - len x < d → (Rp x y).coeff d = 0 := by
  apply R_ind
  · intro x d hd; rw [Rp_one]; split_ifs with h
    · subst h; rw [len_one] at hd; simp at hd
      rw [Polynomial.coeff_one]; simp; omega
    · simp
  · intro y k hk hy ih x d hd
    have ly := rd_len y k hk hy
    rw [Rp_rec x y k hk hy]
    split_ifs with hx
    · have lx := rd_len x k hk hx
      exact ih _ d (by omega)
    · have lx := rd_or' x k hk hx
      rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub]
      rcases d with _ | d
      · rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul_zero, ih x 0 (by omega)]; simp
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, ih _ d (by omega), ih x d (by omega),
          ih x (d + 1) (by omega)]; simp

lemma Rp_eval_one : ∀ x y : Pm n, (Rp x y).eval 1 = if x = y then 1 else 0 := by
  apply R_ind
  · intro x; rw [Rp_one]; split_ifs <;> simp
  · intro y k hk hy ih x
    rw [Rp_rec x y k hk hy]
    by_cases hx : rd x k hk
    · rw [if_pos hx, ih]
      by_cases hxy : x = y
      · rw [if_pos hxy, if_pos (by rw [hxy])]
      · rw [if_neg hxy, if_neg (fun he => hxy (by simpa [mul_sw_sw] using congrArg (· * sw k hk) he))]
    · rw [if_neg hx]
      by_cases hxy : x = y
      · subst hxy; exact absurd hy hx
      rw [if_neg hxy]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_one, ih]
      rw [if_neg (fun he => hx (by
        have := congrArg (· * sw k hk) he; simp only [mul_sw_sw] at this; rw [this]; exact hy))]
      ring

lemma rho_uu (v : Pm n) (k : ℕ) (hk : k + 1 < n) :
    rho k hk (uu v) = if rd v k hk then (Polynomial.X : Polynomial ℤ) • uu (v * sw k hk)
      else uu (v * sw k hk) + ((Polynomial.X : Polynomial ℤ) - 1) • uu v := by
  split_ifs with h
  · rw [uu_desc v k hk h]; unfold rhoq
    rw [map_add, map_smul, rho_sq]
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have h2 : rd (v * sw k hk) k hk := (rd_mul_sw v k hk).2 h
    rw [uu_desc _ k hk h2, mul_sw_sw]; unfold rhoq
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Rp_inv_vec : ∀ y : Pm n, (∑ z : Pm n, Rp z y • uu z) = ee y := by
  intro y
  revert y
  have := R_ind (fun (_ : Pm n) y => (∑ z : Pm n, Rp z y • uu z) = ee y)
  refine fun y => this ?_ ?_ 1 y
  · intro _
    rw [Finset.sum_eq_single (1 : Pm n)]
    · rw [Rp_one, if_pos rfl, uu_one, one_smul]
    · intro z _ hz; rw [Rp_one, if_neg hz, zero_smul]
    · simp
  · intro y k hk hy ih _
    have e1 : ee y = rho k hk (ee (y * sw k hk)) := ee_desc y k hk hy
    rw [e1, ← ih 1, map_sum]
    simp only [map_smul, rho_uu]
    -- split the left sum according to descents
    have hL : ∀ z : Pm n, Rp z y • uu z =
        (if rd z k hk then Rp (z * sw k hk) (y * sw k hk) • uu z else 0)
        + (if rd z k hk then 0 else (Polynomial.X : Polynomial ℤ) • (Rp (z * sw k hk) (y * sw k hk) • uu z))
        + (if rd z k hk then 0 else ((Polynomial.X : Polynomial ℤ) - 1) • Rp z (y * sw k hk) • uu z) := by
      intro z; rw [Rp_rec z y k hk hy]
      split_ifs <;> simp [add_smul, mul_smul]
    rw [Finset.sum_congr rfl (fun z _ => hL z), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have r1 : (∑ z : Pm n, if rd z k hk then Rp (z * sw k hk) (y * sw k hk) • uu z else 0) =
        ∑ v : Pm n, if rd v k hk then 0 else Rp v (y * sw k hk) • uu (v * sw k hk) := by
      rw [← Equiv.sum_comp (Equiv.mulRight (sw k hk))]
      apply Finset.sum_congr rfl; intro v _
      simp only [Equiv.coe_mulRight, mul_sw_sw, rd_mul_sw]
      split_ifs <;> rfl
    have r2 : (∑ z : Pm n, if rd z k hk then 0 else
          (Polynomial.X : Polynomial ℤ) • (Rp (z * sw k hk) (y * sw k hk) • uu z)) =
        ∑ v : Pm n, if rd v k hk then (Polynomial.X : Polynomial ℤ) • (Rp v (y * sw k hk) • uu (v * sw k hk))
          else 0 := by
      rw [← Equiv.sum_comp (Equiv.mulRight (sw k hk))]
      apply Finset.sum_congr rfl; intro v _
      simp only [Equiv.coe_mulRight, mul_sw_sw, rd_mul_sw]
      split_ifs <;> rfl
    rw [r1, r2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro v _
    split_ifs with h
    · simp [smul_smul, mul_comm]
    · simp only [add_zero, smul_add, smul_smul]
      rw [mul_comm]


lemma coeff_rec_succ (A B : Polynomial ℤ) (i : ℕ) :
    (Polynomial.X * A + (Polynomial.X - 1) * B).coeff (i + 1) =
      A.coeff i + B.coeff i - B.coeff (i + 1) := by
  rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
    Polynomial.coeff_X_mul]; ring

lemma coeff_rec_zero (A B : Polynomial ℤ) :
    (Polynomial.X * A + (Polynomial.X - 1) * B).coeff 0 = - B.coeff 0 := by
  rw [Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_X_mul_zero]; ring

lemma Rp_pal : ∀ x y : Pm n, Br x y → ∀ i j : ℕ, i + j = len y - len x →
    (Rp x y).coeff i = (-1) ^ (len y - len x) * (Rp x y).coeff j := by
  apply R_ind (fun x y => Br x y → ∀ i j : ℕ, i + j = len y - len x →
    (Rp x y).coeff i = (-1) ^ (len y - len x) * (Rp x y).coeff j)
  · intro x hb i j hij
    have := eq_one_of_br_one x hb; subst this
    rw [len_one] at hij; simp at hij; rw [hij.1, hij.2]; simp
  · intro y k hk hy ih x hb i j hij
    have ly := rd_len y k hk hy
    by_cases hx : rd x k hk
    · have lx := rd_len x k hk hx
      rw [Rp_rec x y k hk hy, if_pos hx]
      have := ih (x * sw k hk) (br_down_d x y k hk hx hy hb) i j (by omega)
      rw [this]; congr 2; omega
    · have lx := rd_or' x k hk hx
      have hx' := (rd_or x k hk).1 hx
      have hbB := br_down_a x y k hk hx' hy hb
      have lB := len_le_of_br hbB
      set d := len y - len x with hd
      obtain ⟨d1, hd1⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
      have ihB := ih x hbB
      have eB : len (y * sw k hk) - len x = d1 := by omega
      rw [eB] at ihB
      have degA := Rp_deg (x * sw k hk) (y * sw k hk)
      have degB := Rp_deg x (y * sw k hk)
      rw [Rp_rec x y k hk hy, if_neg hx]
      set A := Rp (x * sw k hk) (y * sw k hk)
      set B := Rp x (y * sw k hk)
      rw [hd1, pow_succ]
      rcases i with _ | i <;> rcases j with _ | j
      · omega
      · rw [coeff_rec_zero, coeff_rec_succ, degA j (by push_cast; omega),
          degB (j + 1) (by push_cast; omega), ihB 0 j (by omega)]
        ring
      · rw [coeff_rec_zero, coeff_rec_succ, degA i (by push_cast; omega),
          degB (i + 1) (by push_cast; omega), ihB i 0 (by omega)]
        ring
      · rw [coeff_rec_succ, coeff_rec_succ, ihB i (j + 1) (by omega), ihB (i + 1) j (by omega)]
        have hA : A.coeff i = (-1) ^ d1 * (-1) * A.coeff j := by
          by_cases hbA : Br (x * sw k hk) (y * sw k hk)
          · have lA := len_le_of_br hbA
            obtain ⟨d2, hd2⟩ : ∃ d2, d1 = d2 + 1 := ⟨d1 - 1, by omega⟩
            rw [ih _ hbA i j (by omega), hd2, pow_succ]
            have : len (y * sw k hk) - len (x * sw k hk) = d2 := by omega
            rw [this]; simp only [A]; ring
          · have := Rp_zero_of_not_br _ _ hbA
            simp only [A, this, Polynomial.coeff_zero, mul_zero]
        rw [hA]; ring

lemma uu_eq (z x : Pm n) : uu z x = (-1) ^ (len x + len z) * Rp x z := by
  unfold Rp; rw [← mul_assoc, ← pow_add]
  have : Even (len x + len z + (len x + len z)) := ⟨_, rfl⟩
  rw [this.neg_one_pow, one_mul]

lemma Rp_inv (x y : Pm n) :
    (∑ z : Pm n, (-1) ^ (len x + len z) * Rp x z * Rp z y) = if x = y then 1 else 0 := by
  have := congrFun (Rp_inv_vec y) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, uu_eq] at this
  rw [ee, Pi.single_apply] at this
  rw [← this]
  apply Finset.sum_congr rfl; intro z _; ring


/-! ## Kazhdan-Lusztig polynomials -/

noncomputable def trunc (d : ℕ) (F : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range d, if 2 * k < d then Polynomial.C (-F.coeff k) * Polynomial.X ^ k else 0

lemma trunc_coeff (d : ℕ) (F : Polynomial ℤ) (t : ℕ) :
    (trunc d F).coeff t = if 2 * t < d then -F.coeff t else 0 := by
  unfold trunc
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single t]
  · split_ifs <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro b _ hb
    split_ifs <;> simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hb]
  · intro ht
    rw [Finset.mem_range] at ht
    split_ifs with h
    · omega
    · rfl

lemma len_le_sq (y : Pm n) : len y ≤ n * n := by
  unfold len
  calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp

open Classical in
noncomputable def Pf : ℕ → Pm n → Pm n → Polynomial ℤ
  | 0, x, y => if x = y then 1 else 0
  | m + 1, x, y => if x = y then 1 else if Br x y then
      trunc (len y - len x) (∑ z : Pm n, if z = x then 0 else Rp x z * Pf m z y) else 0

lemma Pf_not_br (m : ℕ) (x y : Pm n) (h : ¬ Br x y) : Pf m x y = 0 := by
  have hne : x ≠ y := fun he => h (he ▸ br_refl x)
  cases m with
  | zero => simp [Pf, hne]
  | succ m => simp [Pf, hne, h]

open Classical in
lemma Pf_succ (m : ℕ) (x y : Pm n) : Pf (m + 1) x y = if x = y then 1 else if Br x y then
      trunc (len y - len x) (∑ z : Pm n, if z = x then 0 else Rp x z * Pf m z y) else 0 := by
  rfl

lemma Pf_stable : ∀ (m : ℕ) (x y : Pm n), len y - len x < m → Pf (m + 1) x y = Pf m x y := by
  intro m
  induction m with
  | zero => intro x y h; omega
  | succ m ih =>
    intro x y hd
    rw [Pf_succ (m + 1), Pf_succ m]
    have hs : (∑ z : Pm n, if z = x then 0 else Rp x z * Pf (m + 1) z y) =
        ∑ z : Pm n, if z = x then 0 else Rp x z * Pf m z y := by
      apply Finset.sum_congr rfl; intro z _
      by_cases hz : z = x
      · rw [if_pos hz, if_pos hz]
      · rw [if_neg hz, if_neg hz]
        by_cases hR : Rp x z = 0
        · rw [hR, zero_mul, zero_mul]
        · have hxz := Rp_support x z hR
          have l1 := len_lt_of_br hxz (Ne.symm hz)
          by_cases hzy : Br z y
          · have l2 := len_le_of_br hzy
            rw [ih z y (by omega)]
          · rw [Pf_not_br _ z y hzy, Pf_not_br _ z y hzy]
    rw [hs]

lemma Pf_stable' (x y : Pm n) : ∀ m, len y - len x < m → Pf m x y = Pf (n * n + 1) x y := by
  have key : ∀ j, ∀ m, len y - len x < m → Pf (m + j) x y = Pf m x y := by
    intro j
    induction j with
    | zero => intro m _; rfl
    | succ j ih =>
      intro m hm
      rw [← add_assoc, Pf_stable _ x y (by omega), ih m hm]
  intro m hm
  have := len_le_sq y
  rcases le_total m (n * n + 1) with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, key j m hm]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, key j _ (by omega)]

noncomputable def Pk (x y : Pm n) : Polynomial ℤ := Pf (n * n + 1) x y

open Classical in
lemma Pk_eq (x y : Pm n) : Pk x y = if x = y then 1 else if Br x y then
      trunc (len y - len x) (∑ z : Pm n, if z = x then 0 else Rp x z * Pk z y) else 0 := by
  have := len_le_sq y
  unfold Pk
  rw [← Pf_stable' x y (n * n + 2) (by omega), Pf_succ]

lemma Pk_self (x : Pm n) : Pk x x = 1 := by
  rw [Pk_eq]; simp

lemma Pk_not_br (x y : Pm n) (h : ¬ Br x y) : Pk x y = 0 := by
  have hne : x ≠ y := fun he => h (he ▸ br_refl x)
  rw [Pk_eq]; simp [hne, h]

lemma Pk_coeff (x y : Pm n) (h : Br x y) (hne : x ≠ y) (t : ℕ) :
    (Pk x y).coeff t = if 2 * t < len y - len x then
      -(∑ z : Pm n, if z = x then 0 else Rp x z * Pk z y).coeff t else 0 := by
  rw [Pk_eq]; simp only [hne, h, if_false, if_true]; rw [trunc_coeff]

lemma Pk_natDeg (z y : Pm n) (h : Br z y) : (Pk z y).natDegree ≤ len y - len z := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro t ht
  by_cases hz : z = y
  · subst hz; rw [Pk_self, Polynomial.coeff_one]; simp at ht; simp; omega
  · rw [Pk_coeff z y h hz, if_neg (by push_cast at ht; omega)]

lemma Rp_natDeg (x z : Pm n) (h : Br x z) : (Rp x z).natDegree ≤ len z - len x := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro t ht
  have := len_le_of_br h
  apply Rp_deg; push_cast at ht ⊢; omega

lemma Rp_reflect (x z : Pm n) (h : Br x z) :
    Polynomial.reflect (len z - len x) (Rp x z) = (-1) ^ (len x + len z) * Rp x z := by
  have hl := len_le_of_br h
  have e : ((-1 : Polynomial ℤ)) ^ (len x + len z) = Polynomial.C ((-1) ^ (len z - len x)) := by
    rw [map_pow, map_neg, map_one]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
    rw [hd, show len x + (len x + d) = d + 2 * len x by ring, pow_add, pow_mul]
    simp
  rw [e]
  ext t
  rw [Polynomial.coeff_reflect, Polynomial.coeff_C_mul]
  by_cases ht : t ≤ len z - len x
  · rw [Polynomial.revAt_le ht]
    exact Rp_pal x z h _ _ (by omega)
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
    rw [Rp_deg x z t (by push_cast; omega)]; simp

lemma reflect_sum (N : ℕ) (s : Finset (Pm n)) (f : Pm n → Polynomial ℤ) :
    Polynomial.reflect N (∑ z ∈ s, f z) = ∑ z ∈ s, Polynomial.reflect N (f z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]

noncomputable def GG (x y : Pm n) : Polynomial ℤ := ∑ z : Pm n, Rp x z * Pk z y

lemma GG_not_br (z y : Pm n) (h : ¬ Br z y) : GG z y = 0 := by
  unfold GG
  apply Finset.sum_eq_zero; intro w _
  by_cases h1 : Br z w
  · by_cases h2 : Br w y
    · exact absurd (br_trans h1 h2) h
    · rw [Pk_not_br _ _ h2, mul_zero]
  · rw [Rp_zero_of_not_br _ _ h1, zero_mul]

lemma GG_split (x y : Pm n) :
    GG x y = Pk x y + ∑ z : Pm n, if z = x then 0 else Rp x z * Pk z y := by
  unfold GG
  rw [show Pk x y = ∑ z : Pm n, if z = x then Pk x y else 0 by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro z _
  by_cases h : z = x
  · rw [if_pos h, if_pos h, h, Rp_diag, one_mul, add_zero]
  · rw [if_neg h, if_neg h, zero_add]

lemma sum_ite_ne (x : Pm n) (f : Pm n → Polynomial ℤ) :
    (∑ z : Pm n, if z = x then 0 else f z) = (∑ z : Pm n, f z) - f x := by
  rw [eq_sub_iff_add_eq, show f x = ∑ z : Pm n, if z = x then f x else 0 by simp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro z _
  by_cases h : z = x
  · rw [if_pos h, if_pos h, h, zero_add]
  · rw [if_neg h, if_neg h, add_zero]

lemma KLeq : ∀ (d : ℕ) (x y : Pm n), Br x y → len y - len x = d →
    Polynomial.reflect d (Pk x y) = GG x y := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x y hb hd
  by_cases hxy : x = y
  · subst hxy
    have : d = 0 := by omega
    subst this
    rw [Pk_self, Polynomial.reflect_one, pow_zero]
    unfold GG
    rw [Finset.sum_eq_single x]
    · rw [Rp_diag, Pk_self, one_mul]
    · intro z _ hz
      by_cases h1 : Br x z
      · by_cases h2 : Br z x
        · exact absurd (br_antisymm h2 h1) hz
        · rw [Pk_not_br _ _ h2, mul_zero]
      · rw [Rp_zero_of_not_br _ _ h1, zero_mul]
    · simp
  set F := ∑ z : Pm n, if z = x then 0 else Rp x z * Pk z y with hF
  have hlt := len_lt_of_br hb hxy
  -- termwise reflection
  have hterm : ∀ z : Pm n, Polynomial.reflect d (if z = x then 0 else Rp x z * Pk z y) =
      if z = x then 0 else (-1) ^ (len x + len z) * Rp x z * GG z y := by
    intro z
    split_ifs with hz
    · exact Polynomial.reflect_zero
    by_cases h1 : Br x z
    · by_cases h2 : Br z y
      · have l1 := len_lt_of_br h1 (Ne.symm hz)
        have l2 := len_le_of_br h2
        have hdd : d = (len z - len x) + (len y - len z) := by omega
        rw [hdd, Polynomial.reflect_mul _ _ (Rp_natDeg x z h1) (Pk_natDeg z y h2),
          Rp_reflect x z h1, ih (len y - len z) (by omega) z y h2 rfl]
      · rw [Pk_not_br _ _ h2, GG_not_br _ _ h2, mul_zero, mul_zero, Polynomial.reflect_zero]
    · rw [Rp_zero_of_not_br _ _ h1, zero_mul, mul_zero, zero_mul, Polynomial.reflect_zero]
  have hanti : Polynomial.reflect d F = -F := by
    rw [hF, reflect_sum, Finset.sum_congr rfl (fun z _ => hterm z)]
    have e1 : (∑ z : Pm n, if z = x then (0 : Polynomial ℤ) else
        (-1) ^ (len x + len z) * Rp x z * GG z y) =
        ∑ w : Pm n, (∑ z : Pm n, if z = x then 0 else
          (-1) ^ (len x + len z) * Rp x z * Rp z w) * Pk w y := by
      unfold GG
      calc _ = ∑ z : Pm n, ∑ w : Pm n, (if z = x then (0 : Polynomial ℤ) else
            (-1) ^ (len x + len z) * Rp x z * Rp z w * Pk w y) := by
            apply Finset.sum_congr rfl; intro z _
            by_cases hz : z = x
            · simp [hz]
            · simp only [hz, if_false]; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro w _; ring
        _ = ∑ w : Pm n, ∑ z : Pm n, (if z = x then (0 : Polynomial ℤ) else
            (-1) ^ (len x + len z) * Rp x z * Rp z w * Pk w y) := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro w _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro z _
            split_ifs <;> ring
    have e2 : ∀ w : Pm n, (∑ z : Pm n, if z = x then (0 : Polynomial ℤ) else
          (-1) ^ (len x + len z) * Rp x z * Rp z w) = (if x = w then 1 else 0) - Rp x w := by
      intro w
      rw [sum_ite_ne, Rp_inv, Rp_diag]
      have : Even (len x + len x) := ⟨_, rfl⟩
      rw [this.neg_one_pow]; ring
    rw [e1]
    simp only [e2, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have := GG_split x y
    unfold GG at this
    rw [this]; ring
  -- coefficient comparison
  have hFc : ∀ t, t ≤ d → F.coeff (d - t) = -F.coeff t := by
    intro t ht
    have := congrArg (fun p => Polynomial.coeff p t) hanti
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le ht, Polynomial.coeff_neg] at this
    exact this
  have hFh : ∀ t, d < t → F.coeff t = 0 := by
    intro t ht
    have := congrArg (fun p => Polynomial.coeff p t) hanti
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt ht,
      Polynomial.coeff_neg] at this
    omega
  rw [GG_split, ← hF]
  ext t
  rw [Polynomial.coeff_reflect, Polynomial.coeff_add]
  have hPc := Pk_coeff x y hb hxy
  rw [hd] at hPc
  rw [← hF] at hPc
  by_cases ht : t ≤ d
  · rw [Polynomial.revAt_le ht, hPc, hPc]
    have h1 := hFc t ht
    split_ifs with c1 c2 c2
    · omega
    · rw [h1]; ring
    · ring
    · have : d - t = t := by omega
      rw [this] at h1; omega
  · rw [Polynomial.revAt_eq_self_of_lt (by omega), hPc, if_neg (by omega), hFh t (by omega)]
    ring


/-! ## the longest element -/

lemma w0_mul_w0 : (w0 : Pm n) * w0 = 1 := by
  ext i; simp [Equiv.Perm.mul_apply, w0]; omega

lemma eq_w0_of_all_desc (x : Pm n) (h : ∀ (k : ℕ) (hk : k + 1 < n), rd x k hk) : x = w0 := by
  have : x * w0 = 1 := by
    apply eq_one_of_no_desc
    intro k hk
    have := h (n - 2 - k) (by omega)
    unfold rd at this
    simp only [Equiv.Perm.mul_apply]
    have e1 : (w0 : Pm n) ⟨k, by omega⟩ = ⟨n - 2 - k + 1, by omega⟩ := Fin.ext (by
      rw [w0_val]; simp; omega)
    have e2 : (w0 : Pm n) ⟨k + 1, hk⟩ = ⟨n - 2 - k, by omega⟩ := Fin.ext (by
      rw [w0_val]; simp; omega)
    rw [e1, e2]; exact this
  calc x = x * w0 * w0 := by rw [mul_assoc, w0_mul_w0, mul_one]
    _ = w0 := by rw [this, one_mul]

noncomputable def F0 (x : Pm n) : Polynomial ℤ := ∑ z : Pm n, Rp x z

lemma F0_asc (x : Pm n) (k : ℕ) (hk : k + 1 < n) (hx : ¬ rd x k hk) :
    F0 x = Polynomial.X * F0 (x * sw k hk) := by
  have hxs : rd (x * sw k hk) k hk := (rd_mul_sw x k hk).2 hx
  unfold F0
  rw [Finset.mul_sum]
  have hterm : ∀ y : Pm n, Polynomial.X * Rp (x * sw k hk) y =
      (if rd y k hk then Polynomial.X * Rp x (y * sw k hk) else 0)
      + (if rd y k hk then 0 else Rp x (y * sw k hk))
      - (if rd y k hk then 0 else (Polynomial.X - 1) * Rp x y) := by
    intro y
    by_cases hy : rd y k hk
    · rw [Rp_rec _ y k hk hy, if_pos hxs, mul_sw_sw]; simp [hy]
    · have hys : rd (y * sw k hk) k hk := (rd_mul_sw y k hk).2 hy
      have := Rp_rec x (y * sw k hk) k hk hys
      rw [if_neg hx, mul_sw_sw] at this
      simp only [hy, if_false]; rw [this]; ring
  rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have r1 : (∑ y : Pm n, if rd y k hk then Polynomial.X * Rp x (y * sw k hk) else 0) =
      ∑ u : Pm n, if rd u k hk then 0 else Polynomial.X * Rp x u := by
    rw [← Equiv.sum_comp (Equiv.mulRight (sw k hk))]
    apply Finset.sum_congr rfl; intro v _
    simp only [Equiv.coe_mulRight, mul_sw_sw, rd_mul_sw]
    split_ifs <;> rfl
  have r2 : (∑ y : Pm n, if rd y k hk then 0 else Rp x (y * sw k hk)) =
      ∑ u : Pm n, if rd u k hk then Rp x u else 0 := by
    rw [← Equiv.sum_comp (Equiv.mulRight (sw k hk))]
    apply Finset.sum_congr rfl; intro v _
    simp only [Equiv.coe_mulRight, mul_sw_sw, rd_mul_sw]
    split_ifs <;> rfl
  rw [r1, r2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro u _
  split_ifs <;> ring

lemma F0_w0 : F0 (w0 : Pm n) = 1 := by
  unfold F0
  rw [Finset.sum_eq_single w0]
  · exact Rp_diag _
  · intro z _ hz
    apply Rp_zero_of_not_br
    intro hb; exact hz (br_antisymm (br_w0 z) hb)
  · simp

lemma F0_eq : ∀ (m : ℕ) (x : Pm n), len (w0 : Pm n) - len x = m →
    F0 x = Polynomial.X ^ (len (w0 : Pm n) - len x) := by
  intro m
  induction m with
  | zero =>
    intro x hm
    have hl := len_le_of_br (br_w0 x)
    by_cases hx : x = w0
    · subst hx; rw [F0_w0]; simp
    · have := len_lt_of_br (br_w0 x) hx; omega
  | succ m ih =>
    intro x hm
    have hx : x ≠ w0 := by intro he; subst he; omega
    have : ∃ (k : ℕ) (hk : k + 1 < n), ¬ rd x k hk := by
      by_contra hc; push Not at hc; exact hx (eq_w0_of_all_desc x hc)
    obtain ⟨k, hk, hd⟩ := this
    have l1 := rd_or' x k hk hd
    have l2 := len_le_of_br (br_w0 (x * sw k hk))
    rw [F0_asc x k hk hd, ih (x * sw k hk) (by omega), ← pow_succ']
    congr 1; omega

lemma Pk_w0 : ∀ (m : ℕ) (x : Pm n), len (w0 : Pm n) - len x = m → Pk x w0 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x hm
  by_cases hx : x = w0
  · subst hx; exact Pk_self _
  have hb := br_w0 x
  have hlt := len_lt_of_br hb hx
  have hs : (∑ z : Pm n, if z = x then 0 else Rp x z * Pk z w0) =
      Polynomial.X ^ (len (w0 : Pm n) - len x) - 1 := by
    have e : (∑ z : Pm n, if z = x then 0 else Rp x z * Pk z w0) =
        ∑ z : Pm n, if z = x then 0 else Rp x z := by
      apply Finset.sum_congr rfl; intro z _
      by_cases hz : z = x
      · rw [if_pos hz, if_pos hz]
      rw [if_neg hz, if_neg hz]
      by_cases hR : Rp x z = 0
      · rw [hR, zero_mul]
      · have l1 := len_lt_of_br (Rp_support x z hR) (Ne.symm hz)
        have l2 := len_le_of_br (br_w0 z)
        rw [ih (len (w0 : Pm n) - len z) (by omega) z rfl, mul_one]
    rw [e, sum_ite_ne, ← F0, F0_eq _ x rfl, Rp_diag]
  ext t
  rw [Pk_coeff x w0 hb hx, hs, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
  split_ifs <;> omega


/-! ## assembling part 2 -/

lemma coeff_mul_range (p q : Polynomial ℤ) (d : ℕ) :
    (p * q).coeff d = ∑ i ∈ Finset.range (d + 1), p.coeff i * q.coeff (d - i) := by
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]

lemma neg_one_pow_C (m : ℕ) : ((-1 : Polynomial ℤ)) ^ m = Polynomial.C ((-1) ^ m) := by
  simp

lemma sum_coeff_eq_eval (p : Polynomial ℤ) (d : ℕ) (h : p.natDegree ≤ d) (a : ℤ) :
    (∑ k ∈ Finset.range (d + 1), p.coeff k * a ^ k) = p.eval a := by
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]

instance instDecBrS : DecidableRel (BrS (n := n)) := by
  intro x y; unfold BrS; infer_instance


/-! ## explicit computations in S_4 and S_5 -/

lemma Rp_lead : ∀ x y : Pm n, Br x y → (Rp x y).coeff (len y - len x) = 1 := by
  apply R_ind (fun x y => Br x y → (Rp x y).coeff (len y - len x) = 1)
  · intro x hb
    have := eq_one_of_br_one x hb; subst this
    rw [Rp_diag]; simp
  · intro y k hk hy ih x hb
    have ly := rd_len y k hk hy
    rw [Rp_rec x y k hk hy]
    by_cases hx : rd x k hk
    · have lx := rd_len x k hk hx
      rw [if_pos hx]
      have := ih _ (br_down_d x y k hk hx hy hb)
      rw [show len y - len x = len (y * sw k hk) - len (x * sw k hk) by omega]; exact this
    · rw [if_neg hx]
      have lx := rd_or' x k hk hx
      have hx' := (rd_or x k hk).1 hx
      have hbB := br_down_a x y k hk hx' hy hb
      have lB := len_le_of_br hbB
      rw [show len y - len x = (len (y * sw k hk) - len x) + 1 by omega, coeff_rec_succ,
        ih x hbB, Rp_deg _ _ _ (by push_cast; omega), Rp_deg x _ (len (y * sw k hk) - len x + 1)
          (by push_cast; omega)]
      ring

lemma Pk_zero (z y : Pm n) (h : Br z y) : (Pk z y).coeff 0 = 1 := by
  have := congrArg (fun p => Polynomial.coeff p (len y - len z)) (KLeq _ z y h rfl)
  simp only [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self] at this
  rw [this, GG, Polynomial.finsetSum_coeff, Finset.sum_eq_single y]
  · rw [Pk_self, mul_one, Rp_lead z y h]
  · intro w _ hw
    by_cases h1 : Br z w
    · by_cases h2 : Br w y
      · have l1 := len_le_of_br h1
        have l2 := len_le_of_br h2
        rw [coeff_mul_range]
        apply Finset.sum_eq_zero; intro i hi
        rw [Finset.mem_range] at hi
        by_cases hi' : i ≤ len w - len z
        · rw [Pk_coeff w y h2 hw, if_neg (by omega), mul_zero]
        · rw [Rp_deg z w i (by push_cast; omega), zero_mul]
      · rw [Pk_not_br _ _ h2, mul_zero, Polynomial.coeff_zero]
    · rw [Rp_zero_of_not_br _ _ h1, zero_mul, Polynomial.coeff_zero]
  · simp

lemma Pk_small (z y : Pm n) (h : Br z y) (hd : len y - len z ≤ 2) : Pk z y = 1 := by
  by_cases hz : z = y
  · rw [hz, Pk_self]
  ext t
  rcases t with _ | t
  · rw [Pk_zero z y h]; simp
  · rw [Pk_coeff z y h hz, if_neg (by omega), Polynomial.coeff_one]; simp

def good : ℕ → Pm n → Pm n → Bool
  | 0, u, v => decide (u = v)
  | m + 1, u, v => decide (u = v) || (List.range n).any (fun k =>
      if hk : k + 1 < n then
        decide (rd v k hk) && (if rd u k hk then good m (u * sw k hk) (v * sw k hk)
          else (!decide (BrS (u * sw k hk) (v * sw k hk))) && good m u (v * sw k hk))
      else false)

lemma good_sound : ∀ (m : ℕ) (u v : Pm n), good m u v = true →
    Br u v ∧ Rp u v = (Polynomial.X - 1) ^ (len v - len u) := by
  intro m
  induction m with
  | zero =>
    intro u v h
    simp only [good, decide_eq_true_eq] at h
    subst h; exact ⟨br_refl _, by rw [Rp_diag]; simp⟩
  | succ m ih =>
    intro u v h
    by_cases huv : u = v
    · subst huv; exact ⟨br_refl _, by rw [Rp_diag]; simp⟩
    simp only [good, Bool.or_eq_true, decide_eq_true_eq, huv, false_or, List.any_eq_true] at h
    obtain ⟨k, -, hk2⟩ := h
    by_cases hk : k + 1 < n
    swap
    · simp [hk] at hk2
    rw [dif_pos hk] at hk2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk2
    obtain ⟨hv, hk3⟩ := hk2
    have lv := rd_len v k hk hv
    by_cases hu : rd u k hk
    · rw [if_pos hu] at hk3
      have lu := rd_len u k hk hu
      obtain ⟨b, e⟩ := ih _ _ hk3
      refine ⟨br_lift_dd u v k hk hu hv b, ?_⟩
      rw [Rp_rec u v k hk hv, if_pos hu, e]; congr 1; omega
    · rw [if_neg hu] at hk3
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk3
      obtain ⟨hnb, hk4⟩ := hk3
      rw [brS_iff] at hnb
      obtain ⟨b, e⟩ := ih _ _ hk4
      have l1 := len_le_of_br b
      refine ⟨br_of_br_mul_sw_desc u v k hk hv b, ?_⟩
      rw [Rp_rec u v k hk hv, if_neg hu, Rp_zero_of_not_br _ _ hnb, e, mul_zero, zero_add,
        ← pow_succ']
      congr 1; omega

def cb (d t : ℕ) : ℤ := (-1) ^ (d - t) * (d.choose t : ℤ)

lemma coeff_Xm1_pow (d t : ℕ) : (((Polynomial.X : Polynomial ℤ) - 1) ^ d).coeff t = cb d t := by
  rw [show (Polynomial.X : Polynomial ℤ) - 1 = Polynomial.X + Polynomial.C (-1) by simp; ring,
    Polynomial.coeff_X_add_C_pow]; rfl

def cnd (x y z : Pm n) : Prop := z ≠ x ∧ BrS x z ∧ BrS z y

instance (x y z : Pm n) : Decidable (cnd x y z) := by unfold cnd; infer_instance

lemma term_coeff (x y z : Pm n) (t : ℕ)
    (hz : cnd x y z → good (len z) x z = true ∧ len y - len z ≤ 2) :
    (if z = x then 0 else Rp x z * Pk z y).coeff t =
      if cnd x y z then cb (len z - len x) t else 0 := by
  by_cases hc : cnd x y z
  · rw [if_pos hc, if_neg hc.1]
    obtain ⟨g, hd⟩ := hz hc
    obtain ⟨-, e⟩ := good_sound _ _ _ g
    rw [Pk_small z y ((brS_iff _ _).1 hc.2.2) hd, mul_one, e, coeff_Xm1_pow]
  · rw [if_neg hc]
    by_cases h1 : z = x
    · rw [if_pos h1]; simp
    rw [if_neg h1]
    by_cases h2 : BrS x z
    · have h3 : ¬ BrS z y := fun h3 => hc ⟨h1, h2, h3⟩
      rw [brS_iff] at h3; rw [Pk_not_br _ _ h3]; simp
    · rw [brS_iff] at h2; rw [Rp_zero_of_not_br _ _ h2]; simp

def S1 (x y : Pm n) : ℤ := ∑ w : Pm n, if cnd x y w then cb (len w - len x) 1 else 0

lemma Pk_coeff1 (z y : Pm n) (h : BrS z y) (hd : 2 < len y - len z)
    (hz : ∀ w, cnd z y w → good (len w) z w = true ∧ len y - len w ≤ 2) :
    (Pk z y).coeff 1 = - S1 z y := by
  rw [brS_iff] at h
  have hne : z ≠ y := by intro he; subst he; omega
  rw [Pk_coeff z y h hne, if_pos (by omega), Polynomial.finsetSum_coeff]
  unfold S1
  congr 1
  apply Finset.sum_congr rfl; intro w _
  exact term_coeff z y w 1 (hz w)

def mkP (n : ℕ) (f g : Fin n → Fin n) (h1 : Function.LeftInverse g f)
    (h2 : Function.RightInverse g f) : Pm n := ⟨f, g, h1, h2⟩

def x4 : Pm 4 := mkP 4 ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)
def y4 : Pm 4 := mkP 4 ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)
def x5 : Pm 5 := mkP 5 ![0, 2, 3, 1, 4] ![0, 3, 1, 2, 4] (by decide) (by decide)
def y5 : Pm 5 := mkP 5 ![2, 3, 4, 0, 1] ![3, 4, 0, 1, 2] (by decide) (by decide)

lemma sum4 (f : ℕ → ℤ) : (∑ k ∈ Finset.range 4, f k) = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

lemma sum5 (f : ℕ → ℤ) : (∑ k ∈ Finset.range 5, f k) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_range_succ]

lemma ex4 : ∃ x y : Pm 4, BrS x y ∧
      (∑ k ∈ Finset.range (len y - len x + 1), (Pk x y).coeff k) = 2 ∧
      (∑ k ∈ Finset.range (len y - len x + 1), (Pk x y).coeff k * (-1 : ℤ) ^ k) = 0 := by
  have hb : BrS x4 y4 := by decide
  have hl : len y4 - len x4 = 3 := by decide
  have hH : ∀ w, cnd x4 y4 w → good (len w) x4 w = true ∧ len y4 - len w ≤ 2 := by decide
  have hS : S1 x4 y4 = -1 := by decide
  have hb' := (brS_iff _ _).1 hb
  have hne : x4 ≠ y4 := by decide
  have c0 := Pk_zero x4 y4 hb'
  have c1 := Pk_coeff1 x4 y4 hb (by omega) hH
  have c2 : (Pk x4 y4).coeff 2 = 0 := by rw [Pk_coeff x4 y4 hb' hne, if_neg (by omega)]
  have c3 : (Pk x4 y4).coeff 3 = 0 := by rw [Pk_coeff x4 y4 hb' hne, if_neg (by omega)]
  refine ⟨x4, y4, hb, ?_, ?_⟩
  · rw [hl, sum4, c0, c1, c2, c3, hS]; norm_num
  · rw [hl, sum4, c0, c1, c2, c3, hS]; norm_num

def p1 (z y : Pm n) : ℤ := if len y - len z = 3 then - S1 z y else 0

def T5 (x y : Pm n) : ℤ := ∑ z : Pm n,
  if cnd x y z then cb (len z - len x) 0 * p1 z y + cb (len z - len x) 1 else 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
lemma ex5 : ∃ x y : Pm 5, BrS x y ∧
      (∑ k ∈ Finset.range (len y - len x + 1), (Pk x y).coeff k) = 3 ∧
      (∑ k ∈ Finset.range (len y - len x + 1), (Pk x y).coeff k * (-1 : ℤ) ^ k) = -1 := by
  have hb : BrS x5 y5 := by decide
  have hl : len y5 - len x5 = 4 := by decide
  have hb' := (brS_iff _ _).1 hb
  have hne : x5 ≠ y5 := by decide
  have hX : ∀ z, cnd x5 y5 z → good (len z) x5 z = true ∧ len y5 - len z ≤ 3 := by decide
  have hZ : ∀ z, cnd x5 y5 z → len y5 - len z = 3 →
      ∀ w, cnd z y5 w → good (len w) z w = true ∧ len y5 - len w ≤ 2 := by decide
  have hT : T5 x5 y5 = -2 := by decide
  have c0 := Pk_zero x5 y5 hb'
  have c2 : (Pk x5 y5).coeff 2 = 0 := by rw [Pk_coeff x5 y5 hb' hne, if_neg (by omega)]
  have c3 : (Pk x5 y5).coeff 3 = 0 := by rw [Pk_coeff x5 y5 hb' hne, if_neg (by omega)]
  have c4 : (Pk x5 y5).coeff 4 = 0 := by rw [Pk_coeff x5 y5 hb' hne, if_neg (by omega)]
  have c1 : (Pk x5 y5).coeff 1 = 2 := by
    rw [Pk_coeff x5 y5 hb' hne, if_pos (by omega), Polynomial.finsetSum_coeff,
      show (2 : ℤ) = - T5 x5 y5 by rw [hT]; norm_num, neg_inj]
    unfold T5
    apply Finset.sum_congr rfl; intro z _
    by_cases hc : cnd x5 y5 z
    · rw [if_pos hc, if_neg hc.1]
      obtain ⟨g, hd⟩ := hX z hc
      obtain ⟨-, e⟩ := good_sound _ _ _ g
      have hzy := (brS_iff _ _).1 hc.2.2
      rw [coeff_mul_range, Finset.sum_range_succ, Finset.sum_range_one, e, coeff_Xm1_pow,
        coeff_Xm1_pow, Pk_zero z y5 hzy]
      simp only [Nat.sub_self, Nat.sub_zero]
      unfold p1
      by_cases h3 : len y5 - len z = 3
      · rw [if_pos h3, Pk_coeff1 z y5 hc.2.2 (by omega) (hZ z hc h3)]; ring
      · rw [if_neg h3]
        have hz2 : len y5 - len z ≤ 2 := by omega
        rw [Pk_small z y5 hzy hz2]; simp [Polynomial.coeff_one]
    · rw [if_neg hc]
      by_cases h1 : z = x5
      · rw [if_pos h1]; simp
      rw [if_neg h1]
      by_cases h2 : BrS x5 z
      · have h3 : ¬ BrS z y5 := fun h3 => hc ⟨h1, h2, h3⟩
        rw [brS_iff] at h3; rw [Pk_not_br _ _ h3]; simp
      · rw [brS_iff] at h2; rw [Rp_zero_of_not_br _ _ h2]; simp
  refine ⟨x5, y5, hb, ?_, ?_⟩
  · rw [hl, sum5, c0, c1, c2, c3, c4]; norm_num
  · rw [hl, sum5, c0, c1, c2, c3, c4]; norm_num

theorem part2_core (n : ℕ) : ∃ (R P : Pm n → Pm n → ℕ → ℤ),
    (∀ x k, R x x k = if k = 0 then 1 else 0) ∧
    (∀ x y, ¬ BrS x y → ∀ k, R x y k = 0) ∧
    (∀ x y, BrS x y → ∀ k, len y - len x < k → R x y k = 0) ∧
    (∀ (x y : Pm n) (k : ℕ) (hk : k + 1 < n),
      y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩ →
      ∀ d : ℕ,
        R x y d =
          if x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ then
            R (x * sw k hk) (y * sw k hk) d
          else
            (if d = 0 then 0 else R (x * sw k hk) (y * sw k hk) (d - 1)) +
            (if d = 0 then 0 else R x (y * sw k hk) (d - 1)) - R x (y * sw k hk) d) ∧
    (∀ x y, BrS x y →
      (∑ k ∈ Finset.range (len y - len x + 1), R x y k) = if x = y then 1 else 0) ∧
    (∀ x y, BrS x y → ∀ k, k ≤ len y - len x →
      R x y (len y - len x - k) = (-1 : ℤ) ^ (len y - len x) * R x y k) ∧
    (∀ x y, BrS x y → ∀ d, d ≤ len y - len x →
      (∑ z ∈ Finset.univ.filter (fun z => BrS x z ∧ BrS z y),
        (-1 : ℤ) ^ (len z - len x) * ∑ i ∈ Finset.range (d + 1), R x z i * R z y (d - i)) =
        if x = y ∧ d = 0 then 1 else 0) ∧
    (∀ x k, P x x k = if k = 0 then 1 else 0) ∧
    (∀ x y, ¬ BrS x y → ∀ k, P x y k = 0) ∧
    (∀ x y, BrS x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P x y k = 0) ∧
    (∀ x y, BrS x y → ∀ k, k ≤ len y - len x →
      P x y (len y - len x - k) =
        ∑ z ∈ Finset.univ.filter (fun z => BrS x z ∧ BrS z y),
          ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) ∧
    (∀ x : Pm n,
      BrS x w0 ∧
      (∀ k, P x w0 k = if k = 0 then 1 else 0) ∧
      (∑ k ∈ Finset.range (len (w0 : Pm n) - len x + 1), P x w0 k) = 1 ∧
      (∑ k ∈ Finset.range (len (w0 : Pm n) - len x + 1), P x w0 k * (-1 : ℤ) ^ k) = 1) ∧
    (n = 4 → ∃ x y : Pm n, BrS x y ∧
      (∑ k ∈ Finset.range (len y - len x + 1), P x y k) = 2 ∧
      (∑ k ∈ Finset.range (len y - len x + 1), P x y k * (-1 : ℤ) ^ k) = 0) ∧
    (n = 5 → ∃ x y : Pm n, BrS x y ∧
      (∑ k ∈ Finset.range (len y - len x + 1), P x y k) = 3 ∧
      (∑ k ∈ Finset.range (len y - len x + 1), P x y k * (-1 : ℤ) ^ k) = -1) := by
  refine ⟨fun x y k => (Rp x y).coeff k, fun x y k => (Pk x y).coeff k, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x k; simp only [Rp_diag, Polynomial.coeff_one]
  · intro x y h k; rw [brS_iff] at h; simp [Rp_zero_of_not_br x y h]
  · intro x y h k hk; rw [brS_iff] at h
    have := len_le_of_br h
    exact Rp_deg x y k (by push_cast; omega)
  · intro x y k hk hy d
    have hy' : rd y k hk := hy
    simp only
    rw [Rp_rec x y k hk hy']
    by_cases hx : rd x k hk
    · rw [if_pos hx, if_pos (show x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ from hx)]
    · rw [if_neg hx, if_neg (show ¬ x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ from hx)]
      rcases d with _ | d
      · rw [coeff_rec_zero]; simp
      · rw [coeff_rec_succ]; simp
  · intro x y h; rw [brS_iff] at h
    have := sum_coeff_eq_eval (Rp x y) (len y - len x) (Rp_natDeg x y h) 1
    simp only [one_pow, mul_one] at this
    simp only; rw [this, Rp_eval_one]
  · intro x y h k hk; rw [brS_iff] at h
    exact Rp_pal x y h _ _ (by omega)
  · intro x y h d hd; rw [brS_iff] at h
    have := congrArg (fun p => Polynomial.coeff p d) (Rp_inv x y)
    simp only [Polynomial.finsetSum_coeff] at this
    have e : (if x = y ∧ d = 0 then (1 : ℤ) else 0) =
        (if x = y then (1 : Polynomial ℤ) else 0).coeff d := by
      split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_one]
    rw [e, ← this, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro z _
    simp only
    by_cases hz : BrS x z ∧ BrS z y
    · rw [if_pos hz]
      rw [brS_iff, brS_iff] at hz
      have l1 := len_le_of_br hz.1
      rw [neg_one_pow_C, mul_assoc, Polynomial.coeff_C_mul, coeff_mul_range]
      congr 1
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le l1
      rw [ht, show len x + (len x + t) = t + 2 * len x by ring, pow_add, pow_mul]
      simp
    · rw [if_neg hz]
      rw [brS_iff, brS_iff] at hz
      by_cases h1 : Br x z
      · have h2 : ¬ Br z y := fun h2 => hz ⟨h1, h2⟩
        simp [Rp_zero_of_not_br z y h2]
      · simp [Rp_zero_of_not_br x z h1]
  · intro x k; simp only [Pk_self, Polynomial.coeff_one]
  · intro x y h k; rw [brS_iff] at h; simp [Pk_not_br x y h]
  · intro x y h hne k hk; rw [brS_iff] at h
    simp only; rw [Pk_coeff x y h hne, if_neg (by omega)]
  · intro x y h k hk; rw [brS_iff] at h
    have := congrArg (fun p => Polynomial.coeff p k) (KLeq _ x y h rfl)
    simp only [Polynomial.coeff_reflect, Polynomial.revAt_le hk] at this
    simp only; rw [this, GG, Polynomial.finsetSum_coeff, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro z _
    rw [coeff_mul_range]
    by_cases hz : BrS x z ∧ BrS z y
    · rw [if_pos hz]
    · rw [if_neg hz]
      rw [brS_iff, brS_iff] at hz
      by_cases h1 : Br x z
      · have h2 : ¬ Br z y := fun h2 => hz ⟨h1, h2⟩
        simp [Pk_not_br z y h2]
      · simp [Rp_zero_of_not_br x z h1]
  · intro x
    have hP := Pk_w0 _ x rfl
    refine ⟨(brS_iff _ _).2 (br_w0 x), ?_, ?_, ?_⟩
    · intro k; simp only [hP, Polynomial.coeff_one]
    · simp only [hP, Polynomial.coeff_one]; rw [Finset.sum_ite_eq']; simp
    · simp only [hP, Polynomial.coeff_one]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; rw [if_neg hb, zero_mul]
      · simp
  · intro h; subst h; exact ex4
  · intro h; subst h; exact ex5


/-! ## part 1 -/

lemma poly_of_coeffs (c : ℕ → ℤ) (a : ℕ) (hc : ∀ i, a < i → c i = 0) :
    ∃ p : Polynomial ℤ, (∀ i, p.coeff i = c i) ∧ p.natDegree ≤ a := by
  refine ⟨∑ i ∈ Finset.range (a + 1), Polynomial.C (c i) * Polynomial.X ^ i, ?_, ?_⟩
  · intro t
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range] at h; rw [hc t (by omega)]
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    rw [Finset.mem_range] at hi
    refine le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) (by omega)

theorem part1 (W : Type) [Fintype W] [DecidableEq W]
       (le : W → W → Prop) [DecidableRel le] (len : W → ℕ)
       (_hle_refl : ∀ x, le x x)
       (_hlen_lt : ∀ x y, le x y → x ≠ y → len x < len y)
       (R P : W → W → ℕ → ℤ)
       (_hR_diag : ∀ x k, R x x k = if k = 0 then 1 else 0)
       (_hR_deg : ∀ x y, le x y → ∀ k, len y - len x < k → R x y k = 0)
       (_hP_diag : ∀ x k, P x x k = if k = 0 then 1 else 0)
       (_hP_zero : ∀ x y, ¬ le x y → ∀ k, P x y k = 0)
       (_hP_deg : ∀ x y, le x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P x y k = 0)
       (_hP_kl : ∀ x y, le x y → ∀ k, k ≤ len y - len x →
         P x y (len y - len x - k) =
           ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
             ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) :
      (∀ P' : W → W → ℕ → ℤ,
        (∀ x k, P' x x k = if k = 0 then 1 else 0) →
        (∀ x y, ¬ le x y → ∀ k, P' x y k = 0) →
        (∀ x y, le x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P' x y k = 0) →
        (∀ x y, le x y → ∀ k, k ≤ len y - len x →
          P' x y (len y - len x - k) =
            ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
              ∑ i ∈ Finset.range (k + 1), R x z i * P' z y (k - i)) →
        P' = P) ∧
      (∀ x y, le x y →
        let d := len y - len x
        let evalP := fun u v (q : ℤ) => ∑ k ∈ Finset.range (len v - len u + 1), P u v k * q ^ k
        let evalR := fun u v (q : ℤ) => ∑ k ∈ Finset.range (len v - len u + 1), R u v k * q ^ k
        ((-1 : ℤ) ^ d - 1) * evalP x y (-1) =
          ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y ∧ z ≠ x),
            evalR x z (-1) * evalP z y (-1)) ∧
      (∀ x y, le x y →
        let d := len y - len x
        let P1 := ∑ k ∈ Finset.range (d + 1), P x y k
        let Pm1 := ∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k
        P1 - Pm1 = 2 * ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k ∧
        (P x y 0 = 1 → (∀ k, 0 ≤ P x y k) →
          1 ≤ P1 ∧
          (P1 = 1 ↔ ∀ k, 0 < k → P x y k = 0) ∧
          -P1 ≤ Pm1 ∧ Pm1 ≤ P1 ∧
          (Pm1 = P1 ↔ ∀ k, k % 2 = 1 → P x y k = 0))) := by
  -- P vanishes above the length difference
  have hPhi : ∀ x y, ∀ k, len y - len x < k → P x y k = 0 := by
    intro x y k hk
    by_cases hxy : x = y
    · subst hxy; rw [_hP_diag]; simp; omega
    by_cases hl : le x y
    · exact _hP_deg x y hl hxy k (by omega)
    · exact _hP_zero x y hl k
  have hlen_le : ∀ x y, le x y → len x ≤ len y := by
    intro x y h
    by_cases hxy : x = y
    · rw [hxy]
    · exact le_of_lt (_hlen_lt x y h hxy)
  refine ⟨?_, ?_, ?_⟩
  · -- 1a uniqueness
    intro P' h1 h2 h3 h4
    have key : ∀ (m : ℕ) (x y : W), len y - len x = m → ∀ k, P' x y k = P x y k := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
      intro x y hm k
      by_cases hl : le x y
      swap
      · rw [h2 x y hl, _hP_zero x y hl]
      by_cases hxy : x = y
      · subst hxy; rw [h1, _hP_diag]
      have hlt := _hlen_lt x y hl hxy
      by_cases hk : len y - len x ≤ 2 * k
      · rw [h3 x y hl hxy k hk, _hP_deg x y hl hxy k hk]
      have e1 := h4 x y hl k (by omega)
      have e2 := _hP_kl x y hl k (by omega)
      rw [h3 x y hl hxy _ (by omega)] at e1
      rw [_hP_deg x y hl hxy _ (by omega)] at e2
      have hx : x ∈ Finset.univ.filter (fun z => le x z ∧ le z y) := by
        simp [_hle_refl x, hl]
      rw [← Finset.add_sum_erase _ _ hx] at e1 e2
      have s1 : ∀ Q : W → W → ℕ → ℤ, (∀ i, i ≤ k → Q x y (k - i) = Q x y (k - i)) →
          (∑ i ∈ Finset.range (k + 1), R x x i * Q x y (k - i)) = Q x y k := by
        intro Q _
        rw [Finset.sum_eq_single 0]
        · rw [_hR_diag]; simp
        · intro b _ hb; rw [_hR_diag, if_neg hb, zero_mul]
        · simp
      rw [s1 P' (fun _ _ => rfl)] at e1
      rw [s1 P (fun _ _ => rfl)] at e2
      have hrest : (∑ z ∈ (Finset.univ.filter (fun z => le x z ∧ le z y)).erase x,
            ∑ i ∈ Finset.range (k + 1), R x z i * P' z y (k - i)) =
          ∑ z ∈ (Finset.univ.filter (fun z => le x z ∧ le z y)).erase x,
            ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i) := by
        apply Finset.sum_congr rfl; intro z hz
        have hz' := Finset.mem_erase.1 hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
        have l1 := _hlen_lt x z hz'.2.1 (Ne.symm hz'.1)
        have l2 := hlen_le z y hz'.2.2
        apply Finset.sum_congr rfl; intro i _
        rw [ih (len y - len z) (by omega) z y rfl]
      omega
    funext x y k
    exact key _ x y rfl k
  · -- 1b
    intro x y hl
    simp only
    by_cases hxy : x = y
    · subst hxy
      simp only [Nat.sub_self, pow_zero, sub_self, zero_mul]
      symm; apply Finset.sum_eq_zero; intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have := _hlen_lt x z hz.1 (Ne.symm hz.2.2)
      have := _hlen_lt z x hz.2.1 hz.2.2
      omega
    have hlt := _hlen_lt x y hl hxy
    set d := len y - len x with hd
    -- polynomials
    have mkR : ∀ z, le x z → ∃ p : Polynomial ℤ, (∀ i, p.coeff i = R x z i) ∧
        p.natDegree ≤ len z - len x := fun z hz => poly_of_coeffs _ _ (_hR_deg x z hz)
    have mkP : ∀ z, ∃ p : Polynomial ℤ, (∀ i, p.coeff i = P z y i) ∧
        p.natDegree ≤ len y - len z := fun z => poly_of_coeffs _ _ (hPhi z y)
    -- termwise identity
    have hz_term : ∀ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
        (∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k *
          ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) =
        (∑ k ∈ Finset.range (len z - len x + 1), R x z k * (-1) ^ k) *
        (∑ k ∈ Finset.range (len y - len z + 1), P z y k * (-1) ^ k) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have l1 := hlen_le x z hz.1
      have l2 := hlen_le z y hz.2
      obtain ⟨r, hr, dr⟩ := mkR z hz.1
      obtain ⟨q, hq, dq⟩ := mkP z
      have e1 : (∑ k ∈ Finset.range (len z - len x + 1), R x z k * (-1) ^ k) = r.eval (-1) := by
        rw [← sum_coeff_eq_eval r _ dr]; simp [hr]
      have e2 : (∑ k ∈ Finset.range (len y - len z + 1), P z y k * (-1) ^ k) = q.eval (-1) := by
        rw [← sum_coeff_eq_eval q _ dq]; simp [hq]
      rw [e1, e2, ← Polynomial.eval_mul,
        ← sum_coeff_eq_eval (r * q) d (le_trans Polynomial.natDegree_mul_le (by omega))]
      apply Finset.sum_congr rfl; intro k _
      rw [coeff_mul_range]; simp only [hr, hq]; ring
    have hsum := Finset.sum_congr rfl hz_term
    have hL : (∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k *
        ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
          ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) =
        (-1) ^ d * ∑ k ∈ Finset.range (d + 1), P x y k * (-1) ^ k := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      rw [← _hP_kl x y hl (d + 1 - 1 - k) (by omega)]
      have : d - (d + 1 - 1 - k) = k := by omega
      rw [this]
      have : (-1 : ℤ) ^ d = (-1) ^ (d + 1 - 1 - k) * (-1) ^ k := by
        rw [← pow_add]; congr 1; omega
      have h2 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]
      first
        | linear_combination (P x y k * (-1) ^ (d + 1 - 1 - k)) * h2
        | linear_combination (-(P x y k * (-1) ^ (d + 1 - 1 - k))) * h2
    rw [show (∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k *
        ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
          ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) =
        ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
          ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k *
            ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i) by
        simp only [Finset.mul_sum]; exact Finset.sum_comm] at hL
    rw [hsum] at hL
    have hx : x ∈ Finset.univ.filter (fun z => le x z ∧ le z y) := by
      simp [_hle_refl x, hl]
    rw [← Finset.add_sum_erase _ _ hx] at hL
    have hRx : (∑ k ∈ Finset.range (len x - len x + 1), R x x k * (-1 : ℤ) ^ k) = 1 := by
      simp [_hR_diag]
    rw [hRx, one_mul] at hL
    have hfilt : (Finset.univ.filter (fun z => le x z ∧ le z y)).erase x =
        Finset.univ.filter (fun z => le x z ∧ le z y ∧ z ≠ x) := by
      ext z; simp [and_comm, and_assoc]
    rw [hfilt] at hL
    rw [sub_mul, one_mul, ← hL]; ring
  · -- 1c
    intro x y hl
    simp only
    set d := len y - len x with hd
    have hdiff : (∑ k ∈ Finset.range (d + 1), P x y k) -
        (∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k) =
        2 * ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k := by
      rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [if_neg (by omega), (Nat.even_iff.2 h).neg_one_pow]; ring
      · rw [if_pos h, (Nat.odd_iff.2 h).neg_one_pow]; ring
    refine ⟨hdiff, ?_⟩
    intro h0 hnn
    have hP1 : (∑ k ∈ Finset.range (d + 1), P x y k) =
        1 + ∑ k ∈ Finset.range d, P x y (k + 1) := by
      rw [Finset.sum_range_succ', h0, add_comm]
    have hnn' : 0 ≤ ∑ k ∈ Finset.range d, P x y (k + 1) :=
      Finset.sum_nonneg (fun k _ => hnn _)
    have hodd : 0 ≤ ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k :=
      Finset.sum_nonneg (fun k _ => hnn _)
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro h1 k hk
        by_cases hkd : k ≤ d
        · have hz : ∑ k ∈ Finset.range d, P x y (k + 1) = 0 := by omega
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn (k + 1))).1 hz (k - 1)
            (Finset.mem_range.2 (by omega))
          rwa [show k - 1 + 1 = k by omega] at this
        · exact hPhi x y k (by omega)
      · intro h1
        rw [hP1, Finset.sum_eq_zero (fun k _ => h1 (k + 1) (by omega)), add_zero]
    · have : ∀ k ∈ Finset.range (d + 1), -P x y k ≤ P x y k * (-1) ^ k := by
        intro k _
        rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> linarith [hnn k]
      have := Finset.sum_le_sum this
      rw [Finset.sum_neg_distrib] at this; exact this
    · omega
    · constructor
      · intro h1 k hk
        by_cases hkd : k ≤ d
        · have hz : ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k = 0 := by
            omega
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnn k)).1 hz k
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hk⟩)
        · exact hPhi x y k (by omega)
      · intro h1
        have : ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k = 0 :=
          Finset.sum_eq_zero (fun k hk => h1 k (Finset.mem_filter.1 hk).2)
        omega

end KLx

theorem OMA.solution : type_of% @OMA.S_mo_433731.main := by
  refine ⟨fun W _ _ le _ len => KLx.part1 W le len, fun n => ?_⟩
  exact KLx.part2_core n
