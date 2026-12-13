import OMAStatements.S_arxiv_2304_13823
import Mathlib

open Matrix

namespace OMA.P2304_13823

theorem ofNat_add (k : ℕ) [NeZero k] (a c : ℕ) :
    (Fin.ofNat k a : Fin k) + Fin.ofNat k c = Fin.ofNat k (a + c) := by
  ext; simp [Fin.val_add, Fin.val_ofNat, Nat.add_mod]

theorem one_eq (k : ℕ) [NeZero k] : (1 : Fin k) = Fin.ofNat k 1 := rfl

theorem ofNat_self (k : ℕ) [NeZero k] : (Fin.ofNat k k : Fin k) = 0 := by
  ext; simp

theorem neg_val (k : ℕ) [NeZero k] (r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ k) :
    ((-(Fin.ofNat k r : Fin k)) : Fin k).val = k - r := by
  rw [Fin.val_neg', Fin.val_ofNat]
  rcases Nat.lt_or_ge r k with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
  · have : r = k := by omega
    subst this
    simp

/-- the product `P j m`. -/
def P (k : ℕ) [NeZero k] (b : Fin k → ℚ) (j : Fin k) (m : ℕ) : ℚ :=
  ∏ t ∈ Finset.range m, b (j + 1 + Fin.ofNat k t)

theorem P_succ (k : ℕ) [NeZero k] (b : Fin k → ℚ) (j : Fin k) (m : ℕ) :
    P k b j (m + 1) = P k b j m * b (j + Fin.ofNat k (m + 1)) := by
  unfold P
  rw [Finset.prod_range_succ, add_assoc, one_eq, ofNat_add, add_comm 1 m]

theorem P_full (k : ℕ) [NeZero k] (b : Fin k → ℚ) (j : Fin k) : P k b j k = ∏ t, b t := by
  unfold P
  rw [← Fin.prod_univ_eq_prod_range (fun t => b (j + 1 + Fin.ofNat k t)) k]
  simp only [Fin.ofNat_val_eq_self]
  exact Equiv.prod_comp (Equiv.addLeft (j + 1)) b

theorem Mloop_formula (k : ℕ) [NeZero k] (b : Fin k → ℚ) (j : Fin k) (r : ℕ) (h1 : 1 ≤ r)
    (hr : r ≤ k) :
    OMA.S_arxiv_2304_13823.Mloop k b (j + Fin.ofNat k r) j =
      (-1) ^ (k - r) * P k b j (r - 1) / (∏ t, b t + (-1) ^ (k - 1)) := by
  unfold OMA.S_arxiv_2304_13823.Mloop P
  have e1 : j - (j + Fin.ofNat k r) = -(Fin.ofNat k r : Fin k) := by abel
  have e2 : j + Fin.ofNat k r - 1 - j = Fin.ofNat k (r - 1) := by
    have : (Fin.ofNat k r : Fin k) = Fin.ofNat k (r - 1) + 1 := by
      rw [one_eq, ofNat_add, Nat.sub_add_cancel h1]
    rw [this]; abel
  have e3 : ((Fin.ofNat k (r - 1) : Fin k) : ℕ) = r - 1 := by
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [e1, e2, e3, neg_val k r h1 hr]

theorem loop_mul (k : ℕ) [NeZero k] (hk : 2 ≤ k) (b : Fin k → ℚ)
    (hD : ∏ t, b t + (-1) ^ (k - 1) ≠ 0) :
    OMA.S_arxiv_2304_13823.Aloop k b * OMA.S_arxiv_2304_13823.Mloop k b = 1 := by
  ext i j
  have hne : ∀ i : Fin k, i + 1 ≠ i := by
    intro i h
    have h' : ((i + 1 : Fin k) : ℕ) = i := by rw [h]
    rw [Fin.val_add, one_eq, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < k)] at h'
    rcases Nat.lt_or_ge (i.val + 1) k with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h'; omega
    · have : i.val + 1 = k := by omega
      rw [this, Nat.mod_self] at h'; omega
  have hrow : (OMA.S_arxiv_2304_13823.Aloop k b * OMA.S_arxiv_2304_13823.Mloop k b) i j = b i * OMA.S_arxiv_2304_13823.Mloop k b i j + OMA.S_arxiv_2304_13823.Mloop k b (i + 1) j := by
    rw [mul_apply]
    have : ∀ l, OMA.S_arxiv_2304_13823.Aloop k b i l * OMA.S_arxiv_2304_13823.Mloop k b l j =
        (if l = i then b i * OMA.S_arxiv_2304_13823.Mloop k b i j else 0) + (if l = i + 1 then OMA.S_arxiv_2304_13823.Mloop k b (i + 1) j else 0) := by
      intro l
      unfold OMA.S_arxiv_2304_13823.Aloop
      by_cases h1 : l = i
      · subst h1; simp [Ne.symm (hne l)]
      · by_cases h2 : l = i + 1
        · subst h2; simp [hne i]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hrow, one_apply]
  -- write i = j + r
  obtain ⟨r, h1r, hrk, hi⟩ : ∃ r, 1 ≤ r ∧ r ≤ k ∧ i = j + Fin.ofNat k r := by
    by_cases hij : i = j
    · exact ⟨k, by omega, le_rfl, by rw [ofNat_self, add_zero, hij]⟩
    · refine ⟨(i - j : Fin k).val, ?_, (i - j).isLt.le, by rw [Fin.ofNat_val_eq_self]; abel⟩
      by_contra h0
      have : i - j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact hij (sub_eq_zero.mp this)
  rcases Nat.lt_or_ge r k with hlt | hge
  · -- i ≠ j
    have hij : i ≠ j := by
      intro h
      rw [h] at hi
      have := congrArg Fin.val (add_left_cancel (a := j) (hi.symm.trans (add_zero j).symm))
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt] at this
      simp at this; omega
    have hi1 : i + 1 = j + Fin.ofNat k (r + 1) := by
      rw [hi, add_assoc, one_eq, ofNat_add]
    rw [if_neg hij, hi1, hi, Mloop_formula k b j r h1r hrk,
      Mloop_formula k b j (r + 1) (by omega) (by omega)]
    have hP : P k b j (r + 1 - 1) = P k b j (r - 1) * b (j + Fin.ofNat k r) := by
      rw [show r + 1 - 1 = (r - 1) + 1 by omega, P_succ, Nat.sub_add_cancel h1r]
    rw [hP]
    have hs : ((-1 : ℚ)) ^ (k - r) = -(-1) ^ (k - (r + 1)) := by
      rw [show k - r = (k - (r + 1)) + 1 by omega, pow_succ]; ring
    rw [hs]
    ring
  · have hrk' : r = k := by omega
    subst hrk'
    have hij : i = j := by rw [hi, ofNat_self, add_zero]
    have hi1 : i + 1 = j + Fin.ofNat r 1 := by rw [hij]; rfl
    rw [if_pos hij, hi1]
    rw [Mloop_formula r b j 1 le_rfl (by omega)]
    have hM : OMA.S_arxiv_2304_13823.Mloop r b i j = (-1) ^ (r - r) * P r b j (r - 1) / (∏ t, b t + (-1) ^ (r - 1)) := by
      rw [hi]; exact Mloop_formula r b j r h1r le_rfl
    rw [hM]
    have hPk : P r b j r = P r b j (r - 1) * b j := by
      have := P_succ r b j (r - 1)
      rw [Nat.sub_add_cancel h1r, ofNat_self, add_zero] at this
      exact this
    have hfull := P_full r b j
    rw [hPk] at hfull
    rw [hij]
    have : P r b j (1 - 1) = 1 := by simp [P]
    rw [this]
    field_simp
    rw [← hfull, Nat.sub_self, pow_zero]
    ring

theorem chain_mul (k : ℕ) (b : Fin k → ℚ) (hb : ∀ t, b t ≠ 0) :
    OMA.S_arxiv_2304_13823.Achain k b * OMA.S_arxiv_2304_13823.Mchain k b = 1 := by
  set M := OMA.S_arxiv_2304_13823.Mchain k b
  have hprod : ∏ t, b t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => hb t
  ext i j
  have hrow : (OMA.S_arxiv_2304_13823.Achain k b * M) i j =
      b i * M i j + (if h : i.val + 1 < k then M ⟨i.val + 1, h⟩ j else 0) := by
    rw [mul_apply]
    have : ∀ l, OMA.S_arxiv_2304_13823.Achain k b i l * M l j =
        (if l = i then b i * M i j else 0) + (if l.val = i.val + 1 then M l j else 0) := by
      intro l
      unfold OMA.S_arxiv_2304_13823.Achain
      by_cases h1 : l = i
      · subst h1; simp
      · by_cases h2 : l.val = i.val + 1
        · simp [h1, h2]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
      · simp
      · intro l _ hl
        rw [if_neg]
        intro h'
        exact hl (Fin.ext h')
      · simp
    · refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg]
      intro h'
      exact h (h' ▸ l.isLt)
  rw [hrow, one_apply]
  unfold M OMA.S_arxiv_2304_13823.Mchain
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 : i.val + 1 < k := by have := j.isLt; rw [Fin.lt_def] at hij; omega
    have hle : (⟨i.val + 1, h1⟩ : Fin k) ≤ j := by rw [Fin.le_def, Fin.lt_def] at *; simpa using hij
    rw [dif_pos h1, if_pos hij.le, if_pos hle, if_neg hij.ne]
    have hset : Finset.univ.filter (fun t : Fin k => t < ⟨i.val + 1, h1⟩ ∨ j < t) =
        insert i (Finset.univ.filter (fun t : Fin k => t < i ∨ j < t)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff]
      rw [Fin.lt_def] at hij
      omega
    have hnot : i ∉ Finset.univ.filter (fun t : Fin k => t < i ∨ j < t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt]
      exact ⟨le_rfl, hij.le⟩
    rw [hset, Finset.prod_insert hnot]
    have hs : ((-1 : ℚ)) ^ ((j : ℕ) - i) = -(-1) ^ ((j : ℕ) - (i.val + 1)) := by
      rw [Fin.lt_def] at hij
      rw [show (j : ℕ) - i = ((j : ℕ) - (i.val + 1)) + 1 by omega, pow_succ]; ring
    simp only
    rw [hs]
    ring
  · subst hij
    rw [if_pos le_rfl, if_pos rfl]
    have hle : ∀ h : i.val + 1 < k, ¬ (⟨i.val + 1, h⟩ : Fin k) ≤ i := by
      intro h h'; rw [Fin.le_def] at h'; simp at h'
    split_ifs with h h'
    · exact absurd h' (hle h)
    · have hset : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
        ext t; simp [lt_or_lt_iff_ne]
      rw [hset, Nat.sub_self, pow_zero, one_mul, mul_div_assoc', Finset.mul_prod_erase _ _
        (Finset.mem_univ i), div_self hprod, add_zero]
    · have hset : Finset.univ.filter (fun t : Fin k => t < i ∨ i < t) = Finset.univ.erase i := by
        ext t; simp [lt_or_lt_iff_ne]
      rw [hset, Nat.sub_self, pow_zero, one_mul, mul_div_assoc', Finset.mul_prod_erase _ _
        (Finset.mem_univ i), div_self hprod, add_zero]
  · rw [if_neg (not_le.mpr hij), if_neg hij.ne', mul_zero, zero_add]
    split_ifs with h h'
    · exfalso; rw [Fin.le_def] at h'; rw [Fin.lt_def] at hij; simp at h'; omega
    · rfl
    · rfl

end OMA.P2304_13823

open OMA.P2304_13823 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k _ hk b
  exact ⟨fun hD => Matrix.inv_eq_right_inv (loop_mul k hk b hD),
    fun hb => Matrix.inv_eq_right_inv (chain_mul k b hb)⟩
