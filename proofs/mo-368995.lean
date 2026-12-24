import OMAStatements.S_mo_368995
import Mathlib.Tactic

namespace OMA.S_mo_368995_proof

private lemma w1_term (x y z : ℕ) :
    ((y : ℚ) - (x : ℚ)) * ((z : ℚ) - ((x + y - 1 : ℕ) : ℚ)) =
    ((y : ℚ) - (x : ℚ)) * ((z : ℚ) - ((x : ℚ) + (y : ℚ) - 1)) := by
  by_cases h : x + y = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp
  · have h1 : 1 ≤ x + y := Nat.pos_of_ne_zero h
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]

private lemma jacobi_w1 (a b c : ℕ) :
    ((b : ℚ) - (a : ℚ)) * ((c : ℚ) - ((a + b - 1 : ℕ) : ℚ)) +
    ((c : ℚ) - (b : ℚ)) * ((a : ℚ) - ((b + c - 1 : ℕ) : ℚ)) +
    ((a : ℚ) - (c : ℚ)) * ((b : ℚ) - ((c + a - 1 : ℕ) : ℚ)) = 0 := by
  rw [w1_term a b c, w1_term b c a, w1_term c a b]
  ring

private lemma h1_w1 (ω : ℕ → ℚ)
    (h : ∀ m n : ℕ, ((n : ℚ) - (m : ℚ)) * ω (m + n - 1) = 0) (n : ℕ) : ω n = 0 := by
  have h1 := h 0 (n + 1)
  simp only [Nat.cast_zero, sub_zero, zero_add, Nat.add_sub_cancel] at h1
  exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

private lemma h1_w2 (ωX ωY : ℕ → ℕ → ℚ)
    (hX : ∀ a b c d : ℕ, ((c : ℚ) - (a : ℚ)) * ωX (a + c - 1) (b + d) = 0)
    (hY : ∀ a b c d : ℕ, ((d : ℚ) - (b : ℚ)) * ωY (a + c) (b + d - 1) = 0)
    (a b : ℕ) : ωX a b = 0 ∧ ωY a b = 0 := by
  refine ⟨?_, ?_⟩
  · have h1 := hX 0 0 (a + 1) b
    simp only [Nat.cast_zero, sub_zero, zero_add, Nat.add_sub_cancel] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a))
  · have h2 := hY 0 0 a (b + 1)
    simp only [Nat.cast_zero, sub_zero, zero_add, Nat.add_sub_cancel] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b))

private lemma h2_w1 (ω : ℕ → ℕ → ℚ)
    (hskew : ∀ m n, ω m n = -ω n m)
    (hcoc : ∀ i j k : ℕ,
      ((j : ℚ) - (i : ℚ)) * ω (i + j - 1) k +
      ((k : ℚ) - (j : ℚ)) * ω (j + k - 1) i +
      ((i : ℚ) - (k : ℚ)) * ω (k + i - 1) j = 0) :
    ∃ α : ℕ → ℚ, ∀ m n : ℕ, ω m n = ((n : ℚ) - (m : ℚ)) * α (m + n - 1) := by
  refine ⟨fun n => if n = 1 then ω 0 2 / 2 else ω 1 n / ((n : ℚ) - 1), ?_⟩
  intro m n
  by_cases h0 : m + n = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
    have h00 := hskew 0 0
    simp only [sub_self, zero_mul]
    linarith
  · by_cases h2 : m + n = 2
    · rcases (by omega : (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num
        ring
      · have h11 := hskew 1 1
        simp only [sub_self, zero_mul]
        linarith
      · have h20 := hskew 2 0
        norm_num
        linarith
    · have hk1 : m + n - 1 ≠ 1 := by omega
      have hkcast : ((m + n - 1 : ℕ) : ℚ) - 1 = (m : ℚ) + (n : ℚ) - 2 := by
        have h1 : 1 ≤ m + n := Nat.pos_of_ne_zero h0
        rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
        ring
      have hkne : ((m + n - 1 : ℕ) : ℚ) - 1 ≠ 0 := by
        intro heq
        apply hk1
        have : ((m + n - 1 : ℕ) : ℚ) = 1 := sub_eq_zero.mp heq
        exact_mod_cast this
      have hmn1 := hcoc m n 1
      have h1 : n + 1 - 1 = n := by omega
      have h2' : 1 + m - 1 = m := by omega
      rw [h1, h2'] at hmn1
      push_cast at hmn1
      have hnm := hskew n m
      have hk' := hskew (m + n - 1) 1
      have hmul : (((m + n - 1 : ℕ) : ℚ) - 1) * ω m n
          = ((n : ℚ) - (m : ℚ)) * ω 1 (m + n - 1) := by
        rw [hkcast]
        linear_combination hmn1 - ((n : ℚ) - m) * hk' - (1 - (n : ℚ)) * hnm
      simp only [if_neg hk1]
      field_simp [hkne]
      linear_combination hmul

private def gv (i j k : ℕ) : ℚ :=
  match i, j, k with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

private def gvZ (i j k : ℕ) : ℤ :=
  match i, j, k with
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

private lemma gvZ_cocycle_fin4 : ∀ i j k l : Fin 4,
    -(((j.1 : ℤ) - (i.1 : ℤ)) * gvZ (i.1 + j.1 - 1) k.1 l.1) +
    (((k.1 : ℤ) - (i.1 : ℤ)) * gvZ (i.1 + k.1 - 1) j.1 l.1) -
    (((l.1 : ℤ) - (i.1 : ℤ)) * gvZ (i.1 + l.1 - 1) j.1 k.1) -
    (((k.1 : ℤ) - (j.1 : ℤ)) * gvZ (j.1 + k.1 - 1) i.1 l.1) +
    (((l.1 : ℤ) - (j.1 : ℤ)) * gvZ (j.1 + l.1 - 1) i.1 k.1) -
    (((l.1 : ℤ) - (k.1 : ℤ)) * gvZ (k.1 + l.1 - 1) i.1 j.1) = 0 := by
  decide

private lemma gv_eq_cast (i j k : ℕ) : gv i j k = (gvZ i j k : ℚ) := by
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    rcases k with _ | _ | _ | k <;> simp [gv, gvZ]

private lemma gv_eq_zero_of_ge3 {i j k : ℕ} (h : 3 ≤ i ∨ 3 ≤ j ∨ 3 ≤ k) : gv i j k = 0 := by
  rcases h with hi | hj | hk
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rcases i with _ | _ | _ | _ <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> rfl

private lemma gv_skew (i j k : ℕ) : gv j i k = -gv i j k ∧ gv i k j = -gv i j k := by
  by_cases h : 3 ≤ i ∨ 3 ≤ j ∨ 3 ≤ k
  · have h1 : gv i j k = 0 := gv_eq_zero_of_ge3 h
    have h2 : gv j i k = 0 := gv_eq_zero_of_ge3 (by tauto)
    have h3 : gv i k j = 0 := gv_eq_zero_of_ge3 (by tauto)
    rw [h1, h2, h3]
    simp
  · have hi : i < 3 := by omega
    have hj : j < 3 := by omega
    have hk : k < 3 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num [gv]

private lemma gv_cocycle (i j k l : ℕ) :
    -(((j : ℚ) - (i : ℚ)) * gv (i + j - 1) k l) +
    (((k : ℚ) - (i : ℚ)) * gv (i + k - 1) j l) -
    (((l : ℚ) - (i : ℚ)) * gv (i + l - 1) j k) -
    (((k : ℚ) - (j : ℚ)) * gv (j + k - 1) i l) +
    (((l : ℚ) - (j : ℚ)) * gv (j + l - 1) i k) -
    (((l : ℚ) - (k : ℚ)) * gv (k + l - 1) i j) = 0 := by
  by_cases h : i < 4 ∧ j < 4 ∧ k < 4 ∧ l < 4
  · rcases h with ⟨hi, hj, hk, hl⟩
    have H := gvZ_cocycle_fin4 ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩
    simp only [gv_eq_cast]
    exact_mod_cast H
  · have h1 : gv (i + j - 1) k l = 0 := gv_eq_zero_of_ge3 (by omega)
    have h2 : gv (i + k - 1) j l = 0 := gv_eq_zero_of_ge3 (by omega)
    have h3 : gv (i + l - 1) j k = 0 := gv_eq_zero_of_ge3 (by omega)
    have h4 : gv (j + k - 1) i l = 0 := gv_eq_zero_of_ge3 (by omega)
    have h5 : gv (j + l - 1) i k = 0 := gv_eq_zero_of_ge3 (by omega)
    have h6 : gv (k + l - 1) i j = 0 := gv_eq_zero_of_ge3 (by omega)
    rw [h1, h2, h3, h4, h5, h6]
    ring

private lemma gv_not_coboundary (β : ℕ → ℕ → ℚ) (hβ : ∀ m n, β m n = -β n m) :
    -(((1 : ℚ) - (0 : ℚ)) * β (0 + 1 - 1) 2) +
    (((2 : ℚ) - (0 : ℚ)) * β (0 + 2 - 1) 1) -
    (((2 : ℚ) - (1 : ℚ)) * β (1 + 2 - 1) 0) ≠ gv 0 1 2 := by
  have h11 := hβ 1 1
  have h20 := hβ 2 0
  have hgv : gv 0 1 2 = 1 := rfl
  rw [hgv]
  intro heq
  norm_num at heq
  linarith

private lemma weight_zero_bound (q : ℕ) (w : Fin q → ℤ)
    (hw : ∀ i : Fin q, (-1 : ℤ) ≤ w i) (hsum : (∑ i : Fin q, w i) = 0)
    (i : Fin q) : w i ≤ (q : ℤ) - 1 := by
  have h1 : w i + ∑ j ∈ Finset.univ.erase i, w j = 0 := by
    rw [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hsum]
  have h2 : ∑ j ∈ Finset.univ.erase i, (-1 : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, w j :=
    Finset.sum_le_sum fun j _ => hw j
  have hcard : (Finset.univ.erase i).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hq : 1 ≤ q := Fin.pos i
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_neg, mul_one] at h2
  omega

end OMA.S_mo_368995_proof

theorem OMA.solution : type_of% @OMA.S_mo_368995.main := by
  refine ⟨⟨OMA.S_mo_368995_proof.jacobi_w1,
    OMA.S_mo_368995_proof.h1_w1,
    fun ωX ωY hX hY _ => OMA.S_mo_368995_proof.h1_w2 ωX ωY hX hY⟩,
    OMA.S_mo_368995_proof.h2_w1,
    ⟨OMA.S_mo_368995_proof.gv_skew,
     OMA.S_mo_368995_proof.gv_cocycle,
     OMA.S_mo_368995_proof.gv_not_coboundary⟩,
    OMA.S_mo_368995_proof.weight_zero_bound⟩
