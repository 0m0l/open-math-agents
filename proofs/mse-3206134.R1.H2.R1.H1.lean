import OMAReductions.R_mse_3206134_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H1

open Finset OMA.S_mse_3206134

def apProd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, a, d => apProd k a d * (a + k * d)

theorem apProd_eq_prod (n a d : ℕ) : apProd n a d = ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    rfl

def decDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, m + 1 => ((m + 1) % 10) :: decDigits fuel ((m + 1) / 10)

theorem decDigits_eq_digits : ∀ (fuel m : ℕ), m < 10 ^ fuel → decDigits fuel m = Nat.digits 10 m
  | 0, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0
    simp [decDigits]
  | fuel + 1, 0, _ => by
    simp [decDigits]
  | fuel + 1, m + 1, hm => by
    have hdiv : (m + 1) / 10 < 10 ^ fuel := by
      rw [pow_succ] at hm
      omega
    rw [decDigits, decDigits_eq_digits fuel ((m + 1) / 10) hdiv]
    rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < m + 1)]

def checkCell (dn da dd : ℕ) : Bool :=
  let p := apProd (dn + 6) (da + 1) (5 * (dd + 1))
  !(decide (p < 10 ^ 12)) || !(decide ((decDigits 12 p).reverse = decDigits 12 p))

def checkBox : Bool :=
  (List.range 4).all fun dn =>
    (List.range 87).all fun da =>
      decide ((da + 1) % 5 = 0) || (List.range 19).all fun dd => checkCell dn da dd

theorem checkBox_true : checkBox = true := by
  decide +kernel

theorem prod_mono_len {m n : ℕ} (hmn : m ≤ n) (a d : ℕ) (ha : 1 ≤ a) :
    ∏ i ∈ range m, (a + i * d) ≤ ∏ i ∈ range n, (a + i * d) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [prod_range_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem prod_mono_args (n : ℕ) {a₁ a₂ d₁ d₂ : ℕ} (ha : a₁ ≤ a₂) (hd : d₁ ≤ d₂) :
    ∏ i ∈ range n, (a₁ + i * d₁) ≤ ∏ i ∈ range n, (a₂ + i * d₂) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    refine Nat.mul_le_mul ih ?_
    exact Nat.add_le_add ha (Nat.mul_le_mul_left n hd)

theorem n_le_nine {n a d : ℕ} (ha : 1 ≤ a) (hd : 5 ≤ d)
    (hsmall : ∏ i ∈ range n, (a + i * d) < 10 ^ 12) : n ≤ 9 := by
  by_contra h
  have hn10 : 10 ≤ n := by omega
  have h1 : ∏ i ∈ range 10, (1 + i * 5) ≤ ∏ i ∈ range 10, (a + i * d) :=
    prod_mono_args 10 ha hd
  have h2 : ∏ i ∈ range 10, (a + i * d) ≤ ∏ i ∈ range n, (a + i * d) :=
    prod_mono_len hn10 a d ha
  have hval : 10 ^ 12 ≤ ∏ i ∈ range 10, (1 + i * 5) := by
    rw [← apProd_eq_prod]
    decide +kernel
  omega

theorem a_le_87 {n a d : ℕ} (hn : 6 ≤ n) (ha : 1 ≤ a) (hd : 5 ≤ d)
    (hsmall : ∏ i ∈ range n, (a + i * d) < 10 ^ 12) : a ≤ 87 := by
  by_contra h
  have ha88 : 88 ≤ a := by omega
  have h1 : ∏ i ∈ range 6, (88 + i * 5) ≤ ∏ i ∈ range 6, (a + i * d) :=
    prod_mono_args 6 ha88 hd
  have h2 : ∏ i ∈ range 6, (a + i * d) ≤ ∏ i ∈ range n, (a + i * d) :=
    prod_mono_len hn a d ha
  have hval : 10 ^ 12 ≤ ∏ i ∈ range 6, (88 + i * 5) := by
    rw [← apProd_eq_prod]
    decide +kernel
  omega

theorem d_le_95 {n a d : ℕ} (hn : 6 ≤ n) (ha : 1 ≤ a) (hd5 : d % 5 = 0)
    (hsmall : ∏ i ∈ range n, (a + i * d) < 10 ^ 12) : d ≤ 95 := by
  by_contra h
  have hd100 : 100 ≤ d := by omega
  have h1 : ∏ i ∈ range 6, (1 + i * 100) ≤ ∏ i ∈ range 6, (a + i * d) :=
    prod_mono_args 6 ha hd100
  have h2 : ∏ i ∈ range 6, (a + i * d) ≤ ∏ i ∈ range n, (a + i * d) :=
    prod_mono_len hn a d ha
  have hval : 10 ^ 12 ≤ ∏ i ∈ range 6, (1 + i * 100) := by
    rw [← apProd_eq_prod]
    decide +kernel
  omega

end OMA.P_mse_3206134_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1.H1 := by
  intro n a d hn ha hd _ ha5 hd5 hsmall hpal
  have hd_ge : 5 ≤ d := by omega
  have hn9 : n ≤ 9 := OMA.P_mse_3206134_R1_H2_R1_H1.n_le_nine ha hd_ge hsmall
  have ha87 : a ≤ 87 := OMA.P_mse_3206134_R1_H2_R1_H1.a_le_87 hn ha hd_ge hsmall
  have hd95 : d ≤ 95 := OMA.P_mse_3206134_R1_H2_R1_H1.d_le_95 hn ha hd5 hsmall
  have hdn : n - 6 ∈ List.range 4 := List.mem_range.mpr (by omega)
  have hda : a - 1 ∈ List.range 87 := List.mem_range.mpr (by omega)
  have hdd : d / 5 - 1 ∈ List.range 19 := List.mem_range.mpr (by omega)
  have hbox := OMA.P_mse_3206134_R1_H2_R1_H1.checkBox_true
  unfold OMA.P_mse_3206134_R1_H2_R1_H1.checkBox at hbox
  rw [List.all_eq_true] at hbox
  have h1 := hbox (n - 6) hdn
  rw [List.all_eq_true] at h1
  have h2 := h1 (a - 1) hda
  have hne5 : decide ((a - 1 + 1) % 5 = 0) = false := by
    rw [show a - 1 + 1 = a by omega]
    exact decide_eq_false ha5
  rw [hne5, Bool.false_or, List.all_eq_true] at h2
  have h3 := h2 (d / 5 - 1) hdd
  unfold OMA.P_mse_3206134_R1_H2_R1_H1.checkCell at h3
  dsimp only at h3
  have hrestore_n : n - 6 + 6 = n := by omega
  have hrestore_a : a - 1 + 1 = a := by omega
  have hrestore_d : 5 * (d / 5 - 1 + 1) = d := by omega
  rw [hrestore_n, hrestore_a, hrestore_d, OMA.P_mse_3206134_R1_H2_R1_H1.apProd_eq_prod] at h3
  rw [OMA.P_mse_3206134_R1_H2_R1_H1.decDigits_eq_digits 12 _ hsmall] at h3
  unfold OMA.S_mse_3206134.IsPalindrome at hpal
  simp [hpal] at h3
  norm_num at hsmall
  omega
