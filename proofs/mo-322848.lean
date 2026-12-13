import OMAStatements.S_mo_322848
import Mathlib

namespace OMA.Aux322848
open OMA.S_mo_322848 Polynomial

theorem g_zero_right (n : ℕ) : gaussianMinusOne n 0 = 1 := by
  cases n <;> simp [gaussianMinusOne]

theorem g_succ (n k : ℕ) : gaussianMinusOne (n + 1) (k + 1) =
    gaussianMinusOne n k + (-1) ^ (k + 1) * gaussianMinusOne n (k + 1) := by
  simp [gaussianMinusOne]

theorem g_zero_succ (k : ℕ) : gaussianMinusOne 0 (k + 1) = 0 := by
  simp [gaussianMinusOne]

theorem g_rows (a : ℕ) : (∀ b, gaussianMinusOne (2 * a) (2 * b) = (a.choose b : ℤ)) ∧
    (∀ b, gaussianMinusOne (2 * a) (2 * b + 1) = 0) ∧
    (∀ b, gaussianMinusOne (2 * a + 1) (2 * b) = (a.choose b : ℤ)) ∧
    (∀ b, gaussianMinusOne (2 * a + 1) (2 * b + 1) = (a.choose b : ℤ)) := by
  have odd_row : ∀ a, (∀ b, gaussianMinusOne (2 * a) (2 * b) = (a.choose b : ℤ)) →
      (∀ b, gaussianMinusOne (2 * a) (2 * b + 1) = 0) →
      (∀ b, gaussianMinusOne (2 * a + 1) (2 * b) = (a.choose b : ℤ)) ∧
      (∀ b, gaussianMinusOne (2 * a + 1) (2 * b + 1) = (a.choose b : ℤ)) := by
    intro a he ho
    refine ⟨?_, ?_⟩
    · intro b
      cases b with
      | zero => simp [g_zero_right]
      | succ b =>
        have h1 : 2 * (b + 1) = (2 * b + 1) + 1 := by ring
        rw [h1, g_succ, ho b, show 2 * b + 1 + 1 = 2 * (b + 1) by ring, he (b + 1)]
        simp [pow_succ, pow_mul]
    · intro b
      rw [g_succ, he b, ho b]
      simp
  induction a with
  | zero =>
    have he : ∀ b, gaussianMinusOne (2 * 0) (2 * b) = ((0 : ℕ).choose b : ℤ) := by
      intro b
      cases b with
      | zero => simp [g_zero_right]
      | succ b =>
        rw [show 2 * (b + 1) = (2 * b + 1) + 1 by ring]
        simp [g_zero_succ]
    have ho : ∀ b, gaussianMinusOne (2 * 0) (2 * b + 1) = 0 := by
      intro b; simp [g_zero_succ]
    exact ⟨he, ho, odd_row 0 he ho⟩
  | succ a ih =>
    obtain ⟨_, _, h3, h4⟩ := ih
    have he : ∀ b, gaussianMinusOne (2 * (a + 1)) (2 * b) = ((a + 1).choose b : ℤ) := by
      intro b
      cases b with
      | zero => simp [g_zero_right]
      | succ b =>
        rw [show 2 * (a + 1) = (2 * a + 1) + 1 by ring, show 2 * (b + 1) = (2 * b + 1) + 1 by ring,
          g_succ, h4 b, show 2 * b + 1 + 1 = 2 * (b + 1) by ring, h3 (b + 1)]
        simp [pow_succ, pow_mul, Nat.choose_succ_succ]
    have ho : ∀ b, gaussianMinusOne (2 * (a + 1)) (2 * b + 1) = 0 := by
      intro b
      rw [show 2 * (a + 1) = (2 * a + 1) + 1 by ring, show 2 * b + 1 = 2 * b + 1 by rfl,
        g_succ, h3 b, h4 b]
      simp [pow_succ, pow_mul]
    exact ⟨he, ho, odd_row (a + 1) he ho⟩

theorem g_nonneg (n k : ℕ) : 0 ≤ gaussianMinusOne n k := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' n <;> obtain ⟨b, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [(g_rows a).1 b]; positivity
  · rw [(g_rows a).2.1 b]
  · rw [(g_rows a).2.2.1 b]; positivity
  · rw [(g_rows a).2.2.2 b]; positivity

theorem g_key (N : ℕ) (hN : 4 ≤ N) :
    gaussianMinusOne N 1 + 1 ≤ gaussianMinusOne N (N - 2) := by
  obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' N
  · have ha : 2 ≤ a := by omega
    have e1 := (g_rows a).2.1 0
    have e2 := (g_rows a).1 (a - 1)
    rw [show 2 * 0 + 1 = 1 by rfl] at e1
    rw [show 2 * (a - 1) = 2 * a - 2 by omega] at e2
    rw [e1, e2, Nat.choose_symm_of_eq_add (by omega : a = (a-1) + 1)]
    simp; omega
  · have ha : 2 ≤ a := by omega
    have e1 := (g_rows a).2.2.2 0
    have e2 := (g_rows a).2.2.2 (a - 1)
    rw [show 2 * 0 + 1 = 1 by rfl] at e1
    rw [show 2 * (a - 1) + 1 = 2 * a + 1 - 2 by omega] at e2
    rw [e1, e2, Nat.choose_symm_of_eq_add (by omega : a = (a-1) + 1)]
    simp; omega

end OMA.Aux322848

namespace OMA.Aux322848
open OMA.S_mo_322848 Polynomial

theorem revAt_eq (N i : ℕ) : revAt N i = if i ≤ N then N - i else i := by
  rw [← revAtFun_eq]; rfl

theorem coeff_S (j i : ℕ) : (geometricPolynomial j).coeff i = if i < j then 1 else 0 := by
  unfold geometricPolynomial
  rw [finsetSum_coeff]
  simp [coeff_X_pow]

theorem S_sub (j : ℕ) : geometricPolynomial j - X * geometricPolynomial j = 1 - X ^ j := by
  induction j with
  | zero => simp [geometricPolynomial]
  | succ j ih =>
    have : geometricPolynomial (j + 1) = geometricPolynomial j + X ^ j := by
      unfold geometricPolynomial; rw [Finset.sum_range_succ]
    rw [this]
    linear_combination ih

theorem natDegree_S (j : ℕ) : (geometricPolynomial j).natDegree ≤ j - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_S]; split_ifs with h
  · omega
  · rfl

theorem coeff_XS (j i : ℕ) : (X * geometricPolynomial j).coeff i = if 1 ≤ i ∧ i ≤ j then 1 else 0 := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_S]; split_ifs <;> omega

theorem natDegree_XS (j : ℕ) : (X * geometricPolynomial j).natDegree ≤ j := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_XS]; split_ifs with h
  · omega
  · rfl

theorem reflect_S (k : ℕ) : reflect k (geometricPolynomial (k + 1)) = geometricPolynomial (k + 1) := by
  ext i
  rw [coeff_reflect, revAt_eq, coeff_S, coeff_S]
  split_ifs <;> omega

theorem reflect_XS (k : ℕ) : reflect (k + 1) (X * geometricPolynomial k) = X * geometricPolynomial k := by
  ext i
  rw [coeff_reflect, revAt_eq, coeff_XS, coeff_XS]
  split_ifs <;> omega

theorem reflect_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (N : ℕ) :
    reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, reflect N (f i) := by
  ext j
  rw [coeff_reflect, finsetSum_coeff, finsetSum_coeff]
  simp [coeff_reflect]

theorem B_succ (n : ℕ) : eulerianMinusOne (n + 1) =
    ∑ k : Fin (n + 1),
        C (gaussianMinusOne (n + 1) (k.val + 1)) *
          (geometricPolynomial (k.val + 1) * (X ^ (n - k.val) + X) +
            C ((2 : ℤ) ^ (k.val + 1)) * X * geometricPolynomial k.val *
              eulerianMinusOne (n - k.val)) := by
  rw [eulerianMinusOne]

noncomputable def T (n k : ℕ) : Polynomial ℤ :=
  C (gaussianMinusOne (n + 1) (k + 1)) * (X ^ (n - k) + X - X ^ (n + 1) - X ^ (k + 2) +
    C ((2 : ℤ) ^ (k + 1)) * (X * eulerianMinusOne (n - k) - X ^ (k + 1) * eulerianMinusOne (n - k)))

theorem D_B (n : ℕ) : eulerianMinusOne (n + 1) - X * eulerianMinusOne (n + 1) =
    ∑ k ∈ Finset.range (n + 1), T n k := by
  rw [B_succ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => C (gaussianMinusOne (n + 1) (k + 1)) *
          (geometricPolynomial (k + 1) * (X ^ (n - k) + X) +
            C ((2 : ℤ) ^ (k + 1)) * X * geometricPolynomial k *
              eulerianMinusOne (n - k)) - X * (C (gaussianMinusOne (n + 1) (k + 1)) *
          (geometricPolynomial (k + 1) * (X ^ (n - k) + X) +
            C ((2 : ℤ) ^ (k + 1)) * X * geometricPolynomial k *
              eulerianMinusOne (n - k)))) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have h1 := S_sub (k + 1)
  have h2 := S_sub k
  have h3 : (X : Polynomial ℤ) ^ (k + 1) * X ^ (n - k) = X ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  unfold T
  linear_combination (C (gaussianMinusOne (n + 1) (k + 1)) * (X ^ (n - k) + X)) * h1 +
    (C (gaussianMinusOne (n + 1) (k + 1)) * C ((2 : ℤ) ^ (k + 1)) * X * eulerianMinusOne (n - k)) * h2 -
    C (gaussianMinusOne (n + 1) (k + 1)) * h3

end OMA.Aux322848

namespace OMA.Aux322848
open OMA.S_mo_322848 Polynomial

theorem coeff_T (n k i : ℕ) : (T n k).coeff (i + 1) = gaussianMinusOne (n + 1) (k + 1) *
    ((if i + 1 = n - k then 1 else 0) + (if i = 0 then 1 else 0) - (if i = n then 1 else 0) -
      (if i = k + 1 then 1 else 0) +
      2 ^ (k + 1) * ((eulerianMinusOne (n - k)).coeff i -
        if k ≤ i then (eulerianMinusOne (n - k)).coeff (i - k) else 0)) := by
  unfold T
  rw [coeff_C_mul]
  congr 1
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul']
  have e1 : (1 = i + 1) ↔ i = 0 := by omega
  have e2 : (i + 1 = n + 1) ↔ i = n := by omega
  have e3 : (i + 1 = k + 2) ↔ i = k + 1 := by omega
  have e4 : (k + 1 ≤ i + 1) ↔ k ≤ i := by omega
  have e5 : i + 1 - (k + 1) = i - k := by omega
  simp only [e1, e2, e3, e4, e5]

end OMA.Aux322848

namespace OMA.Aux322848
open OMA.S_mo_322848 Polynomial

def Inv (m : ℕ) (p : Polynomial ℤ) : Prop :=
  p.natDegree ≤ m ∧ reflect m p = p ∧ (∀ i, 0 ≤ p.coeff i) ∧
  (∀ x y, y ≤ x → x + y ≤ m → p.coeff y ≤ p.coeff x) ∧ (4 ≤ m → p.coeff 1 + 1 ≤ p.coeff 2)

theorem T_nonneg (n k i : ℕ) (hi : 2 * (i + 1) ≤ n + 1)
    (hIH : Inv (n - k) (eulerianMinusOne (n - k))) (hex : ¬ (i = 1 ∧ k = 0)) :
    0 ≤ (T n k).coeff (i + 1) := by
  rw [coeff_T]
  apply mul_nonneg (g_nonneg _ _)
  obtain ⟨_, _, hnn, hmono, hstr⟩ := hIH
  have hpow : (1 : ℤ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hE : 0 ≤ (eulerianMinusOne (n - k)).coeff i -
      (if k ≤ i then (eulerianMinusOne (n - k)).coeff (i - k) else 0) := by
    split_ifs with h
    · have := hmono i (i - k) (by omega) (by omega); linarith
    · have := hnn i; linarith
  by_cases hik : i = k + 1
  · subst hik
    have hk1 : 1 ≤ k := by omega
    have hE1 : 1 ≤ (eulerianMinusOne (n - k)).coeff (k + 1) -
        (if k ≤ k + 1 then (eulerianMinusOne (n - k)).coeff (k + 1 - k) else 0) := by
      rw [if_pos (by omega), show k + 1 - k = 1 by omega]
      have h1 := hstr (by omega)
      have h2 := hmono (k + 1) 2 (by omega) (by omega)
      linarith
    have hprod : 1 ≤ 2 ^ (k + 1) * ((eulerianMinusOne (n - k)).coeff (k + 1) -
        (if k ≤ k + 1 then (eulerianMinusOne (n - k)).coeff (k + 1 - k) else 0)) := by
      nlinarith
    rw [if_neg (show k + 1 ≠ n by omega), if_pos rfl]
    have a1 : (0 : ℤ) ≤ (if k + 1 + 1 = n - k then 1 else 0) := by split_ifs <;> norm_num
    have a2 : (0 : ℤ) ≤ (if k + 1 = 0 then 1 else 0) := by split_ifs <;> norm_num
    linarith
  · rw [if_neg (show i ≠ n by omega), if_neg hik]
    have a1 : (0 : ℤ) ≤ (if i + 1 = n - k then 1 else 0) := by split_ifs <;> norm_num
    have a2 : (0 : ℤ) ≤ (if i = 0 then 1 else 0) := by split_ifs <;> norm_num
    have := mul_nonneg (show (0:ℤ) ≤ 2 ^ (k + 1) by positivity) hE
    linarith

theorem T_first (n : ℕ) (hn : 3 ≤ n) : (T n 0).coeff 2 = - gaussianMinusOne (n + 1) 1 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, coeff_T]
  rw [if_neg (show 1 + 1 ≠ n - 0 by omega), if_neg (show (1 : ℕ) ≠ 0 by omega),
    if_neg (show (1 : ℕ) ≠ n by omega), if_pos (show (1 : ℕ) = 0 + 1 by rfl),
    if_pos (show 0 ≤ 1 by omega), show 1 - 0 = 1 by rfl]
  ring

theorem T_last (n : ℕ) (hn : 3 ≤ n) (hIH : Inv 2 (eulerianMinusOne 2)) :
    gaussianMinusOne (n + 1) (n - 1) ≤ (T n (n - 2)).coeff 2 := by
  have e : (T n (n - 2)).coeff 2 = (T n (n - 2)).coeff (1 + 1) := rfl
  rw [e, coeff_T, show n - (n - 2) = 2 by omega, show n - 2 + 1 = n - 1 by omega]
  have hg := g_nonneg (n + 1) (n - 1)
  rw [if_pos (show 1 + 1 = 2 by rfl), if_neg (show (1 : ℕ) ≠ 0 by omega),
    if_neg (show (1 : ℕ) ≠ n by omega), if_neg (show (1 : ℕ) ≠ n - 1 by omega)]
  obtain ⟨_, _, hnn, hmono, _⟩ := hIH
  have hE : 0 ≤ (eulerianMinusOne 2).coeff 1 -
      (if n - 2 ≤ 1 then (eulerianMinusOne 2).coeff (1 - (n - 2)) else 0) := by
    split_ifs with h
    · have := hmono 1 (1 - (n - 2)) (by omega) (by omega); linarith
    · have := hnn 1; linarith
  have := mul_nonneg (show (0:ℤ) ≤ 2 ^ (n - 1) by positivity) hE
  nlinarith

end OMA.Aux322848

namespace OMA.Aux322848
open OMA.S_mo_322848 Polynomial

theorem B_zero : eulerianMinusOne 0 = 0 := by rw [eulerianMinusOne]

theorem Inv_zero : Inv 0 (eulerianMinusOne 0) := by
  rw [B_zero]
  refine ⟨by simp, by simp, by simp, by simp, by omega⟩

theorem incr (n : ℕ) (IH : ∀ m ≤ n, Inv m (eulerianMinusOne m)) (i : ℕ) (hi : 2 * (i + 1) ≤ n + 1) :
    (eulerianMinusOne (n + 1)).coeff i ≤ (eulerianMinusOne (n + 1)).coeff (i + 1) ∧
    (i = 1 → (eulerianMinusOne (n + 1)).coeff i + 1 ≤ (eulerianMinusOne (n + 1)).coeff (i + 1)) := by
  have hD := congrArg (fun p => Polynomial.coeff p (i + 1)) (D_B n)
  simp only [coeff_sub, coeff_X_mul, finsetSum_coeff] at hD
  by_cases h1 : i = 1
  · subst h1
    have hn : 3 ≤ n := by omega
    have hsub : ({0, n - 2} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k => (T n k).coeff (1 + 1)) (by
        intro k hk hk2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk2
        rw [Finset.mem_range] at hk
        exact T_nonneg n k 1 hi (IH (n - k) (by omega)) (by omega))
    rw [Finset.sum_pair (show (0:ℕ) ≠ n - 2 by omega)] at hle
    have h0 := T_first n hn
    have h2 := T_last n hn (IH 2 (by omega))
    have hk := g_key (n + 1) (by omega)
    rw [show n + 1 - 2 = n - 1 by omega] at hk
    have hle' : (T n 0).coeff 2 + (T n (n - 2)).coeff 2 ≤
        ∑ k ∈ Finset.range (n + 1), (T n k).coeff (1 + 1) := hle
    refine ⟨by linarith, fun _ => by linarith⟩
  · have hsum : 0 ≤ ∑ k ∈ Finset.range (n + 1), (T n k).coeff (i + 1) := by
      apply Finset.sum_nonneg
      intro k hk
      rw [Finset.mem_range] at hk
      exact T_nonneg n k i hi (IH (n - k) (by omega)) (by omega)
    refine ⟨by linarith, fun h => absurd h h1⟩

theorem reflect_X_add (n k : ℕ) (hk : k ≤ n) :
    reflect (n + 1 - k) ((X : Polynomial ℤ) ^ (n - k) + X) = X ^ (n - k) + X := by
  ext i
  rw [coeff_reflect, revAt_eq]
  simp only [coeff_add, coeff_X_pow, coeff_X]
  split_ifs <;> omega

theorem step (n : ℕ) (IH : ∀ m ≤ n, Inv m (eulerianMinusOne m)) :
    Inv (n + 1) (eulerianMinusOne (n + 1)) := by
  have hdeg : (eulerianMinusOne (n + 1)).natDegree ≤ n + 1 := by
    rw [B_succ]
    apply natDegree_sum_le_of_forall_le
    intro k _
    have hk := k.isLt
    refine (natDegree_C_mul_le _ _).trans ?_
    apply natDegree_add_le_of_degree_le
    · have a1 : ((X : Polynomial ℤ) ^ (n - k.val) + X).natDegree ≤ n - k.val + 1 :=
        natDegree_add_le_of_degree_le ((natDegree_X_pow_le _).trans (by omega))
          (natDegree_X_le.trans (by omega))
      exact (natDegree_mul_le_of_le (natDegree_S (k.val + 1)) a1).trans (by omega)
    · have b1 : (C ((2:ℤ) ^ (k.val + 1)) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      have b2 := natDegree_mul_le_of_le b1 (natDegree_S k.val)
      have b3 := natDegree_mul_le_of_le b2 (IH (n - k.val) (by omega)).1
      exact b3.trans (by omega)
  have hrefl : reflect (n + 1) (eulerianMinusOne (n + 1)) = eulerianMinusOne (n + 1) := by
    rw [B_succ, reflect_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hk := k.isLt
    have r1 : reflect (n + 1) (geometricPolynomial (k.val + 1) * (X ^ (n - k.val) + X)) =
        geometricPolynomial (k.val + 1) * (X ^ (n - k.val) + X) := by
      have a1 : ((X : Polynomial ℤ) ^ (n - k.val) + X).natDegree ≤ n + 1 - k.val :=
        natDegree_add_le_of_degree_le ((natDegree_X_pow_le _).trans (by omega))
          (natDegree_X_le.trans (by omega))
      have h := reflect_mul (geometricPolynomial (k.val + 1)) (X ^ (n - k.val) + X)
        ((natDegree_S (k.val + 1)).trans (by omega) : _ ≤ k.val) a1
      rw [show k.val + (n + 1 - k.val) = n + 1 by omega] at h
      rw [h, reflect_S, reflect_X_add n k.val (by omega)]
    have r2 : reflect (n + 1) (C ((2:ℤ) ^ (k.val + 1)) * X * geometricPolynomial k.val *
        eulerianMinusOne (n - k.val)) = C ((2:ℤ) ^ (k.val + 1)) * X * geometricPolynomial k.val *
        eulerianMinusOne (n - k.val) := by
      have e : C ((2:ℤ) ^ (k.val + 1)) * X * geometricPolynomial k.val * eulerianMinusOne (n - k.val) =
          C ((2:ℤ) ^ (k.val + 1)) * ((X * geometricPolynomial k.val) * eulerianMinusOne (n - k.val)) := by
        ring
      rw [e, reflect_C_mul]
      have h := reflect_mul (X * geometricPolynomial k.val) (eulerianMinusOne (n - k.val))
        ((natDegree_XS k.val).trans (by omega) : _ ≤ k.val + 1) (IH (n - k.val) (by omega)).1
      rw [show k.val + 1 + (n - k.val) = n + 1 by omega] at h
      rw [h, reflect_XS, (IH (n - k.val) (by omega)).2.1]
    rw [reflect_C_mul, reflect_add, r1, r2]
  have hsym : ∀ x, x ≤ n + 1 → (eulerianMinusOne (n + 1)).coeff x =
      (eulerianMinusOne (n + 1)).coeff (n + 1 - x) := by
    intro x hx
    conv_lhs => rw [← hrefl]
    rw [coeff_reflect, revAt_le hx]
  have hinc := incr n IH
  have hhalf : ∀ x y, y ≤ x → 2 * x ≤ n + 1 →
      (eulerianMinusOne (n + 1)).coeff y ≤ (eulerianMinusOne (n + 1)).coeff x := by
    intro x y hyx hx
    induction x, hyx using Nat.le_induction with
    | base => exact le_refl _
    | succ x hyx ih => exact (ih (by omega)).trans (hinc x (by omega)).1
  have hmono : ∀ x y, y ≤ x → x + y ≤ n + 1 →
      (eulerianMinusOne (n + 1)).coeff y ≤ (eulerianMinusOne (n + 1)).coeff x := by
    intro x y hyx hxy
    by_cases hx : 2 * x ≤ n + 1
    · exact hhalf x y hyx hx
    · rw [hsym x (by omega)]
      exact hhalf (n + 1 - x) y (by omega) (by omega)
  have h0 : 0 ≤ (eulerianMinusOne (n + 1)).coeff 0 := by
    rw [B_succ, finsetSum_coeff]
    apply Finset.sum_nonneg
    intro k _
    rw [mul_coeff_zero, coeff_C_zero]
    apply mul_nonneg (g_nonneg _ _)
    simp only [mul_coeff_zero, coeff_add, coeff_C_zero, coeff_X_zero, coeff_X_pow, coeff_S]
    split_ifs <;> norm_num
  have hnn : ∀ i, 0 ≤ (eulerianMinusOne (n + 1)).coeff i := by
    intro i
    by_cases hi : i ≤ n + 1
    · exact h0.trans (hmono i 0 (Nat.zero_le _) (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have hstr : 4 ≤ n + 1 → (eulerianMinusOne (n + 1)).coeff 1 + 1 ≤
      (eulerianMinusOne (n + 1)).coeff 2 := fun h => (hinc 1 (by omega)).2 rfl
  exact ⟨hdeg, hrefl, hnn, hmono, hstr⟩

theorem all_inv (n : ℕ) : Inv n (eulerianMinusOne n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact Inv_zero
    | succ n => exact step n (fun m hm => ih m (by omega))

end OMA.Aux322848

theorem OMA.solution : type_of% @OMA.S_mo_322848.main := by
  intro n _
  obtain ⟨_, hrefl, _, hmono, _⟩ := OMA.Aux322848.all_inv n
  refine ⟨n / 2, Nat.div_le_self _ _, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    exact hmono b a hab (by omega)
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    have hsym : (OMA.S_mo_322848.eulerianMinusOne n).coeff b =
        (OMA.S_mo_322848.eulerianMinusOne n).coeff (n - b) := by
      conv_lhs => rw [← hrefl]
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le hb.2]
    rcases eq_or_lt_of_le hab with h | h
    · subst h; exact le_refl _
    · show (OMA.S_mo_322848.eulerianMinusOne n).coeff b ≤ (OMA.S_mo_322848.eulerianMinusOne n).coeff a
      rw [hsym]; exact hmono a (n - b) (by omega) (by omega)
