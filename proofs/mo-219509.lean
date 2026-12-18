import OMAStatements.S_mo_219509
import Mathlib

namespace Aux219509

open Filter Topology

noncomputable def P (x : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + x ^ (2 * i + 1)) / (1 - x ^ (2 * i + 2))

noncomputable def NN (x : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * x ^ (2 * j) * (1 - (-1) ^ j * x ^ (2 * j - 1)) * (1 - (-1) ^ j * x ^ (2 * j + 1))

noncomputable def G (x : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0, j => (1 + x ^ (4 * j + 2), 1)
  | n + 1, j => ((1 + x ^ (4 * j + 2)) * (G x n (j + 1)).1 + NN x (j + 1) * (G x n (j + 1)).2,
      (G x n (j + 1)).1)

lemma pow_small (k : ℕ) (hk : k ≠ 0) : (1/100:ℝ)^k ≤ 1/100 :=
  pow_le_of_le_one (by norm_num) (by norm_num) hk

lemma pow_nn (k : ℕ) : 0 ≤ (1/100:ℝ)^k := by positivity

lemma pow_small2 (k : ℕ) (hk : 2 ≤ k) : (1/100:ℝ)^k ≤ 1/10000 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add]
  have h1 := pow_le_one₀ (n := m) (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)
  have h0 := pow_nn m
  have h2 : (1/100:ℝ)^2 = 1/10000 := by norm_num
  rw [h2]
  nlinarith

lemma NN_bound (j : ℕ) : |NN (1/100) (j+1)| ≤ 103/1000000 := by
  unfold NN
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have y0 : |(1/100:ℝ)^(2*(j+1))| ≤ 1/10000 := by
    rw [abs_of_nonneg (pow_nn _)]
    exact pow_small2 _ (by omega)
  have u : |1 - (-1)^(j+1) * (1/100:ℝ)^(2*(j+1)-1)| ≤ 101/100 := by
    have hy := pow_small (2*(j+1)-1) (by omega)
    have hy0 := pow_nn (2*(j+1)-1)
    rcases neg_one_pow_eq_or ℝ (j+1) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  have v : |1 - (-1)^(j+1) * (1/100:ℝ)^(2*(j+1)+1)| ≤ 101/100 := by
    have hy := pow_small (2*(j+1)+1) (by omega)
    have hy0 := pow_nn (2*(j+1)+1)
    rcases neg_one_pow_eq_or ℝ (j+1) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  calc _ ≤ (1/10000 : ℝ) * (101/100) * (101/100) := by gcongr
    _ ≤ 103/1000000 := by norm_num

lemma inv (n j : ℕ) : 0 < (G (1/100) n j).2 ∧
    |(G (1/100) n j).1 - (G (1/100) n j).2| ≤ (G (1/100) n j).2 / 1000 := by
  induction n generalizing j with
  | zero =>
    simp only [G]
    refine ⟨one_pos, ?_⟩
    have h1 := pow_small2 (4*j+2) (by omega)
    have h0 := pow_nn (4*j+2)
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    obtain ⟨hb, hab⟩ := ih (j+1)
    simp only [G]
    rw [abs_le] at hab
    have hN := abs_le.mp (NN_bound j)
    have h1 := pow_small2 (4*j+2) (by omega)
    have h0 := pow_nn (4*j+2)
    have ha : 0 < (G (1/100) n (j+1)).1 := by linarith
    refine ⟨ha, ?_⟩
    rw [abs_le]
    constructor <;>
      nlinarith [mul_nonneg h0 ha.le, mul_le_mul_of_nonneg_right h1 ha.le,
        mul_le_mul_of_nonneg_right hN.2 hb.le, mul_le_mul_of_nonneg_right hN.1 hb.le]

lemma vbound (m : ℕ) :
    (1/10) * (1 - 1/100) * (G (1/100) (m+1) 0).2 / (G (1/100) (m+1) 0).1 ≤ 99001/1000000 := by
  obtain ⟨hb, hab⟩ := inv m 1
  simp only [G]
  rw [abs_le] at hab
  have hN := abs_le.mp (NN_bound 0)
  have hd : (1/100:ℝ)^(4*0+2) = 1/10000 := by norm_num
  rw [hd]
  have ha : 0 < (G (1/100) m (0+1)).1 := by linarith
  have hden : 999996/1000000 * (G (1/100) m (0+1)).1 ≤
      (1 + 1/10000) * (G (1/100) m (0+1)).1 + NN (1/100) (0+1) * (G (1/100) m (0+1)).2 := by
    nlinarith [mul_le_mul_of_nonneg_right hN.2 hb.le, mul_le_mul_of_nonneg_right hN.1 hb.le]
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma P_nonneg (n : ℕ) : 0 ≤ P (1/100) n :=
  Finset.prod_nonneg (fun i _ => div_nonneg (by have := pow_nn (2*i+1); linarith)
    (by have := pow_small (2*i+2) (by omega); linarith))

lemma P_le (n : ℕ) : P (1/100) n ≤ 2^n := by
  unfold P
  calc _ ≤ ∏ i ∈ Finset.range n, (2:ℝ) := Finset.prod_le_prod
        (fun i _ => div_nonneg (by have := pow_nn (2*i+1); linarith)
          (by have := pow_small (2*i+2) (by omega); linarith))
        (fun i _ => by
          have h1 := pow_small (2*i+1) (by omega)
          have h2 := pow_small (2*i+2) (by omega)
          rw [div_le_iff₀ (by linarith)]; linarith)
    _ = 2^n := by simp

noncomputable def ta (n : ℕ) : ℝ := (1/100:ℝ)^(n*(n+1)) * P (1/100) n
noncomputable def tb (n : ℕ) : ℝ := (1/100:ℝ)^(n^2) * P (1/100) n

lemma ta_nonneg (n : ℕ) : 0 ≤ ta n := mul_nonneg (pow_nn _) (P_nonneg n)
lemma tb_nonneg (n : ℕ) : 0 ≤ tb n := mul_nonneg (pow_nn _) (P_nonneg n)

lemma geo : Summable (fun n : ℕ => (1/50:ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma ta_le (n : ℕ) : ta n ≤ (1/50:ℝ)^n := by
  unfold ta
  rw [show (1/50:ℝ) = 1/100*2 by norm_num, mul_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_mul_of_pos_right n (by omega))) (P_le n) (P_nonneg n) (pow_nn _)

lemma tb_le (n : ℕ) : tb n ≤ (1/50:ℝ)^n := by
  unfold tb
  rw [show (1/50:ℝ) = 1/100*2 by norm_num, mul_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_self_pow (by norm_num) n)) (P_le n) (P_nonneg n) (pow_nn _)

lemma sa : Summable ta := Summable.of_nonneg_of_le ta_nonneg ta_le geo
lemma sb : Summable tb := Summable.of_nonneg_of_le tb_nonneg tb_le geo

lemma A_ge : 1 + 1/9900 ≤ ∑' n, ta n := by
  have h := sa.sum_le_tsum (Finset.range 2) (fun i _ => ta_nonneg i)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  have e0 : ta 0 = 1 := by simp [ta, P]
  have e1 : ta 1 = 1/9900 := by norm_num [ta, P]
  rw [e0, e1] at h
  exact h

lemma tb_tail (i : ℕ) : tb (i+2) ≤ 4/100000000 * (1/50:ℝ)^i := by
  unfold tb
  have h1 : (1/100:ℝ)^((i+2)^2) ≤ (1/100:ℝ)^(i+4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have h2 := P_le (i+2)
  have h3 : (1/100:ℝ)^(i+4) * 2^(i+2) = 4/100000000 * (1/50:ℝ)^i := by
    rw [pow_add, pow_add, show (1/50:ℝ) = 1/100*2 by norm_num, mul_pow]; ring
  rw [← h3]
  exact mul_le_mul h1 h2 (P_nonneg _) (pow_nn _)

lemma B_bounds : 1 ≤ ∑' n, tb n ∧ ∑' n, tb n ≤ 1 + 1/99 + 1/10000000 := by
  have e := sb.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at e
  have e0 : tb 0 = 1 := by simp [tb, P]
  have e1 : tb 1 = 1/99 := by norm_num [tb, P]
  rw [e0, e1] at e
  have hs2 : Summable (fun i => tb (i+2)) := (summable_nat_add_iff 2).mpr sb
  have t0 : 0 ≤ ∑' i, tb (i+2) := tsum_nonneg (fun i => tb_nonneg _)
  have t1 : ∑' i, tb (i+2) ≤ ∑' i, 4/100000000 * (1/50:ℝ)^i :=
    hs2.tsum_le_tsum tb_tail (geo.mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at t1
  norm_num at t1
  constructor <;> linarith

lemma ratio_ge : 99005/100000 ≤ (∑' n, ta n) / (∑' n, tb n) := by
  have hA := A_ge
  obtain ⟨hB1, hB2⟩ := B_bounds
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem aux (F : ℂ → ℕ → ℕ → ℂ × ℂ) (S : ℂ → ℂ)
    (hF0 : ∀ q j, F q 0 j = (1 + q ^ (4 * j + 2), 1))
    (hF1 : ∀ q n j, F q (n + 1) j =
      ((1 + q ^ (4 * j + 2)) * (F q n (j + 1)).1 +
        ((-1) ^ (j + 1) * q ^ (2 * (j + 1)) * (1 - (-1) ^ (j + 1) * q ^ (2 * (j + 1) - 1)) *
          (1 - (-1) ^ (j + 1) * q ^ (2 * (j + 1) + 1))) * (F q n (j + 1)).2,
        (F q n (j + 1)).1))
    (hS : ∀ q, S q =
      (∑' n : ℕ, q ^ (n * (n + 1)) *
          ∏ i ∈ Finset.range n, (1 + q ^ (2 * i + 1)) / (1 - q ^ (2 * i + 2))) /
        (∑' n : ℕ, q ^ (n ^ 2) *
          ∏ i ∈ Finset.range n, (1 + q ^ (2 * i + 1)) / (1 - q ^ (2 * i + 2)))) :
    ¬ (∀ q w : ℂ, q ≠ 0 → ‖q‖ < 1 → w ^ 2 = q →
      (∀ᶠ n : ℕ in atTop, (F q n 0).1 ≠ 0) ∧
      Tendsto (fun n : ℕ => w * (1 - q) * (F q n 0).2 / (F q n 0).1)
        atTop (𝓝 (w * S q))) := by
  intro h
  have hFG : ∀ n j, F ((1/100:ℝ):ℂ) n j =
      (((G (1/100) n j).1 : ℂ), ((G (1/100) n j).2 : ℂ)) := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [hF0]
      simp only [G]
      push_cast
      rfl
    | succ n ih =>
      intro j
      rw [hF1, ih]
      simp only [G, NN]
      push_cast
      rfl
  have hSr : S ((1/100:ℝ):ℂ) = (((∑' n, ta n) / (∑' n, tb n) : ℝ) : ℂ) := by
    rw [hS]
    simp only [ta, tb, P]
    push_cast
    rfl
  obtain ⟨_, h2⟩ := h ((1/100:ℝ):ℂ) ((1/10:ℝ):ℂ)
    (by norm_num) (by rw [Complex.norm_real]; norm_num)
    (by rw [← Complex.ofReal_pow]; norm_num)
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  have hle : ∀ᶠ n in atTop, (Complex.re ∘ fun n : ℕ => ((1/10:ℝ):ℂ) * (1 - ((1/100:ℝ):ℂ)) *
      (F ((1/100:ℝ):ℂ) n 0).2 / (F ((1/100:ℝ):ℂ) n 0).1) n ≤ 99001/1000000 := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Function.comp_apply]
    rw [hFG]
    have e : ((1/10:ℝ):ℂ) * (1 - ((1/100:ℝ):ℂ)) * ((G (1/100) (m+1) 0).2 : ℂ) /
        ((G (1/100) (m+1) 0).1 : ℂ) =
        (((1/10) * (1 - 1/100) * (G (1/100) (m+1) 0).2 / (G (1/100) (m+1) 0).1 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, Complex.ofReal_re]
    exact vbound m
  have h4 := le_of_tendsto h3 hle
  rw [hSr, ← Complex.ofReal_mul, Complex.ofReal_re] at h4
  have := ratio_ge
  linarith

end Aux219509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219509.main) :=
  Aux219509.aux _ _ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
