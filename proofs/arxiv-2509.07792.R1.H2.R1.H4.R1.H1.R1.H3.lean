import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1

-- Step arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1.H3: hypothesis H3 of reduction arxiv-2509.07792.R1.H2.R1.H4.R1.H1.R1
-- Credit: @Deldor14
-- H3 := ∀ k m : ℕ, ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →     Summable (fun n : ℕ => (1 + Real.log n) ^ k *       ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +         (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +           (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))) ∧     ∑' n : ℕ, (1 + Real.log n) ^ k *       ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +         (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +           (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0)) ≤       C * (T ^ (3 / 4 : ℝ) * Real.log T ^ m)

open Real
open OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1

namespace MomentBound
noncomputable section

def W (j : ℤ) := 1 / |(j : ℝ) + 1/2| ^ (9/8 : ℝ)
lemma wp (j : ℤ) : 0 ≤ W j := by unfold W; positivity
lemma hd (j : ℤ) : 0 < |(j : ℝ) + 1/2| := by
  apply abs_pos.mpr
  rcases le_or_gt 0 j with h|h
  · have : (0:ℝ) ≤ j := by exact_mod_cast h
    linarith
  · have : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith

lemma wrap {T y : ℝ} (ht : 8 ≤ T) (j : ℤ)
    (ha : |(j:ℝ)+1/2| ≤ T)
    (hb : |(j:ℝ)+1/2| * y ≤ 2 * √T) :
    y ≤ 2 * T ^ (5/8:ℝ) * W j := by
  have hp : 0 < T := by linarith
  unfold W
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by have := hd j; positivity)]
  rw [show (9/8:ℝ) = 1 + 1/8 by norm_num, Real.rpow_add (hd j), Real.rpow_one,
    show (5/8:ℝ) = 1/2 + 1/8 by norm_num, Real.rpow_add hp, ← sqrt_eq_rpow]
  rw [← mul_assoc, mul_comm y, ← mul_assoc]
  exact mul_le_mul hb (Real.rpow_le_rpow (abs_nonneg _) ha (by norm_num)) (by positivity) (by positivity)

lemma close {x n : ℝ} (hx : 0 < x) (hn : 0 < n) (h : x ≤ 2*n) :
    |(⌊x⌋:ℝ) - n + 1/2| ≤ 1 + 2*n * |log (x/n)| := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  have hl := log_le_sub_one_of_pos (div_pos hx hn)
  have hu := one_sub_inv_le_log_of_pos (div_pos hx hn)
  rw [inv_div] at hu
  have h₃ := mul_le_mul_of_nonneg_right (hu.trans (le_abs_self _)) hx.le
  have h₄ := mul_le_mul_of_nonneg_right ((neg_le_abs (log (x/n)))) hn.le
  have h₅ := mul_le_mul_of_nonneg_right hl hn.le
  rw [sub_mul, div_mul_cancel₀ _ hx.ne'] at h₃
  rw [sub_mul, div_mul_cancel₀ _ hn.ne'] at h₅
  have h₆ := mul_le_mul_of_nonneg_right h (abs_nonneg (log (x/n)))
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hn.le (abs_nonneg (log (x/n)))]

lemma resonance {T n x : ℝ} (ht : 8 ≤ T) (hn : 0 < n) (hnT : n ≤ T)
    (hx : 0 < x) (hxt : x ≤ T/2) (hn1 : 1 ≤ n) :
    |(if x ≤ 2*n then (⌊x⌋:ℝ) - n else -n) + 1/2| ≤ T ∧
    |(if x ≤ 2*n then (⌊x⌋:ℝ) - n else -n) + 1/2| ≤
      2 * √T * (1 + √n * |log (x/n)|) := by
  have hrt : 1 ≤ √T := by exact (Real.one_le_sqrt.mpr (by linarith : 1 ≤ T))
  have hr : n ≤ √T * √n := by
    calc n = √n * √n := (Real.mul_self_sqrt hn.le).symm
         _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnT) (by positivity)
  have hu := mul_le_mul_of_nonneg_right hr (abs_nonneg (log (x/n)))
  split_ifs with h
  · have hf : (0:ℝ) ≤ ⌊x⌋ := by exact_mod_cast Int.floor_nonneg.mpr hx.le
    exact ⟨abs_le.mpr (by constructor <;> linarith [Int.floor_le x]),by linarith [close hx hn h]⟩
  · rw [abs_of_nonpos (by linarith : -n+1/2 ≤ 0)]
    have hl := one_sub_inv_le_log_of_pos (div_pos hx hn)
    rw [inv_div] at hl
    have ha : 1/2 ≤ |log (x/n)| := by
      have : n/x ≤ 1/2 := (div_le_iff₀ hx).mpr (by linarith)
      linarith [le_abs_self (log (x/n))]
    exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left ha hn.le]⟩

def D (T : ℝ) (n : ℕ) := W (-(n:ℤ)) + W (⌊T/(2*π)⌋ - n)
lemma dp (T : ℝ) (n : ℕ) : 0 ≤ D T n := add_nonneg (wp _) (wp _)
lemma wle (T : ℝ) (n : ℕ) : W (-(n:ℤ)) ≤ D T n := le_add_of_nonneg_right (wp _)

lemma kernels {T : ℝ} (ht : 8 ≤ T) (n : ℕ) (h : π*n ≤ T) :
    (n:ℝ) ^ (-(1/2):ℝ) ≤ 2*T^(5/8:ℝ)*D T n ∧
    1 / (1 + √(n:ℝ) * |log (T/(2*π*n))|) ≤ 2*T^(5/8:ℝ)*D T n := by
  have ht0 : 0 < T := by linarith
  have hnT : (n:ℝ) ≤ T := by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]
  have hrt : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left (wle T n) (show 0 ≤ 2*T^(5/8:ℝ) by positivity)
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have hb : (1:ℝ) ≤ 2*T^(5/8:ℝ)*D T 0 := by
      refine le_trans (wrap ht (0:ℤ) ?_ ?_) (by simpa using he)
      · norm_num; linarith
      · norm_num; linarith
    norm_num [Real.zero_rpow] at *
    exact ⟨by linarith, hb⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  constructor
  · refine le_trans (wrap ht (-(n:ℤ)) ?_ ?_) he
    · push_cast
      exact abs_le.mpr (by constructor <;> linarith)
    · push_cast
      rw [Real.rpow_neg hn0.le, ← sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hs := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnT) (Real.sqrt_nonneg (n:ℝ))
      rw [Real.mul_self_sqrt hn0.le] at hs
      rw [abs_of_nonpos (by linarith : -(n:ℝ)+1/2 ≤ 0)]
      linarith
  · let x := T/(2*π)
    have hx : 0 < x := by unfold x; positivity
    have hxt : x ≤ T/2 := by
      unfold x
      rw [div_le_iff₀ (by positivity : 0 < 2*π)]
      nlinarith [Real.pi_gt_three]
    let j : ℤ := if x ≤ 2*n then ⌊x⌋ - n else -(n:ℤ)
    have hej : W j ≤ D T n := by
      dsimp [j]
      split
      · exact le_add_of_nonneg_left (wp _)
      · exact wle T n
    have hj : (j:ℝ) = if x ≤ 2*n then (⌊x⌋:ℝ) - n else -(n:ℝ) := by
      unfold j; split <;> push_cast <;> rfl
    obtain ⟨ha,hb⟩ := resonance ht hn0 hnT hx hxt hn1
    refine le_trans (wrap ht j ?_ ?_) (mul_le_mul_of_nonneg_left hej (by positivity))
    · rw [hj]; exact ha
    · rw [hj, ← div_div, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      exact hb

lemma logT {T : ℝ} (ht : 8 ≤ T) : 1 ≤ log T := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2*2) (by linarith : 2*2 ≤ T)
  rw [Real.log_mul (by norm_num) (by norm_num)] at hh
  linarith [Real.log_two_gt_d9]

lemma slow (k m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 8 ≤ T → ∀ n : ℕ, π*n ≤ T →
    (1+log n)^k * (2+log n)^m ≤ B*T^(1/8:ℝ) := by
  obtain ⟨A,hA,h⟩ := logpow_le (k+m)
  refine ⟨2^m*(1+A),by positivity,?_⟩
  intro T ht n hn
  have ht1 : 1 ≤ T := by linarith
  have htp : 0 < T := by linarith
  have hT := Real.one_le_rpow ht1 (by norm_num : (0:ℝ) ≤ 1/8)
  have hl := Real.log_natCast_nonneg n
  have hnT : (n:ℝ) ≤ T := by nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n]
  have hB : (1+log n)^(k+m) ≤ (1+A)*T^(1/8:ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl|hn0
    · simp only [Nat.cast_zero, Real.log_zero, add_zero, one_pow]
      nlinarith
    · exact (h n hn0).trans (mul_le_mul (by linarith)
        (Real.rpow_le_rpow (by positivity) hnT (by norm_num)) (by positivity) (by positivity))
  calc
    _ ≤ (1+log n)^k * (2*(1+log n))^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity)
    _ = 2^m * (1+log n)^(k+m) := by rw [pow_add, mul_pow]; ring
    _ ≤ _ := by rw [mul_assoc (2^m:ℝ) (1+A)]; exact mul_le_mul_of_nonneg_left hB (by positivity)

lemma tail (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, ∀ n : ℕ,
    (1+log n)^k * (n:ℝ)^(-(5/4):ℝ) ≤ A * D T n := by
  obtain ⟨A,hA,h⟩ := logpow_le k
  refine ⟨A,hA,?_⟩
  intro T n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have := dp T 0
    rw [Nat.cast_zero, Real.zero_rpow (by norm_num : (-(5/4):ℝ) ≠ 0), mul_zero]
    positivity
  have hn0 : (0:ℝ) < n := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (A * (n:ℝ)^(1/8:ℝ)) * (n:ℝ)^(-(5/4):ℝ) :=
      mul_le_mul_of_nonneg_right (h n hn) (by positivity)
    _ = A * (1 / (n:ℝ)^(9/8:ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hn0,show (1/8+ -(5/4):ℝ) = -(9/8) by norm_num,
        Real.rpow_neg hn0.le, one_div]
    _ ≤ A * W (-(n:ℤ)) := by
      apply mul_le_mul_of_nonneg_left _ hA
      unfold W
      apply one_div_le_one_div_of_le (by have := hd (-(n:ℤ)); positivity)
      apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
      push_cast
      exact abs_le.mpr (by constructor <;> linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left (wle T n) hA

lemma boundSeries (T : ℝ) :
    Summable (D T) ∧ ∑' n, D T n ≤ 2 * ∑' j, W j := by
  have h : Summable W := (Real.summable_one_div_int_add_rpow (1/2) (9/8)).mpr (by norm_num)
  have gen (f : ℕ → ℤ) (hi : Function.Injective f) :
      Summable (fun n => W (f n)) ∧ ∑' n, W (f n) ≤ ∑' j, W j := by
    have hc := h.comp_injective hi
    exact ⟨hc, Summable.tsum_le_tsum_of_inj f hi (fun j _ => wp j) (fun _ => le_rfl) hc h⟩
  obtain ⟨h₁,b₁⟩ := gen (fun n => -(n:ℤ)) (by intro a b h; simp at h; exact h)
  obtain ⟨h₂,b₂⟩ := gen (fun n => ⌊T/(2*π)⌋ - (n:ℤ)) (by intro a b h; simp at h; exact h)
  refine ⟨h₁.add h₂, ?_⟩
  unfold D
  rw [h₁.tsum_add h₂]
  linarith

def cut (m : ℕ) (T : ℝ) (n : ℕ) :=
  if π*n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + log n) ^ (m + 1) +
      (2 + log n) ^ m / (1 + √(n:ℝ) * |log (T / (2 * π * n))|) else 0

def term (k m : ℕ) (T : ℝ) (n : ℕ) :=
  (1 + log n)^k * ((n:ℝ)^(-(5/4):ℝ) * T^(3/4:ℝ) * (2+log T)^m + cut m T n)

lemma error (k m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 8 ≤ T → ∀ n : ℕ,
    (1+log n)^k * cut m T n ≤ C * T^(3/4:ℝ) * D T n := by
  obtain ⟨B,hB,b⟩ := slow k (m+1)
  obtain ⟨A,hA,a⟩ := slow k m
  refine ⟨2*(B+A),by positivity,?_⟩
  intro T ht n
  have ht0 : 0 < T := by linarith
  have hd0 := dp T n
  have hl := log_natCast_nonneg n
  unfold cut
  split_ifs with h
  · obtain ⟨h₁,h₂⟩ := kernels ht n h
    calc
      _ = ((1+log n)^k * (2+log n)^(m+1)) * (n:ℝ)^(-(1/2):ℝ) +
          ((1+log n)^k * (2+log n)^m) * (1 / (1 + √(n:ℝ) * |log (T/(2*π*n))|)) := by ring
      _ ≤ B*T^(1/8:ℝ) * (2*T^(5/8:ℝ)*D T n) + A*T^(1/8:ℝ) * (2*T^(5/8:ℝ)*D T n) :=
        add_le_add (mul_le_mul (b T ht n h) h₁ (by positivity) (by positivity))
          (mul_le_mul (a T ht n h) h₂ (by positivity) (by positivity))
      _ = _ := by
        rw [show (3/4:ℝ) = 1/8 + 5/8 by norm_num,Real.rpow_add ht0]
        ring
  · rw [mul_zero]; positivity

lemma full (k m : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →
    Summable (term k m T) ∧ ∑' n, term k m T n ≤ C * (T^(3/4:ℝ) * log T ^ m) := by
  obtain ⟨A,hA,a⟩ := tail k
  obtain ⟨B,hB,b⟩ := error k m
  refine ⟨(A * 3^m + B) * (2 * ∑' j, W j), ?_⟩
  intro T ht
  have ht0 : 0 < T := by linarith
  have ht1 := logT ht
  have ht2 : 0 ≤ log T := by linarith
  have he : (2 + log T)^m ≤ 3^m * log T^m := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  let M := (A * 3^m + B) * (T^(3/4:ℝ) * log T ^ m)
  have hm : 0 ≤ M := by unfold M; positivity
  have hnon (n : ℕ) : 0 ≤ term k m T n := by
    have := log_natCast_nonneg n
    unfold term cut
    split <;> positivity
  have hle (n : ℕ) : term k m T n ≤ M * D T n := by
    have := dp T n
    have h₁ := mul_le_mul
      (mul_le_mul_of_nonneg_right (a T n) (show 0 ≤ T^(3/4:ℝ) by positivity))
      he (by positivity) (by positivity)
    have h₂ := le_mul_of_one_le_right
      (show 0 ≤ B * T^(3/4:ℝ) * D T n by positivity) (one_le_pow₀ ht1 (n := m))
    unfold term M
    rw [mul_add]
    calc
      _ ≤ A * D T n * T^(3/4:ℝ) * (3^m * log T^m) +
          B * T^(3/4:ℝ) * D T n * log T^m := by
        apply add_le_add _ ((b T ht n).trans h₂)
        convert h₁ using 1
        ring
      _ = _ := by ring
  obtain ⟨hs,hbound⟩ := boundSeries T
  have hsum := Summable.of_nonneg_of_le hnon hle (hs.mul_left M)
  refine ⟨hsum, (hsum.tsum_le_tsum hle (hs.mul_left M)).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hbound hm).trans ?_
  unfold M
  exact le_of_eq (by ring)

end
end MomentBound

theorem OMA.solution : OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1.H3 := by
  exact MomentBound.full
