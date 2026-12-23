import OMAStatements.S_mo_292417

open OMA.S_mo_292417
open Finset

namespace OMA.P_mo_292417

lemma logpositive (d : ℕ) : 0 < Real.log ((d + 3 : ℕ) : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < d + 3 by omega)

lemma kp (d : ℕ) : 0 < kernel d := inv_pos.mpr (logpositive d)

lemma km {i j : ℕ} (h : i ≤ j) : kernel j ≤ kernel i := by
  apply (inv_le_inv₀ (logpositive j) (logpositive i)).2
  apply (Real.log_le_log_iff (by positivity) (by positivity)).2
  exact_mod_cast (show i + 3 ≤ j + 3 by omega)

lemma weq (j : ℕ) :
    weight j = (1 - ∑ i ∈ range j, weight i * kernel (j-i)) / kernel 0 := by
  rw [weight, Fin.sum_univ_eq_sum_range (fun i => weight i * kernel (j-i))]

lemma conv (j : ℕ) : ∑ i ∈ range (j+1), weight i * kernel (j-i) = 1 := by
  rw [sum_range_succ, Nat.sub_self, weq j, div_mul_cancel₀ _ (kp 0).ne']
  ring

lemma wnonneg (j : ℕ) : 0 ≤ weight j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [weq]
    apply div_nonneg (sub_nonneg.mpr ?_) (kp 0).le
    cases j with
    | zero => simp
    | succ j =>
      rw [← conv j]
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left (km (by omega)) (ih i (by simpa using hi))

lemma spos (L : ℕ) (h : 0 < L) : 0 < ∑ i ∈ range L, weight i := by
  have w0 : 0 < weight 0 := by rw [weq]; simp [div_pos, kp]
  exact lt_of_lt_of_le w0 (single_le_sum (fun i _ => wnonneg i) (by simp; omega))

lemma trunc (L k : ℕ) (h : k < L) :
    ∑ i ∈ range L, weight i * (if i ≤ k then kernel (k-i) else 0) = 1 := by
  rw [← conv k]
  calc
    _ = ∑ i ∈ range (k+1), weight i * (if i ≤ k then kernel (k-i) else 0) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi hn
      simp only [mem_range] at hn
      simp [show ¬ i ≤ k by omega]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      simp [show i ≤ k by simpa using hi]

lemma trunc_le (L k : ℕ) :
    ∑ i ∈ range L, weight i * (if i ≤ k then kernel (k-i) else 0) ≤ 1 := by
  by_cases h : k < L
  · rw [trunc L k h]
  · rw [← conv k]
    calc
      _ = ∑ i ∈ range L, weight i * kernel (k-i) := by
        apply sum_congr rfl
        intro i hi
        simp only [mem_range] at hi
        simp [show i ≤ k by omega]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _ => mul_nonneg (wnonneg i) (kp _).le)

def mix (L : ℕ) (p : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range L, if n = p i then c i else 0

lemma mix_eval (L : ℕ) (p : ℕ → ℕ) (c : ℕ → ℝ) (s : Finset ℕ)
    (hp : ∀ i ∈ range L, p i ∈ s) (f : ℕ → ℝ) :
    ∑ n ∈ s, mix L p c n * f n = ∑ i ∈ range L, c i * f (p i) := by
  simp only [mix, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp [ite_mul, hp i hi]

lemma mix_dist (L : ℕ) (p : ℕ → ℕ) (c : ℕ → ℝ) (s : Finset ℕ)
    (hp : ∀ i ∈ range L, p i ∈ s) (hc : ∀ i ∈ range L, 0 ≤ c i)
    (hs : ∑ i ∈ range L, c i = 1) : distribution s (mix L p c) := by
  refine ⟨?_, ?_⟩
  · intro n hn
    exact sum_nonneg (fun i hi => by split <;> simp [hc i hi])
  · simpa using (mix_eval L p c s hp (fun _ => 1)).trans (by simpa using hs)

lemma pn (n m : ℕ) : 0 ≤ payoff n m := by
  unfold payoff
  split <;> first | exact (kp _).le | exact le_rfl

end OMA.P_mo_292417

open OMA.P_mo_292417

theorem OMA.solution : type_of% @OMA.S_mo_292417.main := by
  intro a b hab
  by_cases ha : 3 ≤ a
  · rw [if_pos ha]
    let L := b-a
    let S := ∑ i ∈ range L, weight i
    have hS : 0 < S := spos L (by dsimp [L]; omega)
    let c : ℕ → ℝ := fun i => weight i / S
    have hc : ∀ i ∈ range L, 0 ≤ c i := fun i _ => div_nonneg (wnonneg i) hS.le
    have hs : ∑ i ∈ range L, c i = 1 := by
      simp only [c, ← sum_div]
      exact div_self hS.ne'
    let p : ℕ → ℕ := fun i => a-2+i
    let r : ℕ → ℕ := fun i => b-i
    have hp : ∀ i ∈ range L, p i ∈ Icc 1 b := by
      intro i hi
      simp only [mem_range, L] at hi
      simp only [mem_Icc, p]
      omega
    have hr : ∀ i ∈ range L, r i ∈ Icc (a+1) b := by
      intro i hi
      simp only [mem_range, L] at hi
      simp only [mem_Icc, r]
      omega
    change IsGreatest (mixedGuaranteed a b) S⁻¹
    constructor
    · refine ⟨mix L p c, mix_dist L p c _ hp hc hs, ?_⟩
      intro q hq
      have eqm (m : ℕ) (hm : m ∈ Icc (a+1) b) :
          ∑ n ∈ Icc 1 b, mix L p c n * payoff n m = S⁻¹ := by
        simp only [mem_Icc] at hm
        rw [mix_eval L p c _ hp]
        have ht (i : ℕ) : payoff (p i) m =
            if i ≤ m-(a+1) then kernel (m-(a+1)-i) else 0 := by
          unfold payoff p
          split <;> split <;> first | congr 1 <;> omega | rfl | omega
        simp_rw [ht, c, div_eq_mul_inv, mul_comm (weight _) S⁻¹, mul_assoc, ← mul_sum]
        rw [trunc L (m-(a+1)) (by dsimp [L]; omega), mul_one]
      calc
        S⁻¹ = ∑ m ∈ Icc (a+1) b, q m * S⁻¹ := by rw [← sum_mul, hq.2, one_mul]
        _ = ∑ m ∈ Icc (a+1) b, q m * ∑ n ∈ Icc 1 b, mix L p c n * payoff n m :=
          sum_congr rfl (fun m hm => congrArg (q m * ·) (eqm m hm).symm)
        _ ≤ _ := le_rfl
    · intro v hv
      obtain ⟨w, hw, hwv⟩ := hv
      have hq := mix_dist L r c _ hr hc hs
      refine le_trans (hwv _ hq) ?_
      rw [mix_eval L r c _ hr]
      simp_rw [mul_sum]
      rw [sum_comm]
      simp_rw [← mul_assoc, mul_comm (c _) (w _), mul_assoc, ← mul_sum]
      have col (n : ℕ) : ∑ i ∈ range L, c i * payoff n (r i) ≤ S⁻¹ := by
        by_cases hn : n+3 ≤ b
        · have ht (i : ℕ) : payoff n (r i) =
              if i ≤ b-(n+3) then kernel (b-(n+3)-i) else 0 := by
            unfold payoff r
            split <;> split <;> first | congr 1 <;> omega | rfl | omega
          simp_rw [ht, c, div_eq_mul_inv, mul_comm (weight _) S⁻¹, mul_assoc, ← mul_sum]
          simpa using mul_le_mul_of_nonneg_left (trunc_le L (b-(n+3))) (inv_nonneg.mpr hS.le)
        · simp [payoff, r, show ∀ i : ℕ, ¬ n+3 ≤ b-i by intro i; omega, inv_nonneg.mpr hS.le]
      calc
        _ ≤ ∑ n ∈ Icc 1 b, w n * S⁻¹ :=
          sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left (col n) (hw.1 n hn))
        _ = S⁻¹ := by rw [← sum_mul, hw.2, one_mul]
  · rw [if_neg ha]
    constructor
    · have hp : ∀ i ∈ range 1, (1 : ℕ) ∈ Icc 1 b := by
        intro i hi
        simp; omega
      have hd := mix_dist 1 (fun _ => 1) (fun _ => 1) _ hp (by simp) (by simp)
      exact ⟨_, hd, fun q hq => sum_nonneg (fun m hm =>
        mul_nonneg (hq.1 m hm) (sum_nonneg (fun n hn => mul_nonneg (hd.1 n hn) (pn n m))))⟩
    · intro v hv
      obtain ⟨w, hw, hwv⟩ := hv
      have hp : ∀ i ∈ range 1, a+1 ∈ Icc (a+1) b := by simp; omega
      have hd := mix_dist 1 (fun _ => a+1) (fun _ => 1) _ hp (by simp) (by simp)
      have hh := hwv _ hd
      rw [mix_eval 1 _ _ _ hp] at hh
      simp at hh
      refine hh.trans_eq ?_
      apply sum_eq_zero
      intro n hn
      simp only [mem_Icc] at hn
      simp [payoff, show ¬ n+3 ≤ a+1 by omega]
