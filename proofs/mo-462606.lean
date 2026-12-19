import OMAStatements.S_mo_462606

open OMA.S_mo_462606

namespace OMA.P_mo_462606

lemma normlog (t : ℝ) (ht : 0 ≤ t) (hq : t^2 ≤ 2) :
    (t * Real.log t)^2 ≤ 1 := by
  rcases eq_or_lt_of_le ht with h | h
  · simp [← h]
  have hl := mul_le_mul_of_nonneg_left (Real.neg_inv_le_log ht) ht
  rw [mul_neg, mul_inv_cancel₀ h.ne'] at hl
  have hu : t * Real.log t ≤ 1 := by
    by_cases he : t ≤ 1
    · have := mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos ht he)
      linarith
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) ht
      nlinarith
  simpa only [one_pow] using sq_le_sq' hl hu

lemma local_bound (g : Bool → ℝ) (hg : ∀ b, 0 ≤ g b) :
    squaredLogSum g ≤ ∑ b, g b ^ 2 := by
  let N := probabilityNorm g
  have hs : 0 ≤ ∑ b, g b^2 := Finset.sum_nonneg (fun b _ => sq_nonneg (g b))
  have hn : N^2 = (∑ b, g b^2)/2 := by
    simp only [N, probabilityNorm, Fintype.card_bool, Nat.cast_ofNat]
    exact Real.sq_sqrt (by positivity)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hb (b : Bool) : (g b * Real.log (g b / N))^2 ≤ N^2 := by
    by_cases hz : g b = 0
    · simp [hz, sq_nonneg]
    have hsingle : g b^2 ≤ ∑ b, g b^2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg (g c)) (Finset.mem_univ b)
    have hNp : 0 < N := by
      by_contra h
      have hzero : N = 0 := le_antisymm (le_of_not_gt h) hN
      have hpos : 0 < g b^2 := sq_pos_of_ne_zero hz
      nlinarith
    have hq : (g b / N)^2 ≤ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity : 0 < N^2)]
      linarith
    have hh := normlog (g b / N) (div_nonneg (hg b) hN) hq
    have hm : N * (g b / N) = g b := by field_simp
    calc
      _ = N^2 * ((g b / N) * Real.log (g b / N))^2 := by
        rw [← mul_pow, ← mul_assoc, hm]
      _ ≤ N^2 * 1 := mul_le_mul_of_nonneg_left hh (sq_nonneg N)
      _ = N^2 := mul_one _
  calc
    squaredLogSum g ≤ ∑ _ : Bool, N^2 := Finset.sum_le_sum (fun b _ => hb b)
    _ = ∑ b, g b^2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
        Nat.cast_ofNat]
      linarith

end OMA.P_mo_462606

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_462606.main := by
  classical
  refine ⟨64, fun _ => LinearMap.id, ?_, ?_⟩
  · intro i g hg
    simpa only [LinearMap.id_apply, pow_two] using OMA.P_mo_462606.local_bound g hg
  let z : Fin 64 → Bool := fun _ => false
  let K : ℝ := 2^64
  let f : (Fin 64 → Bool) → ℝ := fun x => if x = z then K else 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hfz : f z = K := by simp [f]
  have hf : ∀ x, 0 < f x := by
    intro x
    dsimp [f]
    split <;> positivity
  refine ⟨f, hf, ?_⟩
  have hc : (Fintype.card (Fin 64 → Bool) : ℝ) = K := by
    norm_num [Fintype.card_fun, K]
  let S : ℝ := ∑ x, f x^2
  have hS : S ≤ K^2 + K := by
    calc
      S ≤ ∑ x : Fin 64 → Bool, ((if x = z then K^2 else 0) + 1) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases h : x = z <;> simp [f, h]
      _ = K^2 + K := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one, hc]
  have hSpos : 0 < S := by
    have hh : f z ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun x => f x^2) (fun x _ => sq_nonneg (f x)) (Finset.mem_univ z)
    rw [hfz] at hh
    exact lt_of_lt_of_le (by positivity) hh
  let N := probabilityNorm f
  have hNp : 0 < N := by
    change 0 < Real.sqrt (S / (Fintype.card (Fin 64 → Bool) : ℝ))
    rw [hc, Real.sqrt_pos]
    positivity
  have hN : N ≤ (2:ℝ)^33 := by
    change Real.sqrt (S / (Fintype.card (Fin 64 → Bool) : ℝ)) ≤ _
    rw [hc, Real.sqrt_le_iff]
    constructor
    · positivity
    · rw [div_le_iff₀ hK]
      dsimp [K] at hS ⊢
      norm_num at hS ⊢
      linarith
  have hr : (2:ℝ)^31 ≤ K / N := by
    rw [le_div_iff₀ hNp]
    calc
      _ ≤ (2:ℝ)^31 * 2^33 := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = K := by norm_num [K]
  have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hlog : 15 ≤ Real.log (K/N) := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < 2^31) hr
    rw [Real.log_pow] at hh
    norm_num at hh
    linarith
  have hterm : (K * 15)^2 ≤ squaredLogSum f := by
    calc
      _ ≤ (K * Real.log (K/N))^2 := by
        apply sq_le_sq'
        · have := mul_nonneg hK.le (show 0 ≤ Real.log (K/N) by linarith)
          have := mul_nonneg hK.le (show (0:ℝ) ≤ 15 by norm_num)
          linarith
        · exact mul_le_mul_of_nonneg_left hlog hK.le
      _ ≤ squaredLogSum f := by
        unfold squaredLogSum
        rw [← hfz]
        exact Finset.single_le_sum (f := fun x => (f x * Real.log (f x / N))^2)
          (fun x _ => sq_nonneg _) (Finset.mem_univ z)
  have hact (x : Fin 64 → Bool) (i : Fin 64) :
      coordinateAction (LinearMap.id : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) i f x = f x := by
    simp [coordinateAction, Function.update_self]
  calc
    (∑ x, f x * ∑ i : Fin 64, coordinateAction LinearMap.id i f x)
        = 64 * S := by
      simp only [hact, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, S, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ < (K * 15)^2 := by
      dsimp [K] at hS ⊢
      norm_num at hS ⊢
      linarith
    _ ≤ squaredLogSum f := hterm
