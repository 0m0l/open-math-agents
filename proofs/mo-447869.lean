import OMAStatements.S_mo_447869
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447869.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k D hD hpos
    have h1 : (-1 : ℤ) ^ k * (D.natAbs : ℤ) = D := by
      rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] at hpos ⊢ <;> omega
    refine ⟨h1, fun m => ?_⟩
    have h2 : (-1 : ℤ) ^ k * ((m ^ 2 * D.natAbs : ℕ) : ℤ) = (m:ℤ)^2 * D := by
      push_cast
      rw [← Int.natCast_natAbs]
      linear_combination (m:ℤ)^2 * h1
    rw [h2]
    rcases Int.even_or_odd' (m:ℤ) with ⟨t, ht | ht⟩
    · left
      rw [ht, show (2*t)^2 * D = 4 * (t^2*D) by ring]
      omega
    · rw [ht, show (2*t+1)^2 * D = 4 * ((t^2+t)*D) + D by ring]
      omega
  · intro k D χ a h
    simp [OMA.S_mo_447869.shimuraCoeff, h]
  · intro n d D h
    rw [Nat.div_pow h, Nat.div_mul_right_comm (pow_dvd_pow_of_dvd h 2)]
  · intro k D χ a s h1 h2
    have e : OMA.S_mo_447869.shimuraCoeff k D χ a =
        LSeries.convolution (fun d : ℕ ↦ χ d * (d : ℂ) ^ (k - 1)) (OMA.S_mo_447869.sqMulCoeff D a) := by
      funext n
      rw [LSeries.convolution_def]
      simp only [OMA.S_mo_447869.shimuraCoeff, OMA.S_mo_447869.sqMulCoeff]
      rw [Nat.sum_divisorsAntidiagonal (fun x y => χ x * (x:ℂ)^(k-1) * a (y^2 * D.natAbs))]
    rw [e, LSeries_convolution' h1 h2]
    congr 1
    unfold LSeries
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with hn | hn
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_sub _ _ (Nat.cast_ne_zero.2 hn), Complex.cpow_natCast]
      have : (n:ℂ)^(k-1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hn)
      field_simp
  · intro k p D χ a lam hk hp h1 h2 e1 e2 b
    have b1 : b 1 = a D.natAbs := by simp [b, OMA.S_mo_447869.shimuraCoeff, h1]
    have bp : b p = lam * b 1 := by
      rw [b1, ← e1]
      simp [b, OMA.S_mo_447869.shimuraCoeff, hp.sum_divisors, Nat.div_self hp.pos, h1]
      ring
    refine ⟨bp, ?_⟩
    have bpp : b (p^2) = a (p^4 * D.natAbs) + χ p * (p:ℂ)^(k-1) * a (p^2 * D.natAbs)
        + χ (p^2) * ((p:ℂ)^2)^(k-1) * a D.natAbs := by
      simp only [b, OMA.S_mo_447869.shimuraCoeff]
      rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have q1 : p^2 / p = p := by rw [pow_two, Nat.mul_div_cancel _ hp.pos]
      have q2 : p^2 / p^2 = 1 := Nat.div_self (pow_pos hp.pos 2)
      simp [q1, q2, h1, ← pow_mul]
    rw [bpp, bp, b1, h2]
    have hpow : (p:ℂ)^(2*k-1) = (p:ℂ)^(k-1) * (p:ℂ)^(k-1) * p := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hpow2 : ((p:ℂ)^2)^(k-1) = (p:ℂ)^(k-1) * (p:ℂ)^(k-1) := by
      rw [← pow_mul, two_mul, pow_add]
    rw [hpow] at e2 ⊢
    rw [hpow2]
    linear_combination e2 + (lam + χ p * (p:ℂ)^(k-1)) * e1
  · intro ι Δ _ aD c L hc h
    have key : ∀ D, Function.Bijective (fun (v : ι → ℂ) i ↦ aD D i * v i) ↔ ∀ i, L D i ≠ 0 := by
      intro D
      have hz : ∀ i, aD D i ≠ 0 ↔ L D i ≠ 0 := by
        intro i
        rw [not_iff_not]
        constructor
        · intro h0
          have := h D i
          rw [h0] at this
          simp at this
          rcases this with h3 | h3
          · exact absurd h3 (hc D i).ne'
          · exact h3
        · intro h0
          have := h D i
          rw [h0, mul_zero] at this
          simpa using this
      simp only [← hz]
      constructor
      · intro hb i h0
        classical
        obtain ⟨v, hv⟩ := hb.2 (Pi.single i 1)
        have := congrFun hv i
        simp [h0] at this
      · intro ha
        refine ⟨fun v w hvw => ?_, fun w => ⟨fun i => w i / aD D i, ?_⟩⟩
        · funext i
          exact mul_left_cancel₀ (ha i) (congrFun hvw i)
        · funext i
          exact mul_div_cancel₀ _ (ha i)
    exact ⟨key, forall_congr' key⟩
