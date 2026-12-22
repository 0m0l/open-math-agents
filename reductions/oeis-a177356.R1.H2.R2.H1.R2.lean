import OMAReductions.R_oeis_a177356_R1_H2_R2

-- Credit: @Schnuffel356
namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R2
open OMA.S_oeis_a177356

-- The digits need not be greedy. Every integral suffix value is at
-- most one above the current modulus, by the geometric tail estimate.
lemma tail_bound (b : ℕ) (hb : 3 ≤ b) (k n e : ℕ) (he : e ≤ 1)
    (d : ℕ → ℕ) (hd : ∀ i < k, d i < b) :
    (∑ i ∈ Finset.range k, (n+i+1)*d i*b^(k-1-i)) + e < (n+2)*b^k := by
  induction k generalizing n d with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_succ]
    have sums : (∑ i ∈ Finset.range k, (n+(i+1)+1)*d (i+1)*b^(k+1-1-(i+1))) =
        ∑ i ∈ Finset.range k, (n+1+i+1)*d (i+1)*b^(k-1-i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show n+(i+1)+1 = n+1+i+1 by omega, show k+1-1-(i+1) = k-1-i by omega]
    rw [sums, show k+1-1-0 = k by omega, Nat.add_zero n]
    have h := ih (n+1) (fun i => d (i+1)) (fun i hi => hd _ (by omega))
    have hq : (n+1)*d 0 + (n+1+2) ≤ (n+2)*b := by
      nlinarith [Nat.mul_le_mul_left (n+1) (show d 0 + 1 ≤ b from hd 0 (by omega))]
    have hm := Nat.mul_le_mul_right (b^k) hq
    rw [Nat.add_mul, Nat.mul_right_comm (n+2) b] at hm
    rw [← Nat.mul_assoc (n+2) (b^k) b]
    omega

lemma strip (b : ℕ) (hb : 3 ≤ b) (k n s e : ℕ) (he : e ≤ 1)
    (d : ℕ → ℕ) (hd : ∀ i < k, d i < b)
    (h : s*b^k = (∑ i ∈ Finset.range k, (n+i+1)*d i*b^(k-1-i)) + e) :
    ∃ m ≤ k, rumorSeq b n s m ≤ 1 := by
  induction k generalizing n s d with
  | zero =>
    simp at h
    exact ⟨0, le_rfl, by simpa [rumorSeq, h] using he⟩
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_succ', ← Nat.mul_assoc, Nat.mul_comm s b] at h
    have sums : (∑ i ∈ Finset.range k, (n+(i+1)+1)*d (i+1)*b^(k+1-1-(i+1))) =
        ∑ i ∈ Finset.range k, (n+1+i+1)*d (i+1)*b^(k-1-i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show n+(i+1)+1 = n+1+i+1 by omega, show k+1-1-(i+1) = k-1-i by omega]
    rw [sums, show k+1-1-0 = k by omega, Nat.add_zero n] at h
    have hd' : ∀ i < k, d (i+1) < b := fun i hi => hd _ (by omega)
    have ht := tail_bound b hb k (n+1) e he (fun i => d (i+1)) hd'
    have hp : 0 < b^k := by positivity
    have hq : (n+1)*d 0 ≤ b*s :=
      le_of_mul_le_mul_right (by omega : (n+1)*d 0*b^k ≤ b*s*b^k) hp
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
    rw [hr, Nat.add_mul] at h
    have htail : r*b^k = (∑ i ∈ Finset.range k, (n+1+i+1)*d (i+1)*b^(k-1-i)) + e := by
      omega
    have hr' : r < n+1+2 := lt_of_mul_lt_mul_right (by omega : r*b^k < (n+1+2)*b^k) hp.le
    have step : rumorSeq b n s 1 = r % (n+1) := by
      change b*s % (1+n) = _
      rw [hr, Nat.add_comm 1 n, Nat.add_comm ((n+1)*d 0) r, Nat.add_mul_mod_self_left]
    by_cases hlt : r < n+1
    · rw [Nat.mod_eq_of_lt hlt] at step
      obtain ⟨m, hm, hz⟩ := ih (n+1) r (fun i => d (i+1)) hd' htail
      have shift (j : ℕ) : rumorSeq b n s (j+1) = rumorSeq b (n+1) r j := by
        induction j with
        | zero => exact step
        | succ j ihj =>
          rw [rumorSeq, ihj, rumorSeq, show j+1+1+n = j+1+(n+1) by omega]
      exact ⟨m+1, by omega, by rwa [shift]⟩
    · refine ⟨1, by omega, ?_⟩
      rw [step, Nat.mod_eq_sub_mod (by omega : n+1 ≤ r)]
      exact (Nat.mod_le _ _).trans (by omega)

-- Static bounded-digit approximation. No prefix constraints or
-- recurrence appear here, and an undershoot by one is allowed.
def H1 : Prop :=
  ∀ (b p s : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ b^(p+1) →
    0 < s → s ≤ b^(p+1) → b ∣ s →
    ∃ (k e : ℕ) (d : ℕ → ℕ), e ≤ 1 ∧ (∀ i < k, d i < b) ∧
      s*b^k = (∑ i ∈ Finset.range k, (b^(p+1)+i+1)*d i*b^(k-1-i)) + e

-- Only unit seeds at moduli coprime to the base need separate treatment.
def H2 : Prop :=
  ∀ (b n : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ n → Nat.Coprime b n →
    ∃ m : ℕ, rumorSeq b n 1 m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2.H1 := by
  intro h₁ h₂ b n s hb hb' hn hs hsn
  obtain ⟨p,hp⟩ : ∃ p : ℕ, n < b^(p+1) := by
    refine ⟨n, ?_⟩
    have grow (u : ℕ) : u < b^(u+1) := by
      induction u with
      | zero => simp; omega
      | succ u ih =>
        rw [pow_succ b (u+1)]
        nlinarith
    exact grow n
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ b^(p+1) from hp)
  have heq : j+1+n = b^(p+1) := by omega
  let t := rumorSeq b n s (j+1)
  have ht : t < b^(p+1) := by
    change b * rumorSeq b n s j % (j+1+n) < _
    rw [heq]
    exact Nat.mod_lt _ (by omega)
  have hdiv : b ∣ t := by
    change b ∣ b * rumorSeq b n s j % (j+1+n)
    rw [heq, pow_succ]
    exact (Nat.dvd_mod_iff (dvd_mul_left b (b^p))).mpr (dvd_mul_right _ _)
  by_cases ht0 : t = 0
  · exact ⟨j+1,ht0⟩
  obtain ⟨k,e,d,he,hd,hw⟩ := h₁ b p t hb hb' (by omega) (by omega) ht.le hdiv
  obtain ⟨m,_,hm⟩ := strip b hb k (b^(p+1)) t e he d hd hw
  have shift (i : ℕ) : rumorSeq b n s (j+1+i) = rumorSeq b (b^(p+1)) t i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq,
        show j+1+i+1+n = i+1+b^(p+1) by omega]
  have small : ∃ j, rumorSeq b n s (j+1) ≤ 1 :=
    ⟨j+m, by rw [show j+m+1 = j+1+m by omega, shift]; exact hm⟩
  obtain ⟨j,hj⟩ := small
  by_cases hz : rumorSeq b n s (j+1) = 0
  · exact ⟨_,hz⟩
  have hu : rumorSeq b n s (j+1) = 1 := by omega
  have hc : Nat.Coprime b (j+1+n) := by
    apply Nat.eq_one_of_dvd_one
    conv_rhs => rw [← hu, rumorSeq]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right b (j+1+n))).mpr
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  obtain ⟨m,hm⟩ := h₂ b (j+1+n) hb hb' (by omega) hc
  have shift (i : ℕ) : rumorSeq b n s (j+1+i) = rumorSeq b (j+1+n) 1 i := by
    induction i with
    | zero => exact hu
    | succ i ih =>
      rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq,
        show j+1+i+1+n = i+1+(j+1+n) by omega]
  exact ⟨j+1+m, by rwa [shift]⟩

end OMA.R_oeis_a177356_R1_H2_R2_H1_R2

