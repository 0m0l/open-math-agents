import OMAStatements.S_oeis_a005243

/-!
Quantitative omission for Hofstadter's consecutive-sum sequence.
For every K there is a missing integer between K+1 and 8*(K+2)^4.
The infinitude assertion is a known theorem of Quanyu Tang, Journal of Integer
Sequences 29 (2026), Article 26.6.1. This proof works directly with the
set-based definition in the OEIS statement.
-/

namespace OMA.HofstadterOmissions

open Finset Classical

private theorem double_prefix (y : ℕ) :
    (∑ i ∈ range (y + 1), i) * 2 = y * (y + 1) := by
  simpa [Nat.mul_comm] using sum_range_id_mul_two (y + 1)

private theorem double_block (x y : ℕ) (_hx : 0 < x) (hxy : x ≤ y) :
    (∑ i ∈ Icc x y, i) * 2 = (y - x + 1) * (x + y) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    show x+b+1-x = b+1 by omega, show x+b-x = b by omega, sum_add_distrib]
  simp only [sum_const, card_range, Nat.nsmul_eq_mul]
  nlinarith [double_prefix b]

private theorem block_ne_pow (x y e : ℕ) (hx : 0 < x) (hxy : x < y) :
    (∑ i ∈ Icc x y, i) ≠ 2^e := by
  intro h
  have hfac := double_block x y hx hxy.le
  rw [h, ← pow_succ] at hfac
  have odd_factor {d : ℕ} (hd : Odd d) (hdiv : d ∣ 2^(e+1)) : d = 1 :=
    ((Nat.coprime_two_right.mpr hd).pow_right _).eq_one_of_dvd hdiv
  have hpar : Odd (y-x+1) ∨ Odd (x+y) := by
    simp only [Nat.odd_iff]
    omega
  rcases hpar with hl | hr
  · have := odd_factor hl (hfac ▸ Nat.dvd_mul_right (y-x+1) (x+y))
    omega
  · have := odd_factor hr (hfac ▸ Nat.dvd_mul_left (x+y) (y-x+1))
    omega

/-- An explicit upper bound for the next omitted positive integer. -/
theorem missing_in_interval {S : Set ℕ}
    (gen : ∀ m ∈ S, 2 < m → ∃ x y : ℕ, x < y ∧ y < m ∧
      ∑ z ∈ (Icc x y).filter (· ∈ S), z = m) (K : ℕ) :
    ∃ z : ℕ, K < z ∧ z ≤ 8*(K+2)^4 ∧ z ∉ S := by
  classical
  let T := (K+2)^2
  let e := Nat.log 2 T + 1
  let v := 2^e
  let N := 2*v^2
  have hv : T < v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
  have hT : 0 < T := by dsimp [T]; positivity
  have hv' : v ≤ 2*T := by
    simpa [v, e, pow_succ, Nat.mul_comm] using
      Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hT.ne')
  have hv0 : 1 < v := by omega
  have hnK : K < N := by dsimp [N,T] at *; nlinarith
  have hn2 : 2 < N := by dsimp [N]; nlinarith
  have hupper : N ≤ 8*(K+2)^4 := by
    have hs := Nat.pow_le_pow_left hv' 2
    dsimp [N,T] at *
    nlinarith
  by_contra! hall
  have mem {z : ℕ} (lo : K < z) (hi : z ≤ N) : z ∈ S :=
    hall z lo (hi.trans hupper)
  obtain ⟨x,y,hxy,hy,hsum⟩ := gen N (mem hnK le_rfl) hn2
  by_cases hx : K < x
  · rw [filter_eq_self.mpr (fun z hz ↦
      mem (hx.trans_le (mem_Icc.mp hz).1) ((mem_Icc.mp hz).2.trans hy.le))] at hsum
    have hpow : N = 2^(2*e+1) := by
      change 2*(2^e)^2 = _
      rw [← pow_mul, pow_succ 2 (2*e), mul_comm e, mul_comm]
    exact block_ne_pow x y (2*e+1) (by omega) hxy (hsum.trans hpow)
  · let A := (Icc x y).filter (· ∈ S)
    have hA : A ⊆ range (y+1) := by
      simp only [A, subset_iff, mem_filter, mem_Icc, mem_range]
      omega
    have hdiff : range (y+1) \ A ⊆ range (K+1) := by
      simp only [A, subset_iff, mem_sdiff, mem_range, mem_filter, mem_Icc]
      intro z hz
      by_contra! h
      exact hz.2 ⟨⟨by omega, by omega⟩, mem (by omega) (by omega)⟩
    have h₁ := sum_le_sum_of_subset (f := fun z => z) hdiff
    have h₂ := sum_sdiff (f := fun z => z) hA
    change (∑ z ∈ A, z) = N at hsum
    simp only [hsum, N] at h₂
    have hB : (∑ i ∈ range (K+1), i) < v := by
      have h := double_prefix K
      dsimp [T] at hv
      nlinarith
    have h := double_prefix y
    rw [← h₂] at h
    by_cases hsmall : y < 2*v
    · have : y*(y+1) < (2*v)*(2*v) :=
        Nat.mul_lt_mul_of_lt_of_le' hsmall (by omega) (by omega)
      nlinarith [Nat.zero_le (∑ z ∈ range (y+1) \ A, z)]
    · have : (2*v)*(2*v+1) ≤ y*(y+1) := by gcongr <;> omega
      nlinarith

end OMA.HofstadterOmissions

theorem OMA.solution : type_of% @OMA.S_oeis_a005243.main := by
  classical
  intro S rule
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨z,hz,-,hout⟩ := OMA.HofstadterOmissions.missing_in_interval (by
    intro m hm hlarge
    rcases (rule m).mp hm with h | h | ⟨x,-,y,-,hxy,hy,hs⟩ <;> try omega
    exact ⟨x,y,hxy,hy,hs⟩) K
  exact ⟨z,⟨by omega,hout⟩,hz⟩
