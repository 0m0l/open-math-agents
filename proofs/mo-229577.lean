import OMAStatements.S_mo_229577
import Mathlib

open OMA.S_mo_229577

private lemma eulerPoly_bCP (n : ℕ) : eulerPoly (2 * n) (bCP n) = (n : ℤ) + 1 := by
  induction n with
  | zero => simp [eulerPoly, bCP]
  | succ n ih =>
    unfold eulerPoly at ih ⊢
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hprev : ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * bCP (n + 1) k =
        ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * bCP n k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [bCP, show (k % 2 = 0 ∧ k ≤ 2 * (n + 1)) ↔ (k % 2 = 0 ∧ k ≤ 2 * n) by omega]
    have hodd : bCP (n + 1) (2 * n + 1) = 0 := by unfold bCP; omega
    have hev : bCP (n + 1) (2 * n + 2) = 1 := by unfold bCP; omega
    have hp : (-1 : ℤ) ^ (2 * n + 2) = 1 := by
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]; norm_num
    rw [hprev, ih, hodd, hev, hp]; push_cast; ring

private lemma cauchy_eval (a b : ℕ) (bX bF : ℕ → ℤ) (s : ℤ)
    (hX : ∀ i, a < i → bX i = 0) (hF : ∀ j, b < j → bF j = 0) :
    ∑ k ∈ Finset.range (a + b + 1), s ^ k * cauchyBetti bX bF k =
      (∑ i ∈ Finset.range (a + 1), s ^ i * bX i) *
      (∑ j ∈ Finset.range (b + 1), s ^ j * bF j) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc ∑ k ∈ Finset.range (a + b + 1), s ^ k * cauchyBetti bX bF k
      = ∑ k ∈ Finset.range (a + b + 1),
          ∑ i ∈ Finset.range (k + 1), (s ^ i * bX i) * (s ^ (k - i) * bF (k - i)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold cauchyBetti; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show s ^ i * bX i * (s ^ (k - i) * bF (k - i)) =
            (s ^ i * s ^ (k - i)) * (bX i * bF (k - i)) by ring,
          ← pow_add, Nat.add_sub_cancel' hle]
    _ = ∑ p ∈ (Finset.range (a + b + 1) ×ˢ Finset.range (a + b + 1)).filter (fun p => p.1 + p.2 ≤ a + b),
          (s ^ p.1 * bX p.1) * (s ^ p.2 * bF p.2) := by
        rw [← Finset.sum_sigma (Finset.range (a + b + 1)) (fun k => Finset.range (k + 1))
          (fun p => (s ^ p.2 * bX p.2) * (s ^ (p.1 - p.2) * bF (p.1 - p.2)))]
        refine Finset.sum_bij (fun ⟨k, i⟩ _ => (i, k - i)) ?_ ?_ ?_ ?_
        · rintro ⟨k, i⟩ h
          simp only [Finset.mem_sigma, Finset.mem_range] at h
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · rintro ⟨k₁, i₁⟩ h₁ ⟨k₂, i₂⟩ h₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
          simp only [Prod.mk.injEq] at heq
          have hk : k₁ = k₂ := by omega
          subst hk; cases heq.1; rfl
        · rintro ⟨i, j⟩ h
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
          exact ⟨⟨i + j, i⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega,
            by simp⟩
        · rintro ⟨k, i⟩ _; rfl
    _ = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          (s ^ p.1 * bX p.1) * (s ^ p.2 * bF p.2) := by
        symm
        refine Finset.sum_subset ?_ ?_
        · rintro ⟨i, j⟩ h
          simp only [Finset.mem_product, Finset.mem_range] at h
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · rintro ⟨i, j⟩ _ hnot
          simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hnot
          by_cases hi : a < i
          · simp [hX i hi]
          · have hj : b < j := by omega
            simp [hF j hj]
    _ = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
          (s ^ i * bX i) * (s ^ j * bF j) := Finset.sum_product _ _ _

private lemma eulerPoly_blowup (n r : ℕ) (bX bM : ℕ → ℤ) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hvan : ∀ i, 2 * (n - r) < i → bM i = 0) :
    eulerPoly (2 * n) (blowupBetti bX bM r) =
      eulerPoly (2 * n) bX + ((r - 1 : ℕ) : ℤ) * eulerPoly (2 * (n - r)) bM := by
  unfold eulerPoly blowupBetti
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.Ico 1 r,
      ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (if 2 * j ≤ k then bM (k - 2 * j) else 0) =
        eulerPoly (2 * (n - r)) bM := fun j hj => by
    have hjr : j < r := (Finset.mem_Ico.mp hj).2
    have hsplit : ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (if 2 * j ≤ k then bM (k - 2 * j) else 0) =
        ∑ i ∈ Finset.range (2 * n - 2 * j + 1), (-1 : ℤ) ^ i * bM i := by
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter (s := Finset.range (2 * n + 1)) (p := fun k => 2 * j ≤ k)]
      refine Finset.sum_bij (fun k _ => k - 2 * j) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro k₁ h₁ k₂ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        exact ⟨i + 2 * j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hp : (-1 : ℤ) ^ k = (-1 : ℤ) ^ (k - 2 * j) := by
          have : k = (k - 2 * j) + 2 * j := by omega
          conv_lhs => rw [this]
          rw [pow_add, pow_mul]; norm_num
        rw [hp]
    rw [hsplit]
    unfold eulerPoly
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot => ?_
    simp only [Finset.mem_range, not_lt] at hnot
    rw [hvan i (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_229577.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) McDuff blow-up Betti formula properties
    intro n r bX bM k
    refine ⟨by unfold blowupBetti; simp,
      fun hnn => by
        unfold blowupBetti
        have h : 0 ≤ ∑ j ∈ Finset.Ico 1 r, if 2 * j ≤ k then bM (k - 2 * j) else 0 :=
          Finset.sum_nonneg fun j _ => by by_cases hc : 2 * j ≤ k <;> simp [hc, hnn]
        linarith,
      fun hr1 hrn => ?_⟩
    by_cases h : ∀ j ∈ Finset.Ico 1 r, ∀ i, 2 * (n - r) < i → i + 2 * j ≤ 2 * n → bM i = 0
    · left
      unfold eulerPoly blowupBetti
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j ∈ Finset.Ico 1 r,
          ∑ m ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ m * (if 2 * j ≤ m then bM (m - 2 * j) else 0) =
            eulerPoly (2 * (n - r)) bM := fun j hj => by
        have hjr : j < r := (Finset.mem_Ico.mp hj).2
        have hsplit : ∑ m ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ m * (if 2 * j ≤ m then bM (m - 2 * j) else 0) =
            ∑ i ∈ Finset.range (2 * n - 2 * j + 1), (-1 : ℤ) ^ i * bM i := by
          simp_rw [mul_ite, mul_zero]
          rw [← Finset.sum_filter (s := Finset.range (2 * n + 1)) (p := fun m => 2 * j ≤ m)]
          refine Finset.sum_bij (fun m _ => m - 2 * j) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
          · intro m₁ h₁ m₂ h₂ heq
            simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega
          · intro i hi
            simp only [Finset.mem_range] at hi
            exact ⟨i + 2 * j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            have hp : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - 2 * j) := by
              have : m = (m - 2 * j) + 2 * j := by omega
              conv_lhs => rw [this]
              rw [pow_add, pow_mul]; norm_num
            rw [hp]
        rw [hsplit]; unfold eulerPoly; symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_range, not_lt] at hnot
        rw [h j hj i (by omega) (by omega), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]; rfl
    · right; push Not at h; exact h
  · -- (2) Leray-Hirsch multiplicativity
    intro a b bX bF hX hF
    refine ⟨cauchy_eval a b bX bF (-1) hX hF, ?_⟩
    simpa [totalBetti] using cauchy_eval a b bX bF 1 hX hF
  · -- (3) General point blow-up of CP^n (n >= 2)
    intro n hn
    have hvan : ∀ i, 2 * (n - n) < i → bPt i = 0 := fun i hi => by
      cases i with
      | zero => omega
      | succ i => rfl
    have hchi_bl : eulerPoly (2 * n) (blowupBetti (bCP n) bPt n) = (n : ℤ) + 1 + ((n : ℤ) - 1) := by
      rw [eulerPoly_blowup n n (bCP n) bPt (by omega) le_rfl hvan, eulerPoly_bCP n]
      have hpt : eulerPoly (2 * (n - n)) bPt = 1 := by simp [eulerPoly, bPt]
      rw [hpt]; omega
    have hchi_cp : eulerPoly (2 * n) (bCP n) = (n : ℤ) + 1 := eulerPoly_bCP n
    have hndvd : ¬ (((n : ℤ) + 1) ∣ ((n : ℤ) + 1 + ((n : ℤ) - 1))) := by
      rintro ⟨q, hq⟩
      have h1 : ((n : ℤ) + 1) ∣ ((n : ℤ) - 1) := ⟨q - 1, by linarith⟩
      rcases h1 with ⟨k, hk⟩
      have : (0 : ℤ) < (n : ℤ) - 1 := by omega
      have : (n : ℤ) - 1 < (n : ℤ) + 1 := by omega
      have hk_pos : 0 < k := by nlinarith
      nlinarith
    have hp1 : eulerPoly (2 * n) (blowupBetti (bCP n) bPt n) =
        eulerPoly 2 (bCP 1) * eulerPoly (2 * (n - 1)) (bCP (n - 1)) := by
      rw [hchi_bl, show (2 : ℕ) = 2 * 1 from rfl, eulerPoly_bCP 1, eulerPoly_bCP (n - 1)]
      omega
    exact ⟨hchi_bl, hchi_cp, by rwa [hchi_cp, hchi_bl], hp1⟩
  · -- (4) Explicit Bl_1(CP^2) Betti obstruction
    intro bF
    have hb0 : blowupBetti (bCP 2) bPt 2 0 = 1 := by
      unfold blowupBetti bCP bPt; decide
    have hb2 : blowupBetti (bCP 2) bPt 2 2 = 2 := by
      unfold blowupBetti bCP bPt; decide
    have hb4 : blowupBetti (bCP 2) bPt 2 4 = 1 := by
      unfold blowupBetti bCP bPt; decide
    refine ⟨hb0, hb2, hb4, fun hnn hall => ?_⟩
    have h0 := hall 0 (by omega)
    have h2 := hall 2 (by omega)
    have h4 := hall 4 (by omega)
    rw [hb0] at h0; rw [hb2] at h2; rw [hb4] at h4
    simp [cauchyBetti, Finset.sum_range_succ, bCP] at h0 h2 h4
    have := hnn 4
    omega
