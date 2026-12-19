import OMAStatements.S_mo_259331
import Mathlib

namespace P259331
open OMA.S_mo_259331

lemma kernel_smul (n : ℕ) (c a : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    kernel n c (fun j => a * g j) k = a * kernel n c g k := by
  unfold kernel
  split_ifs <;> ring

lemma coeffs (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) (hk : k ≤ n) :
    0 ≤ up n c k ∧ 0 ≤ down n c k ∧ 0 ≤ 1 - up n c k - down n c k := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hkn : (k:ℝ) / n ≤ 1 := by rw [div_le_one hnr]; exact_mod_cast hk
  have hk0 : 0 ≤ (k:ℝ) / n := by positivity
  unfold up down
  refine ⟨mul_nonneg (by linarith) (by linarith), by positivity, ?_⟩
  have : c * k / n = c * (k / n) := by ring
  rw [this]
  nlinarith

lemma kernel_mono (n : ℕ) (c : ℝ) (hn : 0 < n) (hc0 : 0 < c) (hc1 : c < 1) (g h : ℕ → ℝ)
    (hgh : ∀ j ≤ n, g j ≤ h j) (k : ℕ) (hk : k ≤ n) : kernel n c g k ≤ kernel n c h k := by
  obtain ⟨h1, h2, h3⟩ := coeffs n c hn hc0 hc1 k hk
  unfold kernel
  split_ifs with hk0
  · exact le_rfl
  · have a1 := hgh (min (k+1) n) (min_le_right _ _)
    have a2 := hgh (k-1) (by omega)
    have a3 := hgh k hk
    have := mul_le_mul_of_nonneg_left a1 h1
    have := mul_le_mul_of_nonneg_left a2 h2
    have := mul_le_mul_of_nonneg_left a3 h3
    linarith

end P259331

open OMA.S_mo_259331 in
theorem OMA.solution : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc0 hc1
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r n c := by unfold r; positivity
  have hr1 : r n c ≤ 1/2 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hd0 : 0 < delta n c := by
    unfold delta; apply mul_pos (by linarith) (pow_pos hr0 _)
  have hd1 : delta n c < 1 := by
    unfold delta
    have : r n c ^ n ≤ 1 := pow_le_one₀ hr0.le (by linarith)
    nlinarith
  have hpot : ∀ k, 0 ≤ potential n c k := by
    intro k; unfold potential
    have : r n c ^ k ≤ 1 := pow_le_one₀ hr0.le (by linarith)
    linarith
  have part3 : ∀ k ≤ n, kernel n c (potential n c) k ≤
      (1 - delta n c) * potential n c k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [kernel, potential]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hmin : up n c (m+1) * potential n c (min (m+1+1) n) =
        up n c (m+1) * potential n c (m+1+1) := by
      rcases Nat.lt_or_ge (m+1) n with h | h
      · rw [min_eq_left (by omega)]
      · have : m + 1 = n := by omega
        have hu : up n c (m+1) = 0 := by
          unfold up; rw [this, div_self hnr.ne']; ring
        rw [hu]; ring
    have hkern : kernel n c (potential n c) (m+1) =
        up n c (m+1) * potential n c (m+1+1) + down n c (m+1) * potential n c m +
          (1 - up n c (m+1) - down n c (m+1)) * potential n c (m+1) := by
      unfold kernel
      rw [if_neg (by omega), hmin]
      rfl
    rw [hkern]
    unfold potential delta
    set R := r n c with hR
    set P := R ^ m with hP
    set Q := R ^ n with hQ
    have e1 : R ^ (m+1+1) = P * R ^ 2 := by rw [hP]; ring
    have e2 : R ^ (m+1) = P * R := by rw [hP]; ring
    rw [e1, e2]
    have hP0 : 0 ≤ P := pow_nonneg hr0.le _
    have hQP : Q ≤ P * R := by
      rw [← e2, hQ]; exact pow_le_pow_of_le_one hr0.le (by linarith) hk
    have hQ0 : 0 ≤ Q := pow_nonneg hr0.le _
    have hPR : P * R ≤ 1 := by rw [← e2]; exact pow_le_one₀ hr0.le (by linarith)
    have hup0 : 0 ≤ up n c (m+1) := (P259331.coeffs n c hn hc0 hc1 (m+1) hk).1
    have hup1 : up n c (m+1) ≤ 1 := by
      unfold up
      have : (0:ℝ) ≤ ((m+1 : ℕ) : ℝ) / n := by positivity
      nlinarith
    have hdown : 2 * R ≤ down n c (m+1) := by
      unfold down
      rw [hR]; unfold r
      rw [le_div_iff₀ hnr]
      have : (1:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      field_simp
      nlinarith
    have key1 : R ≤ down n c (m+1) - up n c (m+1) * R := by nlinarith
    have key2 : P * R ≤ P * (down n c (m+1) - up n c (m+1) * R) := mul_le_mul_of_nonneg_left key1 hP0
    have key3 : Q * (1 - P * R) ≤ Q := by nlinarith
    have key4 : (1 - R) * (Q * (1 - P * R)) ≤ (1 - R) * (P * (down n c (m+1) - up n c (m+1) * R)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have part4 : ∀ t k, k ≤ n → (1 - r n c) * survival n c t k ≤ potential n c k * (1 - delta n c) ^ t := by
    intro t
    induction t with
    | zero =>
      intro k hk
      simp only [survival, pow_zero, mul_one, potential]
      split_ifs with h
      · subst h; simp
      · have : r n c ^ k ≤ r n c := pow_le_of_le_one hr0.le (by linarith) h
        linarith
    | succ t ih =>
      intro k hk
      simp only [survival]
      rw [← P259331.kernel_smul]
      calc kernel n c (fun j => (1 - r n c) * survival n c t j) k
          ≤ kernel n c (fun j => (1 - delta n c) ^ t * potential n c j) k := by
            apply P259331.kernel_mono n c hn hc0 hc1 _ _ _ k hk
            intro j hj
            have := ih j hj
            linarith
        _ = (1 - delta n c) ^ t * kernel n c (potential n c) k := P259331.kernel_smul _ _ _ _ _
        _ ≤ (1 - delta n c) ^ t * ((1 - delta n c) * potential n c k) :=
            mul_le_mul_of_nonneg_left (part3 k hk) (pow_nonneg (by linarith) _)
        _ = potential n c k * (1 - delta n c) ^ (t+1) := by ring
  refine ⟨hd0, hd1, part3, part4, ?_⟩
  intro T k hk
  have hsum : (1 - r n c) * (∑ t ∈ Finset.range T, survival n c t k) ≤
      ∑ t ∈ Finset.range T, potential n c k * (1 - delta n c) ^ t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => part4 t k hk)
  have hg := geom_sum_mul (1 - delta n c) T
  rw [← Finset.mul_sum] at hsum
  have hpw : 0 ≤ (1 - delta n c) ^ T := pow_nonneg (by linarith) _
  have := mul_le_mul_of_nonneg_left hsum hd0.le
  have hpk := hpot k
  nlinarith
