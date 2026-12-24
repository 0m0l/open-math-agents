import OMAReductions.R_Erdos287_erdos_287_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R1_H2_R2.H1 := by
  intro m k s hs bounds total i
  rintro ⟨p, hp, large, small, hi⟩
  let A := univ.filter (fun j => p ∣ s j)
  let B := univ.filter (fun j => ¬ p ∣ s j)
  let D := ∏ j ∈ B, s j
  have clean : ¬ p ∣ D :=
    hp.prime.not_dvd_finsetProd fun j hj => (mem_filter.mp hj).2
  have casesA (j : Fin k) (hj : j ∈ A) :
      s j = p ∨ s j = 2*p ∨ s j = 3*p := by
    obtain ⟨a, ha⟩ := (mem_filter.mp hj).2
    have lt : p*a < p*4 := by rw [← ha, mul_comm p 4]; exact (bounds j).2.trans_lt small
    have al := Nat.lt_of_mul_lt_mul_left lt
    have pos := (bounds j).1
    interval_cases a
    · rw [ha, mul_zero] at pos
      omega
    · exact Or.inl (ha.trans (mul_one p))
    · exact Or.inr (Or.inl (ha.trans (mul_comm p 2)))
    · exact Or.inr (Or.inr (ha.trans (mul_comm p 3)))
  let w (n : ℕ) := if n = p then 6 else if n = 2*p then 3 else 2
  let W := ∑ j ∈ A, w (s j)
  have positive : 0 < W := by
    apply lt_of_lt_of_le _ (single_le_sum (f := fun j => w (s j))
      (fun _ _ => Nat.zero_le _) (show i ∈ A from mem_filter.mpr ⟨mem_univ _, hi⟩))
    unfold w
    split_ifs <;> decide
  have upper : W ≤ 11 := by
    have sub : A.image s ⊆ {p, 2*p, 3*p} := by
      intro n hn
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
      simpa only [mem_insert, mem_singleton] using casesA j hj
    calc
      W = ∑ n ∈ A.image s, w n := (sum_image hs.injOn).symm
      _ ≤ ∑ n ∈ ({p, 2*p, 3*p} : Finset ℕ), w n := sum_le_sum_of_subset sub
      _ = 11 := by
        simp [w, show p ≠ 2*p by omega, show p ≠ 3*p by omega,
          show 2*p ≠ 3*p by omega, show 2*p ≠ p by omega,
          show 3*p ≠ p by omega, show 3*p ≠ 2*p by omega]
  have weight (j : Fin k) (hj : j ∈ A) : w (s j) * s j = 6*p := by
    rcases casesA j hj with h | h | h <;>
      simp [h, w, show 2*p ≠ p by omega, show 3*p ≠ p by omega,
        show 3*p ≠ 2*p by omega] <;> ring
  let Q := ∑ j ∈ B, D / s j
  have nz (j : Fin k) : (s j : ℝ) ≠ 0 := by exact_mod_cast (bounds j).1.ne'
  have eq : D * W + 6*p * Q = 6*p*D := by
    suffices e : (↑(D * W + 6*p * Q) : ℝ) = ↑(6*p*D) by exact_mod_cast e
    unfold W Q
    push_cast
    conv_rhs => rw [← mul_one (6 * (p : ℝ) * D), ← total,
      ← sum_filter_add_sum_filter_not univ (fun j => p ∣ s j)]
    rw [mul_add, mul_sum, mul_sum, mul_sum, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have h : (w (s j) : ℝ) * s j = 6*p := by exact_mod_cast weight j hj
      rw [← h]
      field_simp [nz j]
    · apply sum_congr rfl
      intro j hj
      have h : (↑(D / s j) : ℝ) * s j = D := by
        exact_mod_cast Nat.div_mul_cancel (show s j ∣ D from dvd_prod_of_mem s hj)
      rw [← h]
      field_simp [nz j]
  have dvd : p ∣ D * W := by
    apply (Nat.dvd_add_iff_left (show p ∣ 6*p * Q from dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).mpr
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact (not_le.mpr (upper.trans_lt large)) (Nat.le_of_dvd positive ((hp.dvd_mul.mp dvd).resolve_left clean))
