import OMAStatements.S_mo_258499

open OMA.S_mo_258499

lemma son52_mass_sum (k : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (k + 1), binomialMass k j p = 1 := by
  have := (add_pow p (1 - p) k).symm
  simp only [add_sub_cancel, one_pow] at this
  rw [← this]
  apply Finset.sum_congr rfl; intro j _
  unfold binomialMass; ring

lemma son52_mass_mom (k : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) * binomialMass k j p = k * p := by
  rcases k with _ | k
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h : ∀ j ∈ Finset.range (k + 1),
        ((j + 1 : ℕ) : ℝ) * binomialMass (k + 1) (j + 1) p = (k + 1) * p * binomialMass k j p := by
      intro j _
      unfold binomialMass
      have hc : (((j + 1 : ℕ) : ℝ)) * ((k + 1).choose (j + 1) : ℝ) = (k + 1) * (k.choose j : ℝ) := by
        have := Nat.add_one_mul_choose_eq k j
        have h2 : ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) = ((k + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast at h2 ⊢
        linarith
      have e : k + 1 - (j + 1) = k - j := by omega
      rw [e]
      calc ((j + 1 : ℕ) : ℝ) * (((k + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (k - j))
          = (((j + 1 : ℕ) : ℝ) * ((k + 1).choose (j + 1) : ℝ)) * p ^ (j + 1) * (1 - p) ^ (k - j) := by ring
        _ = _ := by rw [hc]; ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, son52_mass_sum]
    push_cast; ring

lemma son52_TE_affine (n k : ℕ) (p q α β γ : ℝ) :
    trainingExpectation n k p q (fun j l => α + β * (j : ℝ) + γ * (l : ℝ))
      = α + β * (k * p) + γ * (((n - k : ℕ) : ℝ) * q) := by
  unfold trainingExpectation
  have e : ∀ j l : ℕ, binomialMass k j p * binomialMass (n - k) l q * (α + β * (j : ℝ) + γ * (l : ℝ))
      = α * (binomialMass k j p * binomialMass (n - k) l q)
        + β * (((j : ℝ) * binomialMass k j p) * binomialMass (n - k) l q)
        + γ * (binomialMass k j p * ((l : ℝ) * binomialMass (n - k) l q)) := by
    intro j l; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  rw [son52_mass_sum, son52_mass_sum, son52_mass_mom, son52_mass_mom]
  ring

lemma son52_TE_congr (n k : ℕ) (p q : ℝ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ j ≤ k, ∀ l ≤ n - k, f j l = g j l) :
    trainingExpectation n k p q f = trainingExpectation n k p q g := by
  unfold trainingExpectation
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro l hl
  rw [h j (by simpa [Nat.lt_succ_iff] using hj) l (by simpa [Nat.lt_succ_iff] using hl)]

lemma son52_loss_unit (p x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    coinLoss p x = p + x - 2 * p * x := by
  unfold coinLoss
  rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonneg hx.1]; ring

lemma son52_formula (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z - selectorRisk n k p q z =
        2 * z * (1 - z) * (p - q)^2 +
          ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 0 < n - k := by omega
    exact_mod_cast this
  have hnk2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
    rw [Nat.cast_sub hkn.le]
  have hP : pooledRisk n k p q z =
      (z * p + (1 - z) * q) + ((1 - 2 * (z * p + (1 - z) * q)) / n) * (k * p)
        + ((1 - 2 * (z * p + (1 - z) * q)) / n) * (((n - k : ℕ) : ℝ) * q) := by
    unfold pooledRisk
    rw [← son52_TE_affine n k p q (z * p + (1 - z) * q) ((1 - 2 * (z * p + (1 - z) * q)) / n)
      ((1 - 2 * (z * p + (1 - z) * q)) / n)]
    apply son52_TE_congr
    intro j hj l hl
    rw [son52_loss_unit]
    · push_cast; ring
    · constructor
      · positivity
      · rw [div_le_one hn]
        have : j + l ≤ n := by omega
        exact_mod_cast this
  have hS : selectorRisk n k p q z =
      (z * p + (1 - z) * q) + (z * (1 - 2 * p) / k) * (k * p)
        + ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) * q) := by
    unfold selectorRisk
    rw [← son52_TE_affine n k p q (z * p + (1 - z) * q) (z * (1 - 2 * p) / k)
      ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ))]
    apply son52_TE_congr
    intro j hj l hl
    rw [son52_loss_unit p, son52_loss_unit q]
    · field_simp; ring
    · constructor
      · positivity
      · rw [div_le_one hnk]; exact_mod_cast hl
    · constructor
      · positivity
      · rw [div_le_one hk']; exact_mod_cast hj
  have hnk3 : (n : ℝ) - k ≠ 0 := by rw [← hnk2]; exact hnk.ne'
  have hn0 : (n : ℝ) ≠ 0 := hn.ne'
  have hk0 : (k : ℝ) ≠ 0 := hk'.ne'
  rw [hP, hS, hnk2]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  refine ⟨fun n k hk hkn p q z _ _ _ => son52_formula n k hk hkn p q z, ?_⟩
  intro n k hk hkn
  have hform := fun p q => son52_formula n k hk hkn p q (1 / 2)
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hκ0 : 0 < (k : ℝ) / n := div_pos hk' hn
  have hκ1 : (k : ℝ) / n < 1 := (div_lt_one hn).2 hkn'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, hp, q, hq, hlt⟩ h2
    have hκ : (k : ℝ) / n = 1 / 2 := by
      have : (n : ℝ) = 2 * k := by exact_mod_cast h2.symm
      rw [this]; field_simp
    have := hform p q
    rw [hκ] at this
    nlinarith [sq_nonneg (p - q)]
  · intro h2
    have hκ : (k : ℝ) / n ≠ 1 / 2 := by
      intro hh
      apply h2
      have : (2 * k : ℝ) = n := by field_simp at hh; linarith
      exact_mod_cast this
    rcases lt_or_gt_of_ne hκ with hlt | hgt
    · refine ⟨1 / 2 - (k : ℝ) / n, ⟨by linarith, by linarith⟩, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
      have := hform (1 / 2 - (k : ℝ) / n) 0
      set κ := (k : ℝ) / n
      have ha : 0 < 1 / 2 - κ := by linarith
      nlinarith [mul_pos ha ha, mul_pos (mul_pos ha ha) hκ0]
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, (k : ℝ) / n - 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have := hform 0 ((k : ℝ) / n - 1 / 2)
      set κ := (k : ℝ) / n
      have hb : 0 < κ - 1 / 2 := by linarith
      nlinarith [mul_pos hb hb, mul_pos (mul_pos hb hb) (sub_pos.2 hκ1)]
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
    have := hform 1 0
    nlinarith
