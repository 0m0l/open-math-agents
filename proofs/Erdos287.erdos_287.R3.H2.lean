import OMAReductions.R_Erdos287_erdos_287_R3

-- Step Erdos287.erdos_287.R3.H2: hypothesis H2 of reduction Erdos287.erdos_287.R3
-- Credit: @zepedroc

namespace E287H2

theorem core (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (p K D : ℕ) (hp : Nat.Prime p) (hb : s ⟨k - 1, by omega⟩ < p * (K + 1))
    (hD : 0 < D) (hdiv : ∀ j ∈ Finset.Icc 1 K, j ∣ D)
    (hlt : (∑ j ∈ Finset.Icc 1 K, D / j) < p) : ∀ i, ¬ p ∣ s i := by
  intro i₀ hi₀
  have hpos : ∀ i, 2 ≤ s i := by
    intro i
    have := hs.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
    omega
  have hmax : ∀ i, s i < p * (K + 1) := by
    intro i
    have := hs.monotone (show i ≤ (⟨k - 1, by omega⟩ : Fin k) from
      Fin.le_def.mpr (by change i.val ≤ k - 1; omega))
    omega
  -- the cofactor s i / p of a multiple of p lies in [1, K]
  have ht : ∀ i, p ∣ s i → s i = p * (s i / p) ∧ 1 ≤ s i / p ∧ s i / p ≤ K := by
    intro i hi
    have h1 : s i = p * (s i / p) := (Nat.mul_div_cancel' hi).symm
    have h2 := hpos i
    have h3 := hmax i
    refine ⟨h1, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (s i / p) with h | h
      · rw [h] at h1
        omega
      · exact h
    · rw [h1] at h3
      have := Nat.lt_of_mul_lt_mul_left h3
      omega
  have htD : ∀ i, p ∣ s i → s i / p ∣ D := by
    intro i hi
    obtain ⟨_, h2, h3⟩ := ht i hi
    exact hdiv _ (Finset.mem_Icc.mpr ⟨h2, h3⟩)
  -- Q is the product of the terms prime to p
  have hQnd : ¬ p ∣ ∏ i ∈ Finset.univ.filter (fun i => ¬ p ∣ s i), s i := by
    intro h
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    exact (Finset.mem_filter.mp ha).2 hpa
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ i ∈ Finset.univ.filter (fun i => ¬ p ∣ s i), s i := ⟨_, rfl⟩
  rw [← hQ] at hQnd
  have hsQ : ∀ i, ¬ p ∣ s i → s i ∣ Q := by
    intro i hi
    rw [hQ]
    exact Finset.dvd_prod_of_mem s (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  -- the quotients (p * D * Q) / s i
  have hqI : ∀ i, p ∣ s i → p * D * Q / s i = D / (s i / p) * Q := by
    intro i hi
    obtain ⟨h1, h2, _⟩ := ht i hi
    obtain ⟨c, hc⟩ := htD i hi
    have hsi : 0 < s i := by
      have := hpos i
      omega
    apply Nat.div_eq_of_eq_mul_right hsi
    have hdc : D / (s i / p) = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c h2
    rw [hdc]
    calc p * D * Q = p * (s i / p * c) * Q := by rw [← hc]
      _ = p * (s i / p) * (c * Q) := by ring
      _ = s i * (c * Q) := by rw [← h1]
  have hqJ : ∀ i, ¬ p ∣ s i → p * D * Q / s i = p * (D * (Q / s i)) := by
    intro i hi
    obtain ⟨c, hc⟩ := hsQ i hi
    have hsi : 0 < s i := by
      have := hpos i
      omega
    apply Nat.div_eq_of_eq_mul_right hsi
    have hqc : Q / s i = c := by
      rw [hc]
      exact Nat.mul_div_cancel_left c hsi
    rw [hqc, hc]
    ring
  have hdvdN : ∀ i, s i ∣ p * D * Q := by
    intro i
    by_cases hi : p ∣ s i
    · obtain ⟨h1, _, _⟩ := ht i hi
      have h4 : s i ∣ p * D := by
        rw [h1]
        exact Nat.mul_dvd_mul_left p (htD i hi)
      exact Dvd.dvd.mul_right h4 Q
    · exact Dvd.dvd.mul_left (hsQ i hi) _
  -- clear denominators in the real identity
  have hnat : ∑ i : Fin k, p * D * Q / s i = p * D * Q := by
    have hR : ((∑ i : Fin k, p * D * Q / s i : ℕ) : ℝ) = ((p * D * Q : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ i : Fin k, ((p * D * Q / s i : ℕ) : ℝ)
          = ∑ i : Fin k, ((p * D * Q : ℕ) : ℝ) * (1 / (s i : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i _
            have hne : (s i : ℝ) ≠ 0 := by
              have := hpos i
              exact Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_div (hdvdN i) hne]
            ring
        _ = ((p * D * Q : ℕ) : ℝ) * ∑ i : Fin k, 1 / (s i : ℝ) := by rw [Finset.mul_sum]
        _ = ((p * D * Q : ℕ) : ℝ) := by rw [hsum, mul_one]
    exact_mod_cast hR
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i => p ∣ s i) (fun i => p * D * Q / s i)
  rw [hnat] at hsplit
  have hA : ∑ i ∈ Finset.univ.filter (fun i => p ∣ s i), p * D * Q / s i
      = (∑ i ∈ Finset.univ.filter (fun i => p ∣ s i), D / (s i / p)) * Q := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    exact hqI i (Finset.mem_filter.mp hi).2
  have hB : ∑ i ∈ Finset.univ.filter (fun i => ¬ p ∣ s i), p * D * Q / s i
      = p * ∑ i ∈ Finset.univ.filter (fun i => ¬ p ∣ s i), D * (Q / s i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact hqJ i (Finset.mem_filter.mp hi).2
  rw [hA, hB] at hsplit
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i ∈ Finset.univ.filter (fun i => p ∣ s i), D / (s i / p) :=
    ⟨_, rfl⟩
  rw [← hX] at hsplit
  have hXpos : 0 < X := by
    rw [hX]
    apply Finset.sum_pos
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      obtain ⟨_, h2, _⟩ := ht i hi'
      exact Nat.div_pos (Nat.le_of_dvd hD (htD i hi')) h2
    · exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have hXlt : X < p := by
    refine lt_of_le_of_lt ?_ hlt
    rw [hX]
    calc ∑ i ∈ Finset.univ.filter (fun i => p ∣ s i), D / (s i / p)
        = ∑ j ∈ (Finset.univ.filter (fun i => p ∣ s i)).image (fun i => s i / p), D / j := by
          symm
          apply Finset.sum_image
          intro i hi j hj hij
          have hi' : p ∣ s i := by simpa using hi
          have hj' : p ∣ s j := by simpa using hj
          have hij' : s i / p = s j / p := hij
          apply hs.injective
          calc s i = p * (s i / p) := (ht i hi').1
            _ = p * (s j / p) := by rw [hij']
            _ = s j := (ht j hj').1.symm
      _ ≤ ∑ j ∈ Finset.Icc 1 K, D / j := by
          apply Finset.sum_le_sum_of_subset
          intro j hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨_, h2, h3⟩ := ht i (Finset.mem_filter.mp hi).2
          exact Finset.mem_Icc.mpr ⟨h2, h3⟩
  have hpN : p ∣ X * Q + p * ∑ i ∈ Finset.univ.filter (fun i => ¬ p ∣ s i), D * (Q / s i) := by
    rw [hsplit]
    exact Dvd.intro (D * Q) (by ring)
  have hpXQ : p ∣ X * Q := (Nat.dvd_add_left (dvd_mul_right p _)).mp hpN
  rcases hp.dvd_mul.mp hpXQ with h | h
  · have := Nat.le_of_dvd hXpos h
    omega
  · exact hQnd h

end E287H2

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3.H2 := by
  intro k hk s hs h0 hsum p K D hp hb hD hdiv hlt
  exact E287H2.core k hk s hs h0 hsum p K D hp hb hD hdiv hlt
