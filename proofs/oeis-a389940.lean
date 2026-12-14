import OMAStatements.S_oeis_a389940

open OMA.S_oeis_a389940

namespace OMA.P_oeis_a389940

lemma gcd_one_of (f : Fin 4 → ℕ) (h : ∀ d, (∀ i, d ∣ f i) → d = 1) :
    Finset.univ.gcd f = 1 :=
  h _ (fun i => Finset.gcd_dvd (Finset.mem_univ i))

lemma mem_aux (A R3 R4 : ℕ) (α β : ℝ) (hA : 0 < A) (h3p : 0 < R3) (h4p : 0 < R4)
    (hg : Finset.univ.gcd ![A, A, R3, R4] = 1)
    (h3 : 3 * α ^ 2 = 4 * (A : ℝ) * R3 - (A : ℝ) ^ 2)
    (h4 : 3 * β ^ 2 = 4 * (A : ℝ) * R4 - (A : ℝ) ^ 2)
    (h34 : 3 * (α + β) ^ 2 = 4 * (R3 : ℝ) * R4) :
    R3 ∈ admissibleRadii := by
  refine ⟨![A, A, R3, R4], ?_, hg, ⟨2, rfl⟩, ![-(A : ℝ), A, 0, 0],
    ![0, 0, α * √3, -(β * √3)], ?_⟩
  · intro i; fin_cases i <;> simp [hA, h3p, h4p]
  · have hs : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring_nf <;> ring_nf at hs h3 h4 h34 ⊢ <;>
      simp only [hs] <;> linarith

lemma memA (t : ℕ) : 3 * t ^ 2 + 9 * t + 7 ∈ admissibleRadii := by
  apply mem_aux (3 * (t + 1) ^ 2) _ (3 * (t + 1) ^ 2 * (3 * t ^ 2 + 9 * t + 7))
    (((t : ℝ) + 1) * (3 * t + 5)) (3 * ((t : ℝ) + 1) ^ 2 * (2 * t + 3))
    (by positivity) (by positivity) (by positivity)
  · apply gcd_one_of
    intro d hd
    have h0 := hd 0
    have h2 := hd 2
    simp at h0 h2
    have hc : Nat.Coprime (3 * (t + 1) ^ 2) (3 * t ^ 2 + 9 * t + 7) := by
      rw [← Nat.isCoprime_iff_coprime]
      push_cast
      apply IsCoprime.mul_left
      · exact ⟨-((t : ℤ) ^ 2 + 3 * t + 2), 1, by ring⟩
      · apply IsCoprime.pow_left
        exact ⟨-(3 * (t : ℤ) + 6), 1, by ring⟩
    exact Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd h0 h2)
  · push_cast; ring
  · push_cast; ring
  · push_cast; ring

lemma memB (n : ℕ) : 3 * (3 * n + 1) ^ 2 + 9 * (3 * n + 1) + 9 ∈ admissibleRadii := by
  set t := 3 * n + 1 with ht
  have e : 3 * t ^ 2 + 9 * t + 9 = 3 * (t ^ 2 + 3 * t + 3) := by ring
  rw [e]
  apply mem_aux (3 * t ^ 2) _ (t ^ 2 * (t ^ 2 + 3 * t + 3))
    (3 * (t : ℝ) * (t + 2)) ((t : ℝ) ^ 2 * (2 * t + 3))
    (by positivity) (by positivity) (by positivity)
  · apply gcd_one_of
    intro d hd
    have h0 := hd 0
    have h2 := hd 2
    have h3 := hd 3
    simp at h0 h2 h3
    have htw : Nat.Coprime (t ^ 2) (t ^ 2 + 3 * t + 3) := by
      apply Nat.Coprime.pow_left
      rw [← Nat.isCoprime_iff_coprime]
      push_cast
      exact ⟨1 + (n : ℤ) * (t + 3), -(n : ℤ), by rw [ht]; push_cast; ring⟩
    have h3c : Nat.Coprime 3 (t ^ 2 * (t ^ 2 + 3 * t + 3)) := by
      rw [← Nat.isCoprime_iff_coprime]
      push_cast
      apply IsCoprime.mul_right
      · apply IsCoprime.pow_right
        exact ⟨-(n : ℤ), 1, by rw [ht]; push_cast; ring⟩
      · exact ⟨-((t : ℤ) + 1 + 3 * n ^ 2 + 2 * n), 1, by rw [ht]; push_cast; ring⟩
    have hd3 : d ∣ 3 := by
      have := Nat.dvd_gcd h0 h2
      rw [Nat.gcd_mul_left, htw.gcd_eq_one, mul_one] at this
      exact this
    exact Nat.dvd_one.mp (h3c.gcd_eq_one ▸ Nat.dvd_gcd hd3 h3)
  · push_cast; ring
  · push_cast; ring
  · push_cast; ring

end OMA.P_oeis_a389940

open OMA.P_oeis_a389940 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389940.main) := by
  rintro ⟨-, h⟩
  obtain ⟨N, hN⟩ := h 2
  set t := 3 * N + 1 with ht
  have ha := memA t
  have hb : 3 * t ^ 2 + 9 * t + 9 ∈ admissibleRadii := memB N
  have hNa : N ≤ 3 * t ^ 2 + 9 * t + 7 := by nlinarith
  by_cases h1 : 3 * t ^ 2 + 9 * t + 8 ∈ admissibleRadii
  · have := hN _ _ hNa (by omega) ha h1 (by
      rw [Set.disjoint_left]
      intro x hx
      simp only [Set.mem_Ioo] at hx
      omega)
    omega
  · have := hN _ _ hNa (by omega) ha hb (by
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Set.mem_Ioo] at hx
      have : x = 3 * t ^ 2 + 9 * t + 8 := by omega
      exact h1 (this ▸ hx'))
    omega
