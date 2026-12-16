import OMAStatements.S_mo_501888

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_501888_R2

/-- The last digit and the even-square obstruction rule out these residue classes. -/
def H1 : Prop :=
  ∀ (N n : ℕ) (a : ℕ → ℕ), 0 < N → 0 < n →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ (n % 2 = 0 ∧ N % 4 ≠ 0)) →
    5 ^ N - 1 ≠ n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i)

/-- The remaining rigidity question concerns only the admissible residue classes. -/
def H2 : Prop :=
  ∀ (N n : ℕ) (a : ℕ → ℕ), 0 < N → 0 < n →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    (n % 5 = 1 ∨ n % 5 = 4) → (n % 2 = 1 ∨ N % 4 = 0) →
    5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) → n = 1

lemma all_four_sum (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, (4 : ℕ) * 5 ^ (N - i)) + 1 = 5 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hscale : (∑ i ∈ Finset.Icc 1 N, (4 : ℕ) * 5 ^ (N + 1 - i)) =
        5 * ∑ i ∈ Finset.Icc 1 N, (4 : ℕ) * 5 ^ (N - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_Icc.mp hi).2
      rw [show N + 1 - i = (N - i) + 1 by omega, pow_succ]
      ring
    rw [hscale, pow_succ]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_501888.main := by
  intro h₁ h₂ N n a hN hn ha heq
  have hgood : (n % 5 = 1 ∨ n % 5 = 4) ∧ (n % 2 = 1 ∨ N % 4 = 0) := by
    by_contra h
    exact h₁ N n a hN hn ha (by omega) heq
  have hn1 := h₂ N n a hN hn ha hgood.1 hgood.2 heq
  refine ⟨hn1, ?_⟩
  intro i hi
  rcases ha i hi with hzero | hfour
  · exfalso
    have hlt : (∑ j ∈ Finset.Icc 1 N, a j * 5 ^ (N - j)) <
        ∑ j ∈ Finset.Icc 1 N, (4 : ℕ) * 5 ^ (N - j) := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact Nat.mul_le_mul_right _ (by rcases ha j hj with h | h <;> omega)
      · refine ⟨i, hi, ?_⟩
        rw [hzero, zero_mul]
        positivity
    have hsum := all_four_sum N
    rw [hn1, one_pow, one_mul] at heq
    omega
  · exact hfour

lemma equation_zmod (m N n : ℕ) (a : ℕ → ℕ)
    (heq : 5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i)) :
    (5 : ZMod m) ^ N - 1 = (n : ZMod m) ^ 2 *
      ∑ i ∈ Finset.Icc 1 N, (a i : ZMod m) * 5 ^ (N - i) := by
  have hp : 1 ≤ (5 : ℕ) ^ N := Nat.succ_le_of_lt (by positivity)
  have hc := congrArg (fun x : ℕ => (x : ZMod m)) heq
  simpa only [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_mul, Nat.cast_sum] using hc

lemma square_residue (n : ℕ) (h : (n : ZMod 5) ^ 2 * 4 = -1) :
    n % 5 = 1 ∨ n % 5 = 4 := by
  have hc : ((n % 5 : ℕ) : ZMod 5) = (n : ZMod 5) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simp)
  rw [← hc] at h
  have hr := Nat.mod_lt n (by decide : 0 < 5)
  generalize n % 5 = r at h hr ⊢
  interval_cases r <;> first | decide | exact False.elim (by revert h; decide)

lemma length_residue (N : ℕ) (h : (5 : ZMod 16) ^ N = 1) : N % 4 = 0 := by
  have hreduce : (5 : ZMod 16) ^ N = (5 : ZMod 16) ^ (N % 4) := by
    conv_lhs => rw [← Nat.mod_add_div N 4]
    rw [pow_add, pow_mul, show (5 : ZMod 16) ^ 4 = 1 by decide, one_pow, mul_one]
  rw [hreduce] at h
  have hr := Nat.mod_lt N (by decide : 0 < 4)
  generalize N % 4 = r at h hr ⊢
  interval_cases r <;> first | decide | exact False.elim (by revert h; decide)

/-- The special case is unconditional; no assumption on the remaining classes is used. -/
theorem special_case : H1 := by
  intro N n a hN _ ha hbad heq
  have hlast : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hsum5 : (∑ i ∈ Finset.Icc 1 N, (a i : ZMod 5) * 5 ^ (N - i)) =
      (a N : ZMod 5) := by
    rw [Finset.sum_eq_single N]
    · simp
    · intro i hi hne
      have hi' := (Finset.mem_Icc.mp hi).2
      rw [show (5 : ZMod 5) = 0 by decide, zero_pow (by omega : N - i ≠ 0), mul_zero]
    · exact fun h => (h hlast).elim
  have h5 := equation_zmod 5 N n a heq
  rw [hsum5, show (5 : ZMod 5) = 0 by decide, zero_pow (by omega : N ≠ 0), zero_sub] at h5
  have haN : a N = 4 := by
    rcases ha N hlast with hzero | hfour
    · simp [hzero] at h5
      exact ((by decide : (1 : ZMod 5) ≠ 0) h5).elim
    · exact hfour
  have hsq : n % 5 = 1 ∨ n % 5 = 4 := by
    rw [haN] at h5
    exact square_residue n h5.symm
  have heven : n % 2 = 0 → N % 4 = 0 := by
    intro h2
    have hd : 4 ∣ ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) := by
      apply Finset.dvd_sum
      intro i hi
      rcases ha i hi with h | h <;> simp [h]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h2
    obtain ⟨s, hs⟩ := hd
    have h16 : 16 ∣ (5 ^ N - 1 : ℕ) := by
      refine ⟨k ^ 2 * s, ?_⟩
      rw [heq, hk, hs]
      ring
    have hcast := (ZMod.natCast_eq_zero_iff _ _).2 h16
    have hp : 1 ≤ (5 : ℕ) ^ N := Nat.succ_le_of_lt (by positivity)
    apply length_residue N
    apply sub_eq_zero.mp
    simpa only [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
  rcases hbad with h | h | h | ⟨h, hNbad⟩
  · omega
  · omega
  · omega
  · exact hNbad (heven h)

end OMA.R_mo_501888_R2
