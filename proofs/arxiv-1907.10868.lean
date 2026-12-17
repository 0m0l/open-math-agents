import OMAStatements.S_arxiv_1907_10868
import Mathlib

namespace OMA.P_arxiv_1907_10868

open OMA.S_arxiv_1907_10868

/-- If n times a nonzero square is a sum of two squares, so is n. -/
lemma sq_mul_cancel (n d : ℕ) (hd : d ≠ 0) (h : ∃ a b : ℕ, n * d ^ 2 = a ^ 2 + b ^ 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro q hq h3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  have hmem : q ∈ (n * d ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hqp, dvd_mul_of_dvd_left hq.2.1 _, by positivity⟩
  have := h q hmem h3
  rw [padicValNat.mul (by omega) (by positivity), padicValNat.pow d 2] at this
  rw [Nat.even_add] at this
  exact this.mpr (even_two_mul _)

/-- A natural number which is a sum of two rational squares is a sum of two natural squares. -/
lemma rat_sum_sq (n : ℕ) (x y : ℚ) (h : x ^ 2 + y ^ 2 = n) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  apply sq_mul_cancel n (x.den * y.den) (by positivity)
  refine ⟨(x.num * y.den).natAbs, (y.num * x.den).natAbs, ?_⟩
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have key : ((n * (x.den * y.den) ^ 2 : ℕ) : ℤ)
      = (x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 := by
    have : (((n * (x.den * y.den) ^ 2 : ℕ) : ℤ) : ℚ)
        = (((x.num * y.den) ^ 2 + (y.num * x.den) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hx, hy, ← h]
      ring
    exact_mod_cast this
  have : ((n * (x.den * y.den) ^ 2 : ℕ) : ℤ)
      = (((x.num * y.den).natAbs ^ 2 + (y.num * x.den).natAbs ^ 2 : ℕ) : ℤ) := by
    rw [key]
    push_cast
    rw [sq_abs, sq_abs]
  exact_mod_cast this

lemma m_odd (j : ℕ) : Odd (m j) := by
  cases j with
  | zero => simp [m]
  | succ j =>
    simp only [m]
    apply Finset.prod_induction _ (fun t => Odd t)
    · intro a b ha hb
      exact ha.mul hb
    · exact odd_one
    · intro l _
      exact ⟨m l ^ 4, rfl⟩

lemma N_mod (j : ℕ) : ∃ s, 2 * m j ^ 4 + 1 = 4 * s + 3 := by
  obtain ⟨s, hs⟩ := (m_odd j).pow (n := 4)
  exact ⟨s, by omega⟩

lemma not_sum_sq_mod4 (a b s : ℕ) (h : 4 * s + 3 = a ^ 2 + b ^ 2) : False := by
  have h2 : ((4 * s + 3 : ℕ) : ZMod 4) = ((a ^ 2 + b ^ 2 : ℕ) : ZMod 4) := by rw [h]
  push_cast at h2
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, mul_comm, mul_zero, zero_add] at h2
  have key : ∀ u v : ZMod 4, (3 : ZMod 4) ≠ u ^ 2 + v ^ 2 := by decide
  exact key _ _ h2

lemma N_not_sum (j : ℕ) : ¬ ∃ a b : ℕ, 2 * m j ^ 4 + 1 = a ^ 2 + b ^ 2 := by
  rintro ⟨a, b, h⟩
  obtain ⟨s, hs⟩ := N_mod j
  exact not_sum_sq_mod4 a b s (hs ▸ h)

lemma N_dvd_m (j k : ℕ) (hjk : j < k) : 2 * m j ^ 4 + 1 ∣ m k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [m]
  exact Finset.dvd_prod_of_mem (fun l : Fin (k + 1) => 2 * m l ^ 4 + 1)
    (Finset.mem_univ (⟨j, hjk⟩ : Fin (k + 1)))

lemma N_coprime (j k : ℕ) (hjk : j < k) :
    Nat.Coprime (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1) := by
  have hd := N_dvd_m j k hjk
  have h1 : 2 * m j ^ 4 + 1 ∣ 2 * m k ^ 4 :=
    Dvd.dvd.mul_left (dvd_pow hd (by norm_num)) 2
  rw [Nat.coprime_iff_gcd_eq_one, ← Nat.dvd_one]
  have g1 := Nat.gcd_dvd_left (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1)
  have g2 := Nat.gcd_dvd_right (2 * m j ^ 4 + 1) (2 * m k ^ 4 + 1)
  exact (Nat.dvd_add_right (g1.trans h1)).mp g2

/-- If u v are coprime and u * v is a sum of two squares, so is u. -/
lemma coprime_sum_sq (u v : ℕ) (hc : Nat.Coprime u v) (hv : v ≠ 0)
    (h : ∃ a b : ℕ, u * v = a ^ 2 + b ^ 2) : ∃ a b : ℕ, u = a ^ 2 + b ^ 2 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff] at h ⊢
  intro q hq h3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  have hqu : q ∣ u := Nat.dvd_of_mem_primeFactors hq
  have hmem : q ∈ (u * v).primeFactors := by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hqp, dvd_mul_of_dvd_left hq.2.1 _, by positivity⟩
  have := h q hmem h3
  have hqv : ¬ q ∣ v := by
    intro hqv
    exact hqp.one_lt.ne' (Nat.dvd_one.mp (Nat.Coprime.gcd_eq_one hc ▸ Nat.dvd_gcd hqu hqv))
  rw [padicValNat.mul (by omega) hv, padicValNat.eq_zero_of_not_dvd hqv, add_zero] at this
  exact this

lemma ratio_case (j k : ℕ) (hjk : j < k) (x y : ℚ)
    (h : x ^ 2 + y ^ 2 = ((2 * m j ^ 4 + 1 : ℕ) : ℚ) / ((2 * m k ^ 4 + 1 : ℕ) : ℚ)
      ∨ x ^ 2 + y ^ 2 = ((2 * m k ^ 4 + 1 : ℕ) : ℚ) / ((2 * m j ^ 4 + 1 : ℕ) : ℚ)) : False := by
  set A := 2 * m j ^ 4 + 1 with hA
  set B := 2 * m k ^ 4 + 1 with hB
  have hA0 : (A : ℚ) ≠ 0 := by positivity
  have hB0 : (B : ℚ) ≠ 0 := by positivity
  have hprod : ∃ a b : ℕ, A * B = a ^ 2 + b ^ 2 := by
    rcases h with h | h
    · apply rat_sum_sq (A * B) (x * B) (y * B)
      have : (x * B) ^ 2 + (y * B) ^ 2 = (x ^ 2 + y ^ 2) * B * B := by ring
      rw [this, h]
      push_cast
      field_simp
    · apply rat_sum_sq (A * B) (x * A) (y * A)
      have : (x * A) ^ 2 + (y * A) ^ 2 = (x ^ 2 + y ^ 2) * A * A := by ring
      rw [this, h]
      push_cast
      field_simp
  exact N_not_sum j (coprime_sum_sq A B (N_coprime j k hjk) (by positivity) hprod)

theorem solution_main : type_of% @OMA.S_arxiv_1907_10868.main := by
  refine ⟨?_, ?_⟩
  · rintro j ⟨x, y, _, h⟩
    exact N_not_sum j (rat_sum_sq _ x y h)
  · rintro j k hjk ⟨x, y, _, h⟩
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact ratio_case j k hlt x y (Or.inl h)
    · exact ratio_case k j hlt x y (Or.inr h)

end OMA.P_arxiv_1907_10868

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main :=
  OMA.P_arxiv_1907_10868.solution_main
