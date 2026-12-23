import OMAReductions.R_oeis_a001171_R1_H1_R1

-- The polynomial recurrence through H1_proof is from @chenyk2000,
-- proofs/oeis-a001171.R1.H1.lean. The two-step induction below extracts the even coefficients.
namespace OMA_oeis_a001171_R1_H1

open scoped BigOperators
open Polynomial

/-- The polynomial U(n) from OMA.R_oeis_a001171_R1.H1. -/
noncomputable def U_poly (n : ℕ) : Polynomial ℚ :=
  ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)

/-- Falling factorial z * (z - 1) * ... * (z - n + 1). -/
def ff (z : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => ff z n * (z - (n : ℚ))

lemma ff_succ_left (z : ℚ) : ∀ n : ℕ, ff (z + 1) (n + 1) = (z + 1) * ff z n
  | 0 => by simp [ff]
  | n + 1 => by
      rw [ff, ff_succ_left z n, ff]
      push_cast
      ring

lemma ff_eq_prod (z : ℚ) : ∀ n : ℕ, ff z n = ∏ i ∈ Finset.range n, (z - (i : ℚ))
  | 0 => by simp [ff]
  | n + 1 => by
      rw [ff, Finset.prod_range_succ, ff_eq_prod z n]

lemma ff_neg_one : ∀ n : ℕ, ff (-1) n = (-1 : ℚ) ^ n * (Nat.factorial n : ℚ)
  | 0 => by simp [ff]
  | n + 1 => by
      rw [ff, ff_neg_one n, pow_succ, Nat.factorial_succ]
      push_cast
      ring

lemma ff_zero_of_lt {j n : ℕ} (h1 : 1 ≤ j) (h2 : j < n) : ff ((j : ℚ) - 1) n = 0 := by
  rw [ff_eq_prod]
  apply Finset.prod_eq_zero (i := j - 1)
  · rw [Finset.mem_range]
    omega
  · have hcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    rw [hcast, sub_self]

/-- Summand of Jackson's closed formula for C_n(z). -/
def F_term (n j : ℕ) (z : ℚ) : ℚ :=
  if j < n then
    (-1 : ℚ) ^ (n - 1 - j) * (Nat.choose (n - 1) j : ℚ) / (Nat.factorial n : ℚ) *
      (ff (z + (j : ℚ)) n) ^ 2
  else 0

/-- Jackson's closed formula for C_n(z). -/
def C_closed (n : ℕ) (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range n, F_term n j z

/-- Polynomial factor of the Zeilberger telescoping certificate. -/
def R_cert (k j z : ℚ) : ℚ :=
  -(k + 2) * z ^ 2 + 2 * (k - j - 1) * z + k * (k - 1 - j) * (2 * k - j)

/-- Zeilberger telescoping companion G(k, j, z). -/
def G_term (k j : ℕ) (z : ℚ) : ℚ :=
  if 1 ≤ j ∧ j ≤ k then
    (-1 : ℚ) ^ (k - j) * (Nat.choose (k - 1) (j - 1) : ℚ) / (Nat.factorial (k + 1) : ℚ) *
      (ff (z + (j : ℚ)) k) ^ 2 * R_cert (k : ℚ) ((j : ℚ) - 1) z
  else 0

private lemma choose_mul_pred_both : ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → j ≤ k →
    k * (k - 1).choose (j - 1) = j * k.choose j := by
  intro k j hk hj1 _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [Nat.succ_sub_one]
  simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m r)

private lemma choose_mul_pred_left : ∀ k j : ℕ, 1 ≤ k → j ≤ k →
    k * (k - 1).choose j = (k - j) * k.choose j := by
  intro k j hk hj
  by_cases hjk : j = k
  · subst j
    have hlt : k - 1 < k := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · have h1 : k - j ≥ 1 := by omega
    have h2 : k - j ≤ k := by omega
    have hsym1 : (k - 1).choose j = (k - 1).choose (k - 1 - j) :=
      (Nat.choose_symm (by omega)).symm
    have hsym2 : k.choose j = k.choose (k - j) :=
      (Nat.choose_symm hj).symm
    have heq : k - j - 1 = k - 1 - j := by omega
    rw [hsym1, hsym2, ← heq]
    exact choose_mul_pred_both k (k - j) hk h1 h2

private lemma choose_mul_sub_two (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) :
    k * (k - 1) * (k - 2).choose j = (k - j) * (k - 1 - j) * k.choose j := by
  by_cases hjk : j ≤ k - 1
  · have h1 : (k - 1) * (k - 2).choose j = (k - 1 - j) * (k - 1).choose j := by
      have := choose_mul_pred_left (k - 1) j (by omega) hjk
      simpa [show k - 1 - 1 = k - 2 by omega] using this
    have h2 := choose_mul_pred_left k j (by omega) hj
    calc k * (k - 1) * (k - 2).choose j
        = k * ((k - 1) * (k - 2).choose j) := by ring
      _ = k * ((k - 1 - j) * (k - 1).choose j) := by rw [h1]
      _ = (k - 1 - j) * (k * (k - 1).choose j) := by ring
      _ = (k - 1 - j) * ((k - j) * k.choose j) := by rw [h2]
      _ = (k - j) * (k - 1 - j) * k.choose j := by ring
  · have hj_eq : j = k := by omega
    subst j
    have hlt : k - 2 < k := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma neg_one_pow_sub_one (a : ℕ) (ha : 1 ≤ a) :
    (-1 : ℚ) ^ (a - 1) = -(-1 : ℚ) ^ a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp [pow_succ]

private lemma neg_one_pow_sub_two (a : ℕ) (ha : 2 ≤ a) :
    (-1 : ℚ) ^ (a - 2) = (-1 : ℚ) ^ a := by
  have h1 : a - 2 = a - 1 - 1 := by omega
  rw [h1, neg_one_pow_sub_one (a - 1) (by omega), neg_one_pow_sub_one a (by omega), neg_neg]

private lemma ff_k_from_km1 (k : ℕ) (hk : 2 ≤ k) (u : ℚ) :
    ff u k = ff u (k - 1) * (u - ((k : ℚ) - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [ff]

private lemma ff_kp1_from_km1 (k : ℕ) (hk : 2 ≤ k) (u : ℚ) :
    ff u (k + 1) = ff u (k - 1) * (u - ((k : ℚ) - 1)) * (u - (k : ℚ)) := by
  rw [ff, ff_k_from_km1 k hk u]

private lemma ff_succ_k_from_km1 (k : ℕ) (hk : 2 ≤ k) (u : ℚ) :
    ff (u + 1) k = (u + 1) * ff u (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa [Nat.add_sub_cancel] using ff_succ_left u m

private lemma scale_F_succ (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) (z : ℚ) :
    (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * F_term (k + 1) j z =
      (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
        ((k : ℚ) * (z + (j : ℚ) - (k : ℚ) + 1) ^ 2 * (z + (j : ℚ) - (k : ℚ)) ^ 2) := by
  have hfac : (Nat.factorial (k + 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (k + 1)
  have hlt : j < k + 1 := by omega
  simp only [F_term, if_pos hlt, Nat.add_sub_cancel]
  rw [ff_kp1_from_km1 k hk (z + (j : ℚ))]
  field_simp [hfac]
  ring

private lemma scale_F_cur (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) (z : ℚ) :
    (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * F_term k j z =
      (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
        (-(((k : ℚ) + 1) * ((k : ℚ) - (j : ℚ)) * (z + (j : ℚ) - (k : ℚ) + 1) ^ 2)) := by
  by_cases hlt : j < k
  · have hfac : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hfac1 : (Nat.factorial (k + 1) : ℚ) = ((k : ℚ) + 1) * (Nat.factorial k : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hch : (k : ℚ) * (Nat.choose (k - 1) j : ℚ) = ((k : ℚ) - (j : ℚ)) * (Nat.choose k j : ℚ) := by
      have h := choose_mul_pred_left k j (by omega) hj
      have hcast : ((k - j : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) := Nat.cast_sub hj
      rw [← hcast]
      exact_mod_cast h
    have hpow : (-1 : ℚ) ^ (k - 1 - j) = -(-1 : ℚ) ^ (k - j) := by
      rw [show k - 1 - j = k - j - 1 by omega]
      exact neg_one_pow_sub_one (k - j) (by omega)
    simp only [F_term, if_pos hlt]
    rw [hfac1, hpow, ff_k_from_km1 k hk (z + (j : ℚ))]
    have : (k : ℚ) * (((k : ℚ) + 1) * (Nat.factorial k : ℚ)) *
        (-(-1 : ℚ) ^ (k - j) * (Nat.choose (k - 1) j : ℚ) / (Nat.factorial k : ℚ) *
          (ff (z + (j : ℚ)) (k - 1) * (z + (j : ℚ) - ((k : ℚ) - 1))) ^ 2) =
        (-1 : ℚ) ^ (k - j) * ((k : ℚ) * (Nat.choose (k - 1) j : ℚ)) *
          (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
          (-(((k : ℚ) + 1) * (z + (j : ℚ) - (k : ℚ) + 1) ^ 2)) := by
      field_simp [hfac]; ring
    rw [this, hch]
    ring
  · have hjeq : j = k := by omega
    subst j
    simp [F_term]

private lemma scale_F_pred (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) (z : ℚ) :
    (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * (((k : ℚ) - 1) * (k : ℚ) ^ 2 * F_term (k - 1) j z) =
      (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
        ((k : ℚ) ^ 3 * ((k : ℚ) + 1) * ((k : ℚ) - (j : ℚ)) * ((k : ℚ) - 1 - (j : ℚ))) := by
  by_cases hlt : j < k - 1
  · have hfac : (Nat.factorial (k - 1) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
    have hfac1 : (Nat.factorial (k + 1) : ℚ) =
        ((k : ℚ) + 1) * (k : ℚ) * (Nat.factorial (k - 1) : ℚ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp only [Nat.succ_sub_one, Nat.factorial_succ]
      push_cast; ring
    have hch : (k : ℚ) * ((k : ℚ) - 1) * (Nat.choose (k - 2) j : ℚ) =
        ((k : ℚ) - (j : ℚ)) * ((k : ℚ) - 1 - (j : ℚ)) * (Nat.choose k j : ℚ) := by
      have h := choose_mul_sub_two k j hk hj
      have h1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
      have h2 : ((k - j : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) := Nat.cast_sub hj
      have h3 : ((k - 1 - j : ℕ) : ℚ) = (k : ℚ) - 1 - (j : ℚ) := by
        rw [Nat.cast_sub (by omega), h1]
      have hq : ((k * (k - 1) * (k - 2).choose j : ℕ) : ℚ) =
          (((k - j) * (k - 1 - j) * k.choose j : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at hq
      rw [h1, h2, h3] at hq
      exact hq
    have hpow : (-1 : ℚ) ^ (k - 1 - 1 - j) = (-1 : ℚ) ^ (k - j) := by
      rw [show k - 1 - 1 - j = k - j - 2 by omega]
      exact neg_one_pow_sub_two (k - j) (by omega)
    simp only [F_term, if_pos hlt]
    rw [show k - 1 - 1 = k - 2 by omega] at *
    rw [hfac1]
    have hpow' : (-1 : ℚ) ^ (k - 2 - j) = (-1 : ℚ) ^ (k - j) := by
      rw [show k - 2 - j = k - j - 2 by omega]
      exact neg_one_pow_sub_two (k - j) (by omega)
    rw [hpow']
    have : (k : ℚ) * (((k : ℚ) + 1) * (k : ℚ) * (Nat.factorial (k - 1) : ℚ)) *
        (((k : ℚ) - 1) * (k : ℚ) ^ 2 *
          ((-1 : ℚ) ^ (k - j) * (Nat.choose (k - 2) j : ℚ) / (Nat.factorial (k - 1) : ℚ) *
            (ff (z + (j : ℚ)) (k - 1)) ^ 2)) =
        (-1 : ℚ) ^ (k - j) * ((k : ℚ) * ((k : ℚ) - 1) * (Nat.choose (k - 2) j : ℚ)) *
          (ff (z + (j : ℚ)) (k - 1)) ^ 2 * ((k : ℚ) ^ 3 * ((k : ℚ) + 1)) := by
      field_simp [hfac]
    rw [this, hch]
    ring
  · have hcases : j = k - 1 ∨ j = k := by omega
    simp only [F_term, if_neg hlt, mul_zero]
    rcases hcases with rfl | rfl
    · have : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
      rw [this]; ring
    · ring

private lemma scale_G_succ (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) (z : ℚ) :
    (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * G_term k (j + 1) z =
      (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
        (-(((k : ℚ) - (j : ℚ)) * (z + (j : ℚ) + 1) ^ 2 * R_cert (k : ℚ) (j : ℚ) z)) := by
  by_cases hlt : j < k
  · have hcond : 1 ≤ j + 1 ∧ j + 1 ≤ k := by omega
    have hfac : (Nat.factorial (k + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k + 1)
    have hch : (k : ℚ) * (Nat.choose (k - 1) j : ℚ) = ((k : ℚ) - (j : ℚ)) * (Nat.choose k j : ℚ) := by
      have h := choose_mul_pred_left k j (by omega) hj
      have hcast : ((k - j : ℕ) : ℚ) = (k : ℚ) - (j : ℚ) := Nat.cast_sub hj
      have hq : ((k * (k - 1).choose j : ℕ) : ℚ) = (((k - j) * k.choose j : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at hq
      rw [hcast] at hq
      exact hq
    have hpow : (-1 : ℚ) ^ (k - (j + 1)) = -(-1 : ℚ) ^ (k - j) := by
      rw [show k - (j + 1) = k - j - 1 by omega]
      exact neg_one_pow_sub_one (k - j) (by omega)
    simp only [G_term, if_pos hcond, Nat.add_sub_cancel]
    rw [hpow]
    have hff : ff (z + ((j + 1 : ℕ) : ℚ)) k = (z + (j : ℚ) + 1) * ff (z + (j : ℚ)) (k - 1) := by
      have : z + ((j + 1 : ℕ) : ℚ) = (z + (j : ℚ)) + 1 := by push_cast; ring
      rw [this, ff_succ_k_from_km1 k hk]
    rw [hff]
    have hr : (((j + 1 : ℕ) : ℚ) - 1) = (j : ℚ) := by push_cast; ring
    rw [hr]
    have : (k : ℚ) * (Nat.factorial (k + 1) : ℚ) *
        (-(-1 : ℚ) ^ (k - j) * (Nat.choose (k - 1) j : ℚ) / (Nat.factorial (k + 1) : ℚ) *
          ((z + (j : ℚ) + 1) * ff (z + (j : ℚ)) (k - 1)) ^ 2 * R_cert (k : ℚ) (j : ℚ) z) =
        (-1 : ℚ) ^ (k - j) * ((k : ℚ) * (Nat.choose (k - 1) j : ℚ)) *
          (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
          (-((z + (j : ℚ) + 1) ^ 2 * R_cert (k : ℚ) (j : ℚ) z)) := by
      field_simp [hfac]
    rw [this, hch]
    ring
  · have hjeq : j = k := by omega
    subst j
    simp [G_term]

private lemma scale_G_cur (k j : ℕ) (hk : 2 ≤ k) (hj : j ≤ k) (z : ℚ) :
    (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * G_term k j z =
      (-1 : ℚ) ^ (k - j) * (Nat.choose k j : ℚ) * (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
        ((j : ℚ) * (z + (j : ℚ) - (k : ℚ) + 1) ^ 2 * R_cert (k : ℚ) ((j : ℚ) - 1) z) := by
  by_cases hj1 : 1 ≤ j
  · have hcond : 1 ≤ j ∧ j ≤ k := ⟨hj1, hj⟩
    have hfac : (Nat.factorial (k + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (k + 1)
    have hch : (k : ℚ) * (Nat.choose (k - 1) (j - 1) : ℚ) = (j : ℚ) * (Nat.choose k j : ℚ) := by
      have h := choose_mul_pred_both k j (by omega) hj1 hj
      exact_mod_cast h
    simp only [G_term, if_pos hcond]
    rw [ff_k_from_km1 k hk (z + (j : ℚ))]
    have : (k : ℚ) * (Nat.factorial (k + 1) : ℚ) *
        ((-1 : ℚ) ^ (k - j) * (Nat.choose (k - 1) (j - 1) : ℚ) / (Nat.factorial (k + 1) : ℚ) *
          (ff (z + (j : ℚ)) (k - 1) * (z + (j : ℚ) - ((k : ℚ) - 1))) ^ 2 *
          R_cert (k : ℚ) ((j : ℚ) - 1) z) =
        (-1 : ℚ) ^ (k - j) * ((k : ℚ) * (Nat.choose (k - 1) (j - 1) : ℚ)) *
          (ff (z + (j : ℚ)) (k - 1)) ^ 2 *
          ((z + (j : ℚ) - (k : ℚ) + 1) ^ 2 * R_cert (k : ℚ) ((j : ℚ) - 1) z) := by
      field_simp [hfac]; ring
    rw [this, hch]
    ring
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [G_term]

lemma zeilberger_step (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : j ≤ k) (z : ℚ) :
    ((k : ℚ) + 2) * F_term (k + 1) j z -
      2 * (2 * (k : ℚ) + 1) * z * F_term k j z -
      ((k : ℚ) - 1) * (k : ℚ) ^ 2 * F_term (k - 1) j z =
    G_term k (j + 1) z - G_term k j z := by
  have hscale_ne : (k : ℚ) * (Nat.factorial (k + 1) : ℚ) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (by omega : k ≠ 0)
    · exact_mod_cast Nat.factorial_ne_zero (k + 1)
  apply mul_left_cancel₀ hscale_ne
  have h1 := scale_F_succ k j hk hj z
  have h2 := scale_F_cur k j hk hj z
  have h3 := scale_F_pred k j hk hj z
  have h4 := scale_G_succ k j hk hj z
  have h5 := scale_G_cur k j hk hj z
  have hlhs :
      (k : ℚ) * (Nat.factorial (k + 1) : ℚ) *
        (((k : ℚ) + 2) * F_term (k + 1) j z -
          2 * (2 * (k : ℚ) + 1) * z * F_term k j z -
          ((k : ℚ) - 1) * (k : ℚ) ^ 2 * F_term (k - 1) j z) =
      ((k : ℚ) + 2) * ((k : ℚ) * (Nat.factorial (k + 1) : ℚ) * F_term (k + 1) j z) -
        2 * (2 * (k : ℚ) + 1) * z * ((k : ℚ) * (Nat.factorial (k + 1) : ℚ) * F_term k j z) -
        (k : ℚ) * (Nat.factorial (k + 1) : ℚ) *
          (((k : ℚ) - 1) * (k : ℚ) ^ 2 * F_term (k - 1) j z) := by ring
  have hrhs :
      (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * (G_term k (j + 1) z - G_term k j z) =
      (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * G_term k (j + 1) z -
        (k : ℚ) * (Nat.factorial (k + 1) : ℚ) * G_term k j z := by ring
  rw [hlhs, hrhs, h1, h2, h3, h4, h5]
  simp only [R_cert]
  ring

theorem C_closed_rec (k : ℕ) (hk : 2 ≤ k) (z : ℚ) :
    ((k : ℚ) + 2) * C_closed (k + 1) z =
      2 * (2 * (k : ℚ) + 1) * z * C_closed k z +
      ((k : ℚ) - 1) * (k : ℚ) ^ 2 * C_closed (k - 1) z := by
  have hsum :
      ∑ j ∈ Finset.range (k + 1),
        (((k : ℚ) + 2) * F_term (k + 1) j z -
          2 * (2 * (k : ℚ) + 1) * z * F_term k j z -
          ((k : ℚ) - 1) * (k : ℚ) ^ 2 * F_term (k - 1) j z) =
      ∑ j ∈ Finset.range (k + 1), (G_term k (j + 1) z - G_term k j z) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact zeilberger_step k hk j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) z
  have htele : ∑ j ∈ Finset.range (k + 1), (G_term k (j + 1) z - G_term k j z) = 0 := by
    rw [Finset.sum_range_sub (fun j => G_term k j z) (k + 1)]
    have htop : G_term k (k + 1) z = 0 := by
      simp [G_term]
    have hbot : G_term k 0 z = 0 := by simp [G_term]
    rw [htop, hbot, sub_self]
  rw [htele] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hs1 : ∑ j ∈ Finset.range (k + 1), F_term (k + 1) j z = C_closed (k + 1) z := rfl
  have hs2 : ∑ j ∈ Finset.range (k + 1), F_term k j z = C_closed k z := by
    rw [Finset.sum_range_succ]
    simp [C_closed, F_term]
  have hs3 : ∑ j ∈ Finset.range (k + 1), F_term (k - 1) j z = C_closed (k - 1) z := by
    have hk1 : k + 1 = (k - 1) + 2 := by omega
    rw [hk1, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [C_closed, F_term]
  rw [hs1, hs2, hs3] at hsum
  linarith

lemma C_closed_neg_one (k : ℕ) (hk : 1 ≤ k) :
    C_closed k (-1) = (-1 : ℚ) ^ (k + 1) * (Nat.factorial k : ℚ) := by
  unfold C_closed
  rw [Finset.sum_eq_single 0]
  · simp only [F_term, if_pos (by omega : 0 < k), Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one, Nat.cast_zero, add_zero, ff_neg_one]
    have hfac : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hpow : (-1 : ℚ) ^ (k - 1) = (-1 : ℚ) ^ (k + 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, pow_add]; norm_num
    have hsq : ((-1 : ℚ) ^ k * (Nat.factorial k : ℚ)) ^ 2 = (Nat.factorial k : ℚ) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [hpow, hsq]
    field_simp [hfac]
  · intro j hj hne
    have hj1 : 1 ≤ j := by omega
    have hjlt : j < k := Finset.mem_range.mp hj
    simp only [F_term, if_pos hjlt]
    have harg : (-1 : ℚ) + (j : ℚ) = (j : ℚ) - 1 := by ring
    rw [harg, ff_zero_of_lt hj1 hjlt]
    ring
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (by omega))

lemma C_closed_two (z : ℚ) : C_closed 2 z = 2 * z ^ 3 := by
  simp [C_closed, Finset.sum_range_succ, F_term, ff, Nat.factorial]
  ring

lemma C_closed_three (z : ℚ) : C_closed 3 z = 5 * z ^ 4 + z ^ 2 := by
  simp [C_closed, Finset.sum_range_succ, F_term, ff, Nat.factorial]
  ring

section

open Equiv
open scoped Matrix

abbrev PermN (n : ℕ) := Equiv.Perm (Fin n)

def cycGraph {n : ℕ} (p : PermN n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j => p i = j)

noncomputable def cyc {n : ℕ} (p : PermN n) : ℕ :=
  Nat.card (cycGraph p).ConnectedComponent

lemma comp_step {n : ℕ} (p : PermN n) (i : Fin n) :
    (cycGraph p).connectedComponentMk (p i) = (cycGraph p).connectedComponentMk i := by
  by_cases hi : p i = i
  · rw [hi]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := cycGraph p) ⟨hi, Or.inr rfl⟩

/-- An invariant two-coloring chooses one color for each connected component. -/
def Paint {n : ℕ} (p : PermN n) := {f : Fin n → Bool // ∀ i, f (p i) = f i}

lemma card_paint {n : ℕ} (p : PermN n) : Nat.card (Paint p) = 2 ^ cyc p := by
  classical
  let e : ((cycGraph p).ConnectedComponent → Bool) ≃ Paint p :=
    { toFun := fun f => ⟨fun i => f ((cycGraph p).connectedComponentMk i),
          fun i => congrArg f (comp_step p i)⟩
      invFun := fun f => Quot.lift f.1 (by
        intro a b hab
        obtain ⟨w⟩ := hab
        induction w with
        | nil => rfl
        | @cons u v _ hadj _ ih =>
          apply Eq.trans _ ih
          rcases hadj.2 with e | e
          · rw [← e]; exact (f.2 u).symm
          · rw [← e]; exact f.2 v)
      left_inv := fun f => by funext c; induction c using Quot.ind with | _ i => rfl
      right_inv := fun f => by rfl }
  rw [← Nat.card_congr e, Nat.card_fun, show Nat.card Bool = 2 from Nat.card_eq_fintype_card]
  rfl

abbrev ins {n : ℕ} (a : Fin (n+1)) (p : PermN n) : PermN (n+1) :=
  Perm.decomposeFin.symm (a, p)

/-- Inserting a vertex either creates a free color or identifies it with an old color. -/
lemma paint_ins {n : ℕ} (a : Fin (n+1)) (p : PermN n) (f : Fin (n+1) → Bool) :
    (∀ i, f (ins a p i) = f i) ↔
      f a = f 0 ∧ ∀ i : Fin n, f (p i).succ = f i.succ := by
  have swap_eq (h : f a = f 0) (j : Fin (n+1)) : f (swap 0 a j) = f j := by
    by_cases hj : j = 0
    · simpa [hj] using h
    by_cases ha : j = a
    · simpa [ha] using h.symm
    rw [swap_apply_of_ne_of_ne hj ha]
  constructor
  · intro h
    have hz : f a = f 0 := by simpa [ins] using h 0
    refine ⟨hz, fun j => ?_⟩
    simpa only [ins, Perm.decomposeFin_symm_apply_succ, swap_eq hz] using h j.succ
  · rintro ⟨hz, hs⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ins] using hz
    · simpa only [ins, Perm.decomposeFin_symm_apply_succ, swap_eq hz] using hs j

lemma cyc_ins_zero {n : ℕ} (p : PermN n) : cyc (ins 0 p) = cyc p + 1 := by
  let e : Paint (ins 0 p) ≃ Bool × Paint p :=
    { toFun := fun f => (f.1 0, ⟨fun j => f.1 j.succ, ((paint_ins 0 p f.1).mp f.2).2⟩)
      invFun := fun bp => ⟨Fin.cons bp.1 bp.2.1, (paint_ins 0 p _).mpr
        ⟨rfl, fun i => by simpa using bp.2.2 i⟩⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_prod, card_paint, card_paint, show Nat.card Bool = 2 from Nat.card_eq_fintype_card] at h
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  simpa [pow_succ, Nat.mul_comm] using h

lemma cyc_ins_succ {n : ℕ} (a : Fin n) (p : PermN n) : cyc (ins a.succ p) = cyc p := by
  let e : Paint (ins a.succ p) ≃ Paint p :=
    { toFun := fun f => ⟨fun j => f.1 j.succ, ((paint_ins a.succ p f.1).mp f.2).2⟩
      invFun := fun f => ⟨Fin.cons (f.1 a) f.1, (paint_ins a.succ p _).mpr
        ⟨rfl, fun i => by simpa using f.2 i⟩⟩
      left_inv := fun f => by
        apply Subtype.ext
        funext i
        exact Fin.cases ((paint_ins a.succ p f.1).mp f.2).1 (fun _ => rfl) i
      right_inv := fun _ => rfl }
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  change 2 ^ cyc (ins a.succ p) = 2 ^ cyc p
  rw [← card_paint, ← card_paint]
  exact Nat.card_congr e

lemma cyc_conj {n : ℕ} (a p : PermN n) : cyc (a * p * a⁻¹) = cyc p := by
  let e : cycGraph p ≃g cycGraph (a * p * a⁻¹) :=
    { toEquiv := a
      map_rel_iff' := by
        intro i j
        simp [cycGraph, SimpleGraph.fromRel_adj, Perm.mul_apply] }
  exact (Nat.card_congr e.connectedComponentEquiv).symm

lemma cyc_inv {n : ℕ} (p : PermN n) : cyc p⁻¹ = cyc p := by
  have h : cycGraph p⁻¹ = cycGraph p := by
    ext i j
    simp only [cycGraph, SimpleGraph.fromRel_adj, Perm.inv_eq_iff_eq]
    tauto
  simp only [cyc, h]

lemma cyc_mul_comm {n : ℕ} (p q : PermN n) : cyc (p * q) = cyc (q * p) := by
  simpa [mul_assoc] using cyc_conj p (q * p)

lemma sum_ins {n : ℕ} (f : PermN (n+1) → ℚ) :
    ∑ p, f p = ∑ p : PermN n, (f (ins 0 p) + ∑ i : Fin n, f (ins i.succ p)) := by
  rw [← Equiv.sum_comp (Perm.decomposeFin.symm : _ ≃ PermN (n+1)) f,
    Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun p _ => Fin.sum_univ_succ _

lemma signed_cycles (x : ℚ) (n : ℕ) :
    ∑ p : PermN n, x ^ cyc p * (Perm.sign p : ℚ) = ff x n := by
  induction n with
  | zero =>
    have h : cyc (1 : PermN 0) = 0 := by simp [cyc]
    simp [h, ff, Finset.univ_unique, Unique.default_eq (1 : PermN 0)]
  | succ n ih =>
    rw [sum_ins]
    simp only [cyc_ins_zero, cyc_ins_succ, ins, Perm.decomposeFin.symm_sign,
      if_true, Fin.succ_ne_zero, if_false, one_mul, neg_one_mul, Units.val_neg, Int.cast_neg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ, ff, ← ih,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    ring

/-- Oriented simplex volume in homogeneous coordinates with leading coordinate one. -/
noncomputable def frame {k n : ℕ} (V : Fin n → Fin (k+1) → ℚ) (t : Fin (k+1) → Fin n) : ℚ :=
  (Matrix.of fun i => V (t i)).det

/-- The sum of the determinants formed by replacing one vertex follows from Cramer's rule. -/
lemma sum_update_frame {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ℚ)
    (w : Fin (k+1) → ℚ) (hA : ∀ i, A i 0 = 1) (hw : w 0 = 1) :
    ∑ i, (A.updateRow i w).det = A.det := by
  have h := congrFun (Matrix.mulVec_cramer A.transpose w) 0
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hA, hw,
    Matrix.cramer_transpose_apply] using h

/-- A swap with a spare vertex either fixes the simplex or replaces one of its vertices. -/
lemma sum_swaps_frame {k n : ℕ} (V : Fin (n+1) → Fin (k+1) → ℚ)
    (hV : ∀ a, V a 0 = 1) (t : Fin (k+1) → Fin n) (ht : Function.Injective t) :
    (∑ i : Fin n, frame V (fun j => swap 0 i.succ (t j).succ)) =
      ((n : ℚ) - k) * frame V (fun j => (t j).succ) := by
  classical
  let A := Matrix.of fun j => V (t j).succ
  let b (r : Fin (k+1)) := (A.updateRow r (V 0)).det
  have hrow (i : Fin n) :
      frame V (fun j => swap 0 i.succ (t j).succ) =
        A.det + ∑ r, if t r = i then b r - A.det else 0 := by
    by_cases hi : ∃ r, t r = i
    · obtain ⟨r, rfl⟩ := hi
      simp only [ht.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true, add_sub_cancel]
      apply congrArg Matrix.det
      ext j c
      by_cases hj : j = r
      · subst j
        change V (swap 0 (t r).succ (t r).succ) c = (A.updateRow r (V 0)) r c
        rw [swap_apply_right, Matrix.updateRow_self]
      · have hne : (t j).succ ≠ (t r).succ := fun hh => hj (ht (Fin.succ_injective _ hh))
        change V (swap 0 (t r).succ (t j).succ) c = (A.updateRow r (V 0)) j c
        rw [Matrix.updateRow_ne hj, swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne]
        rfl
    · have hne (r : Fin (k+1)) : t r ≠ i := fun he => hi ⟨r, he⟩
      simp only [hne, if_false, Finset.sum_const_zero, add_zero]
      unfold frame
      congr 1
      ext j c
      change V (swap 0 i.succ (t j).succ) c = V (t j).succ c
      rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective n).ne (hne j))]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu : ∑ r, b r = A.det := sum_update_frame A (V 0) (fun j => hV _) (hV 0)
  rw [hu]
  change _ = ((n : ℚ) - k) * A.det
  push_cast
  ring

lemma frame_top {k : ℕ} (x : ℚ) (V : Fin (k+1) → Fin (k+1) → ℚ)
    (t : Fin (k+1) → Fin (k+1)) (ht : Function.Injective t) :
    ∑ p : PermN (k+1), x ^ cyc p * frame V (fun r => p (t r)) =
      ff x (k+1) * frame V t := by
  let e : PermN (k+1) := Equiv.ofBijective t ⟨ht, Finite.surjective_of_injective ht⟩
  let A := Matrix.of V
  have h (p : PermN (k+1)) :
      frame V (fun r => p (t r)) = (Perm.sign p : ℚ) * frame V t := by
    change ((A.submatrix p id).submatrix e id).det = _ * (A.submatrix e id).det
    rw [Matrix.det_permute, Matrix.det_permute, Matrix.det_permute]
    ring
  simp_rw [h, ← mul_assoc, ← Finset.sum_mul, signed_cycles]

lemma frame_conj {k n : ℕ} (x : ℚ) (V : Fin n → Fin (k+1) → ℚ)
    (t : Fin (k+1) → Fin n) (e : PermN n) :
    ∑ p : PermN n, x ^ cyc p * frame V (fun r => p (t r)) =
      ∑ p : PermN n, x ^ cyc p * frame (fun i => V (e i)) (fun r => p (e⁻¹ (t r))) := by
  rw [← Equiv.sum_comp (MulAut.conj e).toEquiv
    (fun p : PermN n => x ^ cyc p * frame V (fun r => p (t r)))]
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply,
    cyc_conj, Perm.mul_apply, frame]

lemma frame_step {k n : ℕ} (x : ℚ) (V : Fin (n+1) → Fin (k+1) → ℚ)
    (hV : ∀ a, V a 0 = 1) (t : Fin (k+1) → Fin n) (ht : Function.Injective t) :
    ∑ p : PermN (n+1), x ^ cyc p * frame V (fun r => p (t r).succ) =
      (x + n - k) * ∑ p : PermN n,
        x ^ cyc p * frame (fun j => V j.succ) (fun r => p (t r)) := by
  rw [sum_ins, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [cyc_ins_zero, cyc_ins_succ, ins, Perm.decomposeFin_symm_apply_succ,
    swap_self, Equiv.refl_apply, pow_succ, ← Finset.mul_sum]
  rw [sum_swaps_frame V hV (fun r => p (t r)) (p.injective.comp ht)]
  unfold frame
  ring

/-- The cycle-weighted permutation sum acts by a falling factorial on affine simplex volumes. -/
lemma frame_eigen {k n : ℕ} (x : ℚ) (V : Fin n → Fin (k+1) → ℚ) (hV : ∀ a, V a 0 = 1)
    (t : Fin (k+1) → Fin n) (ht : Function.Injective t) :
    ∑ p : PermN n, x ^ cyc p * frame V (fun r => p (t r)) =
      ff (x + n - 1 - k) n * frame V t := by
  have hn : k+1 ≤ n := by simpa using Fintype.card_le_of_injective t ht
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show x + ((k+1 : ℕ) : ℚ) - 1 - k = x by push_cast; ring]
    exact frame_top x V t ht
  | succ n hkn ih =>
    have hm : ¬ Function.Surjective t := by
      intro hh
      have := Fintype.card_le_of_surjective t hh
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨a, ha⟩ : ∃ a, ∀ r, t r ≠ a := by simpa [Function.Surjective] using hm
    let e := swap 0 a
    have hz (r) : e⁻¹ (t r) ≠ 0 := by
      intro hr
      have h := congrArg e hr
      exact ha r (by simpa [e] using h)
    let u (r) := Fin.pred (e⁻¹ (t r)) (hz r)
    have hu (r) : (u r).succ = e⁻¹ (t r) := Fin.succ_pred _ _
    have hinj : Function.Injective u := fun i j hh => ht (e⁻¹.injective (by
      simpa only [hu] using congrArg Fin.succ hh))
    rw [frame_conj x V t e]
    simp_rw [← hu]
    rw [frame_step x _ (fun a => hV _) u hinj, ih _ (fun a => hV _) u hinj]
    have hs : x + (n : ℚ) - k = (x + n - 1 - k) + 1 := by ring
    have hs' : x + ((n+1 : ℕ) : ℚ) - 1 - k = x + (n : ℚ) - k := by push_cast; ring
    rw [hs', hs, ff_succ_left]
    simp [frame, hu, mul_assoc]

def point {n : ℕ} (a b : Fin n) : ℚ := if a = b then 1 else 0

/-- Pullback by a permutation on functions modulo constants, using differences from vertex zero. -/
def standard {m : ℕ} (p : PermN (m+1)) : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j =>
  point (p i.succ) j.succ - point (p 0) j.succ

noncomputable def detector {m : ℕ} (p : PermN (m+1)) : ℚ := (1 - standard p).det

lemma det_minor_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    (1 - M).det = ∑ k ∈ Finset.range (m+1), (-1 : ℚ)^k *
      ∑ S ∈ Finset.univ.powersetCard k, (M.submatrix (Subtype.val : S → Fin m) Subtype.val).det := by
  have he := Matrix.eval_charpoly M 1
  rw [map_one, Polynomial.eval_eq_sum_range] at he
  simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, one_pow, mul_one] at he
  rw [← he, ← Finset.sum_range_reflect (fun j => M.charpoly.coeff j)]
  apply Finset.sum_congr rfl
  intro k hk
  simpa using Matrix.charpoly_coeff_eq_sum_minors M k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk))

lemma all_same_conj {m : ℕ} (p : PermN (m+1)) (h : ∀ a, p.SameCycle 0 a) :
    IsConj (finRotate (m+1)) p := by
  cases m with
  | zero =>
    have he : p = finRotate 1 := by apply Equiv.ext; intro i; apply Fin.ext; omega
    rw [he]
  | succ m =>
    have hmove (a : Fin (m+2)) : p a ≠ a := by
      intro ha
      have all (b : Fin (m+2)) : a = b := ((h a).symm.trans (h b)).eq_of_left ha
      exact zero_ne_one ((all 0).symm.trans (all 1))
    have hc : p.IsCycle := ⟨0, hmove 0, fun {y} _ => h y⟩
    apply (isCycle_finRotate (n := m)).isConj hc
    simp [support_finRotate, Finset.eq_univ_iff_forall.mpr
      (fun i => Perm.mem_support.mpr (hmove i))]

/-- An invariant function separating two cycles gives a nonzero vector in the kernel. -/
lemma detector_support {m : ℕ} (p : PermN (m+1)) (hp : ¬ IsConj (finRotate (m+1)) p) :
    detector p = 0 := by
  classical
  have hn : ¬ ∀ a, p.SameCycle 0 a := fun h => hp (all_same_conj p h)
  obtain ⟨a, ha⟩ := not_forall.mp hn
  let f (i : Fin (m+1)) : ℚ := if p.SameCycle 0 i then 0 else 1
  have hz : f 0 = 0 := if_pos (Perm.SameCycle.refl _ _)
  have hp' (i) : f (p i) = f i := by simp [f]
  have hpoint (i : Fin (m+1)) : ∑ j : Fin m, point i j.succ * f j.succ = f i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [point, hz, Ne.symm (Fin.succ_ne_zero _)]
    · simp [point, ite_mul]
  have hv : (1 - standard p) *ᵥ (fun j => f j.succ) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    ext i
    simp only [Matrix.mulVec, dotProduct, standard, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      hpoint, hp', hz, sub_zero]
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j.succ = a := by
    have hne : a ≠ 0 := fun he => ha (he ▸ Perm.SameCycle.refl _ _)
    exact ⟨a.pred hne, Fin.succ_pred _ _⟩
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := j)
  simp [hj, f, ha]

def headEquiv (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by rintro (⟨⟩ | i) <;> rfl
  right_inv := fun i => Fin.cases rfl (fun _ => rfl) i

lemma affine_det {k : ℕ} (A : Matrix (Fin (k+1)) (Fin (k+1)) ℚ) (hA : ∀ i, A i 0 = 1) :
    A.det = (Matrix.of fun i j : Fin k => A i.succ j.succ - A 0 j.succ).det := by
  let B : Matrix Unit (Fin k) ℚ := Matrix.of fun _ j => A 0 j.succ
  let C : Matrix (Fin k) Unit ℚ := Matrix.of fun _ _ => 1
  let D := A.submatrix Fin.succ Fin.succ
  have he : A.submatrix (headEquiv k) (headEquiv k) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) B C D := by
    ext (i | i) (j | j) <;> simp [headEquiv, B, C, D, hA]
  rw [← Matrix.det_submatrix_equiv_self (headEquiv k) A, he, Matrix.det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [B, C, D, Matrix.mul_apply]

def faceVerts {k m : ℕ} (t : Fin k → Fin m) : Fin (k+1) → Fin (m+1) :=
  Fin.cons 0 (fun i => (t i).succ)

def faceCoords {k m : ℕ} (t : Fin k → Fin m) (a : Fin (m+1)) : Fin (k+1) → ℚ :=
  Fin.cons 1 (fun j => point a (t j).succ)

lemma faceVerts_inj {k m : ℕ} (t : Fin k → Fin m) (ht : Function.Injective t) :
    Function.Injective (faceVerts t) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact fun _ => rfl
  · simp [faceVerts, Ne.symm (Fin.succ_ne_zero _)]
  · simp [faceVerts]
  · simpa [faceVerts] using fun h => ht h

/-- A principal minor is the volume of a simplex with vertex zero adjoined. -/
lemma frame_eq_minor {k m : ℕ} (t : Fin k → Fin m) (p : PermN (m+1)) :
    frame (faceCoords t) (fun i => p (faceVerts t i)) = ((standard p).submatrix t t).det := by
  unfold frame
  rw [affine_det _ (fun _ => rfl)]
  rfl

noncomputable def minor {m : ℕ} (p : PermN (m+1)) (S : Finset (Fin m)) : ℚ :=
  ((standard p).submatrix (Subtype.val : S → Fin m) Subtype.val).det

lemma minor_one {m : ℕ} (S : Finset (Fin m)) : minor 1 S = 1 := by
  have h : (standard (1 : PermN (m+1))).submatrix (Subtype.val : S → Fin m) Subtype.val = (1 : Matrix S S ℚ) := by
    ext i j
    change point i.val.succ j.val.succ - point 0 j.val.succ = _
    simp only [point, Fin.succ_inj, if_neg (Fin.succ_ne_zero j.val).symm, sub_zero,
      Matrix.one_apply, Subtype.ext_iff]
  rw [minor, h, Matrix.det_one]

lemma minor_eigen {m k : ℕ} (x : ℚ) (S : Finset (Fin m)) (hS : S.card = k)
    (p : PermN (m+1)) :
    ∑ q : PermN (m+1), x ^ cyc q * minor (p*q) S =
      ff (x + m - k) (m+1) * minor p S := by
  classical
  let e := (Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card S = k)).symm
  let t (j : Fin k) : Fin m := (e j).1
  have ht : Function.Injective t := Subtype.val_injective.comp e.injective
  have hm (r : PermN (m+1)) : minor r S =
      frame (faceCoords t) (fun i => r (faceVerts t i)) := by
    rw [frame_eq_minor]
    exact (Matrix.det_submatrix_equiv_self e ((standard r).submatrix
      (Subtype.val : S → Fin m) Subtype.val)).symm
  simp_rw [hm, Perm.mul_apply]
  have h := frame_eigen x (fun a => faceCoords t (p a)) (fun _ => rfl)
    (faceVerts t) (faceVerts_inj t ht)
  rw [show x + ((m+1 : ℕ) : ℚ) - 1 - k = x + m - k by push_cast; ring] at h
  exact h

/-- Convolution of the cycle weight with itself on the symmetric group. -/
noncomputable def kernel {n : ℕ} (x : ℚ) (s : PermN n) : ℚ :=
  ∑ p : PermN n, x ^ cyc p * x ^ cyc (p⁻¹ * s)

lemma kernel_sum {n : ℕ} (x : ℚ) (g : PermN n → ℚ) :
    ∑ s, kernel x s * g s =
      ∑ p : PermN n, x ^ cyc p * ∑ q : PermN n, x ^ cyc q * g (p*q) := by
  simp only [kernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Equiv.sum_comp (Equiv.mulLeft p)
    (fun s : PermN n => x ^ cyc p * x ^ cyc (p⁻¹ * s) * g s), Finset.mul_sum]
  simp [mul_assoc]

lemma kernel_conj {n : ℕ} (x : ℚ) (a s : PermN n) : kernel x (a*s*a⁻¹) = kernel x s := by
  unfold kernel
  rw [← Equiv.sum_comp (MulAut.conj a).toEquiv
    (fun p : PermN n => x ^ cyc p * x ^ cyc (p⁻¹ * (a*s*a⁻¹)))]
  apply Finset.sum_congr rfl
  intro p hp
  change x ^ cyc (a*p*a⁻¹) * x ^ cyc ((a*p*a⁻¹)⁻¹ * (a*s*a⁻¹)) = _
  rw [show (a*p*a⁻¹)⁻¹ * (a*s*a⁻¹) = a*(p⁻¹*s)*a⁻¹ by group, cyc_conj, cyc_conj]

lemma kernel_cycles {n : ℕ} (x : ℚ) (s : PermN n) :
    kernel x s = ∑ p : PermN n, x ^ (cyc p + cyc (s*p)) := by
  unfold kernel
  rw [← Equiv.sum_comp (Equiv.inv (PermN n))
    (fun p : PermN n => x ^ cyc p * x ^ cyc (p⁻¹ * s))]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Equiv.inv_apply, inv_inv, cyc_inv, pow_add]
  rw [cyc_mul_comm p s]

lemma ff_nat_diag (n : ℕ) : ff (n : ℚ) n = (n.factorial : ℚ) := by
  induction n with
  | zero => simp [ff]
  | succ n ih => rw [Nat.cast_succ, ff_succ_left, ih, Nat.factorial_succ]; push_cast; ring

lemma ff_nat_lt {a n : ℕ} (h : a < n) : ff (a : ℚ) n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ff]
    by_cases ha : a = n
    · simp [ha]
    · rw [ih (by omega), zero_mul]

lemma ff_one_weight {m k : ℕ} (hk : k ≤ m) :
    ff (1 + m - k) (m+1) = if k = 0 then ((m+1).factorial : ℚ) else 0 := by
  by_cases h : k = 0
  · subst k
    simpa [add_comm] using ff_nat_diag (m+1)
  · rw [if_neg h, show (1 : ℚ) + m - k = ((m+1-k : ℕ) : ℚ) by
          rw [Nat.cast_sub (by omega : k ≤ m+1), Nat.cast_add, Nat.cast_one]; ring]
    exact ff_nat_lt (by omega)

/-- Expand the determinant against an arbitrary weight on permutations. -/
lemma weighted_minors {m : ℕ} (w : PermN (m+1) → ℚ) (L : ℕ → ℚ)
    (h : ∀ k (S : Finset (Fin m)), S.card = k → ∑ p, w p * minor p S = L k) :
    ∑ p, w p * detector p =
      ∑ k ∈ Finset.range (m+1), (-1 : ℚ)^k * (m.choose k : ℚ) * L k := by
  calc
    ∑ p, w p * detector p = ∑ p, ∑ k ∈ Finset.range (m+1),
        ∑ S ∈ Finset.univ.powersetCard k, (-1 : ℚ)^k * (w p * minor p S) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [detector, det_minor_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      unfold minor
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
      calc
        _ = ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (-1 : ℚ)^k * L k := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [← Finset.mul_sum, h k S (Finset.mem_powersetCard.mp hS).2]
        _ = _ := by simp [Finset.card_powersetCard]; ring

/-- Normalization of the determinant supported on the full cycles. -/
lemma detector_total (m : ℕ) : ∑ p : PermN (m+1), detector p = ((m+1).factorial : ℚ) := by
  have h := weighted_minors (m := m) (fun _ => 1) (fun k => ff (1 + m - k) (m+1)) (by
    intro k S hS
    simpa [minor_one] using minor_eigen 1 S hS 1)
  simp only [one_mul] at h
  rw [h, Finset.sum_eq_single 0]
  · rw [ff_one_weight (by omega : 0 ≤ m)]
    simp
  · intro k hk hne
    rw [ff_one_weight (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), if_neg hne, mul_zero]
  · simp

/-- Evaluate the same weighted determinant sum on full cycles and on principal minors. -/
lemma jackson_sum (m : ℕ) (x : ℚ) :
    kernel x (finRotate (m+1)) * ((m+1).factorial : ℚ) =
      ∑ k ∈ Finset.range (m+1), (-1 : ℚ)^k * (m.choose k : ℚ) *
        (ff (x + m - k) (m+1))^2 := by
  have h := weighted_minors (m := m) (kernel x) (fun k => (ff (x + m - k) (m+1))^2) (by
    intro k S hS
    rw [kernel_sum]
    simp_rw [minor_eigen x S hS]
    calc
      _ = ff (x + m - k) (m+1) * ∑ p : PermN (m+1), x ^ cyc p * minor p S := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ = _ := by
        have he := minor_eigen x S hS 1
        simp only [one_mul, minor_one, mul_one] at he
        rw [he, pow_two])
  rw [← h, ← detector_total m, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hc : IsConj (finRotate (m+1)) p
  · obtain ⟨a, rfl⟩ := isConj_iff.mp hc
    rw [kernel_conj]
  · rw [detector_support p hc, mul_zero, mul_zero]

lemma rotate_graph {m : ℕ} (p : PermN (m+1)) :
    SimpleGraph.fromRel (fun i j : Fin (m+1) => j.val = ((p i).val + 1) % (m+1)) =
      cycGraph (finRotate (m+1) * p) := by
  unfold cycGraph
  congr 1
  funext i j
  apply propext
  rw [Equiv.Perm.mul_apply, Fin.ext_iff, coe_finRotate]
  by_cases h : p i = Fin.last m
  · simp [h, eq_comm]
  · rw [if_neg h, Nat.mod_eq_of_lt (by have := Fin.val_lt_last h; omega)]
    exact eq_comm

lemma kernel_closed (m : ℕ) (x : ℚ) : kernel x (finRotate (m+1)) = C_closed (m+1) x := by
  have hn : ((m+1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  apply mul_right_cancel₀ hn
  rw [jackson_sum, C_closed, Finset.sum_mul, ← Finset.sum_range_reflect
    (fun j => F_term (m+1) j x * ((m+1).factorial : ℚ)) (m+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [Nat.add_sub_cancel, F_term, if_pos (by omega : m-k < m+1),
    show m - (m-k) = k by omega, Nat.choose_symm hkm, Nat.cast_sub hkm]
  rw [show x + (m : ℚ) - k = x + ((m : ℚ) - k) by ring]
  field_simp [hn]

/-- Jackson's formula for the cycle enumerator at the shifted argument. -/
theorem U_poly_eval_eq_C_closed (n : ℕ) (hn : 1 ≤ n) (x : ℚ) :
    (U_poly n).eval x = C_closed n (x - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← kernel_closed, kernel_cycles, U_poly, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [eval_pow, eval_sub, eval_X, eval_one, rotate_graph]
  rfl

end

lemma U_poly_rec (k : ℕ) (hk : 2 ≤ k) :
    Polynomial.C ((k : ℚ) + 2) * U_poly (k + 1) =
      Polynomial.C (2 * (k : ℚ) + 1) * (2 * Polynomial.X - 2) * U_poly k +
      Polynomial.C (((k : ℚ) - 1) * (k : ℚ) ^ 2) * U_poly (k - 1) := by
  apply Polynomial.funext
  intro x
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat]
  rw [U_poly_eval_eq_C_closed (k + 1) (by omega) x,
      U_poly_eval_eq_C_closed k (by omega) x,
      U_poly_eval_eq_C_closed (k - 1) (by omega) x]
  have h := C_closed_rec k hk (x - 1)
  linarith

noncomputable def B_poly (k : ℕ) : Polynomial ℚ :=
  (2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) * U_poly k - U_poly (k + 1)

lemma B_poly_rec (k : ℕ) (hk : 2 ≤ k) :
    Polynomial.C ((k : ℚ) + 3) * B_poly (k + 1) =
      Polynomial.C (k : ℚ) * (2 * Polynomial.X + Polynomial.C ((k : ℚ) + 1)) * B_poly k -
      Polynomial.C (4 * (k : ℚ)) * Polynomial.X ^ 2 * U_poly k := by
  have hU := U_poly_rec (k + 1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hU
  dsimp only [B_poly]
  simp only [Nat.cast_add, Nat.cast_one]
  have hC1 : Polynomial.C ((k : ℚ) + 1 + 2) = Polynomial.C ((k : ℚ) + 3) := by congr 1; ring
  have hC2 : Polynomial.C (2 * ((k : ℚ) + 1) + 1) = Polynomial.C (2 * (k : ℚ) + 3) := by congr 1; ring
  have hC3 : Polynomial.C (((k : ℚ) + 1 - 1) * ((k : ℚ) + 1) ^ 2) =
      Polynomial.C ((k : ℚ) * ((k : ℚ) + 1) ^ 2) := by congr 1; ring
  rw [hC1, hC2, hC3] at hU
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at hU ⊢
  linear_combination -hU

lemma B_poly_two : B_poly 2 = -(Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2) := by
  apply Polynomial.funext
  intro x
  simp only [B_poly, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X, eval_ofNat, eval_one,
    Nat.cast_ofNat]
  rw [U_poly_eval_eq_C_closed 2 (by omega) x, U_poly_eval_eq_C_closed 3 (by omega) x,
      C_closed_two, C_closed_three]
  ring

lemma B_poly_coeff_zero_one (k : ℕ) (hk : 2 ≤ k) :
    (B_poly k).coeff 0 = 0 ∧ (B_poly k).coeff 1 = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [B_poly_two]
      have h : -(Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2 : Polynomial ℚ) =
          -(Polynomial.X ^ 4) + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 := by ring
      rw [h]
      simp [coeff_X_pow]
  | succ k hk ih =>
      have hrec := B_poly_rec k hk
      have hne : (k : ℚ) + 3 ≠ 0 := by positivity
      rw [mul_assoc (C (k : ℚ)), add_mul, mul_assoc (C (4 * (k : ℚ))),
        show (2 : ℚ[X]) * X * B_poly k = C 2 * (X * B_poly k) by
          rw [map_ofNat, mul_assoc]] at hrec
      constructor <;> apply (mul_eq_zero.mp _).resolve_left hne
      · simpa only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_mul_zero, coeff_X_pow_mul',
          if_neg (by decide : ¬ 2 ≤ 0), ih.1, mul_zero, add_zero, sub_zero] using congrArg (fun p : ℚ[X] => p.coeff 0) hrec
      · simpa only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_mul, coeff_X_pow_mul',
          if_neg (by decide : ¬ 2 ≤ 1), ih.1, ih.2, mul_zero, add_zero, sub_zero] using congrArg (fun p : ℚ[X] => p.coeff 1) hrec

lemma U_poly_coeff_zero (k : ℕ) (hk : 1 ≤ k) :
    (U_poly k).coeff 0 = (-1 : ℚ) ^ (k + 1) * (Nat.factorial k : ℚ) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, U_poly_eval_eq_C_closed k hk 0, zero_sub]
  exact C_closed_neg_one k hk

theorem H1_proof : OMA.R_oeis_a001171_R1.H1 := by
  intro k hk
  change ((k : ℚ) + 3) * (B_poly (k + 1)).coeff 2 =
    (k : ℚ) * ((k : ℚ) + 1) * (B_poly k).coeff 2 -
      4 * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) * (Nat.factorial k : ℚ))
  have hrec := congr_arg (fun p : Polynomial ℚ => p.coeff 2) (B_poly_rec k hk)
  have hsplit : (2 * Polynomial.X + Polynomial.C ((k : ℚ) + 1)) * B_poly k =
      Polynomial.C 2 * (Polynomial.X * B_poly k) + Polynomial.C ((k : ℚ) + 1) * B_poly k := by
    simp only [map_ofNat]; ring
  rw [mul_assoc (Polynomial.C (k : ℚ)), hsplit, mul_assoc (Polynomial.C (4 * (k : ℚ)))] at hrec
  simp only [coeff_C_mul, coeff_sub, coeff_add, coeff_X_mul, coeff_X_pow_mul',
    le_refl, ↓reduceIte, Nat.sub_self] at hrec
  have hb1 : (B_poly k).coeff 1 = 0 := (B_poly_coeff_zero_one k hk).2
  have hu0 : (U_poly k).coeff 0 = (-1 : ℚ) ^ (k + 1) * (Nat.factorial k : ℚ) :=
    U_poly_coeff_zero k (by omega)
  rw [hb1, hu0] at hrec
  linarith


private lemma even_coeff (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℚ) + 1) * (B_poly (2*m)).coeff 2 = -(Nat.factorial (2*m) : ℚ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Nat.mul_one, B_poly_two]
    norm_num [Polynomial.coeff_X_pow_mul', Nat.factorial]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    norm_num
  | succ m hm ih =>
    have recE := H1_proof (2*m) (by omega)
    have recO := H1_proof (2*m+1) (by omega)
    change (((2*m : ℕ) : ℚ) + 3) * (B_poly (2*m+1)).coeff 2 =
      ((2*m : ℕ) : ℚ) * (((2*m : ℕ) : ℚ) + 1) * (B_poly (2*m)).coeff 2 -
        4 * ((2*m : ℕ) : ℚ) * ((-1 : ℚ)^(2*m+1) * (Nat.factorial (2*m) : ℚ)) at recE
    change (((2*m+1 : ℕ) : ℚ) + 3) * (B_poly (2*m+1+1)).coeff 2 =
      ((2*m+1 : ℕ) : ℚ) * (((2*m+1 : ℕ) : ℚ) + 1) * (B_poly (2*m+1)).coeff 2 -
        4 * ((2*m+1 : ℕ) : ℚ) * ((-1 : ℚ)^(2*m+1+1) * (Nat.factorial (2*m+1) : ℚ)) at recO
    have sign : (-1 : ℚ)^(2*m) = 1 := by rw [pow_mul]; norm_num
    rw [pow_succ, sign] at recE
    rw [pow_succ, pow_succ (-1 : ℚ) (2*m), sign, Nat.factorial_succ] at recO
    push_cast at recE recO
    have odd : ((m : ℚ)+1) * (B_poly (2*m+1)).coeff 2 =
        2 * (m : ℚ) * (Nat.factorial (2*m) : ℚ) := by
      apply mul_left_cancel₀ (by positivity : 2 * (m : ℚ) + 3 ≠ 0)
      linear_combination ((m : ℚ)+1) * recE + 2 * (m : ℚ) * (2 * (m : ℚ)+1) * ih
    rw [show 2*(m+1) = 2*m+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination recO / 2 + (2 * (m : ℚ)+1) * odd

end OMA_oeis_a001171_R1_H1

theorem OMA.solution : OMA.R_oeis_a001171_R1_H1_R1.H1 := by
  intro m hm
  exact OMA_oeis_a001171_R1_H1.even_coeff m (by omega)
