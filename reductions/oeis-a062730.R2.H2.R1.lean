import OMAReductions.R_oeis_a062730_R2

/-!
# Product bound for the right gap in a Pascal-row three-term progression

Source: https://oeis.org/A062730
Credit: @kimihiro64; uses the unequal-gap target of @UlteriorAI's R2.

Keep the adjacent binomial ratios multiplied. Between indices j and k
each ratio is at least (r+1-k)/k. Three-term progression implies the total
ratio is strictly less than two. The integer inequality needs no division.
-/

namespace OMA.R_oeis_a062730_R2_H2_R1

private lemma choose_growth (r j k d : ℕ) (h : j+d ≤ k) :
    r.choose j * (r+1-k)^d ≤ r.choose (j+d) * k^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      r.choose j * (r+1-k)^(d+1) =
          (r.choose j * (r+1-k)^d) * (r+1-k) := by rw [pow_succ,mul_assoc]
      _ ≤ (r.choose (j+d) * k^d) * (r+1-k) :=
          Nat.mul_le_mul_right _ (ih (by omega))
      _ = (r.choose (j+d) * (r+1-k)) * k^d := by ring
      _ ≤ (r.choose (j+d) * (r-(j+d))) * k^d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (r.choose (j+d+1) * (j+d+1)) * k^d := by rw [Nat.choose_succ_right_eq]
      _ ≤ (r.choose (j+d+1) * k) * k^d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = r.choose (j+(d+1)) * k^(d+1) := by
        rw [show j+(d+1)=j+d+1 by omega, pow_succ]
        ac_rfl

/-- Every increasing three-term progression on the left half passes the product filter. -/
theorem new_right_gap_bound (r i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : 2*k ≤ r)
    (hap : 2*r.choose j = r.choose i + r.choose k) :
    (r+1-k)^(k-j) < 2*k^(k-j) := by
  have h := choose_growth r j k (k-j) (by omega)
  rw [show j+(k-j)=k by omega] at h
  have hi : 0 < r.choose i := Nat.choose_pos (by omega)
  have hck : r.choose k < 2*r.choose j := by omega
  have ht := h.trans_lt (Nat.mul_lt_mul_of_pos_right hck (pow_pos (by omega : 0 < k) _))
  rw [Nat.mul_comm 2 (r.choose j),Nat.mul_assoc] at ht
  by_contra! hn
  exact (not_lt_of_ge (Nat.mul_le_mul_left (r.choose j) hn)) ht

/-- These parameters pass the previous linear test but not the new product test. -/
theorem strict_gain :
    (476-468 : ℕ)*(1000-468-476) < 476 ∧
    ¬ ((1000+1-476 : ℕ)^(476-468) < 2*476^(476-468)) := by
  norm_num

private def Core (r i j k : ℕ) : Prop :=
  24 ≤ r → i < j → j < k → 2*k ≤ r →
  (i+3 ≤ j ∨ j+3 ≤ k) → (k-j)*(r-j-k) < k →
  (r+1-k)^(k-j) < 2*k^(k-j) →
  2*r.choose j = r.choose i + r.choose k → IsSquare (r+2) ∨ IsSquare (r+4)

/-- The left index gap is shorter, with the extra product restriction. -/
def H1 : Prop := ∀ r i j k : ℕ, j-i < k-j → Core r i j k

/-- The right index gap is shorter, with the extra product restriction. -/
def H2 : Prop := ∀ r i j k : ℕ, k-j < j-i → Core r i j k

theorem main : H1 → H2 → OMA.R_oeis_a062730_R2.H2 := by
  intro h₁ h₂ r i j k hr hij hjk hk hne hwide hlin hap
  have hprod := new_right_gap_bound r i j k hij hjk hk hap
  rcases lt_or_gt_of_ne hne with h | h
  · exact h₁ r i j k h hr hij hjk hk hwide hlin hprod hap
  · exact h₂ r i j k h hr hij hjk hk hwide hlin hprod hap

end OMA.R_oeis_a062730_R2_H2_R1

