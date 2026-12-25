import OMAReductions.R_Erdos1087_erdos_1087_R3

namespace OMA.R_Erdos1087_erdos_1087_R3_H2_R1

open scoped EuclideanGeometry Classical

/-- Split a collision of two distinct edges according to whether they meet.
In the shared-vertex case one point of the four-set remains free. -/
def H1 : Prop :=
  ∀ P : Finset ℝ², Erdos1087.degenerateCount P ≤ P.card * ((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c).card + ((P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d).card

/-- A near-quadratic estimate for incidences of points with perpendicular
bisectors, counting each ordered base separately. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ A N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
    ((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c).card ^ k ≤ A ^ k * P.card ^ (2 * k + 1)

/-- A near-cubic distance energy estimate restricted to disjoint edges. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ B M : ℕ, ∀ P : Finset ℝ², M ≤ P.card →
    ((P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d).card ^ k ≤ B ^ k * P.card ^ (3 * k + 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1087_erdos_1087_R3.H2 := by
  intro cover tri quad k hk
  obtain ⟨A,N,ha⟩ := tri k hk
  obtain ⟨B,M,hb⟩ := quad k hk
  refine ⟨2 * max A B, max N M, ?_⟩
  intro n hn
  let S := {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ Erdos1087.degenerateCount P = m}
  change sSup S ^ k ≤ _
  rcases S.eq_empty_or_nonempty with he | he
  · simp [he, hk.ne']
  have bd : BddAbove S := by
    refine ⟨n.choose 4, ?_⟩
    rintro m ⟨P,rfl,rfl⟩
    exact Erdos1087.degenerateCount_le P
  obtain ⟨P,hP,hval⟩ := Nat.sSup_mem he bd
  rw [← hval, ← hP]
  rw [← hP] at hn
  let T := P.card * ((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c).card
  let D := ((P ×ˢ P ×ˢ P ×ˢ P).filter fun (a,b,c,d) => a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ dist a b = dist c d).card
  have ht : T ^ k ≤ (max A B) ^ k * P.card ^ (3 * k + 1) := by
    calc
      T ^ k = P.card ^ k * ((P ×ˢ P ×ˢ P).filter fun (a,b,c) => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ dist a b = dist a c).card ^ k := mul_pow _ _ _
      _ ≤ P.card ^ k * ((max A B) ^ k * P.card ^ (2 * k + 1)) :=
        Nat.mul_le_mul_left _ ((ha P (max_le_iff.mp hn).1).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_left A B) k)))
      _ = _ := by rw [mul_left_comm, ← pow_add, show k + (2*k+1) = 3*k+1 by omega]
  have hd : D ^ k ≤ (max A B) ^ k * P.card ^ (3 * k + 1) :=
    (hb P (max_le_iff.mp hn).2).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_max_right A B) k))
  have hm : (max T D) ^ k ≤ (max A B) ^ k * P.card ^ (3 * k + 1) := by
    rcases le_total T D with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  calc
    _ ≤ (2 * max T D) ^ k := by
      apply Nat.pow_le_pow_left
      rw [two_mul]
      exact (cover P).trans (Nat.add_le_add (le_max_left T D) (le_max_right T D))
    _ ≤ _ := by rw [mul_pow, mul_pow 2 (max A B), mul_assoc]; exact Nat.mul_le_mul_left _ hm

end OMA.R_Erdos1087_erdos_1087_R3_H2_R1
