import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2_H2_R1

-- Credit: @JinhyeokYun
/-! A fixed-length product below any fixed positive rational stays a
uniform relative distance away. This extends the deficit argument
for Erdős 1052, R4.H1.R2.H2.R2.H2.R2.H2.R1.H2 to arbitrary weights.
For this target the weights are 32768 and 39366. -/

namespace WeightedSuccessorGap1052
open Finset

private theorem remove (N M x δ : ℕ) (hn : 0 < N)
    (eq : (x + 1) * N + δ = x * M) :
    ∃ d : ℕ, 0 < d ∧ N + d = M ∧ N + δ = x * d := by
  have lt : N < M := by
    by_contra! le
    nlinarith only [eq, hn, Nat.zero_le δ, Nat.mul_le_mul_left x le]
  refine ⟨M - N, by omega, by omega, ?_⟩
  have h : N + (M - N) = M := by omega
  nlinarith only [eq, congrArg (fun t : ℕ => x * t) h]

/-- The denominator weight c can even vary from one product to the next. -/
theorem gap (b k : ℕ) (hb : 0 < b) :
    ∃ B : ℕ, ∀ (P : Finset ℕ) (c δ : ℕ), P.card ≤ k → 0 < δ →
      b * (∏ p ∈ P, (p+1)) + δ = c * (∏ p ∈ P, p) →
      b * (∏ p ∈ P, (p+1)) ≤ B * δ := by
  induction k with
  | zero =>
    refine ⟨b, fun P c δ len pos _ => ?_⟩
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero len), prod_empty, mul_one]
    exact Nat.le_mul_of_pos_right b pos
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨2*B + b*(2*B+1)^(k+1), ?_⟩
    intro P c δ len pos eq
    by_cases sm : ∀ p ∈ P, p ≤ 2*B
    · calc
        _ ≤ b * ∏ _p ∈ P, (2*B+1) := Nat.mul_le_mul_left b
            (prod_le_prod (fun _ _ => Nat.zero_le _)
              (fun p hp => Nat.add_le_add_right (sm p hp) 1))
        _ = b * (2*B+1)^P.card := by rw [prod_const]
        _ ≤ b * (2*B+1)^(k+1) := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by omega) len)
        _ ≤ _ := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ pos)
    push Not at sm
    obtain ⟨p,hp,big⟩ := sm
    let N := b * ∏ q ∈ P.erase p, (q+1)
    let M := c * ∏ q ∈ P.erase p, q
    have hn : 0 < N := Nat.mul_pos hb (prod_pos fun _ _ => by omega)
    have num : b * (∏ q ∈ P, (q+1)) = (p+1) * N := by
      rw [← mul_prod_erase _ (fun q => q+1) hp]
      unfold N
      ring
    have den : c * (∏ q ∈ P, q) = p * M := by
      rw [← mul_prod_erase _ (fun q => q) hp]
      unfold M
      ring
    rw [num,den] at eq
    obtain ⟨d,hd,rest,key⟩ := remove N M p δ hn eq
    have prev : N ≤ B*d := hB (P.erase p) c d
      (by rw [card_erase_of_mem hp]; omega) hd rest
    have weight : (p+1)*d ≤ 2*δ := by
      nlinarith only [key,prev,Nat.mul_le_mul_right d big]
    rw [num]
    calc
      _ ≤ (p+1)*(B*d) := Nat.mul_le_mul_left _ prev
      _ = B*((p+1)*d) := by ring
      _ ≤ B*(2*δ) := Nat.mul_le_mul_left B weight
      _ = 2*B*δ := by ring
      _ ≤ _ := Nat.mul_le_mul_right δ (Nat.le_add_right _ _)

/-- For fixed b and k, the distinguished base is bounded even with
arbitrary natural entries and any integer weight c. -/
theorem bounded (b k : ℕ) (hb : 0 < b) :
    ∃ B : ℕ, ∀ (P : Finset ℕ) (c t : ℕ), P.card ≤ k →
      (t+1)*b*(∏ p ∈ P, (p+1)) = t*c*(∏ p ∈ P, p) → t ≤ B := by
  obtain ⟨B,hB⟩ := gap b k hb
  refine ⟨B, ?_⟩
  intro P c t len eq
  rw [mul_assoc (t+1),mul_assoc t] at eq
  obtain ⟨d,hd,rest,key⟩ := remove _ _ t 0 (Nat.mul_pos hb (prod_pos fun _ _ => by omega))
    ((Nat.add_zero _).trans eq)
  have le := hB P c d len hd rest
  rw [add_zero] at key
  rw [key] at le
  exact Nat.le_of_mul_le_mul_right le hd

end WeightedSuccessorGap1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2_H2_R1.H2 := by
  intro k
  obtain ⟨B,hB⟩ := WeightedSuccessorGap1052.bounded (2^15) k (by decide)
  apply (Set.finite_Iic B).subset
  rintro a ⟨P,len,_,eq⟩
  rw [pow_succ (2 : ℕ) a, mul_assoc (2^a) 2 19683] at eq
  exact (Nat.lt_two_pow_self (n := a)).le.trans (hB P (2*19683) (2^a) len eq)
