import OMAReductions.R_OeisA41_noPowerPartitionNumber_R1_H1_R1

/-! The four multipliers below are from Ken Ono, *Distribution of the
partition function modulo m*, Ann. of Math. 151 (2000), Corollaries 9–12.
An inflation multiplies 24k−1 by q². Repeated inflation carries the
quadratic-residue test at the endpoint back to a much smaller index.
For example the 23-adic test alone removes every odd iterate from k=1.
The remaining conjectural cases are separated from a finite computation. -/
-- Credit: @ordinarybob

namespace OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1_H2_R1

/-- Above the finite range, only indices passing every ancestral
quadratic-residue test can still give a square. -/
def H1 : Prop := ∀ k : ℕ, 100000 < k →
  (∀ q r s g : ℕ, (q,r,s,g) ∈ ([(13,6,77,6),(17,5,84,6),(19,4,75,10),(23,1,22,5)] :
      List (ℕ × ℕ × ℕ × ℕ)) →
    ∀ t j : ℕ, q*((fun a : ℕ => q^2*a+s)^[j] t)+r=k →
      ∃ x : ZMod q, x^2=(g : ZMod q)^j*(Nat.partitionNumber (q*t+r) : ZMod q)) →
  ¬ ∃ b : ℕ, 1<b ∧ b^2=Nat.partitionNumber k

/-- Four published one-step coefficient congruences, stated without
reference to square partition numbers. -/
def H2 : Prop := ∀ q r s g : ℕ, (q,r,s,g) ∈ ([(13,6,77,6),(17,5,84,6),(19,4,75,10),(23,1,22,5)] :
      List (ℕ × ℕ × ℕ × ℕ)) →
  ∀ t : ℕ, (Nat.partitionNumber (q*(q^2*t+s)+r) : ZMod q)=
    (g : ZMod q)*(Nat.partitionNumber (q*t+r) : ZMod q)

/-- The 95,000 new indices of the finite computation. -/
def H3 : Prop := ∀ k : ℕ, 5000 < k → k ≤ 100000 →
  ¬ ∃ b : ℕ, 1<b ∧ b^2=Nat.partitionNumber k

theorem inflate (h : H2) (q r s g : ℕ) (hp : (q,r,s,g) ∈ ([(13,6,77,6),(17,5,84,6),(19,4,75,10),(23,1,22,5)] :
      List (ℕ × ℕ × ℕ × ℕ))) (t j : ℕ) :
    (Nat.partitionNumber (q*((fun a : ℕ => q^2*a+s)^[j] t)+r) : ZMod q) =
      (g : ZMod q)^j*(Nat.partitionNumber (q*t+r) : ZMod q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', h q r s g hp, ih, pow_succ]
    ring

/-- A concrete infinite family removed by the reduction. The original
conjecture is unnecessary for this consequence of the published congruence. -/
theorem nonsquare_23_odd (h : H2) (j : ℕ) :
    ¬ ∃ b : ℕ, b^2=Nat.partitionNumber (23*((fun a : ℕ => 23^2*a+22)^[2*j+1] 0)+1) := by
  rintro ⟨b,hb⟩
  have he := inflate h 23 1 22 5 (by decide) 0 (2*j+1)
  simp only [Nat.mul_zero,zero_add,Nat.partitionNumber_one,Nat.cast_one,mul_one] at he
  have sq : (b : ZMod 23)^2=(5 : ZMod 23)^(2*j+1) := by
    rw [←hb,Nat.cast_pow] at he
    simpa only [Nat.cast_ofNat] using he
  have unitTest : ∀ y : ZMod 23, y^22=0 ∨ y^22=1 := by decide
  have v := congrArg (fun x : ZMod 23 => x^11) sq
  change ((b : ZMod 23)^2)^11=((5 : ZMod 23)^(2*j+1))^11 at v
  have sign : ((5 : ZMod 23)^(2*j+1))^11 = -1 := by
    rw [← pow_mul,Nat.mul_comm (2*j+1) 11,pow_mul,show (5 : ZMod 23)^11 = -1 from by decide,
      pow_succ,pow_mul]
    simp
  rw [← pow_mul,sign] at v
  rcases unitTest b with hz|ho
  · rw [show 2*11=22 by decide,hz] at v
    exact (by decide : (0 : ZMod 23)≠ -1) v
  · rw [show 2*11=22 by decide,ho] at v
    exact (by decide : (1 : ZMod 23)≠ -1) v

theorem main : H1 → H2 → H3 → OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1.H2 := by
  intro residual ono finite k hk
  by_cases small : k ≤ 100000
  · exact finite k hk small
  rintro ⟨b,hb,eq⟩
  apply residual k (by omega) _ ⟨b,hb,eq⟩
  intro q r s g hp t j index
  refine ⟨(b : ZMod q),?_⟩
  have v := inflate ono q r s g hp t j
  rw [index,← eq,Nat.cast_pow] at v
  exact v

end OMA.R_OeisA41_noPowerPartitionNumber_R1_H1_R1_H2_R1
