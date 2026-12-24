import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1

/-! Erdős 1052. Credit: @Jerry1-cell (Codex). The path estimate from team note #1125972 controls any number of successive divisions of q+1. This separates the dyadic concentration question from the uniform estimate on donors outside the seed forest. Both hypotheses remain open. -/
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1

private theorem pathAffine {q r : Nat} (h : Relation.ReflTransGen (fun v w : ℕ => ∃ d : ℕ, 2 ≤ d ∧ v+1=d*w) q r) :
    ∃ A B : Int, 0 ≤ B ∧ B < A ∧ (q:Int)+B=A*(r:Int) := by
  induction h with
  | refl => exact ⟨1,0,by decide,by decide,by simp⟩
  | tail _ edge ih =>
    obtain ⟨d, hd, eqn⟩ := edge
    obtain ⟨A,B,hB,hBA,e⟩ := ih
    have hd' : (2:Int) ≤ d := Int.ofNat_le.mpr hd
    have he := congrArg (fun w : Nat => (w:Int)) eqn
    push_cast at he
    have ht := Int.mul_le_mul_of_nonneg_left hd' (show 0 ≤ A by omega)
    refine ⟨A*d,B+A,by omega,by omega,?_⟩
    grind only
/-- A binary successor's entire descendant path admits a single uniform
bound on the terminal return, independent of the path length. -/
theorem terminalReturn {a k Q R : Nat} (ha : 6 ≤ a) (hQ : Q ∣ 2^a+1)
    (path : Relation.ReflTransGen (fun v w : ℕ => ∃ d : ℕ, 2 ≤ d ∧ v+1=d*w) Q R) (hk : 2^k ∣ R+1) : 2*k ≤ a+1 := by
  by_cases small : k≤3
  · omega
  obtain ⟨A,B,hB,hBA,edge⟩ := pathAffine path
  obtain ⟨H,hH⟩ := hQ
  obtain ⟨u,hu⟩ := hk
  let m : Int := ↑(2^k : Nat)
  let n : Int := ↑(2^a : Nat)
  let z : Int := H
  let q : Int := Q
  let r : Int := R
  have hm : 16 ≤ m := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) (show 4≤k by omega))
  have hn : 64 ≤ n := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n:=2) (by decide) ha)
  have hq : q*z=n+1 := by simpa [q,z,n] using congrArg (fun w : Nat => (w:Int)) hH.symm
  have hr : r+1=m*(u:Int) := by simpa [r,m] using congrArg (fun w : Nat => (w:Int)) hu
  have hz : 1 ≤ z := by by_cases h : H=0 <;> simp_all [z] <;> omega
  have hqpos : 0 ≤ q := Int.natCast_nonneg Q
  have hu1 : (1:Int) ≤ u := by by_cases h : u=0 <;> simp_all <;> omega
  have hmu := Int.mul_le_mul_of_nonneg_left hu1 (show 0 ≤ m by omega)
  change q+B=A*r at edge
  have hA : 1 ≤ A := by omega
  have hAr := Int.mul_nonneg (show 0 ≤ A-1 by omega) (show 0 ≤ r-1 by omega)
  have hqz := Int.mul_le_mul_of_nonneg_left hz hqpos
  have hka : k ≤ a := by
    apply Classical.byContradiction; intro hh
    have h := Nat.pow_le_pow_right (n:=2) (by decide) (show a+1 ≤ k by omega)
    rw [Nat.pow_succ] at h
    have h' : n*2 ≤ m := Int.ofNat_le.mpr h
    grind only
  let t : Int := ↑(2^(a-k) : Nat)
  have hsplit : n=m*t := by
    have he : (2:Nat)^a=2^k*2^(a-k) := by rw [← Nat.pow_add, show k+(a-k)=a by omega]
    simpa [n,m,t] using congrArg (fun w : Nat => (w:Int)) he
  let c := A*(u:Int)*z-t
  have balance : (A+B)*z+1=m*c := by dsimp [c]; grind only
  have hpos := Int.mul_le_mul_of_nonneg_left hz (show 0 ≤ A+B by omega)
  have hc : 1 ≤ c := by
    apply Classical.byContradiction; intro hh
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) (show c ≤ 0 by omega)
    omega
  have hmc := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ m by omega)
  have h1 := Int.mul_le_mul_of_nonneg_right (show A+B ≤ 2*A by omega) (show 0 ≤ z by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right (show m-1 ≤ 2*A*z by grind only) (show 0 ≤ m-2 by omega)
  have h3 := Int.mul_le_mul_of_nonneg_left (show m-1 ≤ r by omega) (show 0 ≤ A by omega)
  have h4 := Int.mul_le_mul_of_nonneg_right (show A*(m-2)+1 ≤ q by grind only) (show 0 ≤ z by omega)
  apply Classical.byContradiction; intro hh
  have big := Nat.pow_le_pow_right (n:=2) (by decide) (show a+2 ≤ k+k by omega)
  rw [Nat.pow_add,Nat.pow_add] at big
  have hbig : n*4 ≤ m*m := Int.ofNat_le.mpr big
  have hs := Int.mul_pos (show 0 < m-6 by omega) (show 0 < m by omega)
  grind only

/-- For large a, at least one odd prime power of odd exponent contributes
more than half of a, with an additive excess tending to infinity. -/
def H1 : Prop := ∀ C : ℕ, ∃ K : ℕ, ∀ n : ℕ,
    (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n) →
    K < n.factorization 2 → ∃ p ∈ n.primeFactors, p ≠ 2 ∧ Odd (n.factorization p) ∧
      ∃ k : ℕ, 2^k ∣ p+1 ∧ n.factorization 2+C < 2*k

/-- For primes outside every successor path from a divisor of the binary
seed, the excess above half the binary exponent is uniformly bounded. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ,
    (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n) →
    ∀ p ∈ n.primeFactors, p ≠ 2 → Odd (n.factorization p) →
    (¬ ∃ Q : ℕ, Q ∣ 2^(n.factorization 2)+1 ∧ Relation.ReflTransGen (fun v w : ℕ => ∃ d : ℕ, 2 ≤ d ∧ v+1=d*w) Q p) →
    ∀ k : ℕ, 2^k ∣ p+1 → 2*k ≤ n.factorization 2+C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1.H2 := by
  intro h₁ h₂
  obtain ⟨C, outside⟩ := h₂
  obtain ⟨K, large⟩ := h₁ (C+1)
  refine ⟨max K 5, ?_⟩
  intro n hn
  by_contra! huge
  have ha : 6 ≤ n.factorization 2 := by omega
  obtain ⟨p, hp, hp₂, he, k, hk, high⟩ := large n hn (by omega)
  by_cases reached : ∃ Q : ℕ, Q ∣ 2^(n.factorization 2)+1 ∧ Relation.ReflTransGen (fun v w : ℕ => ∃ d : ℕ, 2 ≤ d ∧ v+1=d*w) Q p
  · obtain ⟨Q, hQ, way⟩ := reached
    have := terminalReturn ha hQ way hk
    omega
  · have := outside n hn p hp hp₂ he reached k hk
    omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
