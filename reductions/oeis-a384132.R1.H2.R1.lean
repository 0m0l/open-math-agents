import OMAReductions.R_oeis_a384132_R1

/-! Scaling a representation gives a representation of every positive
multiple. Strong induction therefore leaves primes and only finitely
many composite kernels. Six explicit identities remove further
divisibility classes from both searches. -/
namespace OMA.R_oeis_a384132_R1_H2_R1

open OMA.S_oeis_a384132

private theorem scale {d k : ℕ} (positive : 0<k)
    (rep : IsSumOfFourDistinctCubes d) : IsSumOfFourDistinctCubes (d*k) := by
  obtain ⟨x,y,z,w,hx,hxy,hyz,hzw,eq⟩ := rep
  refine ⟨x*k,y*k,z*k,w*k,Nat.mul_pos hx positive, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right hxy positive
  · exact Nat.mul_lt_mul_of_pos_right hyz positive
  · exact Nat.mul_lt_mul_of_pos_right hzw positive
  · simp only [mul_pow]
    rw [← add_mul, ← add_mul, ← add_mul, eq]

private theorem liftFactor {d k : ℕ} (positive : 0<k) (div : d∣k)
    (rep : IsSumOfFourDistinctCubes d) : IsSumOfFourDistinctCubes k := by
  obtain ⟨j,rfl⟩ := div
  exact scale (by by_contra! h; interval_cases j; simp at positive) rep

private def SmallDivisor (k : ℕ) : Prop :=
  13∣k ∨ 14∣k ∨ 18∣k ∨ 20∣k ∨ 23∣k ∨ 24∣k

private theorem fromSmallDivisor {k : ℕ} (pos : 0<k) (h : SmallDivisor k) :
    IsSumOfFourDistinctCubes k := by
  rcases h with h | h | h | h | h | h
  · exact liftFactor pos h ⟨1,5,7,12,by decide,by decide,by decide,by decide,by decide⟩
  · exact liftFactor pos h ⟨2,3,8,13,by decide,by decide,by decide,by decide,by decide⟩
  · exact liftFactor pos h ⟨4,7,8,17,by decide,by decide,by decide,by decide,by decide⟩
  · exact liftFactor pos h ⟨11,12,13,14,by decide,by decide,by decide,by decide,by decide⟩
  · exact liftFactor pos h ⟨6,14,15,18,by decide,by decide,by decide,by decide,by decide⟩
  · exact liftFactor pos h ⟨5,14,16,19,by decide,by decide,by decide,by decide,by decide⟩

def H1 : Prop := ∀ k : ℕ, 121<k → k.Prime → IsSumOfFourDistinctCubes k

def H2 : Prop := ∀ a b : ℕ, 2≤a → 2≤b → a≤121 → b≤121 →
  121<a*b → ¬ SmallDivisor (a*b) → IsSumOfFourDistinctCubes (a*b)

theorem main : H1 → H2 → OMA.R_oeis_a384132_R1.H2 := by
  intro primes finite
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro large
    by_cases h : k.Prime
    · exact primes k large h
    by_cases quick : SmallDivisor k
    · exact fromSmallDivisor (by omega) quick
    obtain ⟨d,div,dtwo,dlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega : 2≤k) h
    obtain ⟨e,eq⟩ := div
    have etwo : 2≤e := by
      by_contra! he
      interval_cases e <;> simp_all
    have elt : e<k := by
      have h := Nat.mul_le_mul_right e dtwo
      omega
    by_cases ld : 121<d
    · exact liftFactor (by omega) ⟨e,eq⟩ (ih d dlt ld)
    by_cases le : 121<e
    · exact liftFactor (by omega) ⟨d,by rw [Nat.mul_comm,← eq]⟩ (ih e elt le)
    rw [eq] at large quick ⊢
    exact finite d e dtwo etwo (by omega) (by omega) large quick

end OMA.R_oeis_a384132_R1_H2_R1
