import OMAReductions.R_oeis_a025064_R1_H2_R1

/-! Distinct nontrivial factors of n+1 yield a solution with first entry 1. -/

namespace OMA.R_oeis_a025064_R1_H2_R1_H1_R1

open OMA.S_oeis_a025064

/-- The prime shift has residue 1 modulo 3. -/
def H1 : Prop := ∀ n : ℕ, 462 < n → n % 4 = 2 → Squarefree n →
    (n+1).Prime → n % 3 = 0 → n % 5 ≠ 1 → n % 7 ≠ 3 → n % 7 ≠ 5 → Representable n

/-- The prime shift has residue 2 modulo 3. -/
def H2 : Prop := ∀ n : ℕ, 462 < n → n % 4 = 2 → Squarefree n →
    (n+1).Prime → n % 3 = 1 → n % 5 ≠ 1 → n % 7 ≠ 3 → n % 7 ≠ 5 → Representable n

theorem ofOrderedFactors {n u v : ℕ} (hu : 3 ≤ u) (huv : u < v)
    (he : n+1=u*v) : Representable n := by
  have eu : u-1+1=u := by omega
  have ev : v-1+1=v := by omega
  refine ⟨1,u-1,v-1,by omega,by omega,by omega,?_⟩
  rw [← eu, ← ev] at he
  nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R1.H1 := by
  intro first second n hn hm hs
  by_cases h5 : n % 5 = 1
  · refine ⟨2,3,(n-6)/5,by decide,by decide,by omega,?_⟩
    omega
  by_cases h73 : n % 7 = 3
  · refine ⟨2, 5, (n-10)/7, by decide, by decide, by omega, ?_⟩
    omega
  by_cases h75 : n % 7 = 5
  · refine ⟨3, 4, (n-12)/7, by decide, by decide, by omega, ?_⟩
    omega
  by_cases hp : (n+1).Prime
  · have no : n % 3 ≠ 2 := by
      intro h
      have dv : 3 ∣ n+1 := by omega
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp dv
      omega
    rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with h|h
    · exact first n hn hm hs hp h h5 h73 h75
    · exact second n hn hm hs hp h h5 h73 h75
  obtain ⟨p,pp,hpd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
  obtain ⟨v,he⟩ := hpd
  have two := pp.two_le
  have p3 : 3 ≤ p := by
    by_contra! bad
    have eq : p=2 := by omega
    rw [eq] at he
    omega
  have v3 : 3 ≤ v := by
    by_contra! bad
    have hv : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases hv with h|h|h
    · simp [h] at he
    · have eq : n+1=p := by simpa [h] using he
      exact hp (by rw [eq]; exact pp)
    · rw [h,Nat.mul_comm] at he
      omega
  rcases lt_trichotomy p v with h|h|h
  · exact ofOrderedFactors p3 h he
  · rw [← h] at he
    have hmod : (p*p)%4 = 3 := by omega
    rw [Nat.mul_mod] at hmod
    have cases : p%4=0 ∨ p%4=1 ∨ p%4=2 ∨ p%4=3 := by omega
    rcases cases with hh|hh|hh|hh <;> norm_num [hh] at hmod
  · exact ofOrderedFactors v3 h (by simpa [Nat.mul_comm] using he)

end OMA.R_oeis_a025064_R1_H2_R1_H1_R1
