import OMAReductions.R_mo_336352_R1_H2_R1

namespace OMA.R_mo_336352_R1_H2_R1

/-- At every even argument, the family with c = 2 works precisely when
4n² + 3 has a positive divisor congruent to 7 modulo 8. -/
private theorem c_two_iff (n : ℕ) (hn : 2 ∣ n) :
    (∃ a b : ℤ, 0 < a ∧ 0 < b ∧
      (n : ℤ)^2 = 2 * (4*a*b-a-b)-b) ↔
    ∃ d : ℕ, d % 8 = 7 ∧ d ∣ 4*n^2+3 := by
  obtain ⟨m, rfl⟩ := hn
  let T : ℤ := 2*(m:ℤ)^2
  have he : 4*((2*m : ℕ):ℤ)^2+3 = 8*T+3 := by dsimp [T]; ring
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    let D : ℤ := 4*b-1
    let Q : ℤ := 8*a-3
    have hD : 0 < D := by dsimp [D]; omega
    have hQ : 0 < Q := by dsimp [Q]; omega
    have hprod : 4*((2*m:ℕ):ℤ)^2+3 = D*Q := by
      dsimp only [D,Q]; linear_combination 4*h
    have hlin : 3*D = 8*(D*a-T)-3 := by
      dsimp only [Q] at hprod
      linear_combination hprod - he
    refine ⟨D.toNat, ?_, Q.toNat, ?_⟩
    · omega
    · zify
      rw [Int.toNat_of_nonneg hD.le, Int.toNat_of_nonneg hQ.le]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hprod
  · rintro ⟨d,hdr,k,hp⟩
    have Dpos : 0 < d := by omega
    have Kpos : 0 < k := by
      by_contra! h
      have hk : k=0 := by omega
      rw [hk,Nat.mul_zero] at hp
      omega
    let D : ℤ := d
    let K : ℤ := k
    have hprod : 4*((2*m:ℕ):ℤ)^2+3 = D*K := by dsimp only [D,K]; exact_mod_cast hp
    have hD : 0 < D := by dsimp only [D]; exact_mod_cast Dpos
    have hK : 0 < K := by dsimp only [K]; exact_mod_cast Kpos
    have hres : D%8=7 := by dsimp only [D]; exact_mod_cast hdr
    let j := D/8
    have hdj : D = 8*j+7 := by dsimp [j]; omega
    have hlin : K+3 = 8*((j+1)*K-T) := by
      rw [hdj] at hprod
      linear_combination hprod-he
    have hk5 : K%8=5 := by omega
    refine ⟨(K+3)/8, (D+1)/4, by omega, by omega, ?_⟩
    have hk : K = 8*((K+3)/8)-3 := by omega
    have hd : D = 4*((D+1)/4)-1 := by omega
    rw [hk,hd] at hprod
    nlinarith only [hprod]

private theorem prime_criterion (k : ℕ) :
    (∃ d : ℕ, d % 8 = 7 ∧ d ∣ 4 * (6 * k)^2 + 3) ↔
      ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ p ∣ 48 * k^2 + 1 := by
  have he : 4 * (6 * k)^2 + 3 = 3 * (48 * k^2 + 1) := by ring
  rw [he]
  constructor
  · rintro ⟨d, hd, hdv⟩
    by_contra hn
    have hres : ∀ a : ℕ, a ∣ 3 * (48 * k^2 + 1) → a % 8 = 1 ∨ a % 8 = 3 := by
      apply induction_on_primes
      · simp
      · simp
      · intro p a hp ih hpa
        have hpv := dvd_trans (dvd_mul_right p a) hpa
        have hav := dvd_trans (dvd_mul_left a p) hpa
        have hrp : p % 8 = 1 ∨ p % 8 = 3 := by
          rcases hp.dvd_mul.mp hpv with hp3 | hpk
          · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
            subst p
            decide
          · have hnot : ¬ (p % 8 = 5 ∨ p % 8 = 7) := fun h => hn ⟨p,hp,h,hpk⟩
            have hodd : ¬ 2 ∣ p := by
              intro h2
              have := h2.trans hpk
              omega
            omega
        rw [Nat.mul_mod]
        rcases hrp with h | h <;> rcases ih hav with h' | h' <;> simp [h,h']
    have := hres d hdv
    omega
  · rintro ⟨p, hp, h5 | h7, hpk⟩
    · refine ⟨3 * p, ?_, Nat.mul_dvd_mul_left 3 hpk⟩
      rw [Nat.mul_mod, h5]
    · exact ⟨p, h7, dvd_trans hpk (dvd_mul_left _ _)⟩

end OMA.R_mo_336352_R1_H2_R1

open OMA.R_mo_336352_R1_H2_R1 in
theorem OMA.solution : OMA.R_mo_336352_R1_H2_R1.H1 := by
  intro k
  exact (c_two_iff (6*k) (by omega)).trans (prime_criterion k)
