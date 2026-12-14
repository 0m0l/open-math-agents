import OMAReductions.R_oeis_a400795_R1

/-! A prime pair p and 2p−1 eliminates all large gcd candidates:
a divisor of 2(2p−1) greater than two is already too large for
the quadratic factor equation. Requiring 4p+1 to be prime
gives a concrete admissible triple of linear forms. -/
namespace OMA.R_oeis_a400795_R1_H2_R1

private def Admissible (c : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → ∃ t : ℕ, ¬r ∣ (6*t+1)*(12*t+1)*(24*t+c)

private theorem triple_admissible : Admissible 5 := by
  intro r hr
  by_cases h : r=5
  · subst r
    exact ⟨1,by decide⟩
  · refine ⟨0,?_⟩
    norm_num
    intro hd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with e | e
    · exact hr.ne_one e
    · exact h e

private theorem obstruction {r g u v : ℕ} (prime : r.Prime)
    (hg : 2<g) (hu : 0<u) (hv : 0<v) :
    2*r ≠ g^2*(u*v)+g*(u+v-1) := by
  intro eq
  have div : g ∣ 2*r := by
    refine ⟨g*(u*v)+(u+v-1),?_⟩
    rw [eq]
    ring
  obtain ⟨k,hk⟩ := div
  have pos : 0<k := by
    by_contra! z
    have ez : k=0 := by omega
    simp [ez] at hk
    have := prime.pos
    omega
  have fact : r ∣ g*k := hk ▸ dvd_mul_left r 2
  rcases prime.dvd_mul.mp fact with h | h
  · have rg := Nat.le_of_dvd (by omega : 0<g) h
    have square : g*g+g ≤ 2*r := by
      rw [eq,pow_two]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.mul_pos hu hv))
        (by simpa using Nat.mul_le_mul_left g (show 1≤u+v-1 by omega))
    have twice := Nat.mul_le_mul_left g (show 2≤g by omega)
    omega
  · have rk := Nat.le_of_dvd pos h
    have bound : g*r≤2*r := (Nat.mul_le_mul_left _ rk).trans_eq hk.symm
    exact (Nat.not_le_of_gt hg) (Nat.le_of_mul_le_mul_right bound prime.pos)

def H1 : Prop := ∀ c B : ℕ, Admissible c →
  ∃ t : ℕ, B<t ∧ (6*t+1).Prime ∧ (12*t+1).Prime ∧ (24*t+c).Prime

def H2 : Prop := Admissible 5

theorem main : H1 → H2 → OMA.R_oeis_a400795_R1.H2 := by
  intro dickson admissible B
  obtain ⟨t, large, pPrime, qPrime, third⟩ := dickson 5 B admissible
  let p := 6*t+1
  have mid : 2*p-1=12*t+1 := by dsimp [p]; omega
  have last : 4*p+1=24*t+5 := by dsimp [p]; omega
  refine ⟨p,2,by dsimp [p]; omega,pPrime,by dsimp [p]; omega,
    by dsimp [p]; omega,?_ ,?_ ,?_⟩
  · intro d hd
    rw [last] at hd
    rcases (Nat.dvd_prime third).mp hd with e | e <;> omega
  · intro d lo hi hd
    have e : d=2 := by omega
    subst d
    rw [mid] at hd
    omega
  · intro g u v hg hu hv
    rw [mid]
    exact obstruction qPrime hg hu hv

theorem admissibility_proved : H2 := triple_admissible

end OMA.R_oeis_a400795_R1_H2_R1
