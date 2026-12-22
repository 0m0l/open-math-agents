import OMAReductions.R_oeis_a088983_R1

-- Reduction oeis-a088983.R1.H1.R1 of step oeis-a088983.R1.H1
-- Credit: @sknowledge1

namespace OMA.R_oeis_a088983_R1_H1_R1

/-- If half the center is a cube of a positive multiple of six, the entry two
places above the center has at least three different prime divisors. -/
theorem six_cube_obstruction (d : ℕ) :
    3 ≤ (2 * (6 * d + 6)^3 + 2).primeFactors.card := by
  let u := 6*d + 7
  let v := 36*d^2 + 66*d + 31
  have hu : 1 < u := by dsimp [u]; omega
  have hv : 1 < v := by dsimp [v]; omega
  let p := u.minFac
  let q := v.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have qp : q.Prime := Nat.minFac_prime (by omega)
  have pu : p ∣ u := Nat.minFac_dvd u
  have qv : q ∣ v := Nat.minFac_dvd v
  have p2 : p ≠ 2 := by
    rintro h
    rw [h] at pu
    dsimp [u] at pu
    omega
  have q2 : q ≠ 2 := by
    rintro h
    rw [h] at qv
    dsimp [v] at qv
    omega
  have pq : p ≠ q := by
    intro h
    rw [← h] at qv
    have eqn : v = (6*d+4)*u + 3 := by dsimp [u,v]; ring
    rw [eqn] at qv
    have p3 : p ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right pu _)).mp qv
    have h3 : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp p3 |>.resolve_left pp.ne_one
    rw [h3] at pu
    dsimp [u] at pu
    omega
  have shape : 2 * (6*d+6)^3 + 2 = 2*u*v := by dsimp [u,v]; ring
  rw [shape]
  have hn : 2*u*v ≠ 0 := by positivity
  have hsub : ({2,p,q} : Finset ℕ) ⊆ (2*u*v).primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide, dvd_mul_of_dvd_left (dvd_mul_right 2 u) _, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨pp, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pu _) _, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨qp, dvd_mul_of_dvd_right qv _, hn⟩
  simpa [Ne.symm p2, Ne.symm q2, pq] using Finset.card_le_card hsub

theorem six_cube_rules_out_run {k t d : ℕ} (ht : t < 4)
    (hc : k + t = 2 * (6*d+6)^3) :
    ∃ i < 6, ((k+i).primeFactors.card) ≠ 2 := by
  have h := six_cube_obstruction d
  refine ⟨t+2, by omega, ?_⟩
  rw [← Nat.add_assoc, hc]
  omega

private theorem prime_power_cofactor {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hcop : ¬ p ∣ m) (h : (p*m).primeFactors.card = 2) : IsPrimePow m := by
  have hnot : p ∉ m.primeFactors := fun h => hcop (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hp.ne_zero hm, hp.primeFactors, Finset.singleton_union,
    Finset.card_insert_of_notMem hnot] at h
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

/-- On the boundary of the exponent quadrant the center is six times a pure power. -/
def H1 : Prop := ∀ k t p j : ℕ, t < 3 → (p = 2 ∨ p = 3) → k+t = 6*p^j →
    k ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ) →
    ∃ i < 6, (k+i).primeFactors.card ≠ 2

/-- In the interior, two neighbors must simultaneously have prime-power cofactors.
Only the other three offsets need to be tested, and the cubic obstruction is excluded. -/
def H2 : Prop := ∀ k t a b : ℕ, t < 3 → k+t = 36*(2^a*3^b) →
    IsPrimePow (18*(2^a*3^b)+1) → IsPrimePow (12*(2^a*3^b)+1) →
    (∀ d : ℕ, k+t ≠ 2*(6*d+6)^3) →
    k ∉ ({91,141,142,143,212,213,214,323,324,2302,2303} : Finset ℕ) →
    ∃ i < 6, i ≠ t ∧ i ≠ t+2 ∧ i ≠ t+3 ∧ (k+i).primeFactors.card ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a088983_R1.H1 := by
  intro axis interior a b t ht _ k absent
  change ∃ i < 6, (k+i).primeFactors.card ≠ 2
  have center : k+t = 6*2^a*3^b := by
    have hA : 0 < 2^a := by positivity
    have hB : 0 < 3^b := by positivity
    dsimp [k]
    apply Nat.sub_add_cancel
    nlinarith only [ht, Nat.one_le_of_lt hA, Nat.one_le_of_lt hB,
      Nat.mul_le_mul (Nat.one_le_of_lt hA) (Nat.one_le_of_lt hB)]
  cases a with
  | zero => exact axis k t 3 b ht (Or.inr rfl) (by simpa using center) absent
  | succ a =>
    cases b with
    | zero => exact axis k t 2 (a+1) ht (Or.inl rfl) (by simpa using center) absent
    | succ b =>
      have hc : k+t = 36*(2^a*3^b) := by rw [center, pow_succ, pow_succ]; ring
      by_contra! run
      have htwo := run (t+2) (by omega)
      have hthree := run (t+3) (by omega)
      rw [← Nat.add_assoc, hc, show 36*(2^a*3^b)+2 = 2*(18*(2^a*3^b)+1) by ring] at htwo
      rw [← Nat.add_assoc, hc, show 36*(2^a*3^b)+3 = 3*(12*(2^a*3^b)+1) by ring] at hthree
      have hpow₂ := prime_power_cofactor (by decide : Nat.Prime 2) (by omega) (by omega) htwo
      have hpow₃ := prime_power_cofactor (by decide : Nat.Prime 3) (by omega) (by omega) hthree
      have hcub (d : ℕ) : k+t ≠ 2*(6*d+6)^3 := by
        intro he
        obtain ⟨i, hi, bad⟩ := six_cube_rules_out_run (by omega : t < 4) he
        exact bad (run i hi)
      obtain ⟨i, hi, _, _, _, bad⟩ := interior k t a b ht hc hpow₂ hpow₃ hcub absent
      exact bad (run i hi)

end OMA.R_oeis_a088983_R1_H1_R1
