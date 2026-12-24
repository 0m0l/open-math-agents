import OMAReductions.R_oeis_a086818_R1

/-!
# First periods and loss of square divisors in the three-digit window

For fixed square divisors of the three early candidates the exponents lie
in one residue class modulo the lcm of the three multiplicative orders.
Start at its first exponent at least three. Moving forward by one period,
only a suffix whose every previous squared prime has order not dividing
that period can lose all its square divisors. At that previous exponent
the entire window is already covered, by strong induction.
-/

namespace OMA.R_oeis_a086818_R1_H1_R2

/-- For each choice of obstructing primes only the initial period is tested. -/
def H1 : Prop :=
  ∀ p q s : ℕ, p.Prime → q.Prime → s.Prime →
    let L := Nat.lcm (orderOf (10 : ZMod (p*p)))
      (Nat.lcm (orderOf (10 : ZMod (q*q))) (orderOf (10 : ZMod (s*s))))
    ∀ r : ℕ, 3 ≤ r → r < 3 + L →
      p*p ∣ 10^r + 11 → q*q ∣ 10^r + 101 → s*s ∣ 10^r + 110 →
      ∀ t : ℕ, 111 ≤ t → t < 1000 → 2 ≤ (Nat.digits 10 t).count 1 →
        ¬ 4 ∣ t → t % 9 ≠ 8 →
        ∃ z : ℕ, z.Prime ∧ z*z ∣ 10^r + t

/-- The propagation problem starts with a fully obstructed window. Only
suffixes with no persistent square divisor require a new witness. -/
def H2 : Prop :=
  ∀ p q s : ℕ, p.Prime → q.Prime → s.Prime →
    let L := Nat.lcm (orderOf (10 : ZMod (p*p)))
      (Nat.lcm (orderOf (10 : ZMod (q*q))) (orderOf (10 : ZMod (s*s))))
    ∀ a : ℕ, 3 ≤ a →
      p*p ∣ 10^a + 11 → q*q ∣ 10^a + 101 → s*s ∣ 10^a + 110 →
      (∀ u : ℕ, 111 ≤ u → u < 1000 → 2 ≤ (Nat.digits 10 u).count 1 →
        ∃ z : ℕ, z.Prime ∧ z*z ∣ 10^a + u) →
      ∀ t : ℕ, 111 ≤ t → t < 1000 → 2 ≤ (Nat.digits 10 t).count 1 →
        ¬ 4 ∣ t → t % 9 ≠ 8 →
        (∀ z : ℕ, z.Prime → z*z ∣ 10^a + t → ¬ orderOf (10 : ZMod (z*z)) ∣ L) →
        ∃ z : ℕ, z.Prime ∧ z*z ∣ 10^(a+L) + t

lemma move (z a L t : ℕ) (h : orderOf (10 : ZMod (z*z)) ∣ L) :
    z*z ∣ 10^(a+L) + t ↔ z*z ∣ 10^a + t := by
  have period : (10 : ZMod (z*z))^L = 1 := by
    obtain ⟨k,rfl⟩ := h
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [pow_add, period, mul_one]

lemma positive {p r t : ℕ} (hp : p.Prime) (hr : 3 ≤ r)
    (h4 : ¬ 4 ∣ t) (h25 : ¬ 25 ∣ t) (h : p*p ∣ 10^r+t) :
    0 < orderOf (10 : ZMod (p*p)) := by
  have nd : ¬ p ∣ 10 := by
    intro d
    have e : p*p ∣ 10^r :=
      (Nat.mul_dvd_mul d d).trans (pow_dvd_pow 10 (by omega : 2 ≤ r))
    have f := (Nat.dvd_add_iff_right e).mpr h
    have cases : p = 2 ∨ p = 5 := by
      rcases hp.dvd_mul.mp (show p ∣ 2 * 5 from d) with h2 | h5
      · exact Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h2 |>.resolve_left hp.ne_one)
      · exact Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 |>.resolve_left hp.ne_one)
    rcases cases with rfl | rfl
    · exact h4 f
    · exact h25 f
  have co := (hp.coprime_iff_not_dvd.mpr nd).symm
  have eu := Nat.ModEq.pow_totient (co.mul_right co)
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eu
  push_cast at eq
  exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one eq)
    (Nat.totient_pos.mpr (Nat.mul_pos hp.pos hp.pos))

lemma witness {n : ℕ} : ¬ Squarefree n ↔ ∃ z : ℕ, z.Prime ∧ z*z ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  push Not
  rfl

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a086818_R1.H1 := by
  intro first propagate r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr h11 h101 h110 t lo hi digits
    apply witness.mpr
    by_cases h4 : 4 ∣ t
    · have pow4 : 4 ∣ 10^r := dvd_trans (by decide : 4 ∣ 10^2)
        (pow_dvd_pow 10 (by omega : 2 ≤ r))
      exact ⟨2, by decide, dvd_add pow4 h4⟩
    by_cases h9 : t % 9 = 8
    · have e : 10^r ≡ 1 [MOD 9] := by
        simpa using (show 10 ≡ 1 [MOD 9] by decide).pow r
      refine ⟨3, by decide, Nat.dvd_of_mod_eq_zero ?_⟩
      rw [Nat.add_mod, show 10^r % 9 = 1 from e, h9]
    obtain ⟨p,hp,dp⟩ := witness.mp h11
    obtain ⟨q,hq,dq⟩ := witness.mp h101
    obtain ⟨s,hs,ds⟩ := witness.mp h110
    let u (z : ℕ) := orderOf (10 : ZMod (z*z))
    let L := Nat.lcm (u p) (Nat.lcm (u q) (u s))
    have pos : 0 < L := Nat.lcm_pos (positive hp hr (by decide) (by decide) dp)
      (Nat.lcm_pos (positive hq hr (by decide) (by decide) dq)
        (positive hs hr (by decide) (by decide) ds))
    by_cases start : r < 3 + L
    · exact first p q s hp hq hs r hr start dp dq ds t lo hi digits h4 h9
    let a := r - L
    have ha : 3 ≤ a := by omega
    have lt : a < r := by omega
    have eq : r = a + L := by omega
    rw [eq] at dp dq ds ⊢
    have up : u p ∣ L := Nat.dvd_lcm_left _ _
    have uq : u q ∣ L := (Nat.dvd_lcm_left _ (u s)).trans (Nat.dvd_lcm_right (u p) _)
    have us : u s ∣ L := (Nat.dvd_lcm_right (u q) _).trans (Nat.dvd_lcm_right (u p) _)
    have ep := (move p a L 11 up).mp dp
    have eq' := (move q a L 101 uq).mp dq
    have es := (move s a L 110 us).mp ds
    have prev := ih a lt ha (witness.mpr ⟨p,hp,ep⟩) (witness.mpr ⟨q,hq,eq'⟩)
      (witness.mpr ⟨s,hs,es⟩)
    by_cases keep : ∃ z : ℕ, z.Prime ∧ z*z ∣ 10^a + t ∧ u z ∣ L
    · obtain ⟨z,hz,dz,period⟩ := keep
      exact ⟨z,hz,(move z a L t period).mpr dz⟩
    exact propagate p q s hp hq hs a ha ep eq' es
      (fun b x y c => witness.mp (prev b x y c)) t lo hi digits h4 h9
      (fun z hz dz period => keep ⟨z,hz,dz,period⟩)

end OMA.R_oeis_a086818_R1_H1_R2
