import OMAReductions.R_oeis_a064224_R2_H2_R1

-- Reduction oeis-a064224.R2.H2.R1.H2.R1 of step oeis-a064224.R2.H2.R1.H2
-- Credit: @Deldor14

namespace OMA.R_oeis_a064224_R2_H2_R1_H2_R1

lemma peel (y n : ℕ) :
    y.ascFactorial (n+2) = y * (y+n+1) * (y+1).ascFactorial n := by
  rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
  ring

/-- At a center, translating by p preserves each pair of opposite factors
    modulo p squared, even when p is not prime. -/
lemma reflectPairs (m y z p : ℕ) (shift : y ≡ z [MOD p])
    (center : p ∣ y+z+2*m-1) :
    y.ascFactorial (2*m) ≡ z.ascFactorial (2*m) [MOD p^2] := by
  induction m generalizing y z with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, peel, peel]
    have hc : p ∣ y+z+2*m+1 := by
      rwa [show y+z+2*m+1 = y+z+2*(m+1)-1 by omega]
    have pair : y*(y+2*m+1) ≡ z*(z+2*m+1) [MOD p^2] := by
      apply Nat.modEq_iff_dvd.mpr
      have prod := mul_dvd_mul shift.dvd (Int.ofNat_dvd.mpr hc)
      push_cast at prod ⊢
      have factor : (z : ℤ)*(z+2*m+1) - (y : ℤ)*(y+2*m+1) =
          ((z : ℤ)-y)*(y+z+2*m+1) := by ring
      rw [pow_two, factor]
      exact prod
    exact pair.mul (ih (y+1) (z+1) (shift.add_right 1) (by
      rwa [show y+1+(z+1)+2*m-1 = y+z+2*m+1 by omega]))

/-- Any possible start in this residue class passes the same square test.
    It is enough to evaluate the product once, at z. -/
lemma centered (k x y z p : ℕ) (hk : k%4 = 2) (hz : 1 ≤ z)
    (modulus : p = k+2*z-1) (shift : y ≡ z [MOD p])
    (eq : x*(x+1) = ∏ i ∈ Finset.range k, (y+i)) :
    (2*x+1)^2 ≡ 4*z.ascFactorial k+1 [MOD p^2] := by
  have hc : p ∣ y+z+k-1 := by
    have e := shift.add_right (z+k-1)
    rw [show y+(z+k-1) = y+z+k-1 by omega, show z+(z+k-1) = p by omega] at e
    exact (e.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have he : 2*(k/2) = k := by omega
  have h := reflectPairs (k/2) y z p shift (by rwa [he])
  rw [he] at h
  rw [← Nat.ascFactorial_eq_prod_range] at eq
  rw [show (2*x+1)^2 = 4*y.ascFactorial k+1 by rw [← eq]; ring]
  exact (h.mul_left 4).add_right 1

/-- Wilson makes the discriminant at z = 3 zero modulo p = k+5. -/
lemma wilsonZero (k : ℕ) (hp : (k+5).Prime) :
    k+5 ∣ 2*(k+2).factorial + 1 := by
  let : Fact (k+5).Prime := ⟨hp⟩
  have w := ZMod.wilsons_lemma (k+5)
  rw [show k+5-1 = k+4 by omega, Nat.factorial_succ, Nat.factorial_succ] at w
  have h : (k : ZMod (k+5)) + 5 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using ZMod.natCast_self (k+5)
  push_cast at w
  rw [eq_neg_of_add_eq_zero_left h] at w
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination w

/-- A square that vanishes modulo a prime vanishes modulo its square.
    Thus no lift of y = 3 can help if this stronger test fails. -/
lemma forcedLift (k x y : ℕ) (hk : k%4 = 2) (hp : (k+5).Prime)
    (hy : y ≡ 3 [MOD k+5])
    (eq : x*(x+1) = ∏ i ∈ Finset.range k, (y+i)) :
    (k+5)^2 ∣ 2*(k+2).factorial + 1 := by
  have e := centered k x y 3 (k+5) hk (by decide) (by omega) hy eq
  have f : 2 * (3 : ℕ).ascFactorial k = (k+2).factorial := by
    rw [Nat.add_comm k 2]
    exact Nat.factorial_mul_ascFactorial 2 k
  rw [show 4*(3 : ℕ).ascFactorial k+1 = 2*(k+2).factorial+1 by rw [← f]; ring] at e
  have d : k+5 ∣ (2*x+1)^2 :=
    (e.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr (wilsonZero k hp)
  exact (e.dvd_iff (dvd_refl _)).mp (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow d) 2)

/-- The necessary condition on the Wilson quotient depends on k alone. -/
lemma quotient (k : ℕ) (hp : (k+5).Prime)
    (lifted : (k+5)^2 ∣ 2*(k+2).factorial + 1) :
    2 * (((k+4).factorial + 1)/(k+5)) ≡ 3 [MOD k+5] := by
  let : Fact (k+5).Prime := ⟨hp⟩
  have dw : k+5 ∣ (k+4).factorial + 1 := by
    have w := ZMod.wilsons_lemma (k+5)
    rw [show k+5-1 = k+4 by omega] at w
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, w, neg_add_cancel]
  apply Nat.ModEq.mul_left_cancel' (by omega : k+5 ≠ 0)
  rw [mul_left_comm, Nat.mul_div_cancel' dw, ← pow_two]
  have h := (lifted.modEq_zero_nat.mul_left ((k+4)*(k+3))).add_right ((k+5)*3)
  rw [mul_zero, zero_add] at h
  have congr : 2*((k+4).factorial+1) + (k+5)^2 =
      (k+4)*(k+3)*(2*(k+2).factorial+1)+(k+5)*3 := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [← congr] at h
  exact Nat.add_modulus_modEq_iff.mp h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
lemma finiteCheck : ∀ t : Fin 500,
    ¬ (18+4*t.val+5)^2 ∣ 2*(18+4*t.val+2).factorial + 1 := by
  decide +kernel

lemma firstRange (k : ℕ) (low : 18 ≤ k) (hk : k%4 = 2)
    (lifted : (k+5)^2 ∣ 2*(k+2).factorial + 1) : 2018 ≤ k := by
  by_contra! h
  let t : Fin 500 := ⟨(k-18)/4, by omega⟩
  have e : 18+4*t.val = k := by dsimp [t]; omega
  have bad := finiteCheck t
  rw [e] at bad
  exact bad lifted

def H1 : Prop := ∀ k : ℕ, 2018 ≤ k → k%4 = 2 →
    ∀ x y : ℕ, 1 < x → 1 < y →
    ¬ ((k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]) →
    (k+5).Prime → y ≡ 3 [MOD k+5] →
    2 * (((k+4).factorial + 1)/(k+5)) ≡ 3 [MOD k+5] →
    (∀ z p : ℕ, 1 ≤ z → z ≤ k → p = k+2*z-1 → y ≡ z [MOD p] →
      ∃ r < p^2, r^2 ≡ 4*z.ascFactorial k+1 [MOD p^2]) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

def H2 : Prop := ∀ k : ℕ, 18 ≤ k → k%4 = 2 →
    ∀ x y : ℕ, 1 < x → 1 < y →
    ¬ ((k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]) →
    (k+5).Prime → ¬ y ≡ 3 [MOD k+5] →
    (∀ z p : ℕ, 1 ≤ z → z ≤ k → p = k+2*z-1 → y ≡ z [MOD p] →
      ∃ r < p^2, r^2 ≡ 4*z.ascFactorial k+1 [MOD p^2]) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

def H3 : Prop := ∀ k : ℕ, 18 ≤ k → k%4 = 2 →
    ∀ x y : ℕ, 1 < x → 1 < y →
    ¬ ((k+1).Prime ∧ (k+1)%3 = 2 ∧ y ≡ 1 [MOD k+1]) →
    ¬ (k+5).Prime →
    (∀ z p : ℕ, 1 ≤ z → z ≤ k → p = k+2*z-1 → y ≡ z [MOD p] →
      ∃ r < p^2, r^2 ≡ 4*z.ascFactorial k+1 [MOD p^2]) →
    x*(x+1) ≠ ∏ i ∈ Finset.range k, (y+i)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a064224_R2_H2_R1.H2 := by
  intro central away composite k hk parity old extra x y hx hy base eq
  have low : 18 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at old extra
    omega
  have sieve : ∀ z p : ℕ, 1 ≤ z → z ≤ k → p = k+2*z-1 → y ≡ z [MOD p] →
      ∃ r < p^2, r^2 ≡ 4*z.ascFactorial k+1 [MOD p^2] := by
    intro z p hz _ hp h
    have e := centered k x y z p parity hz hp h eq
    have pos : 0 < p := by omega
    refine ⟨(2*x+1) % (p^2), Nat.mod_lt _ (by positivity), ?_⟩
    exact ((Nat.mod_modEq _ _).pow 2).trans e
  by_cases hp : (k+5).Prime
  · by_cases hc : y ≡ 3 [MOD k+5]
    · have h := forcedLift k x y parity hp hc eq
      exact central k (firstRange k low parity h) parity x y hx hy base hp hc
        (quotient k hp h) sieve eq
    · exact away k low parity x y hx hy base hp hc sieve eq
  · exact composite k low parity x y hx hy base hp sieve eq

end OMA.R_oeis_a064224_R2_H2_R1_H2_R1
