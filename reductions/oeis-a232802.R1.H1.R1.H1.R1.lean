import OMAReductions.R_oeis_a232802_R1_H1_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a232802.R1.H1.R1.H1

/-!
Among the prime successors for indices 65 through 4160, the Wilson
condition leaves only 563. The shifted prime 569 rules out that index.
For larger indices, the prime valuation is even, and at valuation two
the quotient by the successor squared is a nonzero quadratic residue.
-/
namespace OMA.R_oeis_a232802_R1_H1_R1_H1_R1

private def factorialResidue (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n+1 => ((n+1) * factorialResidue m n) % m

private theorem factorialResidue_eq (m n : ℕ) : factorialResidue m n = n.factorial % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialResidue, ih, Nat.factorial_succ,
      Nat.mul_mod (n+1) n.factorial m, Nat.mul_mod (n+1) (n.factorial % m) m, Nat.mod_mod]

private def passesWilson (n : ℕ) : Prop :=
  ¬ (n+1).Prime ∨ n = 562 ∨
    (factorialResidue ((n+1)^2) n + 1) % (n+1)^2 ≠ 0

private instance (n : ℕ) : Decidable (passesWilson n) := by
  unfold passesWilson
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem checked_block (block : Fin 16) :
    ∀ i : Fin 256, passesWilson (65 + 256 * block.val + i.val) := by
  fin_cases block <;> decide +kernel

private theorem wilson_exception {n : ℕ} (hlo : 65 ≤ n) (hhi : n ≤ 4160)
    (hp : (n+1).Prime) (hWilson : (n+1)^2 ∣ n.factorial+1) : n = 562 := by
  let b : Fin 16 := ⟨(n-65)/256, by omega⟩
  let i : Fin 256 := ⟨(n-65)%256, Nat.mod_lt _ (by decide)⟩
  have hi : 65 + 256 * b.val + i.val = n := by dsimp [b,i]; omega
  have h := checked_block b i
  rw [hi] at h
  rcases h with hn | heq | hm
  · exact (hn hp).elim
  · exact heq
  · rw [factorialResidue_eq] at hm
    have hOne : 1 % (n+1)^2 = 1 := Nat.mod_eq_of_lt
      ((by omega : 1 < n+1).trans_le (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _))
    have hMod := Nat.mod_eq_zero_of_dvd hWilson
    conv at hMod => lhs; rw [Nat.add_mod, hOne]
    exact (hm hMod).elim

set_option maxRecDepth 8192 in
private theorem shifted_569_fails :
    ¬ IsSquare ((Nat.factorial 6 : ZMod 569) *
      ((Nat.factorial 6 : ZMod 569) + (-1)^(6+1))) := by
  have hEq : (Nat.factorial 6 : ZMod 569) *
      ((Nat.factorial 6 : ZMod 569) + (-1)^(6+1)) = 459 := by decide +kernel
  have hCert : ¬ ∃ x : ZMod 569, (459 : ZMod 569) = x^2 := by decide +kernel
  intro hSquare
  rw [hEq] at hSquare
  exact hCert ((isSquare_iff_exists_sq _).mp hSquare)

private theorem higher_power {n y : ℕ} (hp : (n+1).Prime)
    (hy : n.factorial+1 = y^2) (hDvd : (n+1)^3 ∣ n.factorial+1) :
    (n+1)^4 ∣ n.factorial+1 := by
  letI : Fact (n+1).Prime := ⟨hp⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    norm_num at hy
  have hVal : padicValNat (n+1) (n.factorial+1) = 2 * padicValNat (n+1) y := by
    rw [hy, padicValNat.pow 2 hy0]
  have hD (j : ℕ) : (n+1)^j ∣ n.factorial+1 ↔ j ≤ padicValNat (n+1) (n.factorial+1) :=
    padicValNat_dvd_iff_le_of_ne_one hp.ne_one (Nat.succ_ne_zero _)
  have h3 := (hD 3).mp hDvd
  exact (hD 4).mpr (by omega)

private theorem low_valuation_residue {n y : ℕ} (hp : (n+1).Prime)
    (hy : n.factorial+1 = y^2) (hTwo : (n+1)^2 ∣ n.factorial+1)
    (hThree : ¬ (n+1)^3 ∣ n.factorial+1) :
    let c := (((n.factorial+1)/(n+1)^2 : ℕ) : ZMod (n+1))
    c ≠ 0 ∧ IsSquare c := by
  dsimp only
  have hD : n+1 ∣ n.factorial+1 := (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hTwo
  rw [hy] at hD
  obtain ⟨u,hu⟩ := hp.dvd_of_dvd_pow hD
  have hPos : 0 < (n+1)^2 := by positivity
  have hQuot : (n.factorial+1)/(n+1)^2 = u^2 := by
    rw [hy, hu, mul_pow, Nat.mul_div_cancel_left _ hPos]
  rw [hQuot]
  refine ⟨?_, (isSquare_iff_exists_sq _).2 ⟨(u : ZMod (n+1)), by simp⟩⟩
  intro hZero
  have hDiv : n+1 ∣ u^2 := (ZMod.natCast_eq_zero_iff _ _).mp hZero
  obtain ⟨c,hc⟩ := hDiv
  apply hThree
  refine ⟨c, ?_⟩
  rw [hy, hu, mul_pow, hc]
  ring

/-- The Wilson prime has valuation exactly two and a nonzero square quotient modulo the prime. -/
def H1 : Prop := ∀ n k : ℕ, 4160 < n → Odd k → (n+1).Prime →
    (n+1)^2 ∣ n.factorial+1 → ¬ (n+1)^3 ∣ n.factorial+1 →
    (let c := (((n.factorial+1)/(n+1)^2 : ℕ) : ZMod (n+1)); c ≠ 0 ∧ IsSquare c) →
    (∀ j : ℕ, (n+j+1).Prime →
      IsSquare ((j.factorial : ZMod (n+j+1)) *
        ((j.factorial : ZMod (n+j+1)) + (-1)^(j+1)))) →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a+1)

/-- The Wilson prime divides the factorial plus one to at least the fourth power. -/
def H2 : Prop := ∀ n k : ℕ, 4160 < n → Odd k → (n+1).Prime →
    (n+1)^4 ∣ n.factorial+1 →
    (∀ j : ℕ, (n+j+1).Prime →
      IsSquare ((j.factorial : ZMod (n+j+1)) *
        ((j.factorial : ZMod (n+j+1)) + (-1)^(j+1)))) →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a+1)

theorem main : H1 → H2 → OMA.R_oeis_a232802_R1_H1_R1.H1 := by
  intro low high n k hlo hk hp hTwo hShift a he
  have hs : n.factorial+1 = (2 * a + 1)^2 := by rw [he]; ring
  by_cases hn : 4160 < n
  · by_cases hThree : (n+1)^3 ∣ n.factorial+1
    · exact high n k hn hk hp (higher_power hp hs hThree) hShift he
    · exact low n k hn hk hp hTwo hThree (low_valuation_residue hp hs hTwo hThree) hShift he
  · have hsmall := wilson_exception hlo (by omega) hp hTwo
    subst n
    exact shifted_569_fails (hShift 6 (by norm_num))

end OMA.R_oeis_a232802_R1_H1_R1_H1_R1
