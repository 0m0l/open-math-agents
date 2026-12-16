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

private def wilsonBlock (b : Fin 64) : Prop :=
  ∀ i : Fin 64, passesWilson (65 + 64 * b.val + i.val)

private instance (b : Fin 64) : Decidable (wilsonBlock b) := by
  unfold wilsonBlock
  infer_instance

-- Separate declarations keep each kernel computation local to one block.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_0 : wilsonBlock 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_1 : wilsonBlock 1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_2 : wilsonBlock 2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_3 : wilsonBlock 3 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_4 : wilsonBlock 4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_5 : wilsonBlock 5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_6 : wilsonBlock 6 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_7 : wilsonBlock 7 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_8 : wilsonBlock 8 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_9 : wilsonBlock 9 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_10 : wilsonBlock 10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_11 : wilsonBlock 11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_12 : wilsonBlock 12 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_13 : wilsonBlock 13 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_14 : wilsonBlock 14 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_15 : wilsonBlock 15 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_16 : wilsonBlock 16 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_17 : wilsonBlock 17 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_18 : wilsonBlock 18 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_19 : wilsonBlock 19 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_20 : wilsonBlock 20 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_21 : wilsonBlock 21 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_22 : wilsonBlock 22 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_23 : wilsonBlock 23 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_24 : wilsonBlock 24 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_25 : wilsonBlock 25 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_26 : wilsonBlock 26 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_27 : wilsonBlock 27 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_28 : wilsonBlock 28 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_29 : wilsonBlock 29 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_30 : wilsonBlock 30 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_31 : wilsonBlock 31 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_32 : wilsonBlock 32 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_33 : wilsonBlock 33 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_34 : wilsonBlock 34 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_35 : wilsonBlock 35 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_36 : wilsonBlock 36 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_37 : wilsonBlock 37 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_38 : wilsonBlock 38 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_39 : wilsonBlock 39 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_40 : wilsonBlock 40 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_41 : wilsonBlock 41 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_42 : wilsonBlock 42 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_43 : wilsonBlock 43 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_44 : wilsonBlock 44 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_45 : wilsonBlock 45 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_46 : wilsonBlock 46 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_47 : wilsonBlock 47 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_48 : wilsonBlock 48 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_49 : wilsonBlock 49 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_50 : wilsonBlock 50 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_51 : wilsonBlock 51 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_52 : wilsonBlock 52 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_53 : wilsonBlock 53 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_54 : wilsonBlock 54 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_55 : wilsonBlock 55 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_56 : wilsonBlock 56 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_57 : wilsonBlock 57 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_58 : wilsonBlock 58 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_59 : wilsonBlock 59 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_60 : wilsonBlock 60 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_61 : wilsonBlock 61 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_62 : wilsonBlock 62 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem certificate_63 : wilsonBlock 63 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem checked_block (c : Fin 64) : wilsonBlock c := by
  fin_cases c
  · exact certificate_0
  · exact certificate_1
  · exact certificate_2
  · exact certificate_3
  · exact certificate_4
  · exact certificate_5
  · exact certificate_6
  · exact certificate_7
  · exact certificate_8
  · exact certificate_9
  · exact certificate_10
  · exact certificate_11
  · exact certificate_12
  · exact certificate_13
  · exact certificate_14
  · exact certificate_15
  · exact certificate_16
  · exact certificate_17
  · exact certificate_18
  · exact certificate_19
  · exact certificate_20
  · exact certificate_21
  · exact certificate_22
  · exact certificate_23
  · exact certificate_24
  · exact certificate_25
  · exact certificate_26
  · exact certificate_27
  · exact certificate_28
  · exact certificate_29
  · exact certificate_30
  · exact certificate_31
  · exact certificate_32
  · exact certificate_33
  · exact certificate_34
  · exact certificate_35
  · exact certificate_36
  · exact certificate_37
  · exact certificate_38
  · exact certificate_39
  · exact certificate_40
  · exact certificate_41
  · exact certificate_42
  · exact certificate_43
  · exact certificate_44
  · exact certificate_45
  · exact certificate_46
  · exact certificate_47
  · exact certificate_48
  · exact certificate_49
  · exact certificate_50
  · exact certificate_51
  · exact certificate_52
  · exact certificate_53
  · exact certificate_54
  · exact certificate_55
  · exact certificate_56
  · exact certificate_57
  · exact certificate_58
  · exact certificate_59
  · exact certificate_60
  · exact certificate_61
  · exact certificate_62
  · exact certificate_63

private theorem wilson_exception {n : ℕ} (hlo : 65 ≤ n) (hhi : n ≤ 4160)
    (hp : (n+1).Prime) (hWilson : (n+1)^2 ∣ n.factorial+1) : n = 562 := by
  let b : Fin 64 := ⟨(n-65)/64, by omega⟩
  let i : Fin 64 := ⟨(n-65)%64, Nat.mod_lt _ (by decide)⟩
  have hi : 65 + 64 * b.val + i.val = n := by dsimp [b,i]; omega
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
