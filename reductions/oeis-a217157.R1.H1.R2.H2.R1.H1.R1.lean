import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1

/-!
For n = 5m, knowing m modulo v determines (5m)^k modulo 5^k v.
Starting with each of the six residues for m, refine by factors of five.
Stop a branch when two adjacent, non-leading decimal digits are certified.
Only seven of the 3750 residue classes at the final modulus survive.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

def H1 : Prop := ∀ m : ℕ, m % 2048000000 ∈ ([1034761421, 1444361421, 1853961421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)

def H2 : Prop := ∀ m : ℕ, m % 2048000000 ∈ ([10761421, 420361421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)

def H3 : Prop := ∀ m : ℕ, m % 2048000000 ∈ ([522761421, 1341961421] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)

theorem digit_reduce (x i d : ℕ) (hi : i < d) :
    x / 10^i % 10 = (x % 10^d) / 10^i % 10 := by
  have power : 10^d = 10^i * 10^(d-i) := by rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [power, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]

private theorem certify (a v k i t : ℕ)
    (hk : 1 ≤ k ∧ k ≤ 15)
    (hd : 10^(i+2) ∣ 5^k*v)
    (hs : 10^(i+1) ≤ (5*a)^k)
    (he : (5*a)^k / 10^i % 10 = (5*a)^k / 10^(i+1) % 10) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 15 ∧ HasRepeatedDigit ((5*(a+v*t))^j) := by
  have hm : a+v*t ≡ a [MOD v] := by simp [Nat.ModEq]
  have hc := ((hm.pow k).mul_left' (5^k)).of_dvd hd
  rw [← mul_pow, ← mul_pow] at hc
  have hl : i+1 < (Nat.digits 10 ((5*(a+v*t))^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 (Nat.le_add_right a _)) k)
  refine ⟨k,hk.1,hk.2,i,hl,?_⟩
  rw [OMA.R_oeis_a217157_R1.digit_eq _ _ (by omega), OMA.R_oeis_a217157_R1.digit_eq _ _ hl,
    digit_reduce _ i (i+2) (by omega), digit_reduce _ (i+1) (i+2) (by omega), (show (5*(a+v*t))^k % 10^(i+2) = (5*a)^k % 10^(i+2) from hc),
    ← digit_reduce _ i (i+2) (by omega), ← digit_reduce _ (i+1) (i+2) (by omega)]
  exact he

private theorem lift_five (P : ℕ → Prop) (a v t : ℕ)
    (cover : ∀ j : Fin 5, ∀ q : ℕ, P ((a+v*j.val)+(5*v)*q)) : P (a+v*t) := by
  have h := cover ⟨t%5, Nat.mod_lt _ (by decide)⟩ (t/5)
  change P (a + v * (t % 5) + 5 * v * (t / 5)) at h
  rw [show a + v * (t % 5) + 5 * v * (t / 5) = a + v * (t % 5 + 5 * (t / 5)) by ring,
    Nat.mod_add_div] at h
  exact h

private theorem cover_2569421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (2569421 + 81920000 * t)) ^ k) := by
  exact certify 2569421 81920000 2 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_18953421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (18953421 + 81920000 * t)) ^ k) := by
  exact certify 18953421 81920000 12 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_35337421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (35337421 + 81920000 * t)) ^ k) := by
  exact certify 35337421 81920000 9 11 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_51721421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (51721421 + 2048000000 * t)) ^ k) := by
  exact certify 51721421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_461321421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (461321421 + 2048000000 * t)) ^ k) := by
  exact certify 461321421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_870921421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (870921421 + 2048000000 * t)) ^ k) := by
  exact certify 870921421 2048000000 11 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1280521421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1280521421 + 2048000000 * t)) ^ k) := by
  exact certify 1280521421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1690121421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1690121421 + 2048000000 * t)) ^ k) := by
  exact certify 1690121421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_51721421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (51721421 + 409600000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 51721421 409600000 t
  intro j q
  fin_cases j
  · exact cover_51721421_4 q
  · exact cover_461321421_4 q
  · exact cover_870921421_4 q
  · exact cover_1280521421_4 q
  · exact cover_1690121421_4 q

private theorem cover_133641421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (133641421 + 409600000 * t)) ^ k) := by
  exact certify 133641421 409600000 11 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_215561421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (215561421 + 2048000000 * t)) ^ k) := by
  exact certify 215561421 2048000000 9 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_625161421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (625161421 + 2048000000 * t)) ^ k) := by
  exact certify 625161421 2048000000 8 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1034761421_4 (residual : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1034761421 + 2048000000 * t)) ^ k) := by
  apply residual
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1034761421 < 2048000000)]
  decide

private theorem cover_1444361421_4 (residual : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1444361421 + 2048000000 * t)) ^ k) := by
  apply residual
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1444361421 < 2048000000)]
  decide

private theorem cover_1853961421_4 (residual : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1853961421 + 2048000000 * t)) ^ k) := by
  apply residual
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1853961421 < 2048000000)]
  decide

private theorem cover_215561421_3 (residual : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (215561421 + 409600000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 215561421 409600000 t
  intro j q
  fin_cases j
  · exact cover_215561421_4 q
  · exact cover_625161421_4 q
  · exact cover_1034761421_4 residual q
  · exact cover_1444361421_4 residual q
  · exact cover_1853961421_4 residual q

private theorem cover_297481421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (297481421 + 409600000 * t)) ^ k) := by
  exact certify 297481421 409600000 3 6 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_379401421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (379401421 + 409600000 * t)) ^ k) := by
  exact certify 379401421 409600000 12 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_51721421_2 (residual : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (51721421 + 81920000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 51721421 81920000 t
  intro j q
  fin_cases j
  · exact cover_51721421_3 q
  · exact cover_133641421_3 q
  · exact cover_215561421_3 residual q
  · exact cover_297481421_3 q
  · exact cover_379401421_3 q

private theorem cover_68105421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (68105421 + 81920000 * t)) ^ k) := by
  exact certify 68105421 81920000 3 5 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_2569421_1 (residual : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (2569421 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 2569421 16384000 t
  intro j q
  fin_cases j
  · exact cover_2569421_2 q
  · exact cover_18953421_2 q
  · exact cover_35337421_2 q
  · exact cover_51721421_2 residual q
  · exact cover_68105421_2 q

private theorem cover_5846221_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (5846221 + 16384000 * t)) ^ k) := by
  exact certify 5846221 16384000 1 2 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_9123021_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (9123021 + 16384000 * t)) ^ k) := by
  exact certify 9123021 16384000 13 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_12399821_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (12399821 + 16384000 * t)) ^ k) := by
  exact certify 12399821 16384000 14 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_15676621_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (15676621 + 16384000 * t)) ^ k) := by
  exact certify 15676621 16384000 3 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_2569421_0 (residual : H1) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (2569421 + 3276800 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 2569421 3276800 t
  intro j q
  fin_cases j
  · exact cover_2569421_1 residual q
  · exact cover_5846221_1 q
  · exact cover_9123021_1 q
  · exact cover_12399821_1 q
  · exact cover_15676621_1 q

private theorem cover_931021_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (931021 + 16384000 * t)) ^ k) := by
  exact certify 931021 16384000 13 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_4207821_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (4207821 + 16384000 * t)) ^ k) := by
  exact certify 4207821 16384000 14 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_7484621_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (7484621 + 16384000 * t)) ^ k) := by
  exact certify 7484621 16384000 3 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_10761421_4 (residual : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (10761421 + 2048000000 * t)) ^ k) := by
  apply residual
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 10761421 < 2048000000)]
  decide

private theorem cover_420361421_4 (residual : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (420361421 + 2048000000 * t)) ^ k) := by
  apply residual
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 420361421 < 2048000000)]
  decide

private theorem cover_829961421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (829961421 + 2048000000 * t)) ^ k) := by
  exact certify 829961421 2048000000 11 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1239561421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1239561421 + 2048000000 * t)) ^ k) := by
  exact certify 1239561421 2048000000 9 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1649161421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1649161421 + 2048000000 * t)) ^ k) := by
  exact certify 1649161421 2048000000 8 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_10761421_3 (residual : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (10761421 + 409600000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 10761421 409600000 t
  intro j q
  fin_cases j
  · exact cover_10761421_4 residual q
  · exact cover_420361421_4 residual q
  · exact cover_829961421_4 q
  · exact cover_1239561421_4 q
  · exact cover_1649161421_4 q

private theorem cover_92681421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (92681421 + 409600000 * t)) ^ k) := by
  exact certify 92681421 409600000 3 6 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_174601421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (174601421 + 409600000 * t)) ^ k) := by
  exact certify 174601421 409600000 12 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_256521421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (256521421 + 2048000000 * t)) ^ k) := by
  exact certify 256521421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_666121421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (666121421 + 2048000000 * t)) ^ k) := by
  exact certify 666121421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1075721421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1075721421 + 2048000000 * t)) ^ k) := by
  exact certify 1075721421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1485321421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1485321421 + 2048000000 * t)) ^ k) := by
  exact certify 1485321421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1894921421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1894921421 + 2048000000 * t)) ^ k) := by
  exact certify 1894921421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_256521421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (256521421 + 409600000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 256521421 409600000 t
  intro j q
  fin_cases j
  · exact cover_256521421_4 q
  · exact cover_666121421_4 q
  · exact cover_1075721421_4 q
  · exact cover_1485321421_4 q
  · exact cover_1894921421_4 q

private theorem cover_338441421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (338441421 + 409600000 * t)) ^ k) := by
  exact certify 338441421 409600000 11 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_10761421_2 (residual : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (10761421 + 81920000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 10761421 81920000 t
  intro j q
  fin_cases j
  · exact cover_10761421_3 residual q
  · exact cover_92681421_3 q
  · exact cover_174601421_3 q
  · exact cover_256521421_3 q
  · exact cover_338441421_3 q

private theorem cover_27145421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (27145421 + 81920000 * t)) ^ k) := by
  exact certify 27145421 81920000 3 5 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_43529421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (43529421 + 81920000 * t)) ^ k) := by
  exact certify 43529421 81920000 13 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_59913421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (59913421 + 81920000 * t)) ^ k) := by
  exact certify 59913421 81920000 12 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_76297421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (76297421 + 81920000 * t)) ^ k) := by
  exact certify 76297421 81920000 9 11 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_10761421_1 (residual : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (10761421 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 10761421 16384000 t
  intro j q
  fin_cases j
  · exact cover_10761421_2 residual q
  · exact cover_27145421_2 q
  · exact cover_43529421_2 q
  · exact cover_59913421_2 q
  · exact cover_76297421_2 q

private theorem cover_14038221_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (14038221 + 16384000 * t)) ^ k) := by
  exact certify 14038221 16384000 1 2 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_931021_0 (residual : H2) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (931021 + 3276800 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 931021 3276800 t
  intro j q
  fin_cases j
  · exact cover_931021_1 q
  · exact cover_4207821_1 q
  · exact cover_7484621_1 q
  · exact cover_10761421_1 residual q
  · exact cover_14038221_1 q

private theorem cover_111821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (111821 + 81920000 * t)) ^ k) := by
  exact certify 111821 81920000 11 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_16495821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (16495821 + 81920000 * t)) ^ k) := by
  exact certify 16495821 81920000 13 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_32879821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (32879821 + 81920000 * t)) ^ k) := by
  exact certify 32879821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_49263821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (49263821 + 81920000 * t)) ^ k) := by
  exact certify 49263821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_65647821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (65647821 + 81920000 * t)) ^ k) := by
  exact certify 65647821 81920000 7 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_111821_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (111821 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 111821 16384000 t
  intro j q
  fin_cases j
  · exact cover_111821_2 q
  · exact cover_16495821_2 q
  · exact cover_32879821_2 q
  · exact cover_49263821_2 q
  · exact cover_65647821_2 q

private theorem cover_3388621_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (3388621 + 16384000 * t)) ^ k) := by
  exact certify 3388621 16384000 3 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_6665421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (6665421 + 81920000 * t)) ^ k) := by
  exact certify 6665421 81920000 3 5 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_23049421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (23049421 + 81920000 * t)) ^ k) := by
  exact certify 23049421 81920000 2 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_39433421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (39433421 + 81920000 * t)) ^ k) := by
  exact certify 39433421 81920000 12 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_55817421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (55817421 + 81920000 * t)) ^ k) := by
  exact certify 55817421 81920000 9 11 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_72201421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (72201421 + 81920000 * t)) ^ k) := by
  exact certify 72201421 81920000 13 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_6665421_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (6665421 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 6665421 16384000 t
  intro j q
  fin_cases j
  · exact cover_6665421_2 q
  · exact cover_23049421_2 q
  · exact cover_39433421_2 q
  · exact cover_55817421_2 q
  · exact cover_72201421_2 q

private theorem cover_9942221_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (9942221 + 16384000 * t)) ^ k) := by
  exact certify 9942221 16384000 1 2 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_13219021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (13219021 + 81920000 * t)) ^ k) := by
  exact certify 13219021 81920000 10 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_29603021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (29603021 + 81920000 * t)) ^ k) := by
  exact certify 29603021 81920000 10 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_45987021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (45987021 + 81920000 * t)) ^ k) := by
  exact certify 45987021 81920000 13 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_62371021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (62371021 + 81920000 * t)) ^ k) := by
  exact certify 62371021 81920000 11 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_78755021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (78755021 + 81920000 * t)) ^ k) := by
  exact certify 78755021 81920000 10 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_13219021_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (13219021 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 13219021 16384000 t
  intro j q
  fin_cases j
  · exact cover_13219021_2 q
  · exact cover_29603021_2 q
  · exact cover_45987021_2 q
  · exact cover_62371021_2 q
  · exact cover_78755021_2 q

private theorem cover_111821_0 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (111821 + 3276800 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 111821 3276800 t
  intro j q
  fin_cases j
  · exact cover_111821_1 q
  · exact cover_3388621_1 q
  · exact cover_6665421_1 q
  · exact cover_9942221_1 q
  · exact cover_13219021_1 q

private theorem cover_1750221_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1750221 + 16384000 * t)) ^ k) := by
  exact certify 1750221 16384000 1 2 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_5027021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (5027021 + 81920000 * t)) ^ k) := by
  exact certify 5027021 81920000 10 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_21411021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (21411021 + 81920000 * t)) ^ k) := by
  exact certify 21411021 81920000 11 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_37795021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (37795021 + 81920000 * t)) ^ k) := by
  exact certify 37795021 81920000 10 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_54179021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (54179021 + 81920000 * t)) ^ k) := by
  exact certify 54179021 81920000 10 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_70563021_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (70563021 + 81920000 * t)) ^ k) := by
  exact certify 70563021 81920000 10 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_5027021_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (5027021 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 5027021 16384000 t
  intro j q
  fin_cases j
  · exact cover_5027021_2 q
  · exact cover_21411021_2 q
  · exact cover_37795021_2 q
  · exact cover_54179021_2 q
  · exact cover_70563021_2 q

private theorem cover_8303821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (8303821 + 81920000 * t)) ^ k) := by
  exact certify 8303821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_24687821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (24687821 + 81920000 * t)) ^ k) := by
  exact certify 24687821 81920000 7 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_41071821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (41071821 + 81920000 * t)) ^ k) := by
  exact certify 41071821 81920000 11 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_57455821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (57455821 + 81920000 * t)) ^ k) := by
  exact certify 57455821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_73839821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (73839821 + 81920000 * t)) ^ k) := by
  exact certify 73839821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_8303821_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (8303821 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 8303821 16384000 t
  intro j q
  fin_cases j
  · exact cover_8303821_2 q
  · exact cover_24687821_2 q
  · exact cover_41071821_2 q
  · exact cover_57455821_2 q
  · exact cover_73839821_2 q

private theorem cover_11580621_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (11580621 + 16384000 * t)) ^ k) := by
  exact certify 11580621 16384000 3 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_14857421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (14857421 + 81920000 * t)) ^ k) := by
  exact certify 14857421 81920000 9 11 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_31241421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (31241421 + 409600000 * t)) ^ k) := by
  exact certify 31241421 409600000 7 10 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_113161421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (113161421 + 2048000000 * t)) ^ k) := by
  exact certify 113161421 2048000000 8 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_522761421_4 (residual : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (522761421 + 2048000000 * t)) ^ k) := by
  apply residual
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 522761421 < 2048000000)]
  decide

private theorem cover_932361421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (932361421 + 2048000000 * t)) ^ k) := by
  exact certify 932361421 2048000000 11 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1341961421_4 (residual : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1341961421 + 2048000000 * t)) ^ k) := by
  apply residual
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by decide : 1341961421 < 2048000000)]
  decide

private theorem cover_1751561421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1751561421 + 2048000000 * t)) ^ k) := by
  exact certify 1751561421 2048000000 9 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_113161421_3 (residual : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (113161421 + 409600000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 113161421 409600000 t
  intro j q
  fin_cases j
  · exact cover_113161421_4 q
  · exact cover_522761421_4 residual q
  · exact cover_932361421_4 q
  · exact cover_1341961421_4 residual q
  · exact cover_1751561421_4 q

private theorem cover_195081421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (195081421 + 409600000 * t)) ^ k) := by
  exact certify 195081421 409600000 3 6 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_277001421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (277001421 + 409600000 * t)) ^ k) := by
  exact certify 277001421 409600000 12 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_358921421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (358921421 + 2048000000 * t)) ^ k) := by
  exact certify 358921421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_768521421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (768521421 + 2048000000 * t)) ^ k) := by
  exact certify 768521421 2048000000 11 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1178121421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1178121421 + 2048000000 * t)) ^ k) := by
  exact certify 1178121421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1587721421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1587721421 + 2048000000 * t)) ^ k) := by
  exact certify 1587721421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1997321421_4 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1997321421 + 2048000000 * t)) ^ k) := by
  exact certify 1997321421 2048000000 5 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_358921421_3 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (358921421 + 409600000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 358921421 409600000 t
  intro j q
  fin_cases j
  · exact cover_358921421_4 q
  · exact cover_768521421_4 q
  · exact cover_1178121421_4 q
  · exact cover_1587721421_4 q
  · exact cover_1997321421_4 q

private theorem cover_31241421_2 (residual : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (31241421 + 81920000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 31241421 81920000 t
  intro j q
  fin_cases j
  · exact cover_31241421_3 q
  · exact cover_113161421_3 residual q
  · exact cover_195081421_3 q
  · exact cover_277001421_3 q
  · exact cover_358921421_3 q

private theorem cover_47625421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (47625421 + 81920000 * t)) ^ k) := by
  exact certify 47625421 81920000 3 5 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_64009421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (64009421 + 81920000 * t)) ^ k) := by
  exact certify 64009421 81920000 2 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_80393421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (80393421 + 81920000 * t)) ^ k) := by
  exact certify 80393421 81920000 12 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_14857421_1 (residual : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (14857421 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 14857421 16384000 t
  intro j q
  fin_cases j
  · exact cover_14857421_2 q
  · exact cover_31241421_2 residual q
  · exact cover_47625421_2 q
  · exact cover_64009421_2 q
  · exact cover_80393421_2 q

private theorem cover_1750221_0 (residual : H3) (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1750221 + 3276800 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 1750221 3276800 t
  intro j q
  fin_cases j
  · exact cover_1750221_1 q
  · exact cover_5027021_1 q
  · exact cover_8303821_1 q
  · exact cover_11580621_1 q
  · exact cover_14857421_1 residual q

private theorem cover_1955021_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1955021 + 16384000 * t)) ^ k) := by
  exact certify 1955021 16384000 11 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_5231821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (5231821 + 81920000 * t)) ^ k) := by
  exact certify 5231821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_21615821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (21615821 + 81920000 * t)) ^ k) := by
  exact certify 21615821 81920000 11 13 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_37999821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (37999821 + 81920000 * t)) ^ k) := by
  exact certify 37999821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_54383821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (54383821 + 81920000 * t)) ^ k) := by
  exact certify 54383821 81920000 5 7 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_70767821_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (70767821 + 81920000 * t)) ^ k) := by
  exact certify 70767821 81920000 12 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_5231821_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (5231821 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 5231821 16384000 t
  intro j q
  fin_cases j
  · exact cover_5231821_2 q
  · exact cover_21615821_2 q
  · exact cover_37999821_2 q
  · exact cover_54383821_2 q
  · exact cover_70767821_2 q

private theorem cover_8508621_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (8508621 + 16384000 * t)) ^ k) := by
  exact certify 8508621 16384000 3 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_11785421_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (11785421 + 16384000 * t)) ^ k) := by
  exact certify 11785421 16384000 13 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_15062221_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (15062221 + 16384000 * t)) ^ k) := by
  exact certify 15062221 16384000 1 2 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_1955021_0 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (1955021 + 3276800 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 1955021 3276800 t
  intro j q
  fin_cases j
  · exact cover_1955021_1 q
  · exact cover_5231821_1 q
  · exact cover_8508621_1 q
  · exact cover_11785421_1 q
  · exact cover_15062221_1 q

private theorem cover_2364621_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (2364621 + 16384000 * t)) ^ k) := by
  exact certify 2364621 16384000 3 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_5641421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (5641421 + 81920000 * t)) ^ k) := by
  exact certify 5641421 81920000 13 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_22025421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (22025421 + 81920000 * t)) ^ k) := by
  exact certify 22025421 81920000 3 5 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_38409421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (38409421 + 81920000 * t)) ^ k) := by
  exact certify 38409421 81920000 2 4 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_54793421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (54793421 + 81920000 * t)) ^ k) := by
  exact certify 54793421 81920000 7 9 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_71177421_2 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (71177421 + 81920000 * t)) ^ k) := by
  exact certify 71177421 81920000 9 11 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_5641421_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (5641421 + 16384000 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 5641421 16384000 t
  intro j q
  fin_cases j
  · exact cover_5641421_2 q
  · exact cover_22025421_2 q
  · exact cover_38409421_2 q
  · exact cover_54793421_2 q
  · exact cover_71177421_2 q

private theorem cover_8918221_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (8918221 + 16384000 * t)) ^ k) := by
  exact certify 8918221 16384000 13 14 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_12195021_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (12195021 + 16384000 * t)) ^ k) := by
  exact certify 12195021 16384000 11 12 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_15471821_1 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (15471821 + 16384000 * t)) ^ k) := by
  exact certify 15471821 16384000 14 15 t (by decide) (by decide) (by decide) (by decide)

private theorem cover_2364621_0 (t : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (2364621 + 3276800 * t)) ^ k) := by
  apply lift_five (fun m => ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * (m)) ^ k)) 2364621 3276800 t
  intro j q
  fin_cases j
  · exact cover_2364621_1 q
  · exact cover_5641421_1 q
  · exact cover_8918221_1 q
  · exact cover_12195021_1 q
  · exact cover_15471821_1 q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 n _ hn hr
  have combine (a : ℕ) (h125 : a % 125 = 105) (h2p : n % 131072 = a % 131072)
      (small : a < 16384000) : n % 16384000 = a := by
    have base : n ≡ 105 [MOD 125] := by
      exact (show n ≡ 105 [MOD 1000] from hn).of_dvd (by decide)
    have h := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 125 131072)).mp
      ⟨base.trans (show 105 ≡ a [MOD 125] from h125.symm),h2p⟩
    exact Eq.trans h (Nat.mod_eq_of_lt small)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h
  · have hm := combine 12847105 (by decide) h (by decide)
    have hn' : n = 5 * (2569421 + 3276800 * (n / 16384000)) := by omega
    simpa only [← hn'] using (cover_2569421_0 h1 (n / 16384000))
  · have hm := combine 4655105 (by decide) h (by decide)
    have hn' : n = 5 * (931021 + 3276800 * (n / 16384000)) := by omega
    simpa only [← hn'] using (cover_931021_0 h2 (n / 16384000))
  · have hm := combine 559105 (by decide) h (by decide)
    have hn' : n = 5 * (111821 + 3276800 * (n / 16384000)) := by omega
    simpa only [← hn'] using (cover_111821_0 (n / 16384000))
  · have hm := combine 8751105 (by decide) h (by decide)
    have hn' : n = 5 * (1750221 + 3276800 * (n / 16384000)) := by omega
    simpa only [← hn'] using (cover_1750221_0 h3 (n / 16384000))
  · have hm := combine 9775105 (by decide) h (by decide)
    have hn' : n = 5 * (1955021 + 3276800 * (n / 16384000)) := by omega
    simpa only [← hn'] using (cover_1955021_0 (n / 16384000))
  · have hm := combine 11823105 (by decide) h (by decide)
    have hn' : n = 5 * (2364621 + 3276800 * (n / 16384000)) := by omega
    simpa only [← hn'] using (cover_2364621_0 (n / 16384000))

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1
