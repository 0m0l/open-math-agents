import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, base, exp, m, acc =>
    let acc' := match Nat.beq (exp % 2) 1 with
      | true => (acc * base) % m
      | false => acc
    powModAux fuel ((base * base) % m) (exp / 2) m acc'

lemma powModAux_eq :
    ∀ (fuel base exp m acc : ℕ), 0 < m → exp < 2 ^ fuel → acc < m →
      powModAux fuel base exp m acc = (acc * base ^ exp) % m
  | 0, base, exp, m, acc, _, hexp, hacc => by
    have h0 : exp = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst h0
    simp [powModAux, Nat.mod_eq_of_lt hacc]
  | fuel + 1, base, exp, m, acc, hm, hexp, hacc => by
    have hexp2 : exp / 2 < 2 ^ fuel := by
      rw [pow_succ'] at hexp
      omega
    have hdiv : 2 * (exp / 2) + exp % 2 = exp := Nat.div_add_mod exp 2
    have hbase_mod : (base * base) % m ≡ base * base [MOD m] := Nat.mod_modEq (base * base) m
    rcases Nat.mod_two_eq_zero_or_one exp with hr0 | hr1
    · have hbeq : Nat.beq (exp % 2) 1 = false := by rw [hr0]; rfl
      dsimp only [powModAux]
      rw [hbeq, powModAux_eq fuel ((base * base) % m) (exp / 2) m acc hm hexp2 hacc]
      set e := exp / 2
      have hpow_mod : ((base * base) % m) ^ e ≡ (base * base) ^ e [MOD m] := hbase_mod.pow e
      have hmul : acc * ((base * base) % m) ^ e ≡ acc * (base * base) ^ e [MOD m] :=
        (Nat.ModEq.refl acc).mul hpow_mod
      have hexp_eq : exp = 2 * e := by omega
      have hrhs : acc * (base * base) ^ e = acc * base ^ exp := by
        rw [hexp_eq, pow_mul, sq]
      simpa [Nat.ModEq, hrhs] using hmul
    · have hbeq : Nat.beq (exp % 2) 1 = true := by rw [hr1]; rfl
      have hacc' : (acc * base) % m < m := Nat.mod_lt _ hm
      dsimp only [powModAux]
      rw [hbeq, powModAux_eq fuel ((base * base) % m) (exp / 2) m ((acc * base) % m) hm hexp2 hacc']
      set e := exp / 2
      have hpow_mod : ((base * base) % m) ^ e ≡ (base * base) ^ e [MOD m] := hbase_mod.pow e
      have hacc_mod : (acc * base) % m ≡ acc * base [MOD m] := Nat.mod_modEq (acc * base) m
      have hmul :
          ((acc * base) % m) * ((base * base) % m) ^ e ≡
            (acc * base) * (base * base) ^ e [MOD m] :=
        hacc_mod.mul hpow_mod
      have hexp_eq : exp = 2 * e + 1 := by omega
      have hrhs : (acc * base) * (base * base) ^ e = acc * base ^ exp := by
        rw [hexp_eq, pow_succ, pow_mul, sq]
        ring
      simpa [Nat.ModEq, hrhs] using hmul

def smallDivA (q : ℕ) : Bool :=
  Bool.or (Nat.beq (q % 3) 0)
    (Bool.or (Nat.beq (q % 5) 0)
      (Bool.or (Nat.beq (q % 7) 0)
        (Bool.or (Nat.beq (q % 11) 0)
          (Bool.or (Nat.beq (q % 13) 0)
            (Bool.or (Nat.beq (q % 17) 0)
              (Bool.or (Nat.beq (q % 19) 0)
                (Bool.or (Nat.beq (q % 23) 0)
                  (Bool.or (Nat.beq (q % 29) 0)
                    (Bool.or (Nat.beq (q % 31) 0)
                      (Bool.or (Nat.beq (q % 37) 0)
                        (Nat.beq (q % 41) 0)))))))))))

def smallDivB (q : ℕ) : Bool :=
  Bool.or (Nat.beq (q % 43) 0)
    (Bool.or (Nat.beq (q % 47) 0)
      (Bool.or (Nat.beq (q % 53) 0)
        (Bool.or (Nat.beq (q % 59) 0)
          (Bool.or (Nat.beq (q % 61) 0)
            (Bool.or (Nat.beq (q % 67) 0)
              (Bool.or (Nat.beq (q % 71) 0)
                (Bool.or (Nat.beq (q % 73) 0)
                  (Bool.or (Nat.beq (q % 79) 0)
                    (Bool.or (Nat.beq (q % 83) 0)
                      (Bool.or (Nat.beq (q % 89) 0)
                        (Nat.beq (q % 97) 0)))))))))))

def smallDiv (q : ℕ) : Bool :=
  Bool.or (smallDivA q) (smallDivB q)

lemma not_prime_of_mod_zero {q p : ℕ} (hqp : q.Prime) (hp1 : 1 < p) (hpq : p < q)
    (h : Nat.beq (q % p) 0 = true) : False := by
  have hmod : q % p = 0 := Nat.eq_of_beq_eq_true h
  have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hqp.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

lemma smallDivA_false_of_prime {q : ℕ} (hq : 65536 < q) (hqp : q.Prime) :
    smallDivA q = false := by
  cases hs : smallDivA q
  · rfl
  · exfalso
    unfold smallDivA at hs
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | h2
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h2

lemma smallDivB_false_of_prime {q : ℕ} (hq : 65536 < q) (hqp : q.Prime) :
    smallDivB q = false := by
  cases hs : smallDivB q
  · rfl
  · exfalso
    unfold smallDivB at hs
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | hs
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    rcases Bool.or_eq_true_iff.mp hs with h | h2
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h
    · exact not_prime_of_mod_zero hqp (by omega) (by omega) h2

lemma smallDiv_false_of_prime {q : ℕ} (hq : 65536 < q) (hqp : q.Prime) :
    smallDiv q = false := by
  unfold smallDiv
  rw [smallDivA_false_of_prime hq hqp, smallDivB_false_of_prime hq hqp]
  rfl

def checkQ (q : ℕ) : Bool :=
  match smallDiv q with
  | true => true
  | false => Bool.not (Nat.beq (powModAux 23 2 (q - 1) (q * q) 1) 1)

def checkPair (j : ℕ) : Bool :=
  match checkQ (8 * (524288 + j) + 1) with
  | true => checkQ (8 * (524288 + j) + 7)
  | false => false

def checkTree : ℕ → ℕ → Bool
  | 0, start => checkPair start
  | d + 1, start =>
    match checkTree d start with
    | true => checkTree d (start + Nat.pow 2 d)
    | false => false

lemma checkTree_sound :
    ∀ (d start : ℕ), checkTree d start = true → ∀ i < 2 ^ d, checkPair (start + i) = true
  | 0, start, h, i, hi => by
    have hi0 : i = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hi0
    simpa [checkTree] using h
  | d + 1, start, h, i, hi => by
    dsimp only [checkTree] at h
    cases hL : checkTree d start <;> rw [hL] at h
    · contradiction
    · by_cases hlt : i < 2 ^ d
      · exact checkTree_sound d start hL i hlt
      · have hi' : i - 2 ^ d < 2 ^ d := by
          rw [pow_succ'] at hi
          omega
        have hR := checkTree_sound d (start + Nat.pow 2 d) h (i - 2 ^ d) hi'
        have heq : start + Nat.pow 2 d + (i - 2 ^ d) = start + i := by
          change start + 2 ^ d + (i - 2 ^ d) = start + i
          omega
        rwa [heq] at hR

theorem chunk0 : checkTree 13 (8192 * 0) = true := by decide +kernel
theorem chunk1 : checkTree 13 (8192 * 1) = true := by decide +kernel
theorem chunk2 : checkTree 13 (8192 * 2) = true := by decide +kernel
theorem chunk3 : checkTree 13 (8192 * 3) = true := by decide +kernel
theorem chunk4 : checkTree 13 (8192 * 4) = true := by decide +kernel
theorem chunk5 : checkTree 13 (8192 * 5) = true := by decide +kernel
theorem chunk6 : checkTree 13 (8192 * 6) = true := by decide +kernel
theorem chunk7 : checkTree 13 (8192 * 7) = true := by decide +kernel
theorem chunk8 : checkTree 13 (8192 * 8) = true := by decide +kernel
theorem chunk9 : checkTree 13 (8192 * 9) = true := by decide +kernel
theorem chunk10 : checkTree 13 (8192 * 10) = true := by decide +kernel
theorem chunk11 : checkTree 13 (8192 * 11) = true := by decide +kernel
theorem chunk12 : checkTree 13 (8192 * 12) = true := by decide +kernel
theorem chunk13 : checkTree 13 (8192 * 13) = true := by decide +kernel
theorem chunk14 : checkTree 13 (8192 * 14) = true := by decide +kernel
theorem chunk15 : checkTree 13 (8192 * 15) = true := by decide +kernel
theorem chunk16 : checkTree 13 (8192 * 16) = true := by decide +kernel
theorem chunk17 : checkTree 13 (8192 * 17) = true := by decide +kernel
theorem chunk18 : checkTree 13 (8192 * 18) = true := by decide +kernel
theorem chunk19 : checkTree 13 (8192 * 19) = true := by decide +kernel
theorem chunk20 : checkTree 13 (8192 * 20) = true := by decide +kernel
theorem chunk21 : checkTree 13 (8192 * 21) = true := by decide +kernel
theorem chunk22 : checkTree 13 (8192 * 22) = true := by decide +kernel
theorem chunk23 : checkTree 13 (8192 * 23) = true := by decide +kernel
theorem chunk24 : checkTree 13 (8192 * 24) = true := by decide +kernel
theorem chunk25 : checkTree 13 (8192 * 25) = true := by decide +kernel
theorem chunk26 : checkTree 13 (8192 * 26) = true := by decide +kernel
theorem chunk27 : checkTree 13 (8192 * 27) = true := by decide +kernel
theorem chunk28 : checkTree 13 (8192 * 28) = true := by decide +kernel
theorem chunk29 : checkTree 13 (8192 * 29) = true := by decide +kernel
theorem chunk30 : checkTree 13 (8192 * 30) = true := by decide +kernel
theorem chunk31 : checkTree 13 (8192 * 31) = true := by decide +kernel
theorem chunk32 : checkTree 13 (8192 * 32) = true := by decide +kernel
theorem chunk33 : checkTree 13 (8192 * 33) = true := by decide +kernel
theorem chunk34 : checkTree 13 (8192 * 34) = true := by decide +kernel
theorem chunk35 : checkTree 13 (8192 * 35) = true := by decide +kernel
theorem chunk36 : checkTree 13 (8192 * 36) = true := by decide +kernel
theorem chunk37 : checkTree 13 (8192 * 37) = true := by decide +kernel
theorem chunk38 : checkTree 13 (8192 * 38) = true := by decide +kernel
theorem chunk39 : checkTree 13 (8192 * 39) = true := by decide +kernel
theorem chunk40 : checkTree 13 (8192 * 40) = true := by decide +kernel
theorem chunk41 : checkTree 13 (8192 * 41) = true := by decide +kernel
theorem chunk42 : checkTree 13 (8192 * 42) = true := by decide +kernel
theorem chunk43 : checkTree 13 (8192 * 43) = true := by decide +kernel
theorem chunk44 : checkTree 13 (8192 * 44) = true := by decide +kernel
theorem chunk45 : checkTree 13 (8192 * 45) = true := by decide +kernel
theorem chunk46 : checkTree 13 (8192 * 46) = true := by decide +kernel
theorem chunk47 : checkTree 13 (8192 * 47) = true := by decide +kernel
theorem chunk48 : checkTree 13 (8192 * 48) = true := by decide +kernel
theorem chunk49 : checkTree 13 (8192 * 49) = true := by decide +kernel
theorem chunk50 : checkTree 13 (8192 * 50) = true := by decide +kernel
theorem chunk51 : checkTree 13 (8192 * 51) = true := by decide +kernel
theorem chunk52 : checkTree 13 (8192 * 52) = true := by decide +kernel
theorem chunk53 : checkTree 13 (8192 * 53) = true := by decide +kernel
theorem chunk54 : checkTree 13 (8192 * 54) = true := by decide +kernel
theorem chunk55 : checkTree 13 (8192 * 55) = true := by decide +kernel
theorem chunk56 : checkTree 13 (8192 * 56) = true := by decide +kernel
theorem chunk57 : checkTree 13 (8192 * 57) = true := by decide +kernel
theorem chunk58 : checkTree 13 (8192 * 58) = true := by decide +kernel
theorem chunk59 : checkTree 13 (8192 * 59) = true := by decide +kernel
theorem chunk60 : checkTree 13 (8192 * 60) = true := by decide +kernel
theorem chunk61 : checkTree 13 (8192 * 61) = true := by decide +kernel
theorem chunk62 : checkTree 13 (8192 * 62) = true := by decide +kernel
theorem chunk63 : checkTree 13 (8192 * 63) = true := by decide +kernel

lemma chunks_ok (k : ℕ) (hk : k < 64) : checkTree 13 (8192 * k) = true := by
  interval_cases k
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39, chunk40, chunk41, chunk42, chunk43, chunk44, chunk45, chunk46, chunk47, chunk48, chunk49, chunk50, chunk51, chunk52, chunk53, chunk54, chunk55, chunk56, chunk57, chunk58, chunk59, chunk60, chunk61, chunk62, chunk63]

lemma all_pairs_ok {j : ℕ} (hj : j < 524288) : checkPair j = true := by
  have hk : j / 8192 < 64 := by omega
  have hi : j % 8192 < 2 ^ 13 := by
    have : (2 : ℕ) ^ 13 = 8192 := by norm_num
    rw [this]
    exact Nat.mod_lt _ (by norm_num)
  have h := checkTree_sound 13 (8192 * (j / 8192)) (chunks_ok (j / 8192) hk) (j % 8192) hi
  rwa [Nat.div_add_mod j 8192] at h

lemma checkQ_spec {q : ℕ} (hqlo : 4194304 < q) (hq_le : q ≤ 8388608) (hqp : q.Prime)
    (hok : checkQ q = true) : ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1) := by
  intro hdvd
  have hsd : smallDiv q = false := smallDiv_false_of_prime (by omega) hqp
  unfold checkQ at hok
  rw [hsd] at hok
  have hm_gt1 : 1 < q * q := by nlinarith
  have hm_pos : 0 < q * q := by omega
  have hexp : q - 1 < 2 ^ 23 := by
    have : (2 : ℕ) ^ 23 = 8388608 := by norm_num
    omega
  have hpow_eq : powModAux 23 2 (q - 1) (q * q) 1 = 2 ^ (q - 1) % (q * q) := by
    rw [powModAux_eq 23 2 (q - 1) (q * q) 1 hm_pos hexp hm_gt1, one_mul]
  have h1le : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow (q - 1) 2 (by decide)
  have hdvd' : q * q ∣ 2 ^ (q - 1) - 1 := by rwa [← sq]
  have hmod1 : 1 ≡ 2 ^ (q - 1) [MOD q * q] := (Nat.modEq_iff_dvd' h1le).mpr hdvd'
  have hmod_val : 2 ^ (q - 1) % (q * q) = 1 := by
    rw [← hmod1, Nat.mod_eq_of_lt hm_gt1]
  have hpow1 : powModAux 23 2 (q - 1) (q * q) 1 = 1 := hpow_eq.trans hmod_val
  rw [hpow1] at hok
  exact absurd hok Bool.false_ne_true

lemma checkPair_split (j : ℕ) (h : checkPair j = true) :
    checkQ (8 * (524288 + j) + 1) = true ∧ checkQ (8 * (524288 + j) + 7) = true := by
  unfold checkPair at h
  cases h1 : checkQ (8 * (524288 + j) + 1)
  · rw [h1] at h
    exact absurd h Bool.false_ne_true
  · rw [h1] at h
    exact ⟨rfl, h⟩

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro q hqlo hq_le hqp hmod8
  have hj : q / 8 - 524288 < 524288 := by omega
  obtain ⟨h1, h7⟩ := checkPair_split (q / 8 - 524288) (all_pairs_ok hj)
  rcases hmod8 with hq1 | hq7
  · have hq_eq : q = 8 * (524288 + (q / 8 - 524288)) + 1 := by omega
    have hok : checkQ q = true := hq_eq.symm ▸ h1
    exact checkQ_spec hqlo hq_le hqp hok
  · have hq_eq : q = 8 * (524288 + (q / 8 - 524288)) + 7 := by omega
    have hok : checkQ q = true := hq_eq.symm ▸ h7
    exact checkQ_spec hqlo hq_le hqp hok
