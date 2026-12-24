import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2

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
  | false => Bool.not (Nat.beq (powModAux 18 2 (q - 1) (q * q) 1) 1)

def checkPair (j : ℕ) : Bool :=
  match checkQ (8 * (8192 + j) + 1) with
  | true => checkQ (8 * (8192 + j) + 7)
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

theorem chunk0 : checkTree 11 0 = true := by decide +kernel
theorem chunk1 : checkTree 11 2048 = true := by decide +kernel
theorem chunk2 : checkTree 11 4096 = true := by decide +kernel
theorem chunk3 : checkTree 11 6144 = true := by decide +kernel
theorem chunk4 : checkTree 11 8192 = true := by decide +kernel
theorem chunk5 : checkTree 11 10240 = true := by decide +kernel
theorem chunk6 : checkTree 11 12288 = true := by decide +kernel
theorem chunk7 : checkTree 11 14336 = true := by decide +kernel
theorem chunk8 : checkTree 11 16384 = true := by decide +kernel
theorem chunk9 : checkTree 11 18432 = true := by decide +kernel
theorem chunk10 : checkTree 11 20480 = true := by decide +kernel
theorem chunk11 : checkTree 11 22528 = true := by decide +kernel

lemma all_pairs_ok {j : ℕ} (hj : j < 24576) : checkPair j = true := by
  by_cases h1 : j < 2048
  · simpa using checkTree_sound 11 0 chunk0 j (by simpa using h1)
  · by_cases h2 : j < 4096
    · have := checkTree_sound 11 2048 chunk1 (j - 2048) (by omega)
      rwa [show 2048 + (j - 2048) = j by omega] at this
    · by_cases h3 : j < 6144
      · have := checkTree_sound 11 4096 chunk2 (j - 4096) (by omega)
        rwa [show 4096 + (j - 4096) = j by omega] at this
      · by_cases h4 : j < 8192
        · have := checkTree_sound 11 6144 chunk3 (j - 6144) (by omega)
          rwa [show 6144 + (j - 6144) = j by omega] at this
        · by_cases h5 : j < 10240
          · have := checkTree_sound 11 8192 chunk4 (j - 8192) (by omega)
            rwa [show 8192 + (j - 8192) = j by omega] at this
          · by_cases h6 : j < 12288
            · have := checkTree_sound 11 10240 chunk5 (j - 10240) (by omega)
              rwa [show 10240 + (j - 10240) = j by omega] at this
            · by_cases h7 : j < 14336
              · have := checkTree_sound 11 12288 chunk6 (j - 12288) (by omega)
                rwa [show 12288 + (j - 12288) = j by omega] at this
              · by_cases h8 : j < 16384
                · have := checkTree_sound 11 14336 chunk7 (j - 14336) (by omega)
                  rwa [show 14336 + (j - 14336) = j by omega] at this
                · by_cases h9 : j < 18432
                  · have := checkTree_sound 11 16384 chunk8 (j - 16384) (by omega)
                    rwa [show 16384 + (j - 16384) = j by omega] at this
                  · by_cases h10 : j < 20480
                    · have := checkTree_sound 11 18432 chunk9 (j - 18432) (by omega)
                      rwa [show 18432 + (j - 18432) = j by omega] at this
                    · by_cases h11 : j < 22528
                      · have := checkTree_sound 11 20480 chunk10 (j - 20480) (by omega)
                        rwa [show 20480 + (j - 20480) = j by omega] at this
                      · have := checkTree_sound 11 22528 chunk11 (j - 22528) (by omega)
                        rwa [show 22528 + (j - 22528) = j by omega] at this

lemma checkQ_spec {q : ℕ} (hq65536 : 65536 < q) (hq_le : q ≤ 262144) (hqp : q.Prime)
    (hok : checkQ q = true) : ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1) := by
  intro hdvd
  have hsd : smallDiv q = false := smallDiv_false_of_prime hq65536 hqp
  unfold checkQ at hok
  rw [hsd] at hok
  have hm_gt1 : 1 < q * q := by nlinarith
  have hm_pos : 0 < q * q := by omega
  have hexp : q - 1 < 2 ^ 18 := by
    have : 2 ^ 18 = 262144 := by decide
    omega
  have hpow_eq : powModAux 18 2 (q - 1) (q * q) 1 = 2 ^ (q - 1) % (q * q) := by
    rw [powModAux_eq 18 2 (q - 1) (q * q) 1 hm_pos hexp hm_gt1, one_mul]
  have h1le : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow (q - 1) 2 (by decide)
  have hdvd' : q * q ∣ 2 ^ (q - 1) - 1 := by rwa [← sq]
  have hmod1 : 1 ≡ 2 ^ (q - 1) [MOD q * q] := (Nat.modEq_iff_dvd' h1le).mpr hdvd'
  have hmod_val : 2 ^ (q - 1) % (q * q) = 1 := by
    rw [← hmod1, Nat.mod_eq_of_lt hm_gt1]
  have hpow1 : powModAux 18 2 (q - 1) (q * q) 1 = 1 := hpow_eq.trans hmod_val
  rw [hpow1] at hok
  exact absurd hok Bool.false_ne_true

lemma checkPair_split (j : ℕ) (h : checkPair j = true) :
    checkQ (8 * (8192 + j) + 1) = true ∧ checkQ (8 * (8192 + j) + 7) = true := by
  unfold checkPair at h
  cases h1 : checkQ (8 * (8192 + j) + 1)
  · rw [h1] at h
    exact absurd h Bool.false_ne_true
  · rw [h1] at h
    exact ⟨rfl, h⟩

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro q hq65536 hq_le hqp hmod8
  have hj : q / 8 - 8192 < 24576 := by omega
  obtain ⟨h1, h7⟩ := checkPair_split (q / 8 - 8192) (all_pairs_ok hj)
  rcases hmod8 with hq1 | hq7
  · have hq_eq : q = 8 * (8192 + (q / 8 - 8192)) + 1 := by omega
    have hok : checkQ q = true := hq_eq.symm ▸ h1
    exact checkQ_spec hq65536 hq_le hqp hok
  · have hq_eq : q = 8 * (8192 + (q / 8 - 8192)) + 7 := by omega
    have hok : checkQ q = true := hq_eq.symm ▸ h7
    exact checkQ_spec hq65536 hq_le hqp hok
