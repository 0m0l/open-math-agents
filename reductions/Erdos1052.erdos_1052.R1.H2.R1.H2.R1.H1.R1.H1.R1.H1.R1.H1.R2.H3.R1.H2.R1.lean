import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1

/-!
The four primes forced by the binary shift leave room for at most two new
squared odd primes. Each of three exponent residues of 5441 forces three new
ones. The remaining alternatives are 2 modulo 4 and divisible by 256.
-/

namespace Erdos1052ExponentBranch

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1 (prime_of_cert)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2
  (dvd_base_of_mod kernel_component_dvd_2n)

set_option maxRecDepth 16000 in
private theorem prime14802241 : Nat.Prime 14802241 := by
  apply prime_of_cert 14802241 14 [2, 2, 2, 2, 2, 2, 3, 5, 17, 907] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime14814337 : Nat.Prime 14814337 := by
  apply prime_of_cert 14814337 7 [2, 2, 2, 2, 2, 2, 2, 3, 173, 223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime6131 : Nat.Prime 6131 := by
  apply prime_of_cert 6131 2 [2, 5, 613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime2861 : Nat.Prime 2861 := by
  apply prime_of_cert 2861 2 [2, 2, 5, 11, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime57221 : Nat.Prime 57221 := by
  apply prime_of_cert 57221 2 [2, 2, 5, 2861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · exact prime2861

set_option maxRecDepth 16000 in
private theorem prime106545503 : Nat.Prime 106545503 := by
  apply prime_of_cert 106545503 5 [2, 7, 7, 19, 57221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime57221

set_option maxRecDepth 16000 in
private theorem prime213091007 : Nat.Prime 213091007 := by
  apply prime_of_cert 213091007 5 [2, 106545503] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl
  · decide
  · exact prime106545503

set_option maxRecDepth 16000 in
private theorem prime352381995727760867521 : Nat.Prime 352381995727760867521 := by
  apply prime_of_cert 352381995727760867521 47 [2, 2, 2, 2, 2, 2, 3, 5, 191, 1471, 6131, 213091007] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime6131
  · exact prime213091007

set_option maxRecDepth 16000 in
private theorem prime117413 : Nat.Prime 117413 := by
  apply prime_of_cert 117413 2 [2, 2, 149, 197] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime13187 : Nat.Prime 13187 := by
  apply prime_of_cert 13187 2 [2, 19, 347] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime2611027 : Nat.Prime 2611027 := by
  apply prime_of_cert 2611027 2 [2, 3, 3, 11, 13187] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime13187

set_option maxRecDepth 16000 in
private theorem prime2064329 : Nat.Prime 2064329 := by
  apply prime_of_cert 2064329 3 [2, 2, 2, 7, 191, 193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime45717830916109171 : Nat.Prime 45717830916109171 := by
  apply prime_of_cert 45717830916109171 2 [2, 3, 5, 7, 13, 41, 241, 821, 2064329] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime2064329

set_option maxRecDepth 16000 in
private theorem prime56511090512111728150419717934273 : Nat.Prime 56511090512111728150419717934273 := by
  apply prime_of_cert 56511090512111728150419717934273 10 [2, 2, 2, 2, 2, 2, 3, 3, 7, 117413, 2611027, 45717830916109171] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime117413
  · exact prime2611027
  · exact prime45717830916109171

set_option maxRecDepth 16000 in
private theorem prime10529 : Nat.Prime 10529 := by
  apply prime_of_cert 10529 3 [2, 2, 2, 2, 2, 7, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime1347713 : Nat.Prime 1347713 := by
  apply prime_of_cert 1347713 3 [2, 2, 2, 2, 2, 2, 2, 10529] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime10529

set_option maxRecDepth 16000 in
private theorem prime14403713 : Nat.Prime 14403713 := by
  apply prime_of_cert 14403713 3 [2, 2, 2, 2, 2, 2, 2, 131, 859] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime755567 : Nat.Prime 755567 := by
  apply prime_of_cert 755567 5 [2, 7, 29, 1861] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime50580677249 : Nat.Prime 50580677249 := by
  apply prime_of_cert 50580677249 3 [2, 2, 2, 2, 2, 2, 2, 523, 755567] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime755567

set_option maxRecDepth 16000 in
private theorem prime4721 : Nat.Prime 4721 := by
  apply prime_of_cert 4721 6 [2, 2, 2, 2, 5, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime2417153 : Nat.Prime 2417153 := by
  apply prime_of_cert 2417153 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 4721] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime4721

set_option maxRecDepth 16000 in
private theorem prime51001 : Nat.Prime 51001 := by
  apply prime_of_cert 51001 7 [2, 2, 2, 3, 5, 5, 5, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime39168769 : Nat.Prime 39168769 := by
  apply prime_of_cert 39168769 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 51001] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime51001

set_option maxRecDepth 16000 in
private theorem prime11831 : Nat.Prime 11831 := by
  apply prime_of_cert 11831 7 [2, 5, 7, 13, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option maxRecDepth 16000 in
private theorem prime4495781 : Nat.Prime 4495781 := by
  apply prime_of_cert 4495781 2 [2, 2, 5, 19, 11831] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · exact prime11831

set_option maxRecDepth 16000 in
private theorem prime2831263042561 : Nat.Prime 2831263042561 := by
  apply prime_of_cert 2831263042561 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 41, 4495781] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact prime4495781

private theorem remainingResidues (e : ℕ) (he : Even e)
    (h8 : e % 8 ≠ 4) (h16 : e % 16 ≠ 8) (h32 : e % 32 ≠ 16)
    (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64) (h256 : e % 256 ≠ 128) :
    e % 4 = 2 ∨ 256 ∣ e := by
  have h2 : e % 2 = 0 := Nat.even_iff.mp he
  by_cases h4 : e % 4 = 2
  · exact Or.inl h4
  · right
    rw [Nat.dvd_iff_mod_eq_zero]
    have z4 : e % 4 = 0 := by omega
    have z8 : e % 8 = 0 := by omega
    have z16 : e % 16 = 0 := by omega
    have z32 : e % 32 = 0 := by omega
    have z64 : e % 64 = 0 := by omega
    have z128 : e % 128 = 0 := by omega
    omega

theorem repeatPrimeCases {n : ℕ} {S : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ p ∈ S, 128 ≤ p)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (base : ({5441, 65537, 335631827046798245410603730138717057,
      63406006407727721042109834220642811713} : Finset ℕ) ⊆ S)
    (card : S.card ≤ 6)
    (he : Even (n.factorization 5441))
    (h8 : n.factorization 5441 % 8 ≠ 4)
    (h16 : n.factorization 5441 % 16 ≠ 8)
    (h64 : n.factorization 5441 % 64 ≠ 32) :
    (n.factorization 5441 % 4 = 2 ∧ 14802241 ^ 2 ∣ n) ∨
      256 ∣ n.factorization 5441 := by
  obtain ⟨K, K', P, hP, hK, hK1, hKr, eqProd, hmem⟩ := setup7 hu hS h2
  obtain ⟨closed, _, unique, _, _, _, _, _⟩ := facts hP hK eqProd
  have notThree : 3 ∉ S := fun hm => (by decide : ¬ 128 ≤ 3) (hadm 3 hm)
  have notFive : 5 ∉ S := fun hm => (by decide : ¬ 128 ≤ 5) (hadm 5 hm)
  have m5 := (hmem 5).2 ⟨by decide, by decide, h5, notFive⟩
  have m5441 : 5441 ∈ S := base (by decide)
  have component := kernel_component_dvd_2n hu hS h2 m5441
    (by decide : Nat.Prime 5) (by decide) h5 notFive
  have shiftedDvd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hk : n.factorization 5441 % (2 * k) = k) (hd : p ∣ 5441 ^ k + 1) : p ∣ n := by
    have shift := dvd_base_of_mod hk hd
    have hd₂ := (shift.trans (dvd_mul_right _ _)).trans component
    exact (hp.dvd_mul.mp hd₂).resolve_left
      (fun ht => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ht))
  have forceThree {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hk : n.factorization 5441 % (2 * k) = k)
      (hd : p ∣ 5441 ^ k + 1) (hd3 : 3 ∣ p + 1) : p ∈ S := by
    by_contra hs
    have mp := (hmem p).2 ⟨hp, hp2, shiftedDvd hp hp2 hk hd, hs⟩
    exact hp5 (unique 3 (by decide) (by decide) notThree p mp 5 m5 hd3 (by decide))
  have forceSmall {p q k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
      (hk : n.factorization 5441 % (2 * k) = k) (hd : p ∣ 5441 ^ k + 1)
      (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 2100)
      (hout : q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ))
      (hdq : q ∣ p + 1) : p ∈ S := by
    have hnq : ¬ q ∣ n := fun hdn => hout (by simpa using small q hq hdn hlt)
    have notQ : q ∉ S := fun hqS =>
      hnq ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hS q).1 hqS).2.2)
    by_contra hs
    have mp := (hmem p).2 ⟨hp, hp2, shiftedDvd hp hp2 hk hd, hs⟩
    exact hnq (((hmem q).1 (closed q hq hq2 notQ p mp hdq)).2.2.1)
  have overflow {p q r : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
      (hc : ({5441, 65537, 335631827046798245410603730138717057,
        63406006407727721042109834220642811713, p, q, r} : Finset ℕ).card = 7) : False := by
    have sub : ({5441, 65537, 335631827046798245410603730138717057,
        63406006407727721042109834220642811713, p, q, r} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at base ⊢
      exact ⟨base.1, base.2.1, base.2.2.1, base.2.2.2, hp, hq, hr⟩
    have lower := Finset.card_le_card sub
    rw [hc] at lower
    exact (by decide : ¬ 7 ≤ 6) (lower.trans card)
  have h32 : n.factorization 5441 % 32 ≠ 16 := by
    intro h
    exact overflow
      (forceSmall (k := 16) prime14814337 (by decide) h (by decide +kernel)
        (show Nat.Prime 11 by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (forceSmall (k := 16) prime352381995727760867521 (by decide) h (by decide +kernel)
        (show Nat.Prime 41 by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (forceSmall (k := 16) prime56511090512111728150419717934273 (by decide) h (by decide +kernel)
        (show Nat.Prime 83 by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide +kernel)
  have h128 : n.factorization 5441 % 128 ≠ 64 := by
    intro h
    exact overflow
      (forceThree (k := 64) prime1347713 (by decide) (by decide) h
        (by decide +kernel) (by decide +kernel))
      (forceSmall (k := 64) prime14403713 (by decide) h (by decide +kernel)
        (show Nat.Prime 13 by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (forceSmall (k := 64) prime50580677249 (by decide) h (by decide +kernel)
        (show Nat.Prime 83 by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide +kernel)
  have h256 : n.factorization 5441 % 256 ≠ 128 := by
    intro h
    exact overflow
      (forceThree (k := 128) prime2417153 (by decide) (by decide) h
        (by decide +kernel) (by decide +kernel))
      (forceSmall (k := 128) prime39168769 (by decide) h (by decide +kernel)
        (show Nat.Prime 23 by decide) (by decide) (by decide) (by decide) (by decide +kernel))
      (forceSmall (k := 128) prime2831263042561 (by decide) h (by decide +kernel)
        (show Nat.Prime 1361 by norm_num) (by decide) (by decide) (by decide) (by decide +kernel))
      (by decide +kernel)
  rcases remainingResidues _ he h8 h16 h32 h64 h128 h256 with h | h
  · have hm := forceSmall (k := 2) prime14802241 (by decide) h (by decide +kernel)
      (show Nat.Prime 13 by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    exact Or.inl ⟨h, ((hS _).1 hm).2.2⟩
  · exact Or.inr h

end Erdos1052ExponentBranch

-- Credit: @CelestiaDominance
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1_H2_R1

open scoped BigOperators

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    ¬43 ∣ padicValNat 2 n → 17 ∣ padicValNat 2 n →
    Even (n.factorization 5441) → (({5441,65537,335631827046798245410603730138717057,
    63406006407727721042109834220642811713} : Finset ℕ) ⊆ S ∧
  S.card ≤ 6 ∧ 128 ∣ n.factorization 65537 ∧
  n.factorization 5441 % 8 ≠ 4 ∧ n.factorization 5441 % 16 ≠ 8 ∧
  n.factorization 5441 % 64 ≠ 32 ∧
  (∀ z ∈ S, z ≠ 5441 → z ≠ 65537 → 25606 ≤ z) ∧
  (∀ r ∈ ([13,31,41,73,83,109,229] : List ℕ), ¬r ∣ padicValNat 2 n)) →
    n.factorization 5441 % 4 = 2 → 14802241 ^ 2 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → ¬ 11 ∣ padicValNat 2 n →
    ¬43 ∣ padicValNat 2 n → 17 ∣ padicValNat 2 n →
    Even (n.factorization 5441) → (({5441,65537,335631827046798245410603730138717057,
    63406006407727721042109834220642811713} : Finset ℕ) ⊆ S ∧
  S.card ≤ 6 ∧ 128 ∣ n.factorization 65537 ∧
  n.factorization 5441 % 8 ≠ 4 ∧ n.factorization 5441 % 16 ≠ 8 ∧
  n.factorization 5441 % 64 ≠ 32 ∧
  (∀ z ∈ S, z ≠ 5441 → z ≠ 65537 → 25606 ≤ z) ∧
  (∀ r ∈ ([13,31,41,73,83,109,229] : List ℕ), ¬r ∣ padicValNat 2 n)) →
    256 ∣ n.factorization 5441 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hu hns S hS sz prod h4 h3n h5 h7n h19 hall h16n h64n h31 small
    h223 h607 h48 thick hcard ha f hn3 hn7 e16 ec hn5 hn11 h43 h17 he extras
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  have existing := extras
  obtain ⟨base, upper, _, e8, e16', e64, _, _⟩ := existing
  rcases Erdos1052ExponentBranch.repeatPrimeCases hu hS (fun p hp => (sz p hp).1)
    h2 h5 small base upper he e8 e16' e64 with ⟨hres, hsquare⟩ | hdiv
  · exact (hA n hu hns S hS sz prod h4 h3n h5 h7n h19 hall h16n h64n h31 small
      h223 h607 h48 thick hcard ha f hn3 hn7 e16 ec hn5 hn11 h43 h17 he extras
      hres hsquare).trans (Nat.le_max_left _ _)
  · exact (hB n hu hns S hS sz prod h4 h3n h5 h7n h19 hall h16n h64n h31 small
      h223 h607 h48 thick hcard ha f hn3 hn7 e16 ec hn5 hn11 h43 h17 he extras
      hdiv).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H3_R1_H2_R1
