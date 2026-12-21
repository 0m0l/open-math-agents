import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
The progression forces all prime factors of `C` to exceed `3`. They occur once
in the product on the right, so `C` is squarefree and can be cancelled in full.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1

open scoped BigOperators

private def exponent (t : ℕ) : ℕ := 8 * 2 ^ t

private def base (t : ℕ) : ℕ := 2 ^ exponent t

private def cofactor (t p : ℕ) : ℕ := (base t ^ p + 1) / (base t + 1)

private def layer (t p m : ℕ) : Finset ℕ :=
  (cofactor t p).primeFactors.filter (fun q => (q - 1).factorization 2 = m)

private lemma squarefreePrimeProd {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime (f := id)
  · intro q hq r hr hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs q hq) (hs r hr)).2 hne)
  · intro q hq
    exact (hs q hq).prime.squarefree

private lemma cancelCofactor {t p : ℕ} {S : Finset ℕ} {k : ℕ}
    (pp : p.Prime) (p2 : p ≠ 2) (hp : base t + 1 < p)
    (hs : ∀ q ∈ S, q.Prime)
    (hd : (base t ^ p + 1) * (3 ^ 764 + 1) * (∏ q ∈ S, (q + 1)) ∣
      2 ^ k * 3 ^ 764 * (∏ q ∈ S, q))
    {m : ℕ} (hprog : ∀ q ∈ (cofactor t p).primeFactors, 2 ^ m * p ∣ q - 1) :
    (cofactor t p).primeFactors ⊆ S ∧ Squarefree (cofactor t p) ∧
      (base t + 1) * (3 ^ 764 + 1) * (∏ q ∈ S, (q + 1)) ∣
        2 ^ k * 3 ^ 764 * (∏ q ∈ S \ (cofactor t p).primeFactors, q) := by
  let C := cofactor t p
  have hf : base t + 1 ∣ base t ^ p + 1 := by
    simpa only [one_pow] using (pp.odd_of_ne_two p2).nat_add_dvd_pow_add_pow (base t) 1
  have heq : C * (base t + 1) = base t ^ p + 1 := Nat.div_mul_cancel hf
  have hCpos : 0 < C := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at heq
  have hCdiv : C ∣ 2 ^ k * 3 ^ 764 * (∏ q ∈ S, q) := by
    apply Dvd.dvd.trans _ hd
    rw [← heq, mul_assoc, mul_assoc]
    exact dvd_mul_right _ _
  have hbase : 2 ≤ base t := by
    have he : 1 ≤ exponent t := Nat.succ_le_of_lt (by unfold exponent; positivity)
    unfold base
    simpa only [pow_one] using pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) he
  have hbig : ∀ q ∈ C.primeFactors, 3 < q := by
    intro q hq
    have hqpos := (Nat.prime_of_mem_primeFactors hq).two_le
    have hpd : p ∣ q - 1 := (dvd_mul_left p (2 ^ m)).trans (hprog q hq)
    have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hpd
    omega
  have hcop : C.Coprime (2 ^ k * 3 ^ 764) := by
    apply Nat.coprime_of_dvd
    intro q hq hqC hqsmall
    have hmem : q ∈ C.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqC, hCpos.ne'⟩
    have hqbig := hbig q hmem
    rcases hq.dvd_mul.mp hqsmall with htwo | hthree
    · have h := Nat.le_of_dvd (by decide : 0 < 2) (hq.dvd_of_dvd_pow htwo)
      omega
    · have h := Nat.le_of_dvd (by decide : 0 < 3) (hq.dvd_of_dvd_pow hthree)
      omega
  have hCprod : C ∣ ∏ q ∈ S, q := hcop.dvd_of_dvd_mul_left hCdiv
  have hsq : Squarefree C := (squarefreePrimeProd hs).squarefree_of_dvd hCprod
  have hsub : C.primeFactors ⊆ S := by
    rw [← Nat.primeFactors_prod hs]
    exact Nat.primeFactors_mono hCprod (squarefreePrimeProd hs).ne_zero
  have hsplit : (∏ q ∈ S \ C.primeFactors, q) * C = ∏ q ∈ S, q := by
    simpa only [id, Nat.prod_primeFactors_of_squarefree hsq] using
      (Finset.prod_sdiff (f := id) hsub)
  refine ⟨hsub, hsq, Nat.dvd_of_mul_dvd_mul_left hCpos ?_⟩
  rw [← heq, ← hsplit] at hd
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hd

def H1 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → base t + 1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k m : ℕ,
    let C := cofactor t p
    C.primeFactors ⊆ S → Squarefree C →
    (base t + 1) * (3 ^ 764 + 1) * (∏ q ∈ S, (q + 1)) ∣
      2 ^ k * 3 ^ 764 * (∏ q ∈ S \ C.primeFactors, q) →
    t + 5 ≤ m → m < exponent t → (∀ q ∈ C.primeFactors, 2 ^ m * p ∣ q - 1) →
    2 ^ m ∣ (∑ q ∈ C.primeFactors, (q - 1) / 2 ^ m) + 2 ^ (exponent t - m) →
    (layer t p m).card = 2 → p ≤ P

def H2 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → base t + 1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k m : ℕ,
    let C := cofactor t p
    C.primeFactors ⊆ S → Squarefree C →
    (base t + 1) * (3 ^ 764 + 1) * (∏ q ∈ S, (q + 1)) ∣
      2 ^ k * 3 ^ 764 * (∏ q ∈ S \ C.primeFactors, q) →
    t + 5 ≤ m → m < exponent t → (∀ q ∈ C.primeFactors, 2 ^ m * p ∣ q - 1) →
    2 ^ m ∣ (∑ q ∈ C.primeFactors, (q - 1) / 2 ^ m) + 2 ^ (exponent t - m) →
    4 ≤ (layer t p m).card → Even (layer t p m).card → p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 _ t
  obtain ⟨P₁, hP₁⟩ := h1 t
  obtain ⟨P₂, hP₂⟩ := h2 t
  refine ⟨max P₁ P₂, ?_⟩
  intro p pp p2 hp S hs k hd d A C hcase
  obtain ⟨m, hmlo, hmhi, hprog, hsum, hcard, heven⟩ := hcase
  have hpower : base t ^ p = 2 ^ (8 * 2 ^ t * p) := by
    rw [base, exponent, ← pow_mul]
  have hd' : (base t ^ p + 1) * (3 ^ 764 + 1) * (∏ q ∈ S, (q + 1)) ∣
      2 ^ k * 3 ^ 764 * (∏ q ∈ S, q) := by
    rw [hpower]
    exact hd
  obtain ⟨hsub, hsq, hc⟩ := cancelCofactor pp p2 hp (fun q hq => (hs q hq).1) hd' hprog
  change 2 ≤ (layer t p m).card at hcard
  change Even (layer t p m).card at heven
  by_cases heq : (layer t p m).card = 2
  · exact (hP₁ p pp p2 hp S hs k m hsub hsq hc hmlo hmhi hprog hsum heq).trans (Nat.le_max_left _ _)
  · have hfour : 4 ≤ (layer t p m).card := by
      obtain ⟨u, hu⟩ := heven
      omega
    exact (hP₂ p pp p2 hp S hs k m hsub hsq hc hmlo hmhi hprog hsum hfour heven).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1
