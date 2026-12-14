import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1

-- Bound the simple components receiving an odd prime factor of the successor.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ r ∈ S, r.Prime ∧ ¬ r ∣ b) →
      u * (∏ r ∈ S, (1 + r)) = (2 * b) * ∏ r ∈ S, r →
      Odd a → ∀ q ∈ S, q ∣ 2 ^ a + 1 → (orderOf (-2 : ZMod q)).Prime →
        ∀ r ∈ S, r ∣ 1 + q → r ≤ B

-- A prime equal to seven modulo eight cannot divide an odd power of two plus one.
def H2 : Prop :=
  ∀ a q : ℕ, Odd a → q.Prime → q ∣ 2 ^ a + 1 → ¬ 8 ∣ 1 + q

-- In a squarefree product the primes above the cutoff can be cancelled.
-- The surviving simple primes contribute at most a divisor of the factorial.
def H3 : Prop :=
  ∀ (d e c B : ℕ) (S : Finset ℕ), (∀ r ∈ S, r.Prime) →
    d ∣ (2 ^ e * c) * ∏ r ∈ S, r → (∀ r ∈ S, r ∣ d → r ≤ B) →
    ¬ 8 ∣ d → d ∣ 4 * c * B.factorial

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2.H2 := by
  classical
  intro hcut htwo hcancel c hc hpower
  obtain ⟨B, hB⟩ := hcut c hc hpower
  let T := Finset.range (4 * c * B.factorial)
  refine ⟨T.sup (fun q => orderOf (-2 : ZMod q)), ?_⟩
  intro a S b u ha hcard hsub hpr E ho q hq hseed horder
  have hd : 1 + q ∣ u * (∏ r ∈ S, (1 + r)) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r) hq) u
  rw [E] at hd
  have he : 2 * b = 2 ^ (a + 1) * c := by dsimp [b]; ring
  rw [he] at hd
  have h := hcancel (1 + q) (a + 1) c B S (fun r hr => (hpr r hr).1) hd
    (hB a S ha hcard hsub hpr E ho q hq hseed horder) (htwo a q ho (hpr q hq).1 hseed)
  have cp := hc.pos
  have fp := Nat.factorial_pos B
  have hle := Nat.le_of_dvd (by positivity : 0 < 4 * c * B.factorial) h
  exact Finset.le_sup (f := fun r => orderOf (-2 : ZMod r)) (show q ∈ T from
    Finset.mem_range.mpr (by omega))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R2_H2_R1
