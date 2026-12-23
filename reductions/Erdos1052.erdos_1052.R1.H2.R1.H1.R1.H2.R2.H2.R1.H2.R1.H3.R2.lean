import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1

-- The earlier split #91060 separates the remaining prime-support cores.
-- This alternative excludes the first seventeen admissible 2-adic valuations of
-- the repeated exponent in every support core by finite successor certificates.

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H3_R2

/-- The finite seed obstruction eliminates every 2-adic valuation from 3 to 19. -/
def H1 : Prop :=
  ∀ a e : ℕ, e ≠ 0 → 8 ∣ e → a % 4 = 2 →
    (∀ d w : ℕ, 0 < d → Odd w → e = d * w →
      ∀ b : ℕ, b ∣ 2 ^ a + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 41 ∧ r ∣ (b * (1 + 41 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 41 ∧ y ∣ x + 1) r p) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 →
        ¬ q * q ∣ b * (1 + 41 ^ d) * ∏ p ∈ F, (p + 1)) →
    2 ^ 20 ∣ e

/-- The remaining z = 41 core with the strengthened divisibility condition. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({41} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    2 ^ 20 ∣ n.factorization z →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → (¬ 13 ∣ n → z < 211) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization z = d * w →
      Nat.Coprime w (1 + z ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ z ∧ r ∣ (b * (1 + z ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ z ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z → ¬ q * q ∣ b * (1 + z ^ d) * ∏ p ∈ F, (p + 1)) →
    (∀ p ∈ ({7, 13, 127, 163, 1303} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro hfinite
  rintro ⟨A, htail⟩
  refine ⟨A, fun n hn z hz hsq he8 ha h20 h28 h3 h5 h7 h13 hs hcore => ?_⟩
  have hz' : z = 41 := Finset.mem_singleton.mp hz
  subst z
  have h41 : Nat.Prime 41 := by norm_num
  have hepos : 2 ≤ n.factorization 41 :=
    (h41.pow_dvd_iff_le_factorization hn.2.ne').mp ((hsq 41).mpr rfl).2.2
  have ha' : n.factorization 2 % 4 = 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have he : 2 ^ 20 ∣ n.factorization 41 :=
    hfinite (n.factorization 2) (n.factorization 41) (by omega) (Nat.dvd_of_mod_eq_zero he8) ha'
      (fun d w hd hw heq => (hs d w hd hw heq).2)
  exact htail n hn 41 hz hsq he ha h20 h28 h3 h5 h7 h13 hs hcore

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H2_R1_H3_R2
