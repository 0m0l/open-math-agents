import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1

/-!
Both signs in the Aurifeuillean factorization constrain a direct supplier
of 41. Its own half must contain a second primitive prime. The plus half
also has a forbidden successor when 9 does not divide (l-1)/2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=41) → padicValNat 2 n % 4=2 → 13∣n →
    ∀ l : ℕ, l ∣ padicValNat 2 n / 2 → l.Prime → 127<l →
    (¬ 9 ∣ (l-1)/2 → ¬ (2^l+2^((l+1)/2)+1).Prime) ∧
    (∀ p : ℕ, p.Prime → p ∣ 4^l+1 → 41 ∣ p+1 →
      ∃ q : ℕ, q.Prime ∧ q≠5 ∧ q≠p ∧ 4*l+1 ≤ q ∧
        (p*q ∣ 2^l+1-2^((l+1)/2) ∨ p*q ∣ 2^l+2^((l+1)/2)+1) ∧
        p*(4*l+1) ≤ 2^l+2^((l+1)/2)+1)

def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=41) → n.factorization 41 % 131072=0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 → padicValNat 2 n % 4=2 →
    (∀ p ∈ ({7,13,127,163,1303} : Finset ℕ), p∣n) →
    let l := (if 3 ∣ padicValNat 2 n / 2 then padicValNat 2 n / 2 / 3 else padicValNat 2 n / 2).minFac
    281 < l → (l%8=1 ∨ l%8=3) →
    (
    (¬ 9 ∣ (l-1)/2 → ¬ (2^l+2^((l+1)/2)+1).Prime) ∧
    (∀ p : ℕ, p.Prime → p ∣ 4^l+1 → 41 ∣ p+1 →
      ∃ q : ℕ, q.Prime ∧ q≠5 ∧ q≠p ∧ 4*l+1 ≤ q ∧
        (p*q ∣ 2^l+1-2^((l+1)/2) ∨ p*q ∣ 2^l+2^((l+1)/2)+1) ∧
        p*(4*l+1) ≤ 2^l+2^((l+1)/2)+1)) → l≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1.H2 := by
  rintro obstruction ⟨B,bound⟩
  refine ⟨B,?_⟩
  intro n hn rep he h20 h28 ha core large residue
  let b := padicValNat 2 n / 2
  let u := if 3 ∣ b then b/3 else b
  change 281 < u.minFac at large
  have u1 : u≠1 := by rintro h; simp [h] at large
  have idx : u.minFac∣b := by
    apply (Nat.minFac_dvd u).trans
    dsimp [u]
    split_ifs with div
    · exact Nat.div_dvd_of_dvd div
    · exact dvd_refl _
  exact bound n hn rep he h20 h28 ha core large residue
    (obstruction n hn rep ha (core 13 (by decide)) u.minFac idx (Nat.minFac_prime u1) (by omega))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1

